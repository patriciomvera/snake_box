import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s38832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16040911055) (lf 8560117989505461846028) (lf 57349)) (node (lf 119309428007061) (lf 900827137522073616) (lf 8707691958588081111082) (lf 119309428007061)) (node (lf 31339638464533) (lf 1135007169977434140) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632502259728) (lf 1004407180038225934) (lf 12396644407632502259728) (lf 12396644407632502259728))) (node (node (lf 79791760605864921497911300) (lf 8255332411) (lf 1071944682177413140) (lf 79791760605864921497911300)) (node (lf 1351843) (lf 1008906383028650038) (lf 9003056044246666379320) (lf 1351843)) (node (lf 34638576115755) (lf 9298059819944828796958) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 1062972119015325738) (lf 1826967) (lf 1826967))) (node (node (lf 918828891648401546) (lf 3440927) (lf 1044928582776586282) (lf 918828891648401546)) (node (lf 101716705222821) (lf 864770297587728400) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953526433) (lf 918836583665713204) (lf 12953526433) (lf 12953526433)) (node (lf 778319) (lf 765699906710355976) (lf 778319) (lf 778319))) (node (node (lf 10403094675) (lf 3211601) (lf 7010564478907416199204) (lf 10403094675)) (node (lf 3288653839) (lf 1134990677303001112) (lf 3288653839) (lf 3288653839)) (node (lf 8560262142083443753096) (lf 138550948364346) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 8707502790911056789516) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 1335435) (lf 1908945) (lf 747685508603494414) (lf 1335435)) (node (lf 3959676955) (lf 13087473688) (lf 6789203556619568693296) (lf 3959676955)) (node (lf 105015777091763) (lf 1135017065582231580) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556881) (lf 122606687879206) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 110511187435657) (lf 16980549853) (lf 9002776801278559600660) (lf 110511187435657)) (node (lf 1026915284316102818) (lf 12886237248) (lf 8781695128555888640080) (lf 1026915284316102818)) (node (lf 102816351084699) (lf 1134999473396023336) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 950367285460631602) (lf 15101272277) (lf 15101272277))) (node (node (lf 927828394321764490) (lf 3244331) (lf 1062947379332612146) (lf 927828394321764490)) (node (lf 1400875) (lf 8265006115321614434320) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 927853678659469364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 6272640657369000624136) (lf 942181) (lf 942181))) (node (node (lf 46731190509573) (lf 3490139) (lf 8707718976887310499876) (lf 46731190509573)) (node (lf 1450033) (lf 9298059816646293913624) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 112163608428616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 828750301762093068) (lf 7047028777) (lf 7047028777)))) (node (node (node (lf 9463472261) (lf 8389566549) (lf 6789149494732342476814) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 756694358199435294) (lf 9003074054247129382960) (lf 10551960982613777399822)) (node (lf 9076626847213796245654) (lf 6862945487022662680606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 950352990869733412) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 11476770955) (lf 3293443) (lf 9002866873271107174420) (lf 11476770955)) (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 35738356244511) (lf 7822338313941447966760) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 1071979319612260414) (lf 1810635) (lf 1810635))) (node (node (lf 10035389090457605750796) (lf 3178809) (lf 1044949473497514064) (lf 10035389090457605750796)) (node (lf 59926672416811) (lf 83566373601304) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893181639) (lf 7527109351664846848054) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 7674638242969750470664) (lf 1925283) (lf 1925283))) (node (node (lf 2080579607) (lf 3342697) (lf 7674638259462424887334) (lf 2080579607)) (node (lf 11879686289) (lf 927828389891653660) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 138552693194836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 9002749775282748817420) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 10134560903) (lf 974951) (lf 8781478919489890746382) (lf 10134560903)) (node (lf 123705863954585) (lf 918828892922937388) (lf 9003083062545895768114) (lf 123705863954585)) (node (lf 31339638497305) (lf 1008893184392462366) (lf 31339638497305) (lf 31339638497305)) (node (lf 974937) (lf 1099000915631702052) (lf 974937) (lf 974937))) (node (node (lf 80999653353768227677749252) (lf 3358995) (lf 1071946882005975076) (lf 80999653353768227677749252)) (node (lf 57727112224777) (lf 1134986279256293392) (lf 57727112224777) (lf 57727112224777)) (node (lf 105565935550622) (lf 105564659515436) (lf 105565935550622) (lf 105565935550622)) (node (lf 8389402717) (lf 9002641686692668473352) (lf 8389402717) (lf 8389402717))) (node (node (lf 114909770817677) (lf 3227973) (lf 6789167521225479897124) (lf 114909770817677)) (node (lf 11879686309) (lf 6715371531134182948888) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527523827993837576) (lf 9298086854736732602422) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645))) (node (node (lf 1253401) (lf 3473785) (lf 8781713119864653971494) (lf 1253401)) (node (lf 92487031319406406267060242) (lf 837764092583575580) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8781650092566125297806) (lf 1004392886252634124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484331) (lf 9002776796880513089548) (lf 16980484331) (lf 16980484331))))) (node (node (node (node (lf 155659) (lf 1958121) (lf 8707718963693170966540) (lf 155659)) (node (lf 119309428007049) (lf 13087408144) (lf 7674728333653995716650) (lf 119309428007049)) (node (lf 11363446580124630417428) (lf 1008908577555300380) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14027448525) (lf 950349691261059092) (lf 14027448525) (lf 14027448525))) (node (node (lf 84122371432583) (lf 16980598971) (lf 6493992585651732906004) (lf 84122371432583)) (node (lf 1351717) (lf 1135009371618508858) (lf 8707746012778725933118) (lf 1351717)) (node (lf 11585104751532957843482) (lf 9298086841542593069086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076798002143725928598) (lf 950357389721616432) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 2080514063) (lf 3178789) (lf 801737501433020464) (lf 2080514063)) (node (lf 128105521160357) (lf 1134986279256490000) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581217) (lf 900825483422728244) (lf 1581217) (lf 1581217)) (node (lf 1826975) (lf 936836692550746120) (lf 1826975) (lf 1826975))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 8707664933691781955620) (lf 7748434236364146507923)) (node (lf 7449485327) (lf 7527091320773662916632) (lf 7449485327) (lf 7449485327)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 6051198665889813790732) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 7158066364012550996100) (lf 1071986469257216176) (lf 882793497424855054) (lf 7158066364012550996100)) (node (lf 12550627475) (lf 107214597963804) (lf 7674674293757002055728) (lf 12550627475)) (node (lf 105015777091751) (lf 1135019264605519900) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027399313) (lf 122607358967856) (lf 14027399313) (lf 14027399313))) (node (node (lf 7379382255801213173892) (lf 16980549869) (lf 9002803822876323872788) (lf 7379382255801213173892)) (node (lf 1368103) (lf 954875284275494988) (lf 9003074085033454960744) (lf 1368103)) (node (lf 16980123835) (lf 9297978760649094119464) (lf 16980123835) (lf 16980123835)) (node (lf 15101272217) (lf 1098994319501459506) (lf 15101272217) (lf 15101272217))) (node (node (lf 9346855575561) (lf 3326257) (lf 936849888300892216) (lf 9346855575561)) (node (lf 3959775243) (lf 109960827043856) (lf 3959775243) (lf 3959775243)) (node (lf 125908377215173) (lf 13690830900) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 7674593206973476683784) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 83418980840616371454885892) (lf 3408225) (lf 8560226089090658467876) (lf 83418980840616371454885892)) (node (lf 3288670225) (lf 112160387203096) (lf 3288670225) (lf 3288670225)) (node (lf 112713566560397) (lf 9298086866831360507980) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608430249) (lf 1044923083876270092) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 10000375941) (lf 7852433461) (lf 6789167509130851991566) (lf 10000375941)) (node (lf 105014166282395) (lf 837759151492251678) (lf 8707691962986127622194) (lf 105014166282395)) (node (lf 35737953558581) (lf 9297915704756752678942) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 950357388916310052) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 13624270987) (lf 3547567) (lf 9002947938064399990804) (lf 13624270987)) (node (lf 57727112241189) (lf 16913031292) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228341815) (lf 116559507521576) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 1062965523690389572) (lf 2056415) (lf 2056415))) (node (node (lf 97316511015053) (lf 3440955) (lf 1071986464424575084) (lf 97316511015053)) (node (lf 26941055082509) (lf 927825091356753944) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893165191) (lf 7527136373262611120182) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 8560090965708674318344) (lf 1876069) (lf 1876069))) (node (node (lf 2080563207) (lf 3309933) (lf 6789203551122010554406) (lf 2080563207)) (node (lf 12953460881) (lf 10603446300) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 122606285029384) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 7674593209172499939340) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 11208351879) (lf 16577781943) (lf 8781587005880947834894) (lf 11208351879)) (node (lf 106113677861009) (lf 116561319460916) (lf 8707718987882426777656) (lf 106113677861009)) (node (lf 4362543129) (lf 7822239229252087496734) (lf 4362543129) (lf 4362543129)) (node (lf 974871) (lf 1004403883113906214) (lf 974871) (lf 974871))) (node (node (lf 81000834017453136196747268) (lf 3408153) (lf 828753601639153702) (lf 81000834017453136196747268)) (node (lf 57728185999369) (lf 7084261372214724771856) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047669808) (lf 112161729380396) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 6493893499862860808200) (lf 6241820701) (lf 6241820701))) (node (node (lf 114910844690577) (lf 3293511) (lf 8707628904894762926116) (lf 114910844690577)) (node (lf 15906250925) (lf 9297915701458217795608) (lf 15906250925) (lf 15906250925)) (node (lf 114912455614601) (lf 9298167919530025418806) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 9002947931467330224136) (lf 15906676933) (lf 15906676933))) (node (node (lf 10330573011789929414664) (lf 3219847) (lf 7010555475006696325162) (lf 10330573011789929414664)) (node (lf 133603213598867) (lf 112155286732828) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523156041) (lf 950357387305697292) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484325) (lf 7231916387398939181068) (lf 16980484325) (lf 16980484325))))) (node (node (node (node (lf 1204357) (lf 1958065) (lf 9002947933666353479692) (lf 1204357)) (node (lf 7969822186296669536392) (lf 878307490654584856) (lf 8707800044979138199594) (lf 7969822186296669536392)) (node (lf 1499191) (lf 927847081589604380) (lf 1499191) (lf 1499191)) (node (lf 114912858284177) (lf 950356288330924052) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 110511187370119) (lf 2072701) (lf 7674584206371291693076) (lf 110511187370119)) (node (lf 88255274414894044227608610) (lf 900827140743299136) (lf 8781713133058793504830) (lf 88255274414894044227608610)) (node (lf 16845889723) (lf 9298167906335885885470) (lf 16845889723) (lf 16845889723)) (node (lf 729173) (lf 950367285326413872) (lf 729173) (lf 729173))) (node (node (lf 87420906365067) (lf 3309861) (lf 936845490254381104) (lf 87420906365067)) (node (lf 128104984289417) (lf 7379517363785671557136) (lf 128104984289417) (lf 128104984289417)) (node (lf 581699) (lf 1008911876090232884) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 6125057697579801018376) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 29139004465171) (lf 3490133) (lf 7231952429390097743908) (lf 29139004465171)) (node (lf 4228210703) (lf 7822257240352062128152) (lf 4228210703) (lf 4228210703)) (node (lf 8634004080183119200394) (lf 8265069192104676802624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 6789068428839538032652) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 2483101701) (lf 16443662515) (lf 1071944681774759950) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 109964249595932) (lf 8707718983484380266544) (lf 10478164980977407000588)) (node (lf 105015642841255) (lf 13825064988) (lf 105015642841255) (lf 105015642841255)) (node (lf 696403) (lf 107762877620292) (lf 696403) (lf 696403))) (node (node (lf 7379454317793767399556) (lf 1843393) (lf 8707664924895688933396) (lf 7379454317793767399556)) (node (lf 100616656707719) (lf 13690830915) (lf 100616656707719) (lf 100616656707719)) (node (lf 138551351525548) (lf 7379562412976084877352) (lf 138551351525548) (lf 138551351525548)) (node (lf 761883) (lf 950367285863284792) (lf 761883) (lf 761883))) (node (node (lf 44531361898505) (lf 3326259) (lf 1098979474886524984) (lf 44531361898505)) (node (lf 837764100167843978) (lf 9298086833846011674640) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670172896167502018) (lf 1008922871206674484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 9002758780282980319240) (lf 1876163) (lf 1876163))) (node (node (lf 83572884127876) (lf 3539297) (lf 8707908128071660404772) (lf 83572884127876)) (node (lf 35737416605713) (lf 116558433779736) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510062301325) (lf 9298167931624653324364) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638012073) (lf 6272631652368769122316) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 13221666949) (lf 139104664461525) (lf 8781415869095107444750) (lf 13221666949)) (node (lf 105014032031887) (lf 1008913529518686238) (lf 8560145031993947045938) (lf 105014032031887)) (node (lf 35737953558553) (lf 7527046288075924013086) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206549) (lf 950363985986175012) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 1155085) (lf 3326217) (lf 792723705108496420) (lf 1155085)) (node (lf 31338833174537) (lf 83572547584016) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405495) (lf 819749693805723692) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 1062977069569114216) (lf 1728667) (lf 1728667))) (node (node (lf 114908697059465) (lf 3408193) (lf 6567788577942053109796) (lf 114908697059465)) (node (lf 97318390292645) (lf 10200776728) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 105565330604086) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 7674674271766769500168) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671562903) (lf 3482023) (lf 8560118003799113007142) (lf 10671562903)) (node (lf 30240126951443) (lf 864783491727163420) (lf 30240126951443) (lf 30240126951443)) (node (lf 100949364644900102929465358) (lf 950373879711924232) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 6494019602851450667020) (lf 1941613) (lf 1941613)))) (node (node (node (lf 7305658333200028598407) (lf 1693418338862825528) (lf 8781713106670514438158) (lf 7305658333200028598407)) (node (lf 1008911880453079192) (lf 1335348) (lf 8560172056890246201400) (lf 1008911880453079192)) (node (lf 106115288719513) (lf 7084387480700872769566) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777863) (lf 1004399485335765034) (lf 1777863) (lf 1777863))) (node (node (lf 112711552835723) (lf 3375389) (lf 1071947981517602854) (lf 112711552835723)) (node (lf 92919941079177) (lf 7527028265980833103888) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926222979120) (lf 837769590141796404) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305045) (lf 6051198663690790535176) (lf 15101305045) (lf 15101305045))) (node (node (lf 7674638256168252850316) (lf 3539273) (lf 6789194542823244169252) (lf 7674638256168252850316)) (node (lf 130303739076749) (lf 7527046284777389129752) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 7527136375461634375738) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 5460875833932270125068) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122774184073) (lf 3441021) (lf 9002803834970951778346) (lf 84122774184073)) (node (lf 1089973376418857106) (lf 138546787024924) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535523123217) (lf 950367282910494732) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980484269) (lf 6789203536828359393292) (lf 16980484269) (lf 16980484269))))) (node (node (node (node (lf 1204359) (lf 15906709681) (lf 8781713105571002810380) (lf 1204359)) (node (lf 2080612379) (lf 1135014318682636312) (lf 8781695107665167712298) (lf 2080612379)) (node (lf 93694038668630720082395158) (lf 918844280247222300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085556937) (lf 1062965520469164052) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 110510650499205) (lf 1711436585663037532) (lf 6494019607249497178132) (lf 110510650499205)) (node (lf 95119098552453) (lf 954870336271843392) (lf 9002947964452679057476) (lf 95119098552453)) (node (lf 12550758555) (lf 864783491727261736) (lf 12550758555) (lf 12550758555)) (node (lf 6510288921) (lf 1098994319367241776) (lf 6510288921) (lf 6510288921))) (node (node (lf 113810124972175) (lf 3309863) (lf 1098975076840013872) (lf 113810124972175)) (node (lf 8560081976655523119240) (lf 102264245534736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 954873077803057204) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 7674584199774221926408) (lf 15101206689) (lf 15101206689))) (node (node (lf 29139004497941) (lf 3473751) (lf 8781478931584518651940) (lf 29139004497941)) (node (lf 7449600039) (lf 7822284261949826400280) (lf 7449600039) (lf 7449600039)) (node (lf 44535388872717) (lf 123158187999296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 747685508469276684) (lf 1908841) (lf 1908841)))) (node (node (node (lf 4630618117) (lf 2007157) (lf 7674584203072756809742) (lf 4630618117)) (node (lf 1279072873654419468) (lf 286748) (lf 8560172052492199690288) (lf 1279072873654419468)) (node (lf 135802505322663) (lf 1135030259721961500) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 129757338665068) (lf 1728707) (lf 1728707))) (node (node (lf 2885804043) (lf 3195139) (lf 8707691946493453205524) (lf 2885804043)) (node (lf 1035927981128999074) (lf 1135023667417153620) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 16913006764) (lf 8265006128515753967656) (lf 16913006764) (lf 16913006764)) (node (lf 1007643) (lf 1062972119954849848) (lf 1007643) (lf 1007643))) (node (node (lf 44533509398541) (lf 3359031) (lf 936856485370658884) (lf 44533509398541)) (node (lf 1053944578863022218) (lf 138548129792016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670172895966150788) (lf 15033172020) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 8560054936911655288840) (lf 1892547) (lf 1892547))) (node (node (lf 116558232961156) (lf 3342691) (lf 6494019617145101828134) (lf 116558232961156)) (node (lf 97318390276241) (lf 819741997224149020) (lf 97318390276241) (lf 97318390276241)) (node (lf 130305886822541) (lf 123159127523406) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 7010501415318493364236) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1006706695) (lf 134706416615636) (lf 8707655914397899292686) (lf 1006706695)) (node (lf 8191210140627843072142) (lf 819747502097350696) (lf 9002893911361545863218) (lf 8191210140627843072142)) (node (lf 3825655833) (lf 864777994169122846) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406036) (lf 1044957720103157796) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 24740957921293) (lf 3326221) (lf 882795697656070180) (lf 24740957921293)) (node (lf 26940786647049) (lf 864770297587531792) (lf 26940786647049) (lf 26940786647049)) (node (lf 864796144299327646) (lf 1008900880973856812) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956932425629850) (lf 6493884492663606050824) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 88520417976457) (lf 3522881) (lf 8781397866791225835556) (lf 88520417976457)) (node (lf 95119232770189) (lf 7084261376612771282968) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549))) (node (node (lf 12282159251) (lf 3375481) (lf 8560226090190170095654) (lf 12282159251)) (node (lf 92484965266054652776169490) (lf 1008898681950502940) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405532717199) (lf 87970326142988) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429720636300764741676) (lf 7674611223571009454092) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 40134926016521) (lf 2056315) (lf 801728704534691860) (lf 40134926016521)) (node (lf 303139) (lf 878307492667850806) (lf 8707800052675719594040) (lf 303139)) (node (lf 105565532897448) (lf 7600923336363444011038) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023635) (lf 950367284923760682) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 3490077) (lf 828755800662409258) (lf 112711552835717)) (node (lf 128104984289447) (lf 774698304234946576) (lf 128104984289447) (lf 128104984289447)) (node (lf 1581247) (lf 1008906378532012084) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 8707529810309797806088) (lf 16980353237) (lf 16980353237))) (node (node (lf 3422724115) (lf 3359055) (lf 8560081973902582349860) (lf 3422724115)) (node (lf 4228259883) (lf 864774695634239512) (lf 4228259883) (lf 4228259883)) (node (lf 7969930299079227113608) (lf 113262180548666) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986815079) (lf 6493893502061884063756) (lf 7986815079) (lf 7986815079))) (node (node (lf 101715631349909) (lf 107212047613968) (lf 7010591503803715354666) (lf 101715631349909)) (node (lf 64325255864371) (lf 918834384642424860) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395921) (lf 1098994316951322636) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298226494919463764140) (lf 9002812825677532119052) (lf 9298226494919463764140) (lf 9298226494919463764140)))))) (node (node (node (node (node (lf 90117) (lf 131407344877774) (lf 8707691942095406694412) (lf 90117)) (node (lf 101715631349897) (lf 1008913528579162128) (lf 9002839863767970807850) (lf 101715631349897)) (node (lf 64325255864357) (lf 12214255644) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632368042000) (lf 1071979316391034894) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 79791760605869319544422404) (lf 8255266875) (lf 1098966279941685268) (lf 79791760605869319544422404)) (node (lf 1368227) (lf 1135007172595253302) (lf 8781713129760258621496) (lf 1368227)) (node (lf 11584834533905444192282) (lf 109961766567966) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2023623) (lf 1071972721200316458) (lf 2023623) (lf 2023623))) (node (node (lf 918828891447050372) (lf 3473695) (lf 1062942981286101034) (lf 918828891447050372)) (node (lf 97318121808009) (lf 900799095143563280) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581241) (lf 954865381221548084) (lf 1581241) (lf 1581241)) (node (lf 778271) (lf 792721504474628104) (lf 778271) (lf 778271))) (node (node (lf 12013707411) (lf 3244369) (lf 7231925407792333471780) (lf 12013707411)) (node (lf 7449485351) (lf 10200973336) (lf 7449485351) (lf 7449485351)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 8781289767206029213708) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 1597579) (lf 1908913) (lf 765699907113009166) (lf 1597579)) (node (lf 10671579283) (lf 107212987154460) (lf 8707664940288851722288) (lf 10671579283)) (node (lf 101717107957927) (lf 13422362652) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432081) (lf 116009886548010) (lf 14027432081) (lf 14027432081))) (node (node (lf 110512261177481) (lf 2072821) (lf 6567833605142233874452) (lf 110512261177481)) (node (lf 8412490009117514285188) (lf 13087801408) (lf 9003074071839315427408) (lf 8412490009117514285188)) (node (lf 138001260109995) (lf 11274715176) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 950373882530496562) (lf 14564368585) (lf 14564368585))) (node (node (lf 927828394321764486) (lf 3457327) (lf 1098976176351641650) (lf 927828394321764486)) (node (lf 3959791659) (lf 105562780467216) (lf 3959791659) (lf 3959791659)) (node (lf 117111747322053) (lf 954875276826345524) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 6494001586253917896712) (lf 876647) (lf 876647))) (node (node (lf 46732801187861) (lf 3539291) (lf 8781505953182282924068) (lf 46732801187861)) (node (lf 4362477613) (lf 109961363914776) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 116561655005256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 855771899526365196) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 10000343173) (lf 8389566517) (lf 7674593210272011567118) (lf 10000343173)) (node (lf 10551960982613777367054) (lf 89620801290270) (lf 9003083061446384140336) (lf 10551960982613777367054)) (node (lf 9076653869361651826838) (lf 7084306415907579953182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 1004396186398179364) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 13624254603) (lf 3318163) (lf 8707745989688981749780) (lf 13624254603)) (node (lf 26940786663461) (lf 15033172035) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592311) (lf 9298077839840896450600) (lf 4362592311) (lf 4362592311)) (node (lf 2056413) (lf 1098994320306765886) (lf 2056413) (lf 2056413))) (node (node (lf 10035389090457605750792) (lf 3277113) (lf 1098992669026058320) (lf 10035389090457605750792)) (node (lf 24741897609229) (lf 864774695634042904) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 9297996782744185028662) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 8560081958509419560968) (lf 1990851) (lf 1990851))) (node (node (lf 1677910023) (lf 3178861) (lf 8560081975002093977638) (lf 1677910023)) (node (lf 106114751733905) (lf 954849988058529820) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707854109071898132620) (lf 138553498501216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 6272640659568023879692) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 11208302727) (lf 974903) (lf 8781505941087655018510) (lf 11208302727)) (node (lf 106113677910161) (lf 954870334929666092) (lf 7231979461982978293816) (lf 106113677910161)) (node (lf 3825639465) (lf 1134993975837884446) (lf 3825639465) (lf 3825639465)) (node (lf 729111) (lf 950352991003951142) (lf 729111) (lf 729111))) (node (node (lf 81000833945388945089052676) (lf 3277077) (lf 1098968479770247204) (lf 81000833945388945089052676)) (node (lf 31339370061833) (lf 9663905808) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581121) (lf 7527172396562072010796) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 720654014831771656) (lf 6510321693) (lf 6510321693))) (node (node (lf 114910844559501) (lf 3260741) (lf 7010528450110397169700) (lf 114910844559501)) (node (lf 97318390243469) (lf 7084306412609045069848) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877768) (lf 8265096208204882935862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 8560226073697495678984) (lf 15638241477) (lf 15638241477))) (node (node (lf 31337759301641) (lf 3506553) (lf 9003074048749571244070) (lf 31337759301641)) (node (lf 102816619585683) (lf 11543085084) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 950350790235832332) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726093) (lf 6567833600744187363340) (lf 15906726093) (lf 15906726093))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16040927441) (lf 8781505939988143390732) (lf 77978150488493595035746308)) (node (lf 6789122479188201341064) (lf 107212584484888) (lf 8707746001783609655338) (lf 6789122479188201341064)) (node (lf 11363716797751741530148) (lf 12482723868) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 114912858316945) (lf 1004392886789505044) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 92918464454791) (lf 16846315707) (lf 6567779561946705330196) (lf 92918464454791)) (node (lf 29140078370853) (lf 12483584058) (lf 9002947961154144174142) (lf 29140078370853)) (node (lf 12819325107) (lf 113260301500446) (lf 12819325107) (lf 12819325107)) (node (lf 1777753) (lf 950360688256548912) (lf 1777753) (lf 1777753))) (node (node (lf 43432789811215) (lf 3195173) (lf 828759099197292592) (lf 43432789811215)) (node (lf 128104447385737) (lf 9664102416) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115288670369) (lf 918839882200645684) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 1044923083607834632) (lf 1843297) (lf 1843297))) (node (node (lf 1220629) (lf 3391829) (lf 8781451909986754379812) (lf 1220629)) (node (lf 4228210727) (lf 7822239225953552613400) (lf 4228210727) (lf 4228210727)) (node (lf 13758980235) (lf 109964048269376) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 6272559594774731063308) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 1089541) (lf 7852679219) (lf 936836692953399310) (lf 1089541)) (node (lf 12550627467) (lf 102265520603164) (lf 8560118009296671146032) (lf 12550627467)) (node (lf 135802505339063) (lf 13690830876) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206673) (lf 122607493185586) (lf 15101206673) (lf 15101206673))) (node (node (lf 7379454313395251101828) (lf 16980484317) (lf 6789203541226405904404) (lf 7379454313395251101828)) (node (lf 3691323431) (lf 1135019269370642508) (lf 9003083094431732973676) (lf 3691323431)) (node (lf 16980074669) (lf 100066832859176) (lf 16980074669) (lf 16980074669)) (node (lf 14564270233) (lf 1099000916571226162) (lf 14564270233) (lf 14564270233))) (node (node (lf 26939175854093) (lf 3162419) (lf 1044936279357980728) (lf 26939175854093)) (node (lf 7181131819) (lf 8265060158517142978576) (lf 7181131819) (lf 7181131819)) (node (lf 117111478853765) (lf 954876376337989684) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 8560036922513145774088) (lf 1892581) (lf 1892581))) (node (node (lf 83418980840616371656237060) (lf 3440993) (lf 8707800041680603316260) (lf 83418980840616371656237060)) (node (lf 4362477585) (lf 113259898847256) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871693) (lf 113263388508236) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 1062937482385784844) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 11074117765) (lf 68727329169461) (lf 7674611224670521081870) (lf 11074117765)) (node (lf 88521357582479) (lf 900827138461597726) (lf 8781478939281100046386) (lf 88521357582479)) (node (lf 31339772813337) (lf 92369580261406) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307415701) (lf 1004400584444756004) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 11476885643) (lf 3178761) (lf 9003074038853966594068) (lf 11476885643)) (node (lf 31339370061863) (lf 684626310076760080) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148511) (lf 9298167911833444024360) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 1098994320709419076) (lf 1826971) (lf 1826971))) (node (node (lf 114908697059469) (lf 3522875) (lf 1099008062188847212) (lf 114908697059469)) (node (lf 59926672416805) (lf 954846689523630104) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503777927) (lf 7600923349557583544374) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 8707664918298619166728) (lf 7315726437) (lf 7315726437))) (node (node (lf 3691241495) (lf 3342701) (lf 8560090982201348735014) (lf 3691241495)) (node (lf 864788446778294416) (lf 92362466721820) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 61028331806735) (lf 950352988990685192) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 8560036924712169029644) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 13355835527) (lf 135805928259766) (lf 9002947934765865107470) (lf 13355835527)) (node (lf 123705863905425) (lf 138549404860468) (lf 8781505964177399201848) (lf 123705863905425)) (node (lf 3825541145) (lf 8264961087021922041886) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038938879508502) (lf 1004407181648838694) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 81000834017453136398098436) (lf 3424537) (lf 855775199403425830) (lf 81000834017453136398098436)) (node (lf 89464347826477860678565896) (lf 86871082516496) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 175926223028280) (lf 116559775957036) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 7674485120582419595272) (lf 8389369933) (lf 8389369933))) (node (node (lf 6493974569610265067656) (lf 3408201) (lf 8781415881189735350308) (lf 6493974569610265067656)) (node (lf 130304007577741) (lf 92369177608216) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 123157516910646) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 8707908112678497615880) (lf 15906676901) (lf 15906676901))) (node (node (lf 10330573028832560988180) (lf 3375485) (lf 7231916403891613597738) (lf 10330573028832560988180)) (node (lf 837769598262853778) (lf 113254932578332) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750412365) (lf 950360685840629772) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 7674638245168773726220) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1335429) (lf 16040730801) (lf 8707908114877520871436) (lf 1335429)) (node (lf 7969822190145161576584) (lf 918841536568459288) (lf 8781587021274110623786) (lf 7969822190145161576584)) (node (lf 34638441930803) (lf 954868679756480540) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101206735) (lf 950360686377500692) (lf 15101206735) (lf 15101206735))) (node (node (lf 110512261111943) (lf 1711436586065756268) (lf 8707601874500905631764) (lf 110512261111943)) (node (lf 88255274378863047984037892) (lf 918839888039215168) (lf 9003083069142965534782) (lf 88255274378863047984037892)) (node (lf 12550824107) (lf 123155906297886) (lf 12550824107) (lf 12550824107)) (node (lf 5973385241) (lf 1044957720908464176) (lf 5973385241) (lf 5973385241))) (node (node (lf 113809185431691) (lf 3326245) (lf 1044931881311469616) (lf 113809185431691)) (node (lf 128105521160329) (lf 9297978747454954586128) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 12885426228) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 6493992579054663139336) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 46731190509587) (lf 3539285) (lf 7674674287159932289060) (lf 46731190509587)) (node (lf 7449600043) (lf 102264782405656) (lf 7449600043) (lf 7449600043)) (node (lf 1679437) (lf 113262583201856) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 8707529812508821061644) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 4630585349) (lf 16577880243) (lf 1098966279539032078) (lf 4630585349)) (node (lf 1279072873654468628) (lf 116561319460892) (lf 8781505959779352690736) (lf 1279072873654468628)) (node (lf 105015642841239) (lf 1008922871206674460) (lf 105015642841239) (lf 105015642841239)) (node (lf 942163) (lf 116011631378500) (lf 942163) (lf 942163))) (node (node (lf 1138699) (lf 16913268928) (lf 9002812830075578630164) (lf 1138699)) (node (lf 127005875314855) (lf 13691805772) (lf 127005875314855) (lf 127005875314855)) (node (lf 16913006778) (lf 7527136365566029725736) (lf 16913006778) (lf 16913006778)) (node (lf 778267) (lf 1044951124375568440) (lf 778267) (lf 778267))) (node (node (lf 44533509398543) (lf 3391797) (lf 1062953976402378814) (lf 44533509398543)) (node (lf 1053944578930204834) (lf 113259361976336) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7822338331541218279556) (lf 1135023662652096564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 6494019600652427411464) (lf 1876131) (lf 1876131))) (node (node (lf 954846693886673028) (lf 3162467) (lf 8781695104366632828964) (lf 954846693886673028)) (node (lf 35737416572945) (lf 123155503644696) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323533) (lf 123158993305676) (lf 130306155323533) (lf 130306155323533)) (node (lf 1049465172316979368) (lf 6493992581253686394892) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 13221798021) (lf 1135041812513980628) (lf 6789194530728616263694) (lf 13221798021)) (node (lf 8191075032088930599054) (lf 1134996726899245086) (lf 8781505960878864318514) (lf 8191075032088930599054)) (node (lf 4362543159) (lf 94568603549726) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 1004407181514620964) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 15944059559947) (lf 3195149) (lf 801730904363253796) (lf 15944059559947)) (node (lf 57728185999399) (lf 711647907975233552) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405471) (lf 864785690750517292) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 1099008065611399276) (lf 2056395) (lf 2056395))) (node (node (lf 97317584773263) (lf 3440961) (lf 6789149506826970382372) (lf 97317584773263)) (node (lf 11879686315) (lf 6346391613663047041048) (lf 11879686315) (lf 11879686315)) (node (lf 57729259986953) (lf 7527172402059630149686) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 8560117987306438590472) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268893319) (lf 3277173) (lf 8707691956389057855526) (lf 10268893319)) (node (lf 63225610018867) (lf 918826688060915740) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644899552838074382) (lf 1004417075240370184) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 6567806579146423091212) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 1122313) (lf 1693418338862694456) (lf 738678309751390228) (lf 1122313)) (node (lf 1008911880453079184) (lf 548916) (lf 8707746009480191049784) (lf 1008911880453079184)) (node (lf 101717107875993) (lf 7527109338470707314718) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023641) (lf 950357389318963242) (lf 2023641) (lf 2023641))) (node (node (lf 95117487743109) (lf 3391773) (lf 1098969579281874982) (lf 95117487743109)) (node (lf 128104447402149) (lf 7600815242275805528080) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575609) (lf 864791188308672564) (lf 12953575609) (lf 12953575609)) (node (lf 15101305037) (lf 6567707497755597504520) (lf 15101305037) (lf 15101305037))) (node (node (lf 7674638256168252850312) (lf 3391821) (lf 7010555471708161441828) (lf 7674638256168252850312)) (node (lf 15906218125) (lf 8264916047727113371672) (lf 15906218125) (lf 15906218125)) (node (lf 128106595131529) (lf 7822284280641524072506) (lf 128106595131529) (lf 128106595131529)) (node (lf 9003074085041038983332) (lf 720654015100207116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520954929289) (lf 3506557) (lf 6789203553321033809962) (lf 88520954929289)) (node (lf 8929061901273685835922) (lf 426012) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 950373879980359692) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906480301) (lf 7674647252368028483596) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1335431) (lf 1941713) (lf 9003074034455920082956) (lf 1335431)) (node (lf 1946378259) (lf 10200834072) (lf 8781713122063677227050) (lf 1946378259)) (node (lf 93696104730989123407855654) (lf 927851479636181020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 1098994317488193556) (lf 14027432137) (lf 14027432137))) (node (node (lf 92919001325701) (lf 2072827) (lf 6567806583544469602324) (lf 92919001325701)) (node (lf 125905692598437) (lf 1008911880586788928) (lf 9003074065242245660740) (lf 125905692598437)) (node (lf 16845856939) (lf 900812289283096616) (lf 16845856939) (lf 16845856939)) (node (lf 729161) (lf 950360688390766642) (lf 729161) (lf 729161))) (node (node (lf 711647915559436422) (lf 3326247) (lf 828760198708920370) (lf 711647915559436422)) (node (lf 8560118005452542083208) (lf 7379562399781945344016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 1008916274136809524) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 8560027915313891016712) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 46731190542357) (lf 3490135) (lf 9002839860469435924516) (lf 46731190542357)) (node (lf 7449403407) (lf 8265006119719660945432) (lf 7449403407) (lf 7449403407)) (node (lf 59928820162573) (lf 138551351017536) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274569) (lf 765699906978791436) (lf 7047274569) (lf 7047274569)))) (node (node (node (lf 2483200005) (lf 8389566579) (lf 8560027918612425900046) (lf 2483200005)) (node (lf 1302559) (lf 1335324) (lf 8707746005082144538672) (lf 1302559)) (node (lf 7010591510958326464662) (lf 15033171996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 134154579869812) (lf 1990867) (lf 1990867))) (node (node (lf 5033517067) (lf 3227907) (lf 8781478922788425629716) (lf 5033517067)) (node (lf 1035920284480454790) (lf 14228676692) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1564735) (lf 105564391079976) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1098994319904112696) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 44533509398537) (lf 3408183) (lf 1044942876427747396) (lf 44533509398537)) (node (lf 1417261) (lf 711652306021744664) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 16912449588) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8707628889501600137224) (lf 1892515) (lf 1892515))) (node (node (lf 116558434312324) (lf 3178857) (lf 6789167522324991524902) (lf 116558434312324)) (node (lf 11879686313) (lf 864777994168942620) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629901) (lf 138552290541646) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 8560027917512914272268) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 2617319431) (lf 1135041812513980628) (lf 9002812826777043746830) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 864783498371137576) (lf 9002947954557074407474) (lf 8191210140077751713934)) (node (lf 35737953542185) (lf 918821190502875166) (lf 35737953542185) (lf 35737953542185)) (node (lf 9002984002601856041108) (lf 1062965521542905892) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 42333143965709) (lf 3375377) (lf 936838893184614436) (lf 42333143965709)) (node (lf 57727649128485) (lf 900799095143366672) (lf 57727649128485) (lf 57727649128485)) (node (lf 105565935583414) (lf 11543150636) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810525) (lf 6789032397843495747592) (lf 1810525) (lf 1810525))) (node (node (lf 97316510998665) (lf 3547567) (lf 9002758795676143108132) (lf 97316510998665)) (node (lf 11611234445) (lf 9297870665461944008728) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874249) (lf 9298077847537477845046) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 7674701293364533772296) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671546503) (lf 3408249) (lf 8707800042780114944038) (lf 10671546503)) (node (lf 92487031319406406334308386) (lf 1134999473395925020) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532684431) (lf 116009215295500) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788191944845393964) (lf 8560054939110678544396) (lf 13429788191944845393964) (lf 13429788191944845393964)))) (node (node (node (lf 40134926082057) (lf 8389615731) (lf 828750302298963988) (lf 40134926082057)) (node (lf 319523) (lf 954863182198259747) (lf 8781587028970692018232) (lf 319523)) (node (lf 105565532897432) (lf 7822284265248361283614) (lf 105565532897432) (lf 105565532897432)) (node (lf 1728663) (lf 950373881993625642) (lf 1728663) (lf 1728663))) (node (node (lf 774698310208405636) (lf 3522845) (lf 855777398426681386) (lf 774698310208405636)) (node (lf 101716168335497) (lf 7084324422609508073488) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691323553) (lf 1135007169977434164) (lf 106115691323553) (lf 106115691323553)) (node (lf 16980353229) (lf 9002677715489687502856) (lf 16980353229) (lf 16980353229))) (node (node (lf 3422740499) (lf 3440975) (lf 8707655926492527198244) (lf 3422740499)) (node (lf 3288686607) (lf 900803493190074392) (lf 3288686607) (lf 3288686607)) (node (lf 8560226109437932765320) (lf 9298113878533520130106) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 6789041407241773760524) (lf 7047274567) (lf 7047274567))) (node (node (lf 119307817394325) (lf 878288798419763216) (lf 7231952432688632627242) (lf 119307817394325)) (node (lf 29140480991253) (lf 927841584031383580) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 950352989393338382) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 7010591487311040937996) (lf 1957999) (lf 1957999)))))) (node (node (node (node (node (lf 90119) (lf 1958125) (lf 8781478918390379118604) (lf 90119)) (node (lf 119307817394313) (lf 1135014318145765392) (lf 8707718980185845383210) (lf 119307817394313)) (node (lf 64325255864341) (lf 864793387331960860) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912858317001) (lf 116009215361044) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 79791760605869320014209030) (lf 16980599027) (lf 6125057704176870785044) (lf 79791760605869320014209030)) (node (lf 1400995) (lf 12215148598) (lf 9003074058645175894072) (lf 1400995)) (node (lf 11585104751532957909034) (lf 9298077834343338311710) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1630359) (lf 1071979318270083114) (lf 1630359) (lf 1630359))) (node (node (lf 918828891648401540) (lf 3490079) (lf 1071950180540858410) (lf 918828891648401540)) (node (lf 128104984289445) (lf 918813493921480720) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953460897) (lf 1135009369000722484) (lf 12953460897) (lf 12953460897)) (node (lf 1843423) (lf 828750301493657608) (lf 1843423) (lf 1843423))) (node (node (lf 12013723795) (lf 3293521) (lf 7674647265562168016932) (lf 12013723795)) (node (lf 4228259855) (lf 7084369463003828371480) (lf 4228259855) (lf 4228259855)) (node (lf 5302231115) (lf 7600959383852160712768) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 9002650696090946486284) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1335443) (lf 15638077617) (lf 792721504877281294) (lf 1335443)) (node (lf 10671579275) (lf 10939170844) (lf 9002812845468741419056) (lf 10671579275)) (node (lf 101717107957911) (lf 954875276826345500) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206729) (lf 122606956314666) (lf 15101206729) (lf 15101206729))) (node (node (lf 110512261243017) (lf 2072813) (lf 6789194534027151147028) (lf 110512261243017)) (node (lf 1026913085091496068) (lf 13423108168) (lf 9003083079038570184784) (lf 1026913085091496068)) (node (lf 9224227823600260169882) (lf 7084369471799921393704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 1044951123972915250) (lf 14564368537) (lf 14564368537))) (node (node (lf 927828394254614662) (lf 3178801) (lf 855785095008075832) (lf 927828394254614662)) (node (lf 3020251147) (lf 7527172381168909221904) (lf 3020251147) (lf 3020251147)) (node (lf 125907840344261) (lf 1008918473160097844) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 6567788562548890320904) (lf 942183) (lf 942183))) (node (node (lf 46732801122309) (lf 3318163) (lf 9002866882067200196644) (lf 46732801122309)) (node (lf 3288702993) (lf 7822338305145354944536) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 123158724870216) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 882793497290637324) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 11074084997) (lf 7852564565) (lf 8707610878401625505806) (lf 11074084997)) (node (lf 86441664369572064459407374) (lf 819744752982736926) (lf 7010591508201761865778) (lf 86441664369572064459407374)) (node (lf 9076653868811560468630) (lf 7822176178857304195102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 950356289404665892) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 10403045515) (lf 3326211) (lf 9002893894868871446548) (lf 10403045515)) (node (lf 31338833174565) (lf 15033983072) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356211743) (lf 112161460944936) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 1099000917376532542) (lf 1810587) (lf 1810587))) (node (node (lf 79724190736521) (lf 3359035) (lf 1062977066146562152) (lf 79724190736521)) (node (lf 59926403964965) (lf 900803493189877784) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 102266795671606) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 8707655911099364409352) (lf 1990819) (lf 1990819))) (node (node (lf 3691192343) (lf 3195245) (lf 8707655927592038826022) (lf 3691192343)) (node (lf 12953460905) (lf 1008893184392282140) (lf 12953460905) (lf 12953460905)) (node (lf 8707854107422429315212) (lf 116009886015530) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 6494001588452941152268) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 13355786375) (lf 7986896951) (lf 7674728318260832927758) (lf 13355786375)) (node (lf 123705863954577) (lf 105564055535668) (lf 7674701319752812838968) (lf 123705863954577)) (node (lf 3825639449) (lf 10603626526) (lf 3825639449) (lf 3825639449)) (node (lf 974919) (lf 1004396186532397094) (lf 974919) (lf 974919))) (node (node (lf 81000834017446539126980612) (lf 3293461) (lf 765703206855852070) (lf 81000834017446539126980612)) (node (lf 57728186064937) (lf 711647909451644944) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356228145) (lf 7822320301741961707564) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 6051171642093026263048) (lf 6241820749) (lf 6241820749))) (node (node (lf 97317584773257) (lf 3293509) (lf 7231889378995314442276) (lf 97317584773257)) (node (lf 130304007577765) (lf 7527028270378879615000) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485861384) (lf 9298113876334496874550) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 8707800026287440527368) (lf 15638241445) (lf 15638241445))) (node (node (lf 31337759285257) (lf 3539321) (lf 6567833617236861780010) (lf 31337759285257)) (node (lf 133603213631667) (lf 100059182432284) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 950352989259120652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639757) (lf 6789194529629104635916) (lf 139104127639757) (lf 139104127639757))))) (node (node (node (node (lf 1106053) (lf 16040927409) (lf 9002893890470824935436) (lf 1106053)) (node (lf 7969714099905612644488) (lf 107212584681496) (lf 9002893906963499352106) (lf 7969714099905612644488)) (node (lf 11363716797751741530132) (lf 900825483422728220) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085573321) (lf 950350790772703252) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 110510650499207) (lf 16846250171) (lf 6789140490831622602772) (lf 110510650499207)) (node (lf 29139809902597) (lf 13087752250) (lf 8781695118660283990078) (lf 29139809902597)) (node (lf 12819325099) (lf 9298113863140357341214) (lf 12819325099) (lf 12819325099)) (node (lf 6510288981) (lf 1004403883784994864) (lf 6510288981) (lf 6510288981))) (node (node (lf 5301739535) (lf 3227941) (lf 855780696961564720) (lf 5301739535)) (node (lf 101716705222793) (lf 6863008529720864587792) (lf 101716705222793) (lf 101716705222793)) (node (lf 12953460897) (lf 927847081589604404) (lf 12953460897) (lf 12953460897)) (node (lf 12986944728738600517712) (lf 1062937482117349384) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944596496403) (lf 3424597) (lf 9002812838871671652388) (lf 15944596496403)) (node (lf 2886000655) (lf 100065759117336) (lf 2886000655) (lf 2886000655)) (node (lf 15772278987) (lf 7822338327135587500096) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 6493920523659648335884) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 872488965) (lf 16577896691) (lf 1044923084010487822) (lf 872488965)) (node (lf 837756402512576650) (lf 105564055535644) (lf 8707691961886615994416) (lf 837756402512576650)) (node (lf 101717107859607) (lf 954876376337989660) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265082710607389065360) (lf 122607895838776) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 7379454317793297612932) (lf 2072801) (lf 7010564470111323176980) (lf 7379454317793297612932)) (node (lf 6912663591) (lf 13690830883) (lf 6912663591) (lf 6912663591)) (node (lf 16980123821) (lf 9297996775047603634216) (lf 16980123821) (lf 16980123821)) (node (lf 761931) (lf 950363987328352312) (lf 761931) (lf 761931))) (node (node (lf 44531361898509) (lf 3227955) (lf 1062950677867495480) (lf 44531361898509)) (node (lf 90068884532266470469812234) (lf 9298077826646756917264) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377247941) (lf 1135020364117164084) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 8707610875103090622472) (lf 1925349) (lf 1925349))) (node (node (lf 117108257235091) (lf 3490145) (lf 8781587017975575740452) (lf 117108257235091)) (node (lf 35737416605737) (lf 8265096191712208519192) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 9298113888429124780108) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 1071944681640542220) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 13221601413) (lf 112434676543674628493180980) (lf 8560054940210190172174) (lf 13221601413)) (node (lf 105014166282391) (lf 918841536971112478) (lf 9002839868166017318962) (lf 105014166282391)) (node (lf 3825655861) (lf 774706000816341022) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 950360687451242532) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 13624500363) (lf 3211529) (lf 747687708834709540) (lf 13624500363)) (node (lf 26940786663433) (lf 6346364587667236257808) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228341791) (lf 123156577386536) (lf 4228341791) (lf 4228341791)) (node (lf 1728715) (lf 1062965524495695952) (lf 1728715) (lf 1728715))) (node (node (lf 88520417992841) (lf 3350935) (lf 6272640672762163413028) (lf 88520417992841)) (node (lf 59926672416781) (lf 1008889885857382424) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486430125394151096454) (lf 7822284278442500816950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 9002812823478508863496) (lf 7852597349) (lf 7852597349))) (node (node (lf 3691175943) (lf 3162479) (lf 9002812839971183280166) (lf 3691175943)) (node (lf 1466419) (lf 819747494782369820) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 950357387037261832) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 8707610877302113878028) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 11208417415) (lf 7852597305) (lf 8707908115977032499214) (lf 11208417415)) (node (lf 864779649745617040) (lf 138551552344116) (lf 9002866893062316474424) (lf 864779649745617040)) (node (lf 94298575369917379513745432) (lf 9297978755151535980574) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1777875) (lf 1062965521677123622) (lf 1777875) (lf 1777875))) (node (node (lf 95117487743115) (lf 3490073) (lf 1044926383753330726) (lf 95117487743115)) (node (lf 97318121824421) (lf 7084306408210998558736) (lf 97318121824421) (lf 97318121824421)) (node (lf 175926223028272) (lf 123156845821996) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241755165) (lf 8559928836122088685576) (lf 6241755165) (lf 6241755165))) (node (node (lf 7674566190327676371080) (lf 3424585) (lf 9002776810074652622884) (lf 7674566190327676371080)) (node (lf 11611185293) (lf 774702702281457688) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 138550679928886) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 8781695088973470040072) (lf 16443547845) (lf 16443547845))) (node (node (lf 10330573028832560988168) (lf 3391869) (lf 8560081977201117233194) (lf 10330573028832560988168)) (node (lf 1089973376620322978) (lf 116553870114844) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523155985) (lf 950363984375562252) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676909) (lf 8707655913298387664908) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1597573) (lf 1941737) (lf 8781695091172493295628) (lf 1597573)) (node (lf 7969822190145161560200) (lf 954870333587488792) (lf 9002947950159027896362) (lf 7969822190145161560200)) (node (lf 31339772796967) (lf 1008911876090232860) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085573265) (lf 950367283447365652) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 84122371432581) (lf 1711436586065756252) (lf 9002749779680795328532) (lf 84122371432581)) (node (lf 88255274414891845003001860) (lf 918841539252813888) (lf 8707800059272789360708) (lf 88255274414891845003001860)) (node (lf 12550824091) (lf 138549069316126) (lf 12550824091) (lf 12550824091)) (node (lf 6510288969) (lf 1062965522348212272) (lf 6510288969) (lf 6510288969))) (node (node (lf 87420906365063) (lf 3162407) (lf 1062946279820984368) (lf 87420906365063)) (node (lf 6789194545579406164104) (lf 100065222246416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 918844280247222324) (lf 1630403) (lf 1630403)) (node (lf 15101304993) (lf 6567779555349635563528) (lf 15101304993) (lf 15101304993))) (node (node (lf 46732801122323) (lf 3359063) (lf 8560118002699601379364) (lf 46732801122323)) (node (lf 7449436175) (lf 7379562404179991855128) (lf 7449436175) (lf 7449436175)) (node (lf 59928551710789) (lf 8265096213702441074752) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1409392645) (lf 16846315699) (lf 6567779558648170446862) (lf 1409392645)) (node (lf 1279072873654468620) (lf 123158389325852) (lf 9002866888664269963312) (lf 1279072873654468620)) (node (lf 135802505322675) (lf 1135023662652096540) (lf 135802505322675) (lf 135802505322675)) (node (lf 679955) (lf 114359947386960) (lf 679955) (lf 679955))) (node (node (lf 1006739467) (lf 3162371) (lf 7010591491709087449108) (lf 1006739467)) (node (lf 127005875298439) (lf 13826023502) (lf 127005875298439) (lf 127005875298439)) (node (lf 138551351525548) (lf 7600923341861002149928) (lf 138551351525548) (lf 138551351525548)) (node (lf 1007691) (lf 1044957721445335096) (lf 1007691) (lf 1007691))) (node (node (lf 26939175837705) (lf 3506485) (lf 1071961175657136190) (lf 26939175837705)) (node (lf 1053936882281627786) (lf 116557896908816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412634141899923931268) (lf 14227767348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 6789167505832317108232) (lf 1925351) (lf 1925351))) (node (node (lf 116558434312338) (lf 3195235) (lf 8781713118765142343716) (lf 116558434312338)) (node (lf 11215908654132547092496) (lf 138548666662936) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306960629957) (lf 138552156323916) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 6567779557548658819084) (lf 1925227) (lf 1925227)))) (node (node (node (lf 7231862348606289805445) (lf 138554908754148) (lf 7010555459613533536270) (lf 7231862348606289805445)) (node (lf 8191210140627843104918) (lf 1135014319085289502) (lf 9002866889763781591090) (lf 8191210140627843104918)) (node (lf 31339772715033) (lf 819741997224329246) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406084) (lf 950373881590972452) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 42332338626571) (lf 3244301) (lf 828752502127525924) (lf 42332338626571)) (node (lf 57727112241161) (lf 756683904920027152) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372703) (lf 918828887084269612) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 5239505895649074839560) (lf 1663131) (lf 1663131))) (node (node (lf 114909770817679) (lf 3473729) (lf 7674593222366639472676) (lf 114909770817679)) (node (lf 97318390292621) (lf 711652307498156056) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 9298059833138968330294) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 8707691939896383438856) (lf 7315693637) (lf 7315693637))) (node (node (lf 12282175639) (lf 3309941) (lf 9002839861568947552294) (lf 12282175639)) (node (lf 63225878470707) (lf 927833887449874460) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967695) (lf 1062965519663857672) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590604) (lf 6789167508031340363788) (lf 13429788191944845590604) (lf 13429788191944845590604)))) (node (node (node (lf 22541666230281) (lf 1693418338057388088) (lf 765699907515662356) (lf 22541666230281)) (node (lf 8265006124671624741008) (lf 1597492) (lf 9002893914660080746552) (lf 8265006124671624741008)) (node (lf 106115288604825) (lf 7600896314765679738910) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777815) (lf 950360687853895722) (lf 1777815) (lf 1777815))) (node (node (lf 112709673787525) (lf 3440925) (lf 792727003643379754) (lf 112709673787525)) (node (lf 101716705222823) (lf 8264898028930557345808) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575601) (lf 900819985864507444) (lf 12953575601) (lf 12953575601)) (node (lf 16980386013) (lf 6789068426640514777096) (lf 16980386013) (lf 16980386013))) (node (node (lf 7674638256168252833928) (lf 3457357) (lf 7231916400593078714404) (lf 7674638256168252833928)) (node (lf 8707655931444491223180) (lf 94568200896536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906121) (lf 105565599039546) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 6051171644292049518604) (lf 1892455) (lf 1892455))) (node (node (lf 101715631349911) (lf 3539325) (lf 8707664936990316838954) (lf 101715631349911)) (node (lf 31339638579237) (lf 837769590141796380) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 1062965519932293132) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 8560090967907697573900) (lf 139104127590605) (lf 139104127590605))))) (node (node (node (node (lf 1597575) (lf 1941681) (lf 9003083041655174840332) (lf 1597575)) (node (lf 1946378251) (lf 10939990040) (lf 9003074050948594499626) (lf 1946378251)) (node (lf 93696104730989123407855638) (lf 954873077803057180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912724066449) (lf 116009483894820) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 110511187370117) (lf 16980599029) (lf 6789167512429386874900) (lf 110511187370117)) (node (lf 125905692565637) (lf 1008913531800387648) (lf 9003083072441500418116) (lf 125905692565637)) (node (lf 105015911276715) (lf 918826688061014056) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973286937) (lf 1004403883919212594) (lf 5973286937) (lf 5973286937))) (node (node (lf 7600770206283894702214) (lf 3457321) (lf 855781796473192498) (lf 7600770206283894702214)) (node (lf 8560118009301034123400) (lf 7527136352371890192400) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681079912863791333380) (lf 1135017065582231604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 8781388844198808289288) (lf 843877) (lf 843877))) (node (node (lf 46732801155093) (lf 3359067) (lf 7674701308757696561188) (lf 46732801155093)) (node (lf 7449600015) (lf 105563317338136) (lf 7449600015) (lf 7449600015)) (node (lf 51132458639373) (lf 7822338331533634011208) (lf 51132458639373) (lf 51132458639373)) (node (lf 7047274537) (lf 792721504743063564) (lf 7047274537) (lf 7047274537)))) (node (node (node (lf 4630683653) (lf 7852679221) (lf 8707601871202370748430) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 548892) (lf 9002893910262034235440) (lf 10551960965571011592206)) (node (lf 9076653869361651925158) (lf 16912449564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 134155385176180) (lf 1728659) (lf 1728659))) (node (node (lf 9597722763) (lf 3252619) (lf 9002839851673342902292) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 1135030264486920288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244535) (lf 7527172394363048755240) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 1099000916973879352) (lf 1827037) (lf 1827037))) (node (node (lf 10035244958226898321416) (lf 3424567) (lf 1062957274937262148) (lf 10035244958226898321416)) (node (lf 26941055131685) (lf 756688302966538264) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 7084387493895012302902) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 9002776794681489833992) (lf 1990891) (lf 1990891))) (node (node (lf 1237015) (lf 3211625) (lf 8707628905994274553894) (lf 1237015)) (node (lf 106114751766673) (lf 900806791724777500) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 9298167936022699835476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2617368583) (lf 138554908639444) (lf 7674674275065304383502) (lf 2617368583)) (node (lf 88521357598865) (lf 11275624488) (lf 9003056040948131495986) (lf 88521357598865)) (node (lf 35737953542169) (lf 927828389891833886) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002017000365523092) (lf 1062972118612672548) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 42334217707533) (lf 3457297) (lf 1044925284241702948) (lf 42334217707533)) (node (lf 31338833158153) (lf 918813493921284112) (lf 31338833158153) (lf 31338833158153)) (node (lf 864796144299327646) (lf 100067101294636) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321749) (lf 7674476113383164837896) (lf 6510321749) (lf 6510321749))) (node (node (lf 114908697043081) (lf 3178821) (lf 6494019616045590200356) (lf 114908697043081)) (node (lf 15906218155) (lf 86871619387416) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485877828) (lf 112162400469046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 8707718961494147710984) (lf 6778560549) (lf 6778560549))) (node (node (lf 12282224791) (lf 3424633) (lf 9002947947960004640806) (lf 12282224791)) (node (lf 92487031301390908245950482) (lf 11274616860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297862) (lf 122606285062156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824868412175078228012) (lf 8707628891700623392780) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 79790579942186610048679940) (lf 8389615723) (lf 1044923084413141012) (lf 79790579942186610048679940)) (node (lf 352291) (lf 954863182198366262) (lf 9002947957855609290808) (lf 352291)) (node (lf 105565532782744) (lf 8265006123018195828766) (lf 105565532782744) (lf 105565532782744)) (node (lf 1827015) (lf 1044951123436044330) (lf 1827015) (lf 1827015))) (node (node (lf 918813498284261508) (lf 3359007) (lf 882798996190953514) (lf 918813498284261508)) (node (lf 128105521160359) (lf 7527046280379342618640) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575585) (lf 12214255668) (lf 12953575585) (lf 12953575585)) (node (lf 1135030266232471756) (lf 738678308946083848) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 82814444134824463330082835) (lf 3457359) (lf 9002803831672416895012) (lf 82814444134824463330082835)) (node (lf 7449485355) (lf 954846689523826712) (lf 7449485355) (lf 7449485355)) (node (lf 8560262138234951729288) (lf 116560715481146) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 7674485122781442850828) (lf 7047274535) (lf 7047274535))) (node (node (lf 101715094446217) (lf 864780748316999696) (lf 7674674290458467172394) (lf 101715094446217)) (node (lf 64324987412517) (lf 954863182198259740) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396576851988690042896) (lf 1004396184921784334) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1648378493627318350) (lf 7231952416195958210572) (lf 1648378493627318350) (lf 1648378493627318350)))))) (node (node (node (node (node (lf 155655) (lf 16040960209) (lf 9002839847275296391180) (lf 155655)) (node (lf 119309428072601) (lf 9664225296) (lf 9002866885365735079978) (lf 119309428072601)) (node (lf 64324987297813) (lf 954865381221548060) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573325) (lf 122606285127700) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 79791760605869320014209028) (lf 16980599019) (lf 6272631656766815633428) (lf 79791760605869320014209028)) (node (lf 1466531) (lf 13087719478) (lf 9003083065844430651448) (lf 1466531)) (node (lf 11585104751532957909018) (lf 112160789856286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023575) (lf 1098994318964588586) (lf 2023575) (lf 2023575))) (node (node (lf 1171471) (lf 3522847) (lf 1098971778305130538) (lf 1171471)) (node (lf 101716168319113) (lf 1008885487811067920) (lf 101716168319113) (lf 101716168319113)) (node (lf 1581233) (lf 12482723892) (lf 1581233) (lf 1581233)) (node (lf 1827023) (lf 855771899257929736) (lf 1827023) (lf 1827023))) (node (node (lf 12013756563) (lf 3342673) (lf 8560090981101837107236) (lf 12013756563)) (node (lf 7449600049) (lf 7379517368183718068248) (lf 7449600049) (lf 7449600049)) (node (lf 13893214411) (lf 7822320312737077985344) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 720657313635139596) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 1597587) (lf 1712305) (lf 828750301896310798) (lf 1597587)) (node (lf 12550660251) (lf 100066497314844) (lf 7010591507102250238000) (lf 12550660251)) (node (lf 135802102669491) (lf 1008918473160097820) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085524113) (lf 116010289201200) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 6198790635083801870468) (lf 2072797) (lf 8707655917696434176020) (lf 6198790635083801870468)) (node (lf 1026915284114751620) (lf 13423370312) (lf 8781713156148537688168) (lf 1026915284114751620)) (node (lf 12953542829) (lf 8264961092519480180776) (lf 12953542829) (lf 12953542829)) (node (lf 15101272265) (lf 1062965522482430002) (lf 15101272265) (lf 15101272265))) (node (node (lf 1187857) (lf 3211569) (lf 882806692772347960) (lf 1187857)) (node (lf 7181017131) (lf 9298059812248247402512) (lf 7181017131) (lf 7181017131)) (node (lf 112713432342661) (lf 1135019264605519924) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 6789149491433807593480) (lf 942187) (lf 942187))) (node (node (lf 83418980840614172431630340) (lf 3375457) (lf 8707745998485074772004) (lf 83418980840614172431630340)) (node (lf 4362477609) (lf 8265060162915189489688) (lf 4362477609) (lf 4362477609)) (node (lf 130305886871749) (lf 138551887888456) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257833) (lf 936836692819181580) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 13221568645) (lf 7852564533) (lf 8781397854696597929998) (lf 13221568645)) (node (lf 88521357615247) (lf 878301993499017246) (lf 7674674294856513683506) (lf 88521357615247)) (node (lf 1515577) (lf 8264898036627138740254) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1004399484933111844) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 11476787339) (lf 3350935) (lf 8707800032884510294036) (lf 11476787339)) (node (lf 22542605918217) (lf 16912449571) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592287) (lf 8265069178910537269288) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 950373883738456132) (lf 1827019) (lf 1827019))) (node (node (lf 88520417992845) (lf 3391803) (lf 1099005863165591656) (lf 88520417992845)) (node (lf 59926403964941) (lf 918817891967795224) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503843527) (lf 7379562420672666271798) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 7674647250169005228040) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3691175955) (lf 3244397) (lf 9002803832771928522790) (lf 3691175955)) (node (lf 11879653521) (lf 1134993975837704220) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 950340894362599432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 6789149493632830849036) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 10134610055) (lf 16577880247) (lf 8560226076996030562318) (lf 10134610055)) (node (lf 123708011454623) (lf 112163272884276) (lf 8560145035292481929272) (lf 123708011454623)) (node (lf 4362543145) (lf 7084369466302363254814) (lf 4362543145) (lf 4362543145)) (node (lf 581655) (lf 1004399485067329574) (lf 581655) (lf 581655))) (node (node (lf 81000834017453136398098442) (lf 3375385) (lf 792724804620124198) (lf 81000834017453136398098442)) (node (lf 57727649128457) (lf 6862900443329807499280) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047669808) (lf 7822338316140471222316) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369941) (lf 6124958618387998687240) (lf 8389369941) (lf 8389369941))) (node (node (lf 114909770817673) (lf 3342661) (lf 7674611236765148987428) (lf 114909770817673)) (node (lf 11879686285) (lf 7822176175558769311768) (lf 11879686285) (lf 11879686285)) (node (lf 128106595147973) (lf 116560447045686) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 8781587002582412951560) (lf 16443613413) (lf 16443613413))) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 6789194546121779052586) (lf 10330428896601853558792)) (node (lf 133602945163411) (lf 105557411659804) (lf 133602945163411) (lf 133602945163411)) (node (lf 1712209) (lf 1004396184787566604) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 7010555458514021908492) (lf 130307900154029) (lf 130307900154029))))) (node (node (node (node (lf 1138821) (lf 1958097) (lf 8781587004781436207116) (lf 1138821)) (node (lf 7969822190145161576596) (lf 864780748853870616) (lf 8560226092389193351210) (lf 7969822190145161576596)) (node (lf 11363716797751741415444) (lf 918839882200645660) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14027448521) (lf 950352989795991572) (lf 14027448521) (lf 14027448521))) (node (node (lf 92919001325703) (lf 1135045111048913082) (lf 7010501419716539875348) (lf 92919001325703)) (node (lf 88253503491431971867082756) (lf 900825489529700416) (lf 9003056047545201262654) (lf 88253503491431971867082756)) (node (lf 12819325083) (lf 116558836432926) (lf 12819325083) (lf 12819325083)) (node (lf 5973385289) (lf 1004407182319927344) (lf 5973385289) (lf 5973385289))) (node (node (lf 5301854223) (lf 3260709) (lf 882802294725836848) (lf 5301854223)) (node (lf 128105521225897) (lf 7084369458605781860368) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 954868679756480564) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 1098966279136378888) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 46730922074131) (lf 3473749) (lf 7010591500505180471332) (lf 46730922074131)) (node (lf 7449436199) (lf 7084387477402337886232) (lf 7449436199) (lf 7449436199)) (node (lf 13893197963) (lf 112163071557696) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 6567707499954620760076) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1409359877) (lf 16846332147) (lf 1062937482520002574) (lf 1409359877)) (node (lf 1279038238836817932) (lf 107215269134364) (lf 9002839867066505691184) (lf 1279038238836817932)) (node (lf 135802102669479) (lf 1008919572671741980) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 122608298491966) (lf 1728595) (lf 1728595))) (node (node (lf 7379454317793767399558) (lf 2072769) (lf 7674647256766074994708) (lf 7379454317793767399558)) (node (lf 88859811120682653817520134) (lf 13691543628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12886425772) (lf 102265856147496) (lf 12886425772) (lf 12886425772)) (node (lf 1007709) (lf 1004407182856798264) (lf 1007709) (lf 1007709))) (node (node (lf 26939175854089) (lf 3309875) (lf 1071957877122252856) (lf 26939175854089)) (node (lf 129204227498123) (lf 112159850332176) (lf 129204227498123) (lf 129204227498123)) (node (lf 117111747289221) (lf 13825065012) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 8781397851398063046664) (lf 1990885) (lf 1990885))) (node (node (lf 117108257235077) (lf 3514795) (lf 9002947946860493013028) (lf 117108257235077)) (node (lf 26941055115281) (lf 9298113859841822457880) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724033677) (lf 116561923440716) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108474212521) (lf 1098966279404814348) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 11074183301) (lf 139104664576213) (lf 8707628892800135020558) (lf 11074183301)) (node (lf 105014166282383) (lf 954870333990141982) (lf 7674701316454277955634) (lf 105014166282383)) (node (lf 35737953558569) (lf 6715389548831227346974) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330671253) (lf 1004403882979688484) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 7453250302387237781643) (lf 3293449) (lf 765702107344224292) (lf 7453250302387237781643)) (node (lf 57727649128487) (lf 7526956208386795044880) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309023) (lf 138549740404776) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 1098994321514725456) (lf 2056403) (lf 2056403))) (node (node (lf 97316511015049) (lf 3375425) (lf 6494001601647080685604) (lf 97316511015049)) (node (lf 59926403915789) (lf 1134990677302804504) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 7010591485112017682440) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268893331) (lf 3285391) (lf 7674674288259443916838) (lf 10268893331)) (node (lf 32439284441139) (lf 837761893560287260) (lf 32439284441139) (lf 32439284441139)) (node (lf 100948774286038799349235726) (lf 950360685572194312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 9002758782482003574796) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 13356032135) (lf 1693418338862825560) (lf 8781695092272004923406) (lf 13356032135)) (node (lf 1008894837821472912) (lf 426019) (lf 7674728341350577111096) (lf 1008894837821472912)) (node (lf 106115288719529) (lf 100066161770526) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827033) (lf 950356289807319082) (lf 1827033) (lf 1827033))) (node (node (lf 112709673787531) (lf 3522841) (lf 1062940782262845478) (lf 112709673787531)) (node (lf 101716168335525) (lf 7379454313390888255504) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047669808) (lf 138550008840236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 720657313366704136) (lf 8389369885) (lf 8389369885))) (node (node (lf 7674638247921714299016) (lf 3457353) (lf 6567833613938326896676) (lf 7674638247921714299016)) (node (lf 15906218149) (lf 7379472332187444281368) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 7379562422871689527354) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 9003074032256896827400) (lf 16443547813) (lf 16443547813))) (node (node (lf 10330573028832560971784) (lf 3416479) (lf 8707655929791062081578) (lf 10330573028832560971784)) (node (lf 1089971177395601554) (lf 123151745187868) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412361) (lf 1004407179904008204) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484301) (lf 9002803818478277361676) (lf 16980484301) (lf 16980484301))))) (node (node (node (node (lf 1138823) (lf 15906709713) (lf 9003056020057410568204) (lf 1138823)) (node (lf 1269787) (lf 1134996726496591896) (lf 8707908131370195288106) (lf 1269787)) (node (lf 34638307680295) (lf 12885426204) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448465) (lf 1044951121959649300) (lf 14027448465) (lf 14027448465))) (node (node (lf 92918464454789) (lf 1711436586065690716) (lf 6789149498030877360148) (lf 92918464454789)) (node (lf 88255274414894044026257412) (lf 927847087293972544) (lf 8781587035567761784900) (lf 88255274414894044026257412)) (node (lf 16845856947) (lf 94569274638376) (lf 16845856947) (lf 16845856947)) (node (lf 794713) (lf 1071979318672736304) (lf 794713) (lf 794713))) (node (node (lf 113809185431687) (lf 3211559) (lf 1071953479075741744) (lf 113809185431687)) (node (lf 8560118009301034123428) (lf 7084387473004291375120) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 927851479636181044) (lf 1663171) (lf 1663171)) (node (lf 15101272225) (lf 6789140484234552836104) (lf 15101272225) (lf 15101272225))) (node (node (lf 15944596496389) (lf 3424599) (lf 8707691955289546227748) (lf 15944596496389)) (node (lf 4228177935) (lf 7527136356769936703512) (lf 4228177935) (lf 4228177935)) (node (lf 59928820162629) (lf 116561118134336) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 738678309214519308) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 2483134469) (lf 9224480056519836713138) (lf 7010501416418004992014) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 138551552344092) (lf 7674728336952530599984) (lf 10478164980977407000588)) (node (lf 105015642742935) (lf 14227767324) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 129756533358700) (lf 1745107) (lf 1745107))) (node (node (lf 2885787659) (lf 3187075) (lf 7674674278363839266836) (lf 2885787659)) (node (lf 819747502366670982) (lf 1008922877850550356) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 16912957612) (lf 7822284270745919422504) (lf 16912957612) (lf 16912957612)) (node (lf 614427) (lf 1062965522885083192) (lf 614427) (lf 614427))) (node (node (lf 44531361882121) (lf 3522869) (lf 1098982773421408318) (lf 44531361882121)) (node (lf 8633913990596238000266) (lf 123154966773776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670170696942895236) (lf 1135030259721961524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 7674611221371986198536) (lf 1990887) (lf 1990887))) (node (node (lf 954846693886673028) (lf 3309923) (lf 9003074047650059616292) (lf 954846693886673028)) (node (lf 106114751766697) (lf 756691601501437980) (lf 106114751766697) (lf 106114751766697)) (node (lf 121509793800333) (lf 116562057658446) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 1105927) (lf 138554908754132) (lf 7674638246268285353998) (lf 1105927)) (node (lf 8191210140627843104910) (lf 13087522846) (lf 8707746006181656166450) (lf 8191210140627843104910)) (node (lf 3825655849) (lf 837756396002246686) (lf 3825655849) (lf 3825655849)) (node (lf 8117540287063797563540) (lf 1004417077119418404) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 15944059559941) (lf 3293453) (lf 855774099891798052) (lf 15944059559941)) (node (lf 31339370061861) (lf 79168327090192) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911309471) (lf 954857684640104492) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 720652915320127496) (lf 2056347) (lf 2056347))) (node (node (lf 114910844559503) (lf 3506497) (lf 8560036937906308562980) (lf 114910844559503)) (node (lf 11611234469) (lf 6715326495137909162008) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 109963377180726) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 8781478916191355863048) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671546515) (lf 3252619) (lf 9002893904764476096550) (lf 10671546515)) (node (lf 63225610002451) (lf 954855485616750620) (lf 63225610002451) (lf 63225610002451)) (node (lf 113813078204559) (lf 950340894631034892) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788191944845590572) (lf 7010528436916257636364) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 40133852274697) (lf 1693417238545760312) (lf 792721505279934484) (lf 40133852274697)) (node (lf 1008911880453030032) (lf 864791194952532022) (lf 8560226100085774745656) (lf 1008911880453030032)) (node (lf 864792845495894168) (lf 102265185058846) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728711) (lf 950363986388828202) (lf 1728711) (lf 1728711))) (node (node (lf 112711552868493) (lf 3473693) (lf 801734202898137130) (lf 112711552868493)) (node (lf 97318121824393) (lf 92368640737296) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575585) (lf 954863182198259764) (lf 12953575585) (lf 12953575585)) (node (lf 14832804045) (lf 7674512142180183867400) (lf 14832804045) (lf 14832804045))) (node (node (lf 1204243) (lf 3490125) (lf 7674638258362913259556) (lf 1204243)) (node (lf 3288686631) (lf 819738698689445912) (lf 3288686631) (lf 3288686631)) (node (lf 8560262142083443769540) (lf 112162668904506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 6272532573176966791180) (lf 7449944167) (lf 7449944167))) (node (node (lf 88520954912905) (lf 3383707) (lf 9002812842170206535722) (lf 88520954912905)) (node (lf 31339638579221) (lf 864791188308672540) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 1062972117002059788) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 8707664920497642422284) (lf 139104127393965) (lf 139104127393965))))) (node (node (node (node (lf 1204363) (lf 15906513073) (lf 738678309348737038) (lf 1204363)) (node (lf 3959660571) (lf 10201096216) (lf 9003083058147849257002) (lf 3959660571)) (node (lf 93696104730989123407757334) (lf 1008916274136809500) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206733) (lf 122606553661476) (lf 15101206733) (lf 15101206733))) (node (node (lf 92919001391241) (lf 16980599021) (lf 8707628896098669903892) (lf 92919001391241)) (node (lf 774711505958748292) (lf 1135014321366990912) (lf 8707908152260916215888) (lf 774711505958748292)) (node (lf 138001528610995) (lf 954855485616848936) (lf 138001528610995) (lf 138001528610995)) (node (lf 729113) (lf 950363986925699122) (lf 729113) (lf 729113))) (node (node (lf 927820697673220230) (lf 3162411) (lf 1044932980823097394) (lf 927820697673220230)) (node (lf 8560118009301034107016) (lf 7600923328666862616592) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115941660810297348) (lf 13422362676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 9002749773083725561864) (lf 876645) (lf 876645))) (node (node (lf 29139004465157) (lf 3391835) (lf 8560145024297365651492) (lf 29139004465157)) (node (lf 11142328850567661928462) (lf 7527172385566955733016) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 59928551661581) (lf 9298077857433082495048) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047258153) (lf 801728703997820940) (lf 7047258153) (lf 7047258153)))) (node (node (node (lf 4630814725) (lf 8389566565) (lf 8781388847497343172622) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 1597468) (lf 8707908134668730171440) (lf 10551960982613777399830)) (node (lf 9076653869361651925142) (lf 756691602306826270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 1004393987374891044) (lf 1744981) (lf 1744981))) (node (node (lf 10403029131) (lf 3285391) (lf 7674701299961603538964) (lf 10403029131)) (node (lf 1035927981061849222) (lf 15033172003) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592315) (lf 7822320299542938452008) (lf 4362592315) (lf 4362592315)) (node (lf 1810643) (lf 1004417078864248894) (lf 1810643) (lf 1810643))) (node (node (lf 10035389073414974177288) (lf 3506487) (lf 1098986071956291652) (lf 10035389073414974177288)) (node (lf 26941055131661) (lf 774702701744455704) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217785703672605851654) (lf 7379535399074901999670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 6789194527430081380360) (lf 1925315) (lf 1925315))) (node (node (lf 1677910035) (lf 3309929) (lf 6789194543922755797030) (lf 1677910035)) (node (lf 12953460909) (lf 918821190502694940) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 123159530176596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 8781388846397831544844) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 9597689991) (lf 2023543) (lf 8560117990604973473806) (lf 9597689991)) (node (lf 106113677910169) (lf 13087604776) (lf 9003074055346641010738) (lf 106113677910169)) (node (lf 4362543157) (lf 954849988058710046) (lf 4362543157) (lf 4362543157)) (node (lf 729159) (lf 1098994318561935396) (lf 729159) (lf 729159))) (node (node (lf 42334217805837) (lf 3522833) (lf 1062939682751217700) (lf 42334217805837)) (node (lf 57728185999397) (lf 1008885487810871312) (lf 57728185999397) (lf 57728185999397)) (node (lf 105565935583390) (lf 102266124582956) (lf 105565935583390) (lf 105565935583390)) (node (lf 6510321741) (lf 8559919828922833928200) (lf 6510321741) (lf 6510321741))) (node (node (lf 97317584773261) (lf 3195205) (lf 6567806592340562624548) (lf 97317584773261)) (node (lf 130303739125901) (lf 756688303771942936) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 8265069186607118663734) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 8781505937789120135176) (lf 15906709733) (lf 15906709733))) (node (node (lf 12282159239) (lf 3449251) (lf 8781695105466144456742) (lf 12282159239)) (node (lf 92487031319405306755432466) (lf 94561490010140) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191291231262545068174) (lf 950349690724188172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944442740780) (lf 8781415867995595816972) (lf 13429788191944442740780) (lf 13429788191944442740780)))) (node (node (node (lf 79791760533807327459983364) (lf 8389615675) (lf 1062937482922655764) (lf 79791760533807327459983364)) (node (lf 417827) (lf 954870335600754742) (lf 8707908139066776682552) (lf 417827)) (node (lf 1531963) (lf 105563719991326) (lf 1531963) (lf 1531963)) (node (lf 2023647) (lf 1062965521945559082) (lf 2023647) (lf 2023647))) (node (node (lf 7527046280383705464964) (lf 3408159) (lf 936842191719497770) (lf 7527046280383705464964)) (node (lf 128104447402121) (lf 94567664025616) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953526449) (lf 864793387331960884) (lf 12953526449) (lf 12953526449)) (node (lf 794719) (lf 747685508200841224) (lf 794719) (lf 794719))) (node (node (lf 10134659219) (lf 3539279) (lf 6789203550022498926628) (lf 10134659219)) (node (lf 4228259879) (lf 1008889885857579032) (lf 4228259879) (lf 4228259879)) (node (lf 8560262142083443769480) (lf 123157785346106) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 8559928838321111941132) (lf 7449927719) (lf 7449927719))) (node (node (lf 119307280490633) (lf 878307490117713936) (lf 8560118005998136262698) (lf 119307280490633)) (node (lf 64324987412501) (lf 1008906378532012060) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396644407632502292496) (lf 1004399483456716814) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040943823) (lf 7674674273965792755724) (lf 16040943823) (lf 16040943823)))))))
set_option maxRecDepth 524288 in
private def p38832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f479b835704fe3d1c13e936d1e6d4d3e1ab88d6a6234ca47a0828126224d3c19d82a1053e1dac0258f6526ef0d3476e534fa6220a049a7876b06de0a829a7d31111863da446b83571e6e1ed47b2875325a63d84996932f86da3b72996c0b70b3e4c9419652d38502014c3b882a491af230c7b48f6526523d04140933705420a7c7b0872b001a012c0278edd0b823bdc2cf83ff080a4cb47a38f5108460afa3dacf6505021ed43dc8f3706ae4b4c14f48c39eca0a043b782a1054a00ac0258053009e3b747b08ef711861ee499748c39eca1d542cf850f0fb2271c4e488bd1186258446b8521034603a405b932f86ae3cda530cf611dba3d942e0859f14c12bf614082a70ee23d843b58f6526523d0476e85c10b3e4cbc57e49b98e52231c4dc532b86764ca47a08281001e03041538edd0ed60d347b25311a6223d1c9948f4105024d3c19d878f1ea20bbc9958f288f1f0a041fb83f91dee1e3c7b4534fa6223d1c9948281269e3cdc98b82ef05e63d447b183f707f23bdc7b4804f0ede0a9c1b6836f1dba3d9405b874b0f720cb448f88b713861f649bac5930b3e4c247b0534fa6523d04140933d1eb64d3c7a882ef1e520e0c1c08f671dd61f24063848d06714d3e14083f707f23bdc7b483570f1f013c3b782a68bb7193432986890af6145403585db0f1e153299ed3291e820a041c383851ece3bac3e480c706ae0cd2988d3291e820a049a78ef7009e060c99e92b5054e1cbc9589373066a4c440638f5b070a3baa99ed37506ae3cdc994933d1e811f063df87c10db14dce79b93731e814dd61ab8f37269e3bdc0c193291e820a041f59373a62e0de42188f5aa69f4d3c79b937186ae4db29b7c37f1eb54db6140936d0e5a1cbc24983f1003e0cda9b6c281054e003c008849307e21cf419b536b914a1fe29b4c2810ede20c4153801107dd4d3e1909329269e4da49aad3551ea14da614d84051ed220c49b3c8a310a94d3e9b38f51080a4d3c7b4536786424d96994935585de4c5a9a7d3291e820a043b782a700224cfc99ec48b26770de47ad532985020d8499d8f51269e3bdc9aa83f7080a4cf47a38f6905da1dbc79482a700224cfc2459328a6ab4d54176933ca6a30bb4140936305461cac3969350a6c7003400782bb0e6a0cd299ec361266e3d8414082a1267a0a7a9b0c7c306694ca69948f5aa6bf05e41ec532987164ca479b535586c23ca49aa935f1e6e0a047ad932987320e5c994535fa6aa3d6c1c58f28a6ab4d547b4881d1eca1dbc1b08281054e003c02580531dba3d842e0859f19aa0d1c79b848d06614c8e1409322a6bb144c02987710a694d6e28980530ee214da9acc1a711cb230c472535793ce247a9aac36126763d4443688231ec54d4e0608334a6a30aec00b8334a69f013c1b0933b1ea20a0415387650ede4d3c7b145c78cea110a2e0c5c70d8217029a7c86d1ed14d362c585c2a69700642a281b70d5615fa9a4c9c9268f269446b534591aa4d0e4eb8960a683270c3ec533f90620fc299dc30105024cdc7b0933b05424cf60278ef700963b74015800f0a1e0a0439687490ed61dbc7b28f690b3e1904290895d12c222dc45e891f138e0cd479b827d0f7202dc1a3832d0fba11fc44884b6a6770c0499cc281053d4cde14080530ee20a8a998c9c7121b275c4864a6199aa29841fb83fb1ea23c6499882a11e820bbc99653358f9a033419b5331a6623bdc99a8f5106020a8414f872d0ede003c7b4833707fe124c7a3533587ee10147a38f6909264cce3b7883107e200441535331809e0a7c15383010e5e1dbc7a88f6907f23d1c249818307e14cbe0638a61054e1cb419a532d9e5229841d0932ba62e0e041c193299dd63d9c06393278f920cd2992c7d9123e279c4e1532389164c861f583ed00221cbc1534afd9dba0e84775816f02562bf298fc6f10d421c6a98ec9f711f9048e36a85be8243048400b81229b3f367c4218d14a637033436c531989de27744ef895292df27844e8896ea62f3ca47a083771e6d4c5638286a70c4e1c6a989c7050c6e1a843444efb859e0b0c78d4ef19de23bec1fd8f1e9de30ffc1fe8ef0a5cf1c1c9735177a2f6165c8bb514d84f609e413e914c8ae303041aa80fa8acf15c42b386889bdb37b46f78688a6230a1c24e83f10e7a0cca987c7cb06694c36446888b0e8d4c2e968825b0b030894014457b8b0219c42bd53098a26194c3b68538a60f1f1c3e286d8a60b20b44578854a6071aac10853018d56084a97fc9a925fb27bc4c552fb84624be64c689df11e94bde37182310e1a4bd647992f393de26a2978c5850b414bbe86c8301221d4bb67cb83011f394bae3d8857ea5d31c1c2a085870c0a177a973c5410bc54b962c385bca5c73c8c79f82d31e854b863e48338a5bf23f44fb88e6a5bb21a43a352db843e121a10ac7cd0db1082e10a867504154b6624c80cb066d4b5e2ab851d0c0626064af89e913014b563dc87d6a5a7003c19a52d183ae088c12d47f588be13aa3f2c7e50fea1d1a961c70304324b0a967c22704a94b3622484bd25970f3c20e52c9814a15f2963c3cf08194b1634f845910e54b0e26292baa583083410792bf813e11e295ec6ff0d1a1b7438752bb839608fa95cc6df0bf2168295bc0bf01861b6295ac7410e5a4ace02782a6a563060c1f752af84f20a4a956c04901f9) (ReplayFast.packedGroup 6 0x8fa9cec9f1131a191a9cdc9a92579262e06d80771dad25ae4c589ef12d526364ef898ca7331ba49cbc6310d1a191c97f92bca72b191c0f59393931627bc47453918c8e26344ef88f504654e3e44a870f25e74bcc4f6538d8d7222529c5c83911294e264d78904a70f4bd4119538593de23ca9c1c873270326b44d789e2a6ff1314961937d89d64dee47e89f7129d4dde47e89f711e14dd60e892cea63f1c1498f5373844a0952149c03f05253d9e37b85230cad1e56234869f03d91e4e3ca87930d1110be1418479085e1a243ca8f66a6df1cf43a0818707e14db60248102a6cb278c476c9af11d94d5649589088acf1d8c2b387b2a6a70a14060835b066d37460a480fa86e70dcc6e8534f8f8603041af83368f1f1e3c485532b8f164caa082c8a90ece1fe2080c101001e041299ec787106610d44355317850e4c5a99dc76d10a94cbe3c582f90f694ca606485d70236019c344531783064cfa26cc24f09b14c2637886589ecf01bc15d4f65818e0cd27adc7230fb1374602481031ba212e27a3c6d9256e16a40814f41914a12e24b2c9a512c93cde48a89088b5716ac2dd86d89def07e423e4eeb830633fe02481b099a716a436c4afb86aa03041984a618f721f72492c7870e8d24862a28028923f143c320851e917b0a1c39a873d057e00641f948b7850e005c00f82bf0e6e0fca3ddc7b70fad176e05a812b01c113f63518688854f014432981b8853b0144984429b8bb63cdc994829b08fe3d041bc8f5b053a4c5c1798f6305de3d444368f69114613e4259429b8bb63cdc153829b0f720dbc7b2429b854e0dbc3dd85db1e6e4ca47a083791eb60a6c45b84fd19fd22de153836d265e176c79b93291e820de47ad84d1053a4c5c1798f631eca1d2c3dd827d14c20b0414d8edd016e0cb45f3891f116e24944e183b501b61f623ddd3290bb64cbc9b98f471e6e3d041bc8f5b08220dec775829d054e0a6498b82f31ec609f4530829b15f611fc1b7836d1eca3b743dc874b016e0cb448f8921116e22f44e1892d0fb20f6c9af882b1dee4dd47b442a78bb63cdc15387b90f763d944028f66854f176c79b93291e824cec14e931705e63d8c2ed8f3704fa298414d93291e820a041be837b1ece3bac6698afb07563c2423f8af9100a051c7b28edd0e964cb47b080530ee20a9a669ca61053613f4669532fa62e176c79b93291e820a049975333845608a4014532f86fa0dec7b38eeb0f224cae03482bea62f176c994931691a727a4469532193ee276245ac8b500152bee2718f091397093c26f45dba6523d042ed8f5115f613947ad848d1396176c7a893291e822bec2728f5b091a0d5c14e828105e64cac1994afb86ae29849948f4105024cf47ad93211e524cbc00b80c1018e3b740b78eeb02562bec1c48f670f921e4419984d1057d4cbe9908f29053a0bcc1ab932905020cd4995c7c30f9220a227ec4fd1e114c8699485db053a0aa418e880926524c847a048b99172002a990c3831ecd176e14e82ef1e524ca47a0936f053a0bbc794848d0bb529869948f4105020cec530872d0ed63d941a683411dba4d4c79b4a6186764ca47a0828114c23d941a68edd00960a9a3e5c7cb0db14c464eb89c694c30cec5308edd2567012c6e9c281054d3746455889f256d14e628985b90a712bf628787590c821482530c33b26523d04140833f1e6e1f0c99583348b6b0a0495945a78b6a169c36c429d85020a7419d82a1053a4ca47a0876b1eca0d3414f8edc9257279c49548c9919223ba4eac84d035223944ea49d38f6e1ddc3eb87291386279c4d949cb8bb63ca24e2c06b0d11258e289853891af01bc34448c3939e274a45fc78f1389069e0bc882b04fe25744b188b7117e24ac47183dd08b2069a14ec29b25a63d84461876b1eca0a7c76e85c10b3e0a7466a429f8502012c1b6829e91870a04461429d86ae0a72461c29d06ae0a823dac06905751e3e4f489268bb74ca47a0828107060e047b38eeb018e4b8214ecf3726523d0498b837b053a01a4775429d9e6e4ca47a08281262e0df415d87911ecd0a6e14d85db06760a747b4836f11850a7614d8281053a0a940278ef70022176c9b6931108fe4ca41ff8f4707d60d5c9b9429d8bb64cbc2ed833b05361dac9a793291eca1dbc7b487b5053a1d2439592d31ec2143c14080390b3e1f644e388bd12c2148498b863f0c820aec77b80190371176e14d93291e820a04150829f0ed6012c7b2937711ad0a6e9b6931108fe0a0414d85db1ea21e3c7a389cb1ed210146e849cb85024cca2edc29b26520bbc2ed931705024db4988847f0ede0a9c008933f1e8e013c77b804b1dba014c00793291e820cdc3e18f65069a29822edcf691396176c7a349cb85de0a6c99483ff1dee4c5c95a804f26da4c4423f8281066e03049958afc8bb70a6c9b6931108fe272c2ed4dd19dee013c0c182a70e5e0fc24e5c29b26da4c4423f846f095d176e140932085374ca41ab935505363d1c1ab936d262211fc99482810bb63da42028ef703064dcc1f545db86ae0a6c7a3936d262211fc994828110624dcc1f6429b86ae4d947a883f91ed20fdc77b936d06ae4c4479b84811eb60a6c9948f41050237446e9931705e60dec1be8eeb1ece01a43c882bf086e10e42ed89caa6f3228c42d49cb91462172463c8c7139524564f38914a6db)) (q (ReplayFast.packedGroup 6 0x1c2412c42538e12094a967c709259d0956384825484af1c2412b46198d4e18629a8c4d728a54d3e142934ea65f0a0c9975335850a4cd21a8c35126a14b4638492d0a9d3073c106425b8e12096aa73c5430d1153962a086110afd538e2c385c2a9c3010405354df838a107a32ac63710a21952a52c19d294953763c387b2a9b71c1c2a08688a9b3083c10981ad28394ed638493b4a9af135c0ee843ea623190474c49ad909626b230cc7050de6186438d4961a6222582a69c6ef27954ea642594d292ef26bc4bb49ad8c621bbc4d6539d932227ca4d6c89503464e72475c6ff275226b44d589af13be278c47594baa7db1bfc9f654d58222045401454378d3e1bbca1b54bb8d3e11ac03d87a1297523f64fb88fd2575534e37794988e1f1bfc38754d184324aeaa67c62901420834342857ea99b21fc9c754cba792079aa64c2612755531e382826126e927b64f789ed1129531638588b2a9871c0c0e0823ea7eb1ba40cd93caa6430a049fa4979897e13b2443d32112f1221644388850e8d530630585bc92db277c4b646458c62066c9e592f90c891fa69f381e68fc31fa43f054bf92a613aa4b8d49f09cd23be477855f12b625c247dc95b11f552f6374819b03ce4f1c9e554bba94207b23f0c7e10e8d52e60e8825d296f0284106492d93ae24b2a5ad38110e952ce06d8fa6a7bf1c242a0861127bd52c622b94af90c621d2a56c3a90556439aa55c0f5005152a63188644a94f0664a41d48309e152964249394a86b1c0ca1a54a38e0613bc4a7895313ee277c47e89dd047e52863348874a93f4e144a8549da912236aa25c6ed28954e463749390a937255c278549983464e42a4bc1a3046552561ff8232a92724bc460c00b134a2302483c6e304321c0c4835327850a4c9aa48c1c103d5196631b86f90cb1523e050862902e5523603a81ec91e726a44f788f3046950aea15820ca917082c10681d508f14aee38192baa8db1aac050817502e602f4081804d009215e4342820c9e5f22b4a364991935e264246fc95b11bd3c767b68f1d05923cbaa44c9f712f12dbe03a807916dd4d8602080fa83df0a149b041e783de198c0f354879272253aa42c6b90d5e08caa41c1eb29034f944a9547f8cc6198420f547d8c621a440d188490dd2191a9ecc63727b151ee06d85ed02813d9e31b8f66a8f31e8434d80790a7a17c42b15477936251d64ac84f0a8e71bfca0493af0fe951c61d39418a8df14942e054198dfe506232ac5290ca9503e349940ea5c7470c17492e2a8db325c6708ced28d7119c37f9409135a26bc4ab9469874e13c2a32c46728c9519e155841ea5cf183c9735419a8325022a32c3a709dd248e4e88922a8c707049be54618382517e263937d8e064df29cfc873087b10f44f6537b89820704275937b273d4f5e38183ab02124f5c276545d8fea50fca2dd3a112a15166377819927ee4f1c0f554458d3e5112a2bc69f0dde18c40cd88410c8e5156a0f8872a86f18c40cd9436a8a71c240ee822704b55146421938ea89f087c9fb544d8d0a1a0c21f544b81b608c2a24c5870db1511e0d68028a7071a5c95e8849270551160f5936510e5510e0d186e910924e4221ec9ef13b510ee21d86870879510647c89af13e550fe43f943d908622529fcd3f910dd50ee0ea86a5041d50e631894379082191a9d5c709275550d611f9433a6f613baa18c5d5024150be25f84eaa85b0eac278542b831608caa14c7ef0b89509e06d8234a76f1b1435e93b6a84b131c27554238dfe4e1ca04542181424c02a0fd2fd13b5507604a808900514fce2388213041e010c9f9538f8dfe1a5c370938e92771074243893b128f27bc4a3493993ee24e2a0dc9db10e526564fb89950cd550669d784ee8cb31a9432c495992b625624bec9d112f9505e3f786230b8550560cd88412729504e03b81eca823130c275540f833607aaa06c2190e061a5c371870f134e27dc47e92bb899e4aeaa05c84310e54b2e431844d25954dfe229937ea8131a5c371870ea80f12f427554058c564c7aa01c3cf25b5500631d86d8a7ff4adc01453fd875601dc78153fb8c2e178a9fcc6650ac54fde0cc8232a273146c89c53f58eca0a829f7c70927dd4fce38484d527e6017c12c53f38e1213549dc9373044600a29f8c6950bf61c329f7c4d3259d4fb637193a8a77f253c4ab89f7135e23f44d693bf047d4c2631b9308920f4ea40e089b1047e256c48353eb8de6188438d493d93be24f29f4c6e30d324ea40f593e793564f964ef88eaa6fb4df411f53e3929e255c4fb89af11fa26b411f86b10e1d4eee9dd88fca7c301240d8801f02054eb637f85f50e19241648293ad09d94f7e08c85dea7bb18dc37b8658a7b718dc32c53d98a4619529ebc957271209029eac0d104694f4e11a80d102d54f4631b8654a79f26bc4d653cd83060faa9e5c21f04654f2611993c7a70a23a29e2d2df03d502c60ed85450d1102be057800d01614f0e1d584e6a7831c0c0848242a77f198c38753918c624e429dec87f11294eee4fb89a6a7731c2426a93b783ba09529dac2250222094a9cac6930c624e529d9d2bd276313ac9d7c9ad275b26bc4ab539983464e629d5c4d703ba4b3a9d4c6990e1d4e9e43f870303960f3c2658487128e27bc47f823ea74b15042bf53a3a5e622529d0c9ef13d94e7e38184c10442) (q (ReplayFast.packedGroup 6 0x573e379861f0e3556c622395b0ab9b19a443748c5918a278aae5c8f1263a5224ae4d57b0479571e0848240ab8b1cdc42a494b890e252c4fa55c38b161712ae0d5a52b7f4bd438755bda79e1c3aaddc82f10a956e60e980aaab6f042c81555b5817a03eaad9c44d10e556c60398212ab5f075410955ad8a821772ad5d3b5258d56a604781d30419569e4d4950fa70a4e84a8745a38d6a168aad2c2190465568e2c28996ab430134299559f8d0e083aacec6d50b85566e3b68536a97314f4a5c55158dba1a342fa851b2a295466a8c8646ab3314dc3b485c2ab2f01a415f559590da44b2ac9c7a12961564608685cea5cb182497253418e524d029fcc0790f424fe2a98c5550f321564a98558fa7761c32ac6c09f0415562e04f8212ab130f9441b55878ce21a141085585837a08f2ac1c77112c556064319382aaff1a1c109557d83a2084aabdc6670b9d55e6265822129d555de28c883927a155d69c28230a81f071422c940eaae711944395571a8aa191aab7c04d0a6903fe05e80feaadb4bf4323556b92da157aab4c6e7033a212c32355398d3a20e432e85190aca54e42af55678cce07b2ab2c97511ed558e02f80a8aac302a4aafc019036155764be8902aab7221436c555988ca07acaabc66910e5555602380410b81554e376938512e608c4aa8c6b70b41553e02480faa7274e4c0f3554da8fa2124a2a554b8fca16242de5549a56e03faaa3c83927b555163a395438b1a1ffc2ee5541844e096aa9fc043015154f600f81b092d725ac321553b818e4c9a9b2d53526ca4b12a9cc66710da07b22ecd3070bb21642a57c459295d54de2c585beaa6b071422c81ecaa6714f42e7553185360c7a4cdc99b137954be0238532aa5b162436c552b817a040a96bc1df25ad54a6377819b25f650daa93c1c1043208f2a92d31d134e1c3aa91c6dd10824af4a90d2ff0c85547e44f86d8aa3b1b8c3878219134e4c7411e551ba6ee08f2a8cd2fd13521c3a4c7c975131d545e49c92caa9ff1b7442494feaa2b52a497e951393521c32a88c1d70051543ea428894aa1b033c014550b8eda14d2a84d41f0c8521762c385dc90af21743978856a8371a4c42086e70c8e4e5497e866928351e3e957878f0769541e2c285ceaa0b1adc2e755038ea24abaa80c6dd108253fe38692ff0c8d53f60eb8188a9f712ec12d53f18dda066ca07851b27e12676460899ca9f31d8c29a54f78d464f6aa50d3e513421a7ca50940ea9eb1bbc9de54f38d3e066ca1b939303d153c60a6809713ad53be0608102a9b3014c3b88dd2a99f4c744d38712a97316142e654a7a70a2702a4cc6e3297150269e893fb80a214d245dc8bb01c94fc69c994a8a7d31d8c29853e38b1600a245dc8bb11a94efe0409397917223329b1c5410aed4d7e0c593dca697010c0238656a65b077c985c0650d114bde0c5865aa5af076401452c78d4a536277dc45d294d3bde3aa932c93ef143c96b49ef8dd252624f4c6ff27d1279e37f93e293bf1bfc9df41a787f2069a4eec00d2695275e384930a93a31bfc97b49cf8d56533a4e6c6dd272d270637793f6936f112496349b58e0e4fea4d9c6ff27e10a4e3ae8292935f1bfca0440b18e1202c23ddc74b0f7526962808ef693470b3477d427f84fe4d7a4adc28526c5090638182408e271bfc38943e184fe0f821eec27f07b90f6e13f83da87bf09fc1ef43d984fe0f62196c27d06591476287851c8a3f143c28f45218a1e1482148c27905210a5e13c82968b9f1c042e746478c62191a321c6310c851c4637f8710848b1c0c122423d8e0608f2121c7030485174e38085d28b9b1c042e645d18e02174214ac27905290a3e13c828e9297256c4a5493792b624da4ccc9af133123164d788c491f326bc47c48bb93ae22ea4cdc9e9133522e64f488b892bf27a44af490b93d2242a4bac9d112e923764e888dc923b274448e48e193be23824d0c9df13b925a64f7896892e727bc4b9493393de24ca4cbc9f7132d05f64fb817c928b27dc4a2494d929a27024c3c94d130d259e4a689668a7f269429f4985934a2612467c9a5119d250e4e7894291c7273c471472993ce1ca245ac9e71169267e4f389cc8e5326cc394499d936e1ca24cdc9b50e511aee4d186ba9333268435d4997933a1aea4b4c99f0d7519ae4cc866a91c3265c33548c5933619aa29fc9690a7d05f6470817c8017231400548bb9176002aa76c77d055f09ec15753678ec24d9aa75c1cb047f1c0c11f54b98d321c3637f870ca7b31a8c37b93d8a58b218c96246558df219529f5c70527d5514e35594b8a6e71c249b953cd850e4f329bac70926e92bf601e8afca6570a0c9954f65850a3d923dac2830f694cfe143933ea61f0a1498752e1850a4b82152c281054914c628985308a6f144c29b48378c7620da96cc28525b1062631e818885430a0415042a385020a8a15ec28305790afe14182be86630a14198471b8e0a1c6a15dc28305750ae614182b8856f0a0c15b465d8c6e197232bc6370cad196e31b865a8b23145c2c845338a2614ca29ac5130a69177e38385de8a9b14542a64339850a0ce2199c28506650cde1428336866b0a1419a45e18e0e17822eec7070bb9178e38385e28bcb1c1c2f24f1985363c621f8c28707e10fce14383f287df0a1c1f743eb850e0faa1f6c28707d94ac614392b084b3) (ReplayFast.packedGroup 6 0x4a3a20dc41b25260df4903441b86f20e1c90f4419883619a420c573585b60b8479f40e3807214749a280e2ae6700c495757318eae3d6c99887d8ae5f1ddc3a896a11eb700dc957471d8e3a3d6ab96c0812e57259c46853eb8d5209ac9f554cf821617cca678240ae5314f42f785ceae4f20c41f75723ae4642dc8c983fb248d5c9620083f722dd5c8eb9190af08024612b91c3f507ee4242b90c8010a8e1772b8fc6f70b0e18243f5852d0b79556e37d955aae3b15cc3b180470a6d5c6e34a85ef0e195c660c080c500512e5e34a871293a71d2c4e94b95972a4f645cb56fb8cbe199c38693bb047d5a760ee84d504c609628e5c6a5012a06bc1064f498dc64ec43874b6188c611342328b609e471be437d89629e2717d4b4e4f119e260b6c16782e71e213c4e78982e105923c8a789d6fb1e253c967a482e105923c927a4d1cb058e3d22056c04301595c5e12380c502355c56011801502055c4e3b582a2ae23237c4d8570f84be0952b86c76f05415c2e1458937909224dab84c04b26715c1eac7823cae0b4adcaa7570391d24e141175513a70a544a49bd47d0346264c49b840eae0345b48db834122f95bfe7e091b7069a45f204dc09b011e00a2b7ec34520fd5bee16a914eadf357fca2756f7855643a2b7ac303267123f637182192b4a23f447856f3ade65bd41a283431fed5bd68c483471f695bce8fa915f069e3f4a926d24d2de6488c19e9188ade70d041a2916eade3007c0dc524da3ea47941a5915ea1674adcb5680faa1174934859918d080a422a859c403080242ca926d24d2156101c8bf56efadde3ed419e8fe2a8871a44a2156ef86860cfc8b756ed9fa647941a4915eadd71dac15056e9809206e2acbc6ed01be08da11cc7912b2d08be11786b104711e1e3c3886aadcf1a5c38756e58d5a1c32b71c7b12c555b8636f870cadbf013405e80fca7cf1a642fd80770e264f9ca9a56dd937e1e8a4cdc99b0f455b6e141828106315b66027865cadaf218c62a56d5809e014c32b54b5a96a1c32b69c73300261d140d8885527b55b4646896cf929a1e8ab19c5232cc13d9e35193d91ece20e40c59632ad9b1a8cb155575aaea23fab65c69f03d55b2635086f12d7e20c495896c0ac67218cb1956c790625b163b38854ad7b4f44b5e93daad871bdc32e56c190aa1db432b56bfa7b64f440c196bd80a206c2975c62925d5221644295baad771e4c15f56b9a5a25adc12d89d70daa15242ef56b78d0a076c2ef96b58b1e00a2b59c5e30bc21a1436a825aad631a8c7b356af870243c2b56c049009a195aa6ad68d29aa1606b46825904ae076c2c056ab812e022c014565180965942b54c0bd023d5a9e34c870ead4b1cbc1f656a3814605cab50c7a32d3f2534489569d8a361b7497889732a255a6e1138256ad334c74a6856978cea1a142be56958c3a15eab49d2c527024fb2b48c549022e177a62ec34b22c5316e62d85eb18b95a3e39e8858acc3028cb30568d8446075c12a568b90962732a8cc6dd2a315786af0851cad1318a40ba54fd844653f29d3c221274d59a626581cb2cd20884b43c93f27120912b42c4d304ad5a0e0e0961aac17035cb0556818f46020446789beacff0714b0d567d84461b62b3dc1c513d159e602080fca88b20e4a22554d8d225532b36d6692cda55e2a88c1db2a2159de4318c02918b231443a56758d4e189c2bf545590825152b39c9a110e959c643f8896a8ab51543215669839659a2afec19d2bf959be2c886d8acdb4e2449f566b90865332b34c4cb259524d6370939e881b191c49a840caccf243446a56658d261b9c4259569131a27c49de56638fa6225ab30c7b10c5215eab2fc8631ad94e7e421939ea08f0e141c3837f208d5976027965b8ede374ab2bc6972cad4f160e093c5298559660288962acaf1a4434f8bacacab1e243c38688aca71b7432356518ed60dc46e9564f90c62c52b26c6dd2ae1592e0e281eaac931a44b23c8490dca55c2b22c51b2951590e4248b08ac83218c6b3563f90e64e04386563d90c635aab1dc69f13424f9443a866903d558e60078334abfb1b9cafe498f8a36263ab1bc35f03dd58d634888410dce55c2b19c1c5288958c649b89e4926b264449a539fa73e50fab17c21f0dde08d2b16cf731dc604d4812562b8a82183c2bf56298d2e2742b13c6e32c4b1a5cadf5623898a072cb10c9e709d5587e37189af25ea5692b0ec0a508e60754980561b833227a2afdc1992bf54b963f792e4a783072c9e052ffa5fe51f2b0cc46b00ea079a9cdd385273506ee37d87ef0b7906d60dd80110369585e4208872abfb071442595fcac2b1e2c15f56138c4605bab08c00f0151583e0cc846513d158360cc844b13d1582e06d80d30a3a002e4b3800aac13012c07d5607818e00a2b02d2bd13524bf4a1b560391fa269ab00d4d32bff4bd49f655fd88964e52afdc44b03d55236235948cabf3030419a55f78c121782a70c06329c157d628b86d8aae7210cab955f3821e08f2af8c5190b7d57be36e870ca783133c9e055ed8f9a033419a55eb899a09023d7c7a90f5e1d1aaf4c7bd0e8d579e9a2851cabcb088426694c2abc70a8c00682baabc3259c48955df8ed214d2aeed4890b9d576e10c823eabb3189498f55d78c3e4c7aaeac54d0d11574e0859532931f1b94978898f0c855746321941f10dd)))) (q (q (ReplayFast.packedGroup 6 0x603641897f0b0170a2c231919ab013210cbfa58078bd65b82c02c76b1ba5600e08b8172b0031dbc15257ff899a35fa2a0c7070a8213f2bfec7a10dca146ca8445118a225b72bfdc6970dbe2124a9057f9a5e64ef22e3c6730b8d5fde39582beafeb1a5c38789ab13424f94aac56598ed25962ad9c8632b655fce03180aaaa4317d428d95210e195fc63b788548fa71f4c44954a588ca5292bf7c5f92dc15a3e396968ea707218c2269382afdb212432357eb86461222bf4c6df2d4d5f9e9a5820c887b10f433057e588be11a45bd57e3898a13046a25735ae6a31dab23c4eb26fa254435c93a12879516ea2d8892a94b591c33494a4afc30034007811a8c1b1a9c30693a4afbf0424263943304855576aae85cea90f13bca43841ca52b0ec427850c7a546431c32092948b471abc2d154a58dca5292a61c8690a8e4c4a96fc4c10382530c96f8794afbb1a7c2348874afb7218c6a857d9a40221b490e57d7866e1cb46e957d58a2a18e43444c2f985e17ac60d57d381da03cc01454e98d4a06b4a744c2f8bd217d461755098d225422b80c66d0cf6083291cd70124720d2c19e921ca47349041a291f0a46f48dc7f492390b36205491d57d19fde19047c651eba3d60d3419f920aa3d748ec1a391eaaf9f1cb439a87b2af9b073c0c4559f8ce6567abe5c1d300e15f2640a9651063d5f1e143828308815f1633c863b07e21102bd3c1d52f4e084abe1c54500e15cd62609734af8315fc2bc876312c525ae355820d041e029423c48718c4a1c6a043c96b0ab902160428001010d1986438866110ed5426a848876948f075404f8473042529165228a4700515efe0e9809104195ef6375851b28a9591e34f819d2c8d5a8e31496a2af77185438d86710cea177cba6c6d504a559163729644ae6b12f4637573185065d32afdc34f2e61509e3769426ab4b0714afd548d8d3e52329b2c69f26c9176636085d8a9ff1a5ca7f53d7898e4f5aa9ac2df2e69548e3469522a95f1a7ca5746358d3e54d229fc6e32b4905f631a817c8a23144429f44858eda1212a70c2f729c15c3e0e8970eadeb0114b7a57b9818e0cc2ab4c6932ad10a4e13c829295f70a1457d57b583a25ed2738c6a11ce119563518654a82b1bbca0a57b78d2226b2bd5c1a32f5524164828240ad6b178c2f085492d695ed612f93ee89fb18dc27e45cd8bde14f42e657b38db2176606485d8935b4ea435c89acaf63089c38488890df61b62bd7c22704a55eb612e81d104264ed4a0e57ab8dba5ea634695c0af4f19cc22057a5904205d2bd1d7a314d2210453657a39092210c55c51df8cfe1b628acc6a10de24f4278ed1df1e3a0b541709158af2b144c3a187310d4a21549e8488f911e1b62bc8c1f10d11425684590bd07ea42528efcf6d23be0b1c8d94f118c525e524d1cf112f22268c8ab82d91e555e86b4b9300af3f188c0dd579daf3648041a591e6af370cf41a2922ca5931aac28985150f624b22bccc8890db15e5e30481bb8a26145c0dd57958a26145405086ab0af150a628985170df650a2bc9cfe520060d047ea57919e223d0c8bc82c723855dde1829776af1f4e14a13578da0f20ff48395253a4d6468c1fa9252aa032acc553851b15754d8e23496ca8227044c2c785de9d2f183c9b14e718de2195a242c6530a6d120e24286b90905226600681b09127224c35788989bff1a5ca804dfd9bfa39c474b83951bfd14e602687690a715e2e2fb8d88af1300340078124abc71e2c17687652bc55e1e1988333001e5df2b1bc0c12c6d5e163e78746af07056c1e554e182b65382bc0c063014d5dfe39a8334ae27012cb89577d8e5a0a8abbcd7791c3d5dee0608330aef338a419e8e24aeef1d9402582a2aeab138cbaa4e819c3e38e41a58e289bef018c0b64de79d02379c1a28df69d030d0c1a78e80aeeb378472183471cb95dce0a98120aee31e2c15c43df90560f7abb7c2db0692325abb6c78b08520ae29aad35505295dae3b087b2a9870884a614f138d363c4abb3c7652ecd5da646980e4aecf0c2c02282a2aebf0bfcbaf4e8d9222233c03e4e698102233c4884ce38b3e338a733c78b057938fe71f8e8d1c8e0b147334e3faece38fc16b8e68aecf0b2c1618e4eaecb20ac0bc83dcaebf1e2c03182bcae8b1c24ba297472ebd5d8e3c882b8aec301a415b575fae8a35d2baec59b2eb71edc3ec5759808602aaba6c78b2e995d5e03182ba9d0b018c15b4dfd9bfa3a12760c0631d1f1e2c15d4cc7821e331a735c0590101380e094805900f90e767018e6b070e0e72735ce6b1d1d380e7018ec1070a3a5abaad74f1c5d5d4e34a8d86aea3599c070574f8e0a1c24139574d857600743a3574b80520ad4220574989be10fa735c3890706380491a8e6aae8f133463f57458e12131c25f8c76ae87016c15757418ab61e8ab9fc4c718953a16742837b1c0539963bb87a29bfb1c1c384837d07060e247328dfd00d202f4092439d8732399c91a839d1bfd5cf606392e0ae77086437182308cbf1c4438986ad0cbe173ab9cc6970e2557be34695ee997b165c65e5737997232d42f58cb2a527017c08e52438f221ed2147c037051d48d638387091d6b031c03481249d27396475a8e8d05b6393a72cce591d260b7c7234e5985ae0b9472c441b883648d48f883932485481e8cd928105b648ba8cfd19f0806) (q (ReplayFast.packedGroup 6 0x24be0bc892eb19f131c48358cd93622564a1258cb8a5a1972c64c62302e14d662c3860b0b8524be9ac892eb18f0ec427658c5848613bc08383a102e5630e06c8234a8bf0864a2f58c180d2046ac5fd6ad01f914ae295934b2d5a5b5402a546184325182c5dc335094952e62f494b8b04b1614ab285a0898b62ec2628d3aafbf1a5cb2355d78dce6092262c4e3116662ecaeb8b0b098a34a4379861f0e361aa4bef8b82abaf138c45984c5317634a49f595d7170634d423481c1282a2fcac5dc4e3317622cac5ec7a10cc15a5629180a12d2962eec5d95d728ea37044f78c3cb17751d42628db4b17319dc36c58b78dce4ef2c5ac469278962ce07b8174b163062cb0f4b0399362c0cbf286a5148d189e313931eb15f4b4c1ba58ada6661b62c53c52d22b155aeab589aab13702f40ba578fb11e617ab39c8570da61b0cadd852d0ece16f2b23c6e10e1d58fe37086972c7d555e4d08660aa5f21243305475898e4ceaa2dd47513c94cee421845f09d6254c4d08b072c8e1ac49be4b078cc6555a4bfc6692ce521c632b933b27b51316a97945b313613145f986eb043221c434b870f13525e3c5854871a7ae2c1a262d89b2a5e516c262931f0d421bc4438861317e61bac10c8b0b1a3e25fc697589b89c61314c38d4051165616626384ecb0ab131c12055d3a88208d2ae5c10b0b0a572c11a552fa8b6131c421845f30b213ac4a994b78cc661c2a52c4c728e5516ec4d84c51b8630f437682190de21a8498f940510e2184c6d38b391b7625fe06d95d3046a23ec4bf544b84324f5a9f8c2192723131c11f44c5b136131469a8857289613149f88c3726fe0864375845f1086359c9c881b51762066484153919b4644c42398cc90f424e44330914713b620549c2914b0b3608d29f8c4c51b814e468a18821228d1316a258857098a06d434893911082420c9f889ad314d4fc6a528bf2a7231a4461e94b71a3a2e0423481c127e11316348944b10ae628442084c5043226b49bf93910316628c35485931a3e33f428d81d5227e54bc10644c590ae6284a258bf31082117c26291311806308c23997fd17b927be348884913dd512ea2d944b30aa2fb45be98ab843211a4a305855a8b6512cc5581b510ae210c841985503322ec2c2ac45f0dd62d2c2639854b1572ebc6998c35314b07040cc82190dda4f269e49362a897516c0da944b1082215c84198a531532fccc53c19b1705629634889ad294b52945a8544b8dca138ca5b8bf11a6e2e040cd821908d207049b1907b11ce23a423e931d270a08f4a258231020e2c240688627014605b2a5bc691294a21244f78b4ea8b7516c69a94b728b6215c2718843098a12e46b38c372c3a3324c528b3501420f0478791192d120b641b690e2b14b036c1d98faf06ce4462a5bcdc128b76284a2d94b717e64dfc67e54b783aa210434886ab17e608649c893d7031652dc585545bb142215ca2d44c588be1312a2dd8a3108218948a184c708be2104372869130b2516c334859728a9628e27188b2b14362844248d3ab14334ec3488c3d13df08644f7589f88a6117c2348b76b13b11e4a1055078bd6541ac4dc4e32989626634b84532c45625e2268d50b12b344cc49c4631975624628d86910dca190ac47c9e512b213aa27ec1d309f9623605296e2a9cf21a4a73588b883e198416784e8b1131da4298588783aa11cc108586f820e61bac42c1d519f1131626281cb30b1620e1e09688b10307540528473260561fe239958cacc71bacb31587d8d361b9428d864310da1572c3dc45f04421304c3d866326f961ee260822108be1fd49be987112a5574634895d0a86750cc1205879a63221cac3bc7cd0b2161d62f692f0b0e74c3436c58719342555aae9c5f70b0a574ac37c3a102d54c263509308afbf11a40e097de92431454490586d898e61ae1d184eea4e3210c938586988ca116467958678ed21d7c2bb5577861e11f243bc9a112da21dcabb855cb0cb254c27758638c2a5a42c30c7b11051617e431845310e561762628d6ab0b7233c040545ba8b613aa08bc11700511e5e2a58796afbf0eacbef58598dd6591a20ec8630d3e253c4a9893913424f9420e92c507fe07aa08bd2d70562022c08b854900e1615e399874510a91fb639687ed06720dd2ae2c72b2b8961560e09646b0a711a49bd494b92964ef2bd2d7a5063d6146398874310a95f5639c874310d65f52447c7430e7e145c447532b862a4cac18f5271908234d2933d27f2002167c938519fa33e499aab8c6912ae117962f2880f0bbd613e05e984ab09b0754221584b80be046ac24c4430876219c1f8568981425a22ac1c0532b05611e299853126ba011c3b1831eb08b013c15258438a9200a2c20c04f300960fe05e811ab07b060c1f8583bacba60e69ae9158b06f20b442a872b10d501b615b82b900da1e4ac1ac6a12612542c7385833857601b421f5831a5ae1a22c17c0cd067113f62a284fcb05b4cd436c582b81160ac418a5829acda35aac13c6730cea1102a7cc56d29f160963489438b047608c5c1845919f9608e232844d171960862358b6cb03f1dac152581d8ce619d421f581b8e5a1cf442a58198e7a0ce2c0bc05f014d60565d8851b17456046c08912cb02749fc8cb82e11ea9604683f81e51e1910d621d844303b20fc2219c43508661a22c07c66f0db1) (ReplayFast.packedGroup 6 0x191ac8cc4cd1a79645e2668906b22b004c01281b0b22750e44568655173a56a432a8d9903821954b078d12b2234adc081554b81460ee4c4a47af8df6187405193d90a46213c2bd87a92a961ebac87d3db0cba1a8c9ae58b1ac7626aaac2c6dd033a2124bfa4b63ab0a2d8c2318b78ab53195460b558588d632eaa31c5eb1b254f4e35295a90cae14bc0144b0380621d5c14a4655a8c619545819439321e22b49bf809f31624f4c2758957279e26bcc3753d3a6fe0864c2e8cfd0dc626bcb0f89ef134e26a44d8818b1ace4c749c289590d4a13c4106958527a5643e58194630caa291cc3f86a90d4a062cb0f9434b21b060cc85c04f037162c6223845f2b1a62c467c5463a87222b4a31990988be11a45c154638caa64242638bb30432518ac84d8cd135d12160288484aa530d3c88a46558caa117c5f94e2f863a0c543d68dd28cab50e44568c3b0caa2c0ca948a4730fe1a940c58e2eb18b1dc429b58299afe60a469c4655a87222b432a8c3b098e1a6c5a881c12c4126e64dc893107c162ce0ea84dcafd3062c9e54b03afd250e44568b0319995fa658197e9294a328ac3ec6572a164f6ac36c5f530f95fa65ee8b03afd2086423386550f421a6c581497f92fe13aabf4d4390caa22b461d84c708ce1e8434d83a729465fa427755bdab7a255a4bfd37d12fe254ab44c4c118154e4637d80f70fee4d6259fc04f26712c0e26383a72945279e22f846708d22d7a32ad439115a2cfc58189e70caa5874c36968926fe4e42b44d61d31660284b449438b1674dfc540586fa6fe35aaab6c0a10f625b6cab6586d93ce30eab44c6f929d2355cab6c6ab01425a8c1e3968925d602f4490465598761954a1acd3913de36fa64dc95109e1195610c80a130da50e432a86f91aae0a9464d985d08f23334a108f0521aa06f416c9434993750e432a86f91aae0a9405086ab03aa508466684c70c6e326c21594db2ad9588e0149333256e1b64064816caadb131c10c8db9074e043c48253919ac627bc67c49e796062cfc9c889e72a532fccb118c0293cf1aac05081d5041a062c4f38e2f8d2e62cc5f98c3713521b74424956c93cf0754a108447098e279c277961d074e2f724f3c69712a6255c4f389a1279e19a4439870f10721b7cc624c9b9c5e326c7835391a7220284a945391935e269c98e89a9270a0864050939103165cec06884c7283261bc120539184321aac9c8820c9aaf1aac0d7852a9937435c21782c721d52c0e6d28d57167e642404f81271606308cc85990d19352c0e6118c9b08be119c5814c9b898e51cca0c83a7193564362338c9ab21364246abcc23135e269c98e92c31aad6426c848c231a3e642e4f78da2b2132cfc0ea86a5041a062cb0f8c22b20f1be431b88891146125466993d0b19f4e14a425529888e54a4b0f58c5a7b230aac42d3bb135d61b6223845308be6214a1057e992ae1ac4ade57c993be13aa59fd439115a2cfa974c83926112cfe59f8bb3167e5f2434f846925d152464279588a5d3070469c8c3b0332086477d94910742239c474931d270a08f4119822f020e1bb40688db30c3a05c25a0c21918752cfebe497e9098e4ba459f845f08ce2d044d789a7319e6312974c94f12ae641cc6293cf020e043c4d792e916912cfe277986d07420e9c59f8b3d28e62d7a59fc69701465a8c08398c5134e26bc3878b3f0dbe62545a359078d2e255c9e7870f0dbe2ea2c67c1072d462daac62d31d048208645a8562388be1a5cb1156a3878e5a8abf4c6972f92070423498cf098e63144f384ef2fd262cc1d38c2b2c662f72c62c4c70382269c4d589b1263a4f944ac81ed00e618a4c6258fb97e6067461b58b3935e4af461b58958c3a62cabf2c6f929ed4f4e1d093d2af93369461197e517460704b0d8d1ea7e307049f85439a87263eaa15c6e304320284a1555d181a263caa94c18b041550e6a1c97c92a511546348863110de57444ec89e3132a4f3c2a8870cb0e3111c43a57c9a7d622cabded8950cc159d6b489332a87313146c788b32a521bacc3884c50c5650e4bed8d9710821a44b3a8d8b0a365ef4ae884470f321e8465d809f078e0c740b9817504725f2441456758d222104bed8c172cea276cbfed2fd28fa344ab3ac0a110e621bc223879928421a14b3a5439916654a43549871098a075452399072872362c6cb98952ffa32eaa1cc6eb014208340c58d970d2250e44c9898d11f627c460b87d30432338411b80d13105641ec3884c51082365aa94c4c52a522e72c82d4e90051519e0e584cf28cd640ea1d9901831614fac7fcd091932564c67958fd908656caac2c1072b0954a6a9498fb898a366ac7cc04903654f1e9e39490aa5363e410c81c1098a63ec315931f31fa11ac6cb8cbb2a5253cc1e380d100e605d2c7ec1c1282a365ac7dc4c5298a3662c7cc4c5182d63de314857eb1eb20e432d55ffabfe58bac76d8ed13c563ae04f98eab1e7620c67058bd88c662f2c78c7c325b163be2fa8d86b1db4f3cbef58eb878e05d2c74c7d12f260d1c1a691e6b1cf14bc2df58e590825332c71c05f0051585e3489616b1c318a42bc55938d36564ac6fc62302e96376276949f0469636e0188294ab3356642df58d98b5e5682c6bc6ed01be08d2bbec04b01820d64bbe8334a72306f49c858d589823d22c69c6e710824ef2c68c6230b81))) (q (ReplayFast.packedGroup 6 0x5c2e26f8442adcb156409f5661811e621ab11c7ef0c3616f2b01c3e32f9957de42495b2abd71b74bf655c983824d8aae0d2f3112d56fe22f9476ab631b7432155a989de0eac584540b88be502aab6c5870c12170aab5c073042151263d88576a88b161cafb4cb58c6e1c1c2c386092e4232d2a1cc7072891505e2f9810b29124c7435c86b52b9150062978656a7ff0d344494b31821e2cc26d4c18b288936363d1851d12be26f22a2c2210a89343e2c386052b5925f6481931d12fa269cb7285ce9a1b1c1cb9086548ac317cc36f870d134e4c74a448560996b5c7cc3946558e8e4c34a0045618b0a154e08595c88aa32cb42f98da88a8b0424af541bba8721954c89855327d61bec2a28d0d00e6027c0dd8a9d1536344465c87a108c615442b081f103fa305465a92c70b163d822b0d3eb1972118c3d08c150ac232d66ca8703909251f4a0f86608ac34fac65c87a10df61a949ee8657107214642b0853d1b22161c7b04551813e4fac65c84630f422a6c54e807301ee03bc0ae8145182a3384a0e828b126e365435281ad27ba195c41c85190b52158429d853d1b1906ee2a286552ad6644c686809f282e343c65a80950a8a153ca1c85530caa188c3f78f610376170436a858b1a265c7496985370e5e1ccca0e81cf03120fb42558ce10aa21e8465b92ff17a1154634d855127fe43741a791448aa31c0c6098bf70dba21240e588630aa1505e2a28655282e55ae0c5869b182e534637195c0a82f343c65a99131a1a15142a794390aa6075404f80950c461fbc7b081bb0b821b542c592d30a6e1ccca0e818907c612bc1e087ec996b644c686809f0a8a1a6ca1c85530df6195465a8479282e55ac0f894d0aad71954c89855328721bec2a2869b1a1a32d404f8479282e1a9404a820f27ba195c0e798012e4e144c3118f610b0e162cab55417aada062c0f89416aadb025404f80f7267205140ae80ef0d4a083c9ee86570d0a073cb9385130b52177cab5d41d14ca2a5c2f79722996b644c686809f0a8a1a6ca1c85530caa075465a818b03fa505ca68c54f0c461fbc7b081bb0b82161c2c592c70a5a1cec5328a5b152e1ecc3d084630bde49daa0bc0d101de273c5178a2d258d32d6a1c86553226154c2a28d0d013e1a9403986fb28764f7432b8447107232d46878f618df6505a65ac5190d36161c7b085610f422f4465a86e3296317bcab5971a8ac31a6c330896f0ac13d862c485870d8e144c31b853b0a7a2a5c7b04d0d8aa6644c9f586551a1a3662a15d6030e1934362a2869b0aa6644c3118d0d31d60344ad493ff84321b8c479870e9a1b50e42a987ef0c46151434d86fb0caa56a410c86e30e1e269c4d5931d29122684687816d0b86041c2c18587047a5ca43348d0d0aca32d2687d5a90dc6151434d8d0ea7073d8c8d482c723b13d860ea86a50a5a1a2443392dc9b1b177c6c84d0f8e1e26a49c2821927a9273e37195bf2e7515166c68553322650e431181bb1a1e647405086ab1ec20f1cb3096a30f624bacc7596db0a4e14942d489cf0cee19f42a185452e32556a7b0c6ab014211e4a4594210d0a073c2bc85270371343e6c699130aa64fac32a81d5323a5874a1084471a1e3d846708c17270632e4b858d94a707644c355869728553d8607b98829a1f644c35581d5014208340c5855327d619546888d0f0dba5ea45f34d8db2261a942a986231b1a647405085230af21a14b19989c9b1b1954c89855328721bec31187ef03aa472c3528aa11b16028429194e90af216f42c589209a9319ec0e993fe99e7151c3444553a87219542a989dd915a36622aec8ad1a21154e32a94b10aba154c4ee8d49270636324eec5530aba52c438589dd0caa17d436f97fb1a9a1a5c38689a7263a534460945538aba52c438589dd0a9e1a5cc8986550e06342c6878cf30bea1b7c31895150a36072c431870d0316269c4d58995134214f4c7f8d0d013e563422388750aa60f1c30b8f612b4205d22aed4b10e162774c8986550aba55b46c68c0f25ff4bfc95e556d8caa644c38589dd29621574bfd8d968acb1e8423188748abb1a5c6858d0f0bea1b7ca8a851b0e1a062c4d5987f134225b464c87a10aba61c42b254b18caa363ca58870b13ba1a5c32a85f50dbe1c344d489ab270a2684ab68c1728721954c8986a50d2e56c441c95b31aa156c637c9900aadb1954a5889a7263a33cca688be6a96319546c7865532261c2c4ee94390df207543528a472ada1a5c36f85f50e1a26ac4d089a9270a305c65d82190f42646c33294b0aadb195468954b18d2e17d436f870d135625b435288772b62158a4eec6551b32647411d9913296263cc35580a10c5255b4b5187b12dc663ac05e89cf13ba0492ab6c6ab08f2522c10986852f8201442bc54b18caa363cc79991328721be46ab80a129d252c41e3956ca963644c78886290dbe50e437c8d57014253a431b86ab0d2e195423c82130d021a140e9857f0f3256a4c8f870f111226acb1189a114b652c453b58f3b2261aac34b865503aa63cc607942b8dc61c3c4d49385285563ce36f991301421aac0ea820d03161a5c32a95a90e1e26a49c2973b01a2037cc795901b2024f6aabfc6732afd61c6039866530e2082ac8fc6970dc61c3c4d3931d1aa255e46ba591d8caa362aa33c86308ae519ac8dc87510de101411946478336) (q (ReplayFast.packedGroup 6 0x544530c22304a5294e9c99644949306749c99568948b1bb4984915903161464c12822e8c2b1854b694a43821e131c12096fb2ab929060e9825d022a094a515c0a10d561bdc29196b10c3a355c2bc81ad124203bca9b4a27841e56e41054a2589e611ea4e8c34514c1273e21083ea927f1db4ab748bd8ec22152332c019003e047a313c181045918462cf95fa848b091413480a10a064c0410581cf330203cc0dc43bd8dba1b7c3718c24848b0ef413480a129d2091414382830c22620ca4780d1020e189c28193010416651cbd381bd0316199425384ad117a2d045139669145522f60098021003629145208a531492218c22b89348ccb290c5a08a248c4f09a4122862715811846140828308ea0c52122cf11095a028413483bd29d26604be9861103a650842388475088e22f40c580f301da24840688627312a1aac62d893f0cca09145ff8c3917de2f6442182ab0c52523c2bc8069053a4772122c269077a0284c4a94e93302034407980ed12425f4c45e818b03a6508422384710c22316c49f86650c4e091437686ef1b61091613480a1077a6254313998101a253a407980ed12425f4c45e818b03a650842388611127e111c23a8c5b0cca08644e7823711e24c7449c8244939f35a46ac86ef2aca273a122c1cb099e0914a338cc6939f02843558d5f25e21464c7046658d2e199410c89d08ccb273c36f869717aa30045fd8be5021e1614421870d2c7e269c33295dc97ab1b7c05086ab10c618a42bf87990d2e52d24e7cc2917d22fe442188632c7d24fe62d80a104d20ef4a7499812fa6184435588bd01e603b449081d3284211d423884470316034431398950bce05cc2bf81070f3224fc34b89cf18c2218c43a89d912722f542f5946717a52f56a338bd498c32fec2f58bf896830864a8d973a927f24fc6b48ccb1872133ca3381cb04325a1a49fc93f194e2f640e584cf04321bbcaba8244927f1e6449f8bff19f208643778843046e555c47a493f8396133ca33893f27122d041224c5b814209a41de94e933025f4c30886ab117a03cc076892103a6508423a997f08e2111c3138637312a470479485e702e615fc2bc80690f320a7462d8c6b18c2324462382ab1086471c8ad82d91e61316e62d96d70dc2210c33089db274250fc63a85eb094e31ca63ac4a718e95b5e64485eb19093ca605081d32842111c45e86ab0c52523c2bf857900d21e6414e98032dae31b462482ab1e515b5e34b86e10e1a26ac4d088750cc2210cb6b580398d631846488c4710860aac8ee46118c22600aab2d565046d5f2e9c289a90e214706384811500da5f2a794cf2922aa0b648e0598184d2620acbfd2d3054a1d942be570784321a5c3719706aa271a5c37195130a7d65f634b951ca62b099498a594f8bf20374ca29711ae2205029c5d38b2611652eca5994eb2f7245449597430e4a0f72b95c74f0ab20214b95851cb2f3218c67e5977a5ea534acbac213041e017c0219718b2e70114cb8c765054965be31e86370371547e455951eb2db1d0c00a83f10372567c21f57e78d4a06bcbf3596b90620fb2cb4c1d1276a094c0b982232839659e37580db2a2658bacb2c059005a04a404059638e961df4ba05961861a080c053595f818e0ce2caed47d0346264c47d822eb2b7003c08f45638cc6199c2b141e38d3a199c0f185628a571a8c29559598d3e11a443959578dde4e149d094d3277a4ba60c592e8ad831a9437b96c127b90e7e155839eb2ab17742f085490235654e9938017057565468b89195059e454aca7d0d121aa0b9486e594da11a0ffc8cd594bb2960b6c16b912ab297444c16f910ab2931e4caea594783a2097c9804553a9124c742a959458dbe17e4388549d8e021b7cad1547ba93a51eac0ad8151751650e0c081b090b718dc42d5941a9b6150442dc63b10b564fe25f8f48b27b17e4ac793c0b2770f8c211802905320c62b69c1192da6099436086c50bbe64e63428252b26f1d7c3d9491988e2508245cc1d104c2096206ac50f122e24644af88b9119e147406a8080b26b0044007849306ae0cdc39e83f0b26700b43a5859f3263156428e420180ce01ac344820108f564be283910ab25b1f0c7b249358d2e24d29e2c19b278964ae1348a46b2530704b075833aaf24eecbef582f8dc61c3abf1c43b0e6e219cc1957bf8892139abddc50308f54dee22e937aae6b5f8cb9a56d384ca5eea2ecc6d50bb1594e3469652ac0708a4b0155b18d1a56c2ac4c8672b1159163479644917b1aacbdf48b78f9a60ba24ec431093a22dc45e8338a16718dc8594025804a5b4a9fcc69b27f1556634f95589ecf11647b356b783ae5adab26c6912c993bde13e8ef693ef00cc4fb59278b121f3abfcc6e12ff2591ac92c0c73181648e3f985c4972f17ec5cb5921875a116e22d84f0b23f208440a85c0b23b1fccc8dc61b0b8527b635c89ed12a164063b285b4b1ff122c22158cbacb6632c6e958f39efa04d482b55058c7a18ec1f7546f8c3a51ba22ac07508aa07b2121d489263a042c12182410cce5412c5cc7070b0e1824c5c885cabd71a5caf55697814a5a5ac34c84713392e16c348b79089a2e12389d3af0e2561c63d59870ad2f1aacb4b8210b13b19d42225873898e5192a92c6df2a4a1512c38c7a50e8d57d631c95f4afdb0e8c27657a98fe6170ab91c5f31b09) (ReplayFast.packedGroup 6 0x10760e2841c90c330ac6948861165e24ec6d989af13622564662c45f28592186694825d127636cc4d789a925fa07444308db515662abca39947d097636bca6a86f92fcd24ee43088ad1b692186615889109c624ec5d4846911de36bc43088b291df066ca0d486192762ea434f846910c24c7c2f3862b0c4a184c5978da11b5601dc29e8cc510724c244779158998b24ec5d48469112221842628c8726ca35749d58cc492772244694845f108624ec662ccc51aed21864309363175121863778d2910c206649c293a1290a50f29b1c89109c666a46438261298a36ca430c8e913b6117c4218861160e2ea40cc9362927736d4421845f10c224ec262947090c3117c4218860a81f1174b0d53e7a66e196a9e1cd8f28d630aa0f1c9b112b226ac9f2896d1342363c385869f08d207840938277281e36bca2f8da127ce01dc2fd8bf91aba07045838c8703c64f0c9db540f93564f944d493851b1e1c2c0f08c2b04ee4fd40cd940f1aee5724a38cd5d2756321aa2fc127135626846c7870b08d20784615827728be20e4583961b1a51517ea38945f190d51c637186a308d251c4ccf8d5ca8e326c44ac89a9270a4f0c9d593b71aee5fa49ed53c389764f0aa17c26527553316a7a89f512b250ba49dc89110c21314643841128e2331449d978f1aee36cc9ba89af09764ec2a38c89110c21314643988b1aee4dd4cd584bb28e236cac45c86329ea12f44f589f113ea24e44d08959160e622acd5c863298e12ec1d382ab09d2253c4a9893913422c1c20f578f9aba218c4488861098a321c49d8d77298e12eccd58da10d365e3acd5c6a9112221842628c8703a21bbc052820d1a52062cab899ab1b5d24ee25e893b1a51218643082613352321a430caad156236cccd48697135e4e3c64389a9135626c443e887b04ba4e844d08959165e224c3308873252a1d2c4309340b3571bbc37899ab11224c7c262862b0c4a321c5978da103a21a6cbf39835031666b46bb943f28835104a6959ada992531c6ae84bb10c60eacc3c59ab908634a2cd4c89128be2ea410c84c5314609ac9eb8b2ea8bf0704234945f1855669e0cc8d28b34b01a408f56d980a65b62cd1c27704e60744aa059a18dc603641d89710b33f114c261941987565062a54c19b2951644e1389912b33b0e8c278599b90825462b31d8d70d72598ac04c6ef03326022cccc469327d191e3748646b32f11a45839362b32b066422e9995045e23d49c293e512a2079c09d84f0b32b04e409b84f12902079acc4c9db13c627949c288ed12b2066422e822f3312079a477c18b0a3223bacc9c01701f961d6374819b046154e62f8953291df23bc0f341e98dda036cc3a41e3aa72062c0f381e910da078acc8c6f90db1663e11381d104ba0952cc6c1d104ba5eba4c7c69b1082263ac5bc9af08ce51da5a0c1d104ba4ed45a0941cae235c44388499990fe18c4420899913e662daae5c21901b617b4ae5598b837a2c1c223820e91770e8c45d55c7898e571acc4c13509e161969f29864b30f1dbcc225931850e0a0c21d47258e9e64c21eec009000a10541ee8725055d6616cc2915505aa4e0acc2c28905c24e0aa3dc58528f6173acc1c6f70a4616f2529c0a526010e7e1d4839e80f7066c03d8a528fd31fa43875981a7624fb2cb4c12903d1651e0c59308b1c30fd492f58db8036008408f4c8d8b16047a631cc8d18c5625614382850949620e31d83f0af0b1b94ab8551783aa110c109820f296f018cbac496f92de51e29cfc1d104a524ee43f884308be0f3c431893b0d6250f49cf89eb0cc6545a49dc863090e24eca5b894898c75e1463158258192047a646c84310923232c01cf9d02523c0abc5c96711a201fa071c55901c55e164208c5ea617074c9855643ac8643428aec34722b9590e87a83431f3915a6b218b3480cb15a4032854caee71d6cc6d4d49839e3522b21c8412c853b7606d80770bee3b72b7dc6a904d6291ab70c15f0292094ab6bc1192d394e7642094f5273a575ab69c30526415abe0c192b109a20fc2b43c7ff2b59525e3749496ad0b093cbb9566985fa399ab25c20703ea1a2279bc0312e863cdc9574f3186023cc2b22c3612de910b6216806cac7f124c1f856018eae0d3c7ad55dd84ce5a12adec1d104c25ebaadcc9452ab955d60cc9600aacb06e4108538783324e1c9f6555d90fe5faa96dc87f25b5555e22484eaaa6f56f4276541188a65042a96d52d0e8d01be03782baa80f114ca03493590c624d24a5c87f129507ae0e2845903d51c4e22e86990e2613aaa8dc7eb0e8d52c634a853d296152d69a5987c81f303c407c8028a93b17acb70949d134d523e1bb837d06f643a48979243204d519e3c587b4a82718e431d86cd0d9e5e129c9c7630a6d4e262cb85570a394bc680f90d70722433a8e3c5cb0bf947060b18100885f0fec1ff90e2885b10b42174f3186c20a82794c7b9065936c63f985c08ae715cc5fd4d699ad2445cb5790309ad335a41c4839b21cd35a681283832041357ebc58b209ab336242f88d909aaf005c00780aa99f304b47ce4cc7802e003c0534ca7841215d40574c7590560f72639c75b080e00ec14a4c6b8ea20a52630c41532f5316e162829498031144b254245879209a4122946c97f71d8c3d94bf98d3a504a5f4c6ab124200a4048857897ab046430b99689683))))) (q (q (q (ReplayFast.packedGroup 6 0x1240b1810101f6164c2d8801f037206c431f86a50a42084c9e8896503aa2444b93829507ea43da3eac34b068a43d441187d105120a74c5a8031068a0d3c7cd834b21ea1d5c58282e10ab224fccd38f230faa164c56747d58ab20b8401887570a3a25944e48911137e5dcc3d1872310861f52791c1270292058c81190ff00b25cb49c4493f86960d1487a84ff09630cec6e8429d86761f441a58345127e12c487a829d2b92079487c84ff1ba2669c63989091256101c1a2834f1f36013471287d131160cec25c84af08fe22241ef90f7092a229c7a343df82f20f7a6e8c8a309710a7619d87d131160d2c1a2834f1f3624fc25881e1009a00c403990f51c4a1d5c1448f23052a24246e896d12dfa0a7488356fd925607840d88177030643dc22c8c749ba3013427f84b9095e06d4ca193e11112193c669493fa1ea0b84411910089630d141a78f9b009a00c4039834b21ea1d5c3e8833b096241d46e88f23052a2444467893f00f93c8e0268e2531160cec14e99a708060ff487c90f709fe060c25c84af03721be4444864b256e641c081429d809a0a7432984850b6e16a40dc81b5039e060498086d909fe227425c44b1868a0d3c7cd834b21ea38943ab87d131160cecb7e83fb080e181487b910709fe1db4258804d097212bc79184951e8d12c644e849709615bf6026803106760a5448888cf127e01f46e8c127009a0404ada85af204604c487f493f80b2408c324c0bd1ba1181614496d105ba10045818911119e25940c580730416079401d8345069e3e6c1a590f50eae1f4419d8605334e1924b7e804d127e66ae041808500b2049cada9022927f0d141a78f9b0fa20cec3ab834b21ea00ec20081e505ba2c0c4888965334e1924b7e804d16be233c0c5854f127e16bc87f855b22020be49c990e52612016c5bf85fb00f924fe1a2834f1f3601343e885350ec621b45824649a7122bf487f859323811816b6881e508020b740c5807304162d7c5818911119e259401d8345069e3e6c1a590f50eae1f4430291010ec20be4872805b010601f432498b52712209487f46498a9e24fc02685370b6e16bc324871b21fe17ec5bf4605831601cc105803b06761e64302854f0ab2156cb7e90ff0b5e24fa302c073010602145bd805700b2049c81195b52d52040402686050af562d6b7e90d8ada343541a290f8a9ef0cecb86965d0ede596c95982c10056014c02296d1156262d4b6982ed060266ac881907f227a53dc8a2981121de09f405b850f0efa016c04188cb122a22d4ba1817908224da489059ab868e41d487e910121f243942ac993303ca016ccd4c96711a2020ab68c2c106763e1c4f48fab1f4a3b5cb6982ed06021d547d48f991f4215643be805b03ca5b4404159a7a20e0d148a5588b9c460d1471b56fda27a0d1487e55c9adfa41d2582d101068a4512567cacf0f7a0cec58283450676040440e8faa960b04047cd4acf8f7a2b3cc4583432b912b3e58287bd06762b3cb7a98b59e1a0d1c780588b8f7a433c1a3988aaf1f011caef4b058f7a2c14bc783470686622e40e90deaf1f2c143de90cf2b930d3c40e9102a9171664a38c13716493096bc78c24a8bf21b48834b05960a2b3e40e87bc95972b3c06e80df15952b3e56780d9168d2e962cf864117492c163de945f2b2a01cc19d96d32b921dc4a388b05060213fc23e948b0d56622c1a39075220e440487e86410b3e15646ce588ba29644f4a7b907f0c823674bc7c0dd1669572619d96d31e622c12acac8a310ad517e3de833b28be228c6d054f7a28a156489e545f8f7a517ca38c33b28e2013c2da87650ed64ce418088aaa8e3013c19d8347220e16d43b2933922020c04570545f8f7a0cecc87942d8df2368628384b8960b22ac1a38b05220d2b8643690f89157452caca91448f7b0cec6d08dab1b5a4dac3b5942d0b6a014c02287bd067e41d487e8f01026a517c8838641166a5b644558ae0960b4d8c87c4ae195ae037c582884316592b5e56b884315c1517e3b5941a8f7b36ac6d6936b0f7a36829b5d36b1f360cf47cb536b86920cfc86747bd9f361dac19d936b0f7a0df47d6542d9b424efe19d9804a6c721b48804dad9b56368419d90f51f3a0d0c86893bf1b5a014cc02511790da442a6d6c33b068643443b585b520ee22ac3fc981b22321ef488b910f0c824d8c59a80dd1b5a210c69153638686434419d876b0b6a22ac32d8675300a12e425b93ef001e00341ca9362a77f3e741a190d10ed60cec9df941b915221549e1c73d0ff14efe19d876b0b6a41dc9df980492c7258ca7b935ca77f4464b6c8053221e190459a80d901ba30929b1c11b204936ae19d81009b430cec558810113d120d624b883507e13576320803d13ab05e441583ff13a92ac6558834d068e43d2558d103067e44524f4cf9d1f560d047cd493b9856078e49d8ba913d2138c0f18c87155a512c5974aad84d606ea4f4c1e3190e34a4a528db29277669c34f81e3190e0864430c4c73169078e2718aad156221845d484690d3e30ac49d8db327861b8c4d789a903c64e146d089e90fd208bc1198d5d037e070c016821d277d36864308ba9334e30aa6aec4e310c22ea449d8db3185626bc0f18b2f13564f944d49385134e5224371869f08d227a43f4963b279608cc60086670ab635dc35b8d5d26a2041c08c85cf1b55) (ReplayFast.packedGroup 6 0xd1c1a080bf01fe0504868829f1f39050607f829d02fa14641a387d10676050414f818f0b823e8c27a86230795050619283470f720d0413e833b053e063c7d184f50796055c7cc877d071a0e3c7b9814f1dae00cc16a814082af063c7d181571ee60e547d68791102637dc15d41578f321464bb0814f02ae10a476b857b1f4e14447d0418f87160e4c1c88f991f5a490c7b9417d81fe1e6428c829d068e02fc19d8f9702fa43341eb901f031e0e5497890e109ea5d8c1e5842902b6058cb688efd21b615ec288c2e91979063e2c9829d017e0cec07f83471f2e05f486683d7203e063c093815b02c63bf486d803300b21c944b3934311a2260c04091c705d2438486a976308524bc20c7c33b01fe063a1ebc149031f141c1e5417d853a0d1c3dc834104fa02fc3be817d031e3bf416a838d064a0e3c0a0418f817e0a741a38f9702b60d1c7cb804106760f5a0bec0bf053a0d1c7cb833b005600cc2ca40ff853a0d1c05f833b01fe00ac019817d0a22063c7cb85959dfa056c1ebd5b5071a407a0c7c17d0a220d1c1a08303071a063a0bec3470682434478182f107ae0e3487340ff853a0d1c1a080bf067603fc3be85d101fe1df414e83470676165405f829d06820d1c07f817d0efa144402c80b905821d5413e833b1f2e433417a96d10c6614749c485932382436a319c50f12ba259c45a88d102ee020c0f081e519fe41ca0bec7770c6605f4335c81121c105f63be833b05da3e640be90208c671df419d85d081ff0a741a38341017e0cec07f85d101fe0a741a3833b0b2a02fc31980ff05821d5414e83470f723e5c80f90cd029201a4b54866b1b191ace4b296dc8cd7172480f87550b2e436c3d185d5137643844cf87fc8c670b043aa829d068e02fc19d838d0c6626f44df895f119e14742c9866b0a22016404081270d660bb40808f968d6704047cc466b85820a741a080bf21a2439c6d682f1024e39ac7814633858220ba2e8d0d11f3a439c02582ef2cb6442c43691188b2b0c0417690e91f3221b4025965b21e514462888eff05da3bf2288c2f7060643321ebc33b21a23e7481280450fa903fe1608755053a0d1c3dc834104fa02fc19d8325071a0e3c0a0818f0f4626f44af851d0b26165c07f8dad1f3a057488840ff86063e5c80f804102b603fa0c7c33b1dfa3c0c76b8ee302fb012c32441418eaa143c02d882f137626f44df89150e5222d44af88cf2e8618cc9c487250a3e020c04081c507ae21942ca8693031e050446d88dd291205f42e886b30a2219aa417c7550f450a7648f90f9160a43f43aa829d017e433c3e8833b29ee3184183830106123c045589101105e27a4567885498c3441c3aa854f26720a7c150800d0022013c0228f9b0e561cbc3b290751e02167c8808641007a257448a892b1c4a441c63082d521ca0af420884232eca43da630cc9d27b2327a48fc0bf219e1f4419d891f29ee5b4c9b19106959f26f483a804b159d247e05f90cf0fa20cec55889e90096596c88392b30eca4d8a01ec03d123d2c1605f90cf15c30ceca6c493f82f2318214ec7d1017e433c49f829d06020c1488090f929ee517a567c95f159d0a7649f80bf219e0cec14e96d322010a7605f90cf06762cfc14e8f01017e433c19d933721fa156483a97091f36167cc99895d122a4ce4008970d0542441c397864115c22c14712c3ff21ee0fbc208842321ca345602d877d05aa0aba582cd191a2a1bdcb6c4ae1a0ea3c0487c820b03ca10145bd493f817e433c3e8833b156227a40259339067602fc86787d1156227a4025965b220e1d4c14e8f01127e16d43b28771220243f45678965137e21545704acf8066156428f87250c7e164c0dc801f26d924fe19d80bf219e1f4455889e900960a747809075105e43f49ae98c50b6e632a417c02f05820cec05f90cf0fa22ac44f4804b2cb6441c3a9882f12ca259c4df88d110aa43e40f299ab0ab2440444ec7652565215616082ef06124394880877d0ab21e8a417c02f067602fc86787d1156227a4025965b220e1d4c48f855922021d946e9429d817e433c3e8833b008a0a7455890f513d2181417890e50702408c3eac1452b69181619d8413808a4ce214ec0bf219e0cecb7a40bf86760d2c1a2834f21ea3e6c14e8f0102b602fc27f8397861a0f2a0d3c01701f502fe14496d10fa21d5c1a2834b21ea0d3c7cd829d1e0202fc0d3815b00823894c45833b020203ec1cb85b7256e226c6d04397868a0d3c7cd833b069643d414e8f0102b6040402080fb0b161f442de86fb1b41069eae4803b02b60104712988b05120cec1cb99a7020203ec2c985af0b62007c95b98b50c822bf40d3883521ed0e5e0ad80412b92100401d8e2531160cec08080fb0b624adc417889d097212dc42a84f508fe125c3b090fb21ee2c1420982df26aa09fa05fc34b068a43d41a78f9b053a3c040ad80411c4a1f44c45833b020203ecada801f017e06e40d886f70d4a07c495b8253072e16bc9e8889d1b410e5e1a2834f1f360a74780804106760d2c87a815b0fa203ecc458e2502021bdc95b95b52046162ccc18d5705ee43941cb90fb092213d426f429d868a0d3c7cd834b21ea1d5c3e88289067601cc018829d316a1f54b6882dd0c0a41d4024893f21fe4e242ab89651e46244408080fb052a007c2c58403037216f43289106927f)) (q (ReplayFast.packedGroup 6 0x1894a4c52c98a26005428a801d158a1a9ca248625293218a428985150d4e15e4510807308d252f496f8abb14ae1bc498a4999947e087c9648f112afe1c0456288ad285a4bbc564893b13322aeaabfca3f1412297c1d998b6aa9309740e89420a8835104a7a5521966a54064d789b112b23e92322caa3156a55245538645147d2666372858513311916a80864508fe22b4289952115651916a80862b2afe1a743229853263e099452b557f915a1bb42c2821f0e0228849778abb13322b22322cabb0dda146c3225501a85a2acca168a090dda087c289942711ee25d40f495011ce2062cab08a21115a4bbaab0c46900ee532aa16c513002a145c011942caa932a8c5628a3f097e51cc53a5521896a53e631180f71b6153de37b9794a97317a42c2853d2b2151ee10f94268b9f17a42c2853d297251ec2e75499814e15e2a40c61b0fe6660aa2bc2650c5622b498f8a9f28ae2a62a3dc39b07120e548dc545f83a25f52a2cc62b04ca4c7aa16c6f30c3e16f4a1685bea893144c28a86a70c4a5122a16c7f301f550ae13b8258a7bf087c371949911e7036447950958d1a5482845d09521160fe41fe994ca78f008c00e825f03a2047c12c53c5ab1e576a9bbc40122354d8e110821f144533d60858cf49bb3049c38085930b0a1bb4a1380db01fa23c46ec8996a6ab21fc564530791124c1a998c27109894c1e38482272be94bc634b999aa5df1bc4bca5095a11642541fb83fb23354b961859972a39303d404cc09902e947063db87570fae4cc4b9951479f6e3f541a29002a28312fc6bf429d8d3e119414e513fa78e08ba89dc67f0cf21f3419884990db1447e1b0970ca22f1be49e8510f8e9a156401e5101a7da0664ad350ff86ae124cbeb4ed782563b5a87ec1b9001a656a87dcfe51f6e0cf47ea50f7ad4a0a92879c3152c2a0c7a876c119136943860e2960ca1bb22bc67050d984a61b549ef41ed838a07b25fcc4ef29022fe20f6c0770d3a1144c3281eca19f036c0f145278afe15ec2938920a19b0b14915507d915a33ba80fd30710053eb636a85bc9f53003c6e94fa5875625e27cdc86707ca10fa7cccc9d32893d1e06d994525ea08ba791c4c32aad116e1d9845a9e032124431844d2c993bfe23895ae9dfb1aa4735c2612b9d389602894f89bef22c46704dad916222b425c4da183a2136c12a48ef88d223ba3fec4c70ff9263e06d898e99eb036c7b94cd3adaa596a46bc24f02411a3e46b9948810f1a3c28d85e90a7a021a65ec2190a7e4ddc11f4cb58c7a59f264ed2f5284d085610a84a498c31bec9724b6fa3aa454c1fe91c8960b3cfc79382c31e2d2b3e39b886907e210fa4cfc0432ac1247e05e92ac91b71b7cc9e489d8dc60864a15472580661c92432c2692b15215604f8272905f474416d91be836f010c0db47fd84321a4c9e247d58d32569222ac1c508a919ae37b8cb4848b18a4122463381b62dbc76b45d18e6e1eca2cac19d2bd501d603a94ca8a435c34b6c933887af1bb4ae5429d84320704a2c40c58756043429e947a8187122c1f640bf84a20314caa812080170cec05f829d0682030c868800b1b410e4e2d794f8801702fc14e80c30682434428380bf053a0d1c0618f97001643641a090d10676013470f8e1d0c9212bc4448393114e0e5e0268f468727123c97841578ec655ba061c0c300160a741a3834106762b848878fa5224e012cb2d913f2eee21b489d414182c60502061c00b053a0d1c1a080bf0676030c0ab8fa525da4cda0abd2b3053e1dc497740c3a1a2030c7cb41418b5e0402061c0c3203e0504866838f0cd5050617a83d68187204406140ff809a334caa440c3872a4382005c29d068e0d0405f833b01fe002c06181411f3a2274889414186025b4c14f8fa88187434441190dc8017050407f829d068202fc0ab90d12da24374005907303ca0e4c866932f203e030c02c80330eaa155c9c481312f150e4e83981e506824344019875500b60b4441290db0aae66a49c440c3904a436a005c0ff017e055c86e96d1053a050419d834121a20d1c7cb80490c92407c02c800b0726040407d80c3104a016401987550a321f4486d85bd0aae04c49c486f712ce06cc46881e100fd0e4e0198755024e058c86d85572712259c468807f08d60202005c0330eaa143c13e801f02ee03ec0a48163203e436c05c805900164e220abc141006601cc07f8755053a0d1c1a0833b02ae444c7d4912b0096596c8a383930b6a1cbc14f82c105da43b41cb911f07f210542ca81b527c206c431f859302ee1484cbd895c8b2b43b4895911f082a451c1fc80730a325e84bd38cf50aae45040b1810101f616c400f851182fa06e21cbc183256260f40d8848b2afe61321c9c33b0096596c8a3912b00e6146483e820b03ca10143208b7d285a19720abc29d068e1f4419d81572da627a20abc33b1139050607f829d068e0d0419d814102ae3c0c76b97771e15055e19d97672c8a444a0a0c0ff017e437414e83411046434207fc29d068e0d0405f833b01fe15642aa815702820e4c14f9339008a3b5a1c9c301060e3c0a0a0d0d11f2e3bf427f8141072d0e460dc818f836205f635293d082af02fc14e815701fe155486d8341104e43420abc0ff0ab20a741a087d129ee055c88b81572c8a21b47824157a2325914787414182b6058c78440ff853a) (q (ReplayFast.packedGroup 6 0x22c4450826690cb11c40ea86a510c922865648ac530a229d44d789a9270a144c97f9451290a2aec35292f684cf2ad41218a3f116228841338ac48c5b1b8c88045618c5a2284456862d04862ad42b088af2f3e2a7454a86970b0a17acc0389a72912043cabd97068ac3090c10c88ad0c5a08ec55a85130a2e008c00e811d115e2a744ff82730ac21a5c371810b0be640a481586fb2852588c386882101a22a444d8902d11be5b922b0ca9d152a27fc34b8560914322bc517462d915a090c55a8ac50d2e28fc10c982f134e4c74316893b2f3e571c504462d8dc608642c285eb1485099e0e0810f32f9090e1218a8d0c5a295c011801d04ce4eac505935084cf27ec52b88a104ce22c45088a79145e5f6c22c945684cf295c4508227135a19d413389fb2b9e008c00e92df1316047caee498b802a0074054802301fa284454a8a2f13fe262c54849fb94ae22844d681bd044e27ec2718a2884cf06f411389fb04ce284c514ca210a2611a45258a871ce245644318da89427099c11389fb0a26284454f8a79145e218c22c9415153239c46d491589417099408f49ad94ae089c4fd88a10e125f5435386a1135a282c9f78aa29417099413389ff14222a7c53c8a99152228bc03b81c529e526b652b87092faa1a8445084e3044e27ec52548a194ae1c240e88a510c5a1aa4a6497d48c5b2b1452b8a35048618b4bda8a8c8c5b090c5468023003a22841318a29023e4d445098a291142098c4d6862d141528a652688a104c6134c011801d023e550433a8a0c942b06c432e48a189a6008c00e969b023e134c39f80230e72285445088af2f460f2440184a7066a106a450c7430e62214c4509306942b4fbc33a8a4d1419284e45797a2941b144c00a80270362614432d462d8d2e293c95e89ab0c5a26849628a28941729fcb498a32935b145c31c8a132f6228645058a150d2e26b45064a139416285434b8ab51426601c4d492fd28fa2832528c2431519293e0cd9518946b295c1218a8d0e1628d44598a4d8df24c1a51ac697156a28d455d8ab3300e26a497e8a3f28fa29d2525caa315762b2451f88ef144128d628b86392f625312518d9a32d35288e4d88a0392b25042500c47510c927ee38285170c721bd4bcc49f9843209024c7c00b222925f60509302911f01cca5846fd8432270209fc9b111be04fa35dd4a71351191e0e082192be5114622884c3330119161f784a48c5b008c00e811f26a1167628491428aa7062c41c944084874b2456282430c8a2ad451f8553115e18b450c86e3043e1a5c28998e5299a5f7c50a883913524e142ce82331426062cb61462da7da26a437186bb0c5a191a35dd385043e144c28b8623046a0344c6885bf0fa21bdc9d09385043e08cc0cd96711571191e37189a9270a513c533462d8dc626a49c2944f0a261a5c536859da7424e14371821f10fe58bca4e88970b3e14247184553941228fc1218645156a167451086e30d2e17cc38689a925fa4e14289851727be154c4578ac9286e659cb178a6315520344c9145538dc61a5c38689a9270a087c2a986fb15662aec06d98748aa71b8c34b870d13524bf49c285528b3b1b8c34b85f30e1a26a49c28513115e2b24a66996729a620e40c5865d0dee2aca2a9d7a30c8d090e51f855304862ad42ce8f11043e1a5c52b8aa70a7a17bc266810f12fa09022cec64504860f24134847f0e7e1d0c01187390e620ce4401859d09aa4edc457979510a65e8c20d459d848619140e8870907923c44bea86a50b3a2ad41218f110c8a154c553801d0e720afc1348f110bde2aec316958d031637fc4578ac88c5b1ce439887b3150e297c15584570f4247422cec01d0e720afc00a873108ea08243d982a51346297a2a9d2c91589090e9648ac50aa6191455a8a090b3a090c31684cd144518b62f986970dc61c344d3931d0a8a22bc31642438be61a5c35d86e30e1a269c1218a568d774d8c34b94cf144518b65268a5529ee6394527459d94121674322825f08fe2ad439f80230e72007426a810d057e0ce408f88032042408c1c790308b3b4f1c3224553a5922ad42a982210b3a1a5c2b08a088b3b28d41eb8a028aa7154c355859d289227ea2cec5530d564b242ce944914a1167655a8697300e26a49c2947b147d154e2c992c90c8a2ad4011801d0c5a1aec12f9363023a154c51189fb1496294406d85ed0d36659c7898a55262a293a2a9c0150046164c07e85850a2628242f6810b0aa63df483289a70b3a036c51889b314691aee2c992c90c5a2ad42898023003a29a435d823b023a517c5018a010bd644e235dcab50c8a4b2453486910c6222bc9aa86bb13f2280c10f949c8d774d5431f85930dfa1b9434886310b0a11fc38086390bda263c384888f042e1aeca4e88fb146a2af406d962e94d3164c964862d0c8a2ad400a8023156e1a94a4c88af2f2a4d5435e86c514d24d8c5118dd913f5526655a8023003a08ec08e8a0928bf17b4adb4ab7802a008c2c980fd156e28cc59a85eb29654c569648ab50a261a9437c8657031651244fd85ed26295126322870903a25f5426a93c6a62b4d8c5118a5101b658a2964c8b10c8929a69dc945e931f288c4fd8a4b131e2952323c647289e29a24ccc309308919163228aa3156a26649648a3f0d2e666451052c9a59228fa96fc513002a145400e86a72892) (ReplayFast.packedGroup 6 0x7dc120c31b2fc260d40c58107048227dc6858d0919322c044dd86ea93ef363cc4986ea937717dc79546eb9e7e27dc937859f24f10906276894f263a090461e89f9192909064a893a1270a253c98e88d30dd6225435c948504822f224a1c491017d20eebf080bd32aa161c07e453589f6054c1278273115a204440e84e104da0754b4284df08fe127ca6188230e323f3c38a81e1261245640fb81f90a6a02f4b6f858732a914d6a7184df08fe1384bf0853526ba1d244a183db87b640147ff8edb1f6e40043bb803105c2156cb5092ae87b720ec1ed91931e2e46544fb855b1b3d20ee7ac928124fa163c2ad947087b70f6c7ab8f551ea23d4c2cd87b71b3e1e84afd43db87b627dc09b8b2e87b749e493d92770eee0b8479b8f5b2382473c484883b108610c449583db248d250e26f847f09c20e8425d81071e3626ec43684031dc200dc14b890926ae250c79592a1253e3d8c7938f2923b264949074943880600dc14b8913118e243c4a1886d1ed20b7409b8ad708d93da67b5859b2eb63db256bcad71f2a2b92770c40310da3b7c809901505ba5ccc8e08f27121220ec7e5892b07b610c47fa49bb91a63da44dd901d1dc2405c3bb82dd1f775ccc2ad96a09377166c9558f6f25520b744dd4f699e564a947b4901125463d6c793890923ba4d5cc608f29018e485278dcf1b10da3c7c7e091af236e04dc2ad859b16493c6e7dd91a91e3646c409b859b165d3fa620198e09e570b043da998527060b7c78c49f78b36604c9418f5524fe465c4ddc55b2e5d163e80392850b3649f224fc24f09f6138426f81532d0a208c13682730e323f3c38a86a9003a5f844dd88ad103a204424f84290856080c79e99552e4202fc01080bd018e4c34acc87490a661c2c4fb927118c662846e0449f902207547f4858f1e7a5c8405f87b5093e11022c7c81103aa3cacbf086830bba163cc2595649fd30eec25c49bb849e13ec0a98273115a215a469c93b1b1d00064dd89bd122a234ca76800101d13f3e35588111fd13cf638386cd26513b1e2cf8ec6817f177405f85d694d31d9c42d49f7a06229a44fb91e3071e48724fbc9f7241a0e3c8eb4a699f9e0e3c7f049f78b3e29a479e9215026e27da818d29d243e407453492aaa05b166c764502982a601a4c6097170192175c2ee401d803a008c08d50238916422a810d3bb0a893fa6ad693a50b1e612a7cac21912093e465858f8fa89631927a1c5572915175e38386770bae1b62219c70708661b342ee4f3f9ffe400c2cb8ffc9e57006400f811a90b31d8442c4f278efe3cda789c59f14313bde09b808093072c142ab93431306471a492c867124938c6be88fe89c0743ec6ffcdff22e20cfc8b04dff86920d0c8f34dd9a6d6590a598c109166136a642098908a3f156428f45d5817a052c2ea99a49abb00ccb954cf58bf2659a548c6e71521286601f8a18994f00b47014c2f86ae5e1a527c68d149d07ae34f81ea8c3b18748e446e58eb23572043c6e5010d2d8e34994a8960b1d549c44935889a24d2564c16532c127463ab89d0957b1b7c84a4a6d8c7a29b2534c34714d12aeec9a90fe87bf0ffc1ef40c38842030a55cc145309d2ade2c69686956b0c4c653403d8eb200f2559c2fd2ed922f641688bc94bf222c52f44c5912213122ecc6cd0bb12aae1ae98f095530dc4b894aa7819a61da54fd79703c52a763da87351ec921de34d887695331bdc9e94a958a1e582a20ec44d08392a463489454950f1bdcc6545658d36159253fc69f2ae529e63858c2e94db19ecbe24a698f723bda533c6912bed298e05192ea94bf219ca4849e793ce2d8a52bc04f0361295618b82030631294637193c4949b036c37593852742509c11786b903164e2a525c2193185290e0e88a35a3965352519c0412b6928be4459588945307940414a21ae1a4f9a50cc75d2bc20a4a509c757255d284650896672c01284601b859b025a0392505c34b069a3e5a504c2cd05962c12502c6f728010b4e1698a0525c60b941718f2a940b0b4c79391bf05ce4742169c2d3140a0b341678f52940b0b4c79f82d524550b4e16582d305a23d0a417c82f140a654416582d322f120be504882f05ae0b7c8e14a09a2a6453c1729156940b0b0c16490cc820b1f0c0824581850a003c01180c70b0127fe92d90c907ee49f24fdcf911f2a0fe47c749ad8eae5cca04ec6ab013a08324c5c98b23c20e24822498b87060e0483848a187f64dda430c3fb080e1004910996b245d214e0ee98488ffb1d0c1f845ed8bda43c41be90e48bdb0e0c1bb910484cf134c08c969a848706e401481d3258d08c6b4683eb2239035e37480d7034208c20f1cab5048628fc13381e3135e269c98e8aa3043215860879854875b0eb4c5b41e38486158451f82670432078c2f68853153e286423488610ffa2ae2430ca190d3e144c738818b10c1214e42982671545214e2b0826703c6292c1218a3f0dde158413381e30bda08642898e7122b2062c41c823311ea26849f29997144117b611d93311539078e5628ab50486158451f826704761d0c0118731003a4bbc4298aad023a078c54f8a9913fe210408590330e3241ac2f6942d1529078e5568a09155a228437795cb03c62ab4a1648a1a85a042c00a802301fa228455585ed01b61c647be48a1802a008c07e8a0519ea2aaa133ca3f0ac2)))) (q (q (ReplayFast.packedGroup 6 0x3364299817b06fe39da299c63719ae18ec31e83ef19a239cc20b93b289ef1d6c73784f50522244c4a688c7121e230c26c8cef114a39fc31b87bb0fae1f7c74187230e4e164c3d1884d0a9e146c73c95a11bca166c4078e7a89eb136467780051cea140c31b82c105b60b0c16c8f2f1cfa398c6e5971d2ebe39e42118e730dca388c4fb8e0e89b318dc421884119ad05ee48a8c971cea37143178637082211cc210974316da335c73987830f021a4ccbd817b1189121631d86390ebe57a21eecc6b1226253417fc7a305ef156c153c8271cf5020e2a785590ab639e4c6c8e7a80bb01640978080800b020c6e580051c1e0a9c02e8e630c7618dc17b8e6f05ae0f7417f971d193e39e432088591d0d0f7673e8f2b0c6e565217bc0831b960174731863705ee56541ec42f785ee3b02041c0051c1e0a9c02e8e630506111c31d86390c6e19ec336807305ba07941088b5f16fa020c7438c730c82244473c88cf07b21e2c17c87631cde0e4c3a383dd1bca04d41a4808516da153c3f3984687bb39bc1448e7f06960dd45b643938c6e01349c983930a9e39ec09d808487b33a1c0a0c86d1cf9020e153866d000a111c33d80730422383c0f282dd16be00ec02e8e6305120c4473f8b031222233c1ec8de507ba37ec02c808300fa04c40978e7b1cde0d9c17c81411cfa156473c43dd80e60a0c31c863d0cee19b403480bd0052013473c83dd265e39f42be855916f50f7631d863710b20c7a1ecc2a705ba0c4473f8b031222233c0028e0f03ca03446538dfb07b21db4451885a800b0a9c31b863d07e6379401b81b9036a010c02881e11b9639e416e875d052a24444678ca71bf600141ecce790eba0a9c6f2803705ba0a54488896500ba398c14486cd0d7e39fc2e2834f0b3e64cc66a8e7d265e0dd2002c2a70c6e06d40f084470cf619b431e81b90086084c6e582dd00a239e43ae83f31bca00dc14a85091222233c9a38f41194e37ec31b833b06d239bc09a807d010a00142ab80e51cf6146c29942a78802100c7078e87051e39f416f83f31bca18f415383dd1cf20f646e543f3809265ba1ecc3111cfe0a3c73e8559069e3c4a188c8a914d10a3e31d936680bb111c1548d9f00ba0fd47708a6d091639ca02ecd9f058a18dc1478911119e01743ae87570eb61d4473c8e7f1d0e39f429c971d1bca372c01b805b1dee020403e854f03ca1214707405d80ba10547398d9f0c76104431e848b07e509fe0ac8e2284f337ec58083811cdd06ce4098e6e80bb09e46f2828f036639e401f8911119e242449589151b3e0b141548447051201741888dcb00b65d0c3bf8e8307b209fc6fd43d99b9639e426c8e8d07420c5427a83d9286113d66e58e790cee19b473d85790aae04ec57744d9824e052c04085571cf50c461888e6f070237ec55c83d9849e388a188c4f506ce056c18883ca80bb0aa433c867b1cfa1df4a769743000e01746e58dfb19320a1cbe38e7314b20f6418b847f09ea136a13fc3811d1909e614781b31cf200fc4888909125624546cf82c504f209fc4c043dd8c6e18f402181b884ff388c28784f713ee383c59782a9088e19e433d84411ce610541ee817904fe230423f805d09b237ea597c63b0c7a122c1f849f78c6e18f40218b2e93030a3c0d98e79007e24444678d9f058a18dc6e5805b1dee260403e8e0f03c206d2299c155166906ce48888cf13ee379478d86370a6606cc6e5971d0ade316c73e41b3806e367c16286370c7a016c77b898100fa383c0f081b29def04a477b4f1b9b3e0b1402380511b96383c02d81e51302329c77bc1351bf6388c0048e6e8a6727dc6f28037058a39ec299804700a2372c707805b026e2602299ce7b1bca244c4a68911119e1b3431b86bf1dee39f43be87a30a9e56642994ef78c6e5c749c98dcb0a9e016c77b49f79226253448888cf058a18dc0268f1b1cfa5c749c98dcb0a9e00c402d8083145207844fb8e0e9e5721b47434f1b8c6e01343be87a30a9e316e436959b1d0d0a3e62d82c50c6e1d743ab87511cf239fc73e85391bca0a3c1a488191cdd316e62d802b006200ec6e58e0f17972f2c7114ee187ea54147394d9f9cee0dfc6cf8e6e9d1b20347374d9f9cee0e6456b4c99808218e431e80bd31c52c065808dfa979718dc31e8b2f83ee06ca580c39b15af204474149f78c6e18f4c7c49bb8cda603a4c0c2c7006210040f28e8d18b517f628e89810bf9260e09885971305250e2ab859915e21ec4592483b86760d042da8f8a8dd763a4bc9833f240114d6c74922c893f127c1a4834d067e45a224fc4331f7a0cf47ee443386820d2c7d843db86920d3472d4009849e054c27d827309c210440048241915a02ce19d84b88013093c27d84df08fe054c13684e103aa5a1441182730e323f3c38a86a9003a5f841d084bb093e530c40e8811115a14d441d80b300060024a71984b3182046ccaa9835003601ac2c68f3d03f210cc43387470e921bac4a183db1072542c12043dbafc260d437584df08fe13841d084bb020e0f6c78d89bb08be624a4ddc297121224ac1ec8f25187e32647ca8bca92874d74cc393d08dd70eecc1d831a8a6b093c27d84e102a609b40ea968504e6137c23f849f2986208c38c8fcf0e2a1aa4bf083a10976207440888ad0a6a20e441d94e32a1660d40fc89430da63cf4814882d2fe2) (q (ReplayFast.packedGroup 6 0x18c02f803f0cda0c3466380af1d2e047a0a6c0051cea06cc0038e8700be00ec31b80472b36153c3c0803f1cfa1d440d980051cea39bc16d8295122609fc4a68e631cca0bec2984063829e051401ec31106e9001e0d98007007a0534711403d800e05ec19d803b007e39f43a88407052e24444b281b30356018c73c803d0aaa39ec0b38e2280c706cc0bd86d10d9a18e431e804704fe398c14180632fa654320d5c007047206ca003c17b067600ec01f8e7d0ea2101c14b81b3000a39d40038e790356398c13f830d04f109fe01f8e7d0366011c489894d02f60a2431b8e6f070237ec13f85370a9e06a213fc7330ed232641ba427984f206cc0238005052239d20d5c1b3008e001473a82fb00c6136405341a98ea20b2427b400782f60cec01d803f1cfa1d4420382971222259448788e3121224540d980051cea18ec31b863d0c822bf401e8b350a9e06ac160830d05f639bc73183811bf609fcab180411bca036c0d4800702f253b4739841107dd09fe0028e7503660bec186803f0512295471141ab8b2618dc0d58b34807f06cc0bd833b000a39d431b83132e3a39e401f875d04fe0a9c707828f1d0e190459a8407052e24444b288e515fa00f42c9854f035702bc6ab81e10356036cb3c8de4854f06cc0218bca85231364c0b427f836609fc31b971d1cf2388c14480051cea05ec0d981b71c1e3794093803f0676059c0b2814d1cf60dd46fd8599062202d474380e5268a2bf213fc27f036508e60b28e2283671b3433b86bf0cda372c0d982a71cf60bdc6fd813105fe08e43af87631cfe16f473c85790b2e155c59242398366372c14882c71cc61e2c14182391cde2064406941285230bfc1538e7b1b960bdc6fd813100b219dc36685df047239bc0028e7503660c3c1488031052a2bcc57a89110bde616a17fc17b04720f0473742f7847239bc3728dcb036608e4737932f1cc60b1c01882951226231c4888965054e39ec0bd833b0d9e1b3431d86390c6e19dc40c880d1cfe3a0c2ee87cf0eae2c14bad98db30e239e42c993e8854f06cc11c88251cdd06ce11c8e6f1b9639f417b8e7d1b9600c41708295122625343a882a71cf606cc7328e82854f0a9c6e5803105c20a54489894d0ea208e4737817b000a39d409b81311bca37ec1b58e7f32c60bfa0d9c23903650a9e0028e751b9600c411c8e6f0ea20b8414a8911119e244c4a682a70ab6020402c805b1bf60bfe73182f50f6a1dd43d142399b9600c40028e7505b20a54489894d05fe39ec11c8e830706398c1c38e77156639f43a883dc8473372c17f8e7b027600c416c82951216249c489894d12222614467817b0676001473a8dc50c5e0e4c73e87510ab614cc3d183b500ba020404286990efa1dec3bc8dfb0386398c4ca823913b2239c4d3842332b25b2c9f69647257a275473943939b960bfc73d813b00620b6414a8911119e18dc3c28393090a0a0c0098e6300b602042a78557272639e21c9cdcb05fe39ec09d803105b20a5448589271222233c4b283a1052205ec19d82890c6e19dc3368e7f06ea2c1473c83b50ec601341c984e30a6e5f040f080f704ee388a17fcdcb074213d417f8e7d1016372c1d084f505fe39f42d68e8289eb372c16c83a102f60a2429c837509ea205c73e45399b960b6401882951222233c02e8dfb0baa39f44058e7d000a39d474183830a71175616c8031052a2444467805d1bf6244c4a687511cca3a0c2ea84f71cc513d60bd833b051237941ba88072e5e3a0a17fc17b0512020c27a837485230bfc1488dca8a63490c74142919cde0a4429845ad800a39d41c18e6305fa1e2c1c487b51bf514c601882d9052a244c4a68911130a233c3858dc50d9a18bc31b86bf1cf614cc73e85ad0a9e155c73c8763272614c402688150b8516b60028e75027600c416c82951222233c02e80811bf6016c29cce6305fa519a299c13b05b200c43a8855b00ba1e8c3008081010a180c3bb877b0ef21a7c2c281c311c225ec2e942ff85fe372a27ac6370a9e156473c85ad31110bfe018881d1cfe1d5c4118e7d05c20a54489894d05fd0f763bb9740852b05ec19d92af0eb61d44743828f1cf90a4638c8e2282f705ec29c84b882f722b40bd40838c6e020a0bdc5330eb605ec0028e750fae21346e58031052a0c3c73e872705220f7214ac7230fae325c3f38de5109a372c01885330eb605ec27a8295122625344118e7d05ff1c9c17f484d8fae1c8c29c817b000a39d41868c970fce5e0c6f247e7869e229473f47d78fae208c0bd47d78e46229473f8533000a39d436686370d7e39f416482e11cc6372c0db8e0f0fae01040238de51cf217141a786410b3e339a3ebc0051cea018c3c0817a8f0718e431e828300c600a436886cd29c2029c0a780ce836f18dc31e81fd036d1e065648e228e4f1ddc56b47238a7222ca372c1531c4514e60bd80051cea142c71145339d0e001473a817b09fe3742280c15f04ed13de3be87a289b3080c711417b8c6e05ecaca8e8682f739bc0bd83490696379473f84f5000a39d426c85011c4513d620383f31c1d136626c88910971136631b85391cf20fcc7078641114a34ca0bdce6f09ea325c0bd8291800a39d431b83fd080e39cc707950508e606d20bdce6f09ea325c26c907d000a39d42818ce10eb60a4448484f71cfa0c4c17e8dcb1cc6) (ReplayFast.packedGroup 6 0x1f763aa881912c21f7248cc3352bda0ccc11586d8921f4b64c16490b956227a2476c34f142123960c081b891c75cd447184c9099e31c2471d91918cd238647088e322c60d1c7dc48e3869e0d147eb48e1a01246841a192049197451c1a3834f22c1231695b936c91875ecc12d42a7897a0a9a460cf2f17bd216642c88c1244a0fd48be48c188060fe48b7485b9fc60fe47f74859a45e45c41fe9220909b088426097c8903f21244e6469d8dde543a2afc69d12da4f94ab3855e90331d5401c851c902f031c08f4807900e04cc09d8ee2900f3c0c09890248fcf444478481351f4d1f5e3a882e1255d1e1637d85c28f070524b54478180163eac881834321bd1dee37b94388ef31bdca71475d8df616fa1b7c76b06de16d2399c6e32f9608ba393d6bd03691c8e1e7844b099242ac27990ac8e3b13242668c548dcb142489246b3843e1bbcae994f48c731a84b5e462f85761186006955e80eb066423080748bab1fcc07b85c2887b10f4a7a45adab7227aa2b6c68d275114e615984428a67068c0cc8b988a63003ca9e450bafe260e227bc1d509eb1a3c22244d98f261112242c10d2e5110b695d8cf087bb1a5c42198ed2b650f660ce8c12872711940ce8849217909e613c844486d71d8c3b093d085ff1194b6542fb8dc65be2168d02105a102ae00880aa85ef09a40ea891885a31b8c4d942af88d22e02153c4530d2e3d220bcc179006a24bc63a4297a83a083214ac843287a27cc4f888ed13425562148c6a110e10a3e352887084ff0744130825484f311cc2164275928a253a11cc63d3105018e0318ec71d990796127815504e506ce70c8ed30c823b220d5c7550f6e167c3ec40838d9a18dc35f958326b615b42e1407d862e20bc64b40638b3240b2023c2f12ead001e1278270800b0014720807d25ca0014720807d008a001c73786cd0c7618dc31e86bf1cfa018c73c80831bca05ec7438047036e0c1c707981f0c8239fc2e2859f1982348c16783ff1cc639cc21183ee808f0014720804702f718ec31b81418ede4de2041c0051c8201f4022836d2cb63a1c73e829f060e020a031c0051c821dc40318637000a39049ad807d0ade560c36686bf0b860dbca6c408390da39d203ec0071cde001472086cd0c6e1afc6e581ab03c201f473e814105ce020c1b78de51cfe04d40d9817b1cf106ce2cf8d5c80fb0014720807d1cea372c0038e6f0d9a18dc35f8765051e0c2401e8e87053e4c849699845001a37941b78e790b8a383c73f859f0c82330469182cd07fe398c73984232cd106ae0028e4100fa39d46e580071cde1b3431b86bf03561d941478309007a3a1c14f932125a661140158de506760dbc73c85c51c1e04d473f859f0c822e9457e8d2312ce066446c80ea835700147208dcb000e39bc73e82e7010637940a0833b06de39fc3a581ab1cf21564c99859f12ca27244df871d0f4506ae0028e410d9a18dc35f817bab06646c9ad41419cfa020c0028e411b9619dc33694d91cf215f42ac817b0622610474381411c1d05ee73c8de5000e39bc36686bf1cfe17141a68ce28283372c0028e4100fa39d4a6c8e790ab2001c73786370c82339428183a31b0d020e0038e6f1b960b9c0028e4100fa39d4025836d01060a7c1f98dd32cb653641778e0f0e923a1c73c8e63221e1df4359407d9b960014720867b0cda111c0178e0f0422079403e8e7d02823794025836d0076020cb2d8b7b080a3a1a0a0c07d000a390433686370cee0504ac1935b029b186c2bf4141800e39bc6e5813500fa39f40028e41088e00bc70781e50cda19ec10882e30cee39e42be8d5d0ab2167c5bd8e7f080a0c44743407d9b9600147208447005e383c0f2866d0cf608440038e6f05c605046f2807d05e637940028e410d9a1afc99092d306de39e42e28e7f0b3e2d9203ece6300b600b40038e6f026a0b8c22381e500fa232c0a68e7307ee24fa0a6c63b0c7a19e433d83f131fe0fba0a0c0051c821d94031c04b06da374a023c3d91ce900fe31b863d0cf619b4ab2403d861265c201dc6370cee19b42be857f0b5e560a017c6370c7a642a003c0051c820d840028e4100765c340038dcb000a390401d965d1c1e00bc16082ed06020c147318e751cfa016c3be803d1cf2156451488cb122a0abc208841526d239ca01ec00529b2390201dc0051c823a1c01d803d06020c140a08e74807b001459f8e4080770014720803b1cea00f473e87651e6100f670780051c8200ec73a8301266e39e432080071b9619dc33687990ab215f401e97091bc900f631b8ce50d9a1afc068803d1b3a16fc40f85c4807b037c60e403b800e383c0028e410cf619b4223821100760c140a0403b800e372c0f280051c8218dc99b8e790c822d9c16882e91cc6578c73e4007800a3904b7a800506c23902002c005054e383a002ce2300c600ec01f8e7d0ea206cc0028e750406001c1868165015e153c01e8e6305921df4b508294807b06cc0b280051cea080c18680af0a1600fc36886770cf619b43c180470aee189474282750852096a003c0051cea06cc10180631bf6001c743817b051239bc01e804102b20e0473182fb2f01018e0038e87007600fc73e81b302f6001473a828900c605347118203035639bc16d82951226253401e80411932558c141854f0352398a0d5c0051cea06cc101828902f6))) (q (ReplayFast.packedGroup 6 0x2de203dc2871a62346c6928bef00f62dfa143c4eb12ae4f3c1de93b30e2234642fa8d22849b20541ba407d8e4601f430a88b280fb011c08c8617095601f419a95ed0ffe178203ec04709560974391825702323b8c30b824d02b20a1c014804b0c2e12ac143811926a201f423d90f2850f5a442c38f1280fb12ac08c935108ee0a1cbb1807d08ee22944f38ab8850f04649a8847709563b8c30b94452d6626d49b6848b0d06151c44f88a313ce408c55c88c0849b011c255811926a2097439182571dc6185c0b78b672d563a1423b8413049a5acc4da848b0d06151c44f893f1182228c811424d88ee279c701807d901201f2023c72304ae04647718617095e12cc1e087f1008e5ae4b5980f325c205bc0228374808f1c8c25784b30782097412b81191dc6185c126828710024b84507836d02de5aac023847d13ce0e061c6904923760e048f3438d945a414c1c691be94ef429491783ff2441163e4698d971092163a516c37706f64102507c4db25c212bc25987f107823b8c1ba815901e65f4c0d881170a9201c421484311146422c40489e7141e328ca9a8f1705ce45c2507d05f24560dec8ff42878fe20f0412b81191dc6185cb5a92e7136a20a4079854702de025c02287ed0f65095e391825704ba0a1c544811926a218545428a7714ca2a6c5168a0f150659fa542ca1d14e211745428a3b2cfe2b02552c6990fd12a261428281095e12cc1e087f106e90a1e12e82810506046430a815f02b20a1c18a8a8908f50a1e08c8615050e2a269a88a1d158229c451d82fb15152a0e53b8a650896283a143c477322a1d141408283050e29c484593671346297212bc0130e46046430b870904ae05b40b98367150619ec3428e830d821b4c2c3991084af2a0408c861704ae20440b848cb919648048a38343232d2a0ebd784ae84af2a0439181190c2a2a0c34281dd03a23a0c36a858704ae2b040ad828105062a24b518477101220bc52e4a8989762a845388aaf154a28742fa87129507046430a8259097628ec5388aa128e62b02391c1191dc6185c1e4826302e605c4020872314d52a0608c86170bc226d436a993894d7046401496b72e9a5a42391c11904c61c8c0e884f904b11c8e30b811904c60f240b88173008206c4b6b826304ce0fac4578615147629ac5388a1d151606643919575150129ae50b8a8314d62a240cc87229ea73b1cb744f51855610627a4d10721c60cf488c4f419e7e3cf41a58fe89e7f0fd41fc96fe9c93101c9124e099c1239241ff8e5e9c17392c70583ff1cc13cf67da916f069a46222e8c72f0ba13cbe13484752b193caeb7796ec995f380c42c83f507f232ba78dd01b07fe3fda789c00d002e040a77bc05b0efa5a02771c5171dc5177628a85170bba078a2efc5150a2e078c30b85de9d83030476045df8bba54ecaf685de9dc7145474181e29dc3037ccae4ecdaffe324a528c5f514a105aeb28816b30093b1e00f8011020532ae65590889d8301040814e8d880a438a743c637332132b63a2886700520f9c41b416b808a05aa44fc8a9113e32b2741c6170bbd39fe314946c9cfb068ca3e92f92b2d39ee21c8431106e5cc2656c8370fc12ae66568ab89cf3073c0dc4e7783fe65bcbc84e75803200340dc4e739ba203045054e6f83461ba497d947c9cc748848bf834b24913906005912c9b97141c28188a51146142425484ad1c82372c4854e41aef6002c6e892b30eca22aa711d9312dae078ca6a4ab9957245c2707c0490096422a62dc6a51b3d2bd657a8c5a9bf74ce459f80949ba3002c6f28dd12229379600591029ba30cf486f4dcb8dd65dec505cdcb1416437c1a48faa9b974344a948f9c927f127c49f433186625ee406582529b8b05141294d9f8df2536466991169b3b1be432e4d5d808a0bc499c4cf1869a4792673cce7213a480c1ff91f299cf339c85083f723ed339e20283f9213533961fc8ce3a3e23f841a6921c99b3336419f8347214d33667c683411f251bae19983310e5a3ea229ac6eb0a69331e66993d098bb1b8c62e475d823e5aa42c5875c927f24fc660ccc1069e4572660cfb3068a3f4262dcc5b22e532b6bce8cac995f3f0419f916c995b45841a0919699572acc1a09092993359543d94c7398e6326485283fb2441326620083f5214531ce8b89725211131ae00f801101f53176b12823498b748c41a291e89797003cb784ba581824db25bdc3f91c912d9e0fb8b65808606c25afd9430db12c961a68e8a960b0d348cb4b03880e429419e909c960349b485a8407231d2bd657a91a1067a481257ac34118b92b5e3b792b295930d148534ab9af36479a559d09f21320d2c8434ab188ca066434f913e94db0e8409d812f31e529a629899432cdd29663c997569297087c4a54a55ad1a077412c8853159e1ed2514cca318962dac14e8cce812b09a404a820a94231d4c9a049d9912227624fbc4bd280609d4aab49e980b61df44ce49d9994627646578cab274e312a4ecccad189259b465449d58dee570a4d9c6ab29c9261633290fc93030f24c6f48eb8dbe23aa4bdc5872981026e23a809b0415259637198c3318e668410b896492ef26ac4d089a925fa1a54ad8855910dd259608394fa827f04fcaf749618dde4f2249fc49f22f647bc1a18fec91f3036c47c89772aa2509a497c3ab0986521a493c68f0881) (q (ReplayFast.packedGroup 6 0xfba29ec019039e5752277d3a32c8d11563c987b4883f1b4412943df8316621a156c9d919950a560d1968a83db2ec444081ed08d2518464741ed976222044db81ed08fe1bf414a8b3504ee07149d58d66852b0a546df8d6726a2041c08c89b2852b11446df41ed915a14f459a83ab08d237042788951270a07b435c89c11a6907b60e38d34838b0eac34f84690986071443181ed09de24bcc3c894f12a624e44d093e5083e5f746008455055a1d3414a83de8a7b049c31582650c2a50bcb208d671b820714261869f08d214f4275854f129e254c49c89a127ca107cbee8873180218d4155883f032e3bda29ec1c50d3e11a42758db71b46253c4a987010a7a26544d093e51c6a5f742ad863493ef187cbd449b791022ec42348931136e66046df49b7915a24c42348dc109d625449d08d7d24e253d2498c4bf1af9220637e8d96852b5b3c49841cd8e3220a20e3c6ef03320a520cfc4c308a6218c1e789f7259a26dc20c84831102220c0e381cd160e067c156832930d126de10f84c3079e4b34a018409136e106424181c7039a1abc44088830eb60ab41948237006e267252ac11500e1283e10f8234918316343e746fd986e1bf446097b5191e22bc46086fd14aa36bc5b98219141e2e425d6c1d304252e9ec4d817297233e6459a4b73916236fa460c8af1afa22c46e08dbf24e2533237ec8b10df9200600699928dfb30dc4578bb10dfa20046de8d6521c234ca400c80114aa36bc6df93ed135229f446046fd90021bf4544c50927551bf65d88dbf27da26a49c286fc94fb4e849c29662900320044578dc09447087cc6b4801986e36fc4488a231001295645885931b7e112461b427584ea5faa224ca55151229f42248daf172253143f78d9703a211fca808b3504ba0cc45b98cea972311245c88daf08fe29545448b792a412e4653e8d9696f3188c1e080f704ba2e440ba81fd0fe6188c1e094f904ba514c5bc4b918fe6074431194f901ee09745c84a899b5e112452a8a7d15112e461e0942116f32e445bc4a899512087c3718d97174e26bc2338c8f19d6269c4d48cc90982277c98e9385318e13b44fc8235166a0e8408380d1013e584a5c5d38516fb25447d24a898e162df45448b8a974f21346474b8b97162cd2544c8b30c4603dc3f987850b121b1c366939108fe0f040ea8ba70d560284a3794e702de2a2440188ba9513162436386cd29f2144c07b83c10c461fcc9698a8906ea1d1cb9e88670ace20a25d3d4f901ee0f043f9847f26b622dc1ba4b9182ea05c4b8e973d10512e2e6478b7fa04226ba5becc8f1ace6214abc4a7d889222bc53e8dc124e24e3a5bcd35b06e92dce1918de4955f01dca584a9b826a442a542c21f31852a0e4d78a81899a05e64d389a9128a4e149d0817894fb21fc6e04a558892288e69a82fb176111262248c368e4709749d544499afa1c8c6d78a2314aa1122227c7e32a351126227844894d7117c278444f9b2e323c9d5825d166a0eac69a95bf135d1126a628d9708922cd4ccf8d668893112422784bb0986663c634444f878e188c227825d31d603dc53e83a314d529f6a398cd6889f51cc62f444988f211241138a41331e0adc25d9473089d11263718c6918be311426184492aae0aac4a7895712724f3ca3f870e94f71fcc1e094f901ee1234c574a6b83a20974967848d114a263a227cc5f19ee327c12e844f2ded295651187231b5e08643718d97098e26bc4ef9465134e26a4664931d270a571c4fc8b35020e027c10c83c727aa584a511c72314465ed46474a23915e283c59a86e3135e26a49c28a4b1181283e134885704321b8c1e48dc1135e49c425389a9223233ac9c293a127fe08d245dc61b30c11c8e61b8d7d11761c2c45988bb17621c8c3858daf141e4eac9a88277020e04640a38a2293674fb44d493850dc626cc69a86b727ed288e7b085831b2e26ce9f689b112b2269ca448d351b6e1174a39960f09e2199c4d94a0f91762ec49f689a7263a365c9f88c8e93670e1c2e948eb935260ba45dc8af176234d4c048dc08dfb370464786fd1a691fa62848233042e4ee23eac0ef2955099e13182668e471c8c3ea8bed186a0f745fe47d58fd21c8c3ea8d65301233da3f4c72316fa2ebc1ee8b8a8e4730dc45787230faa4fb44d8895913524e14371869914fa353453d8cf708ba0664b0d84f10fd208bc11981bf038600b409a821d11751f569f689ab27ca1f5469a472396962e2c5cc872316f923062538cea913f036411748019af6301c5c898091a051ffe51189ae8e4726bc4d889591e451c4605089b282f3087c96d86ef29ea534cb17949502f1163e26a94d4886f10dc21c868e8a8f1a3c3c9886a8a674eac52a44e9954e1b621ecc6a904c2074410643bd8de650e21c6c06b0cee1b642eb982485a720bc1698045303d095e29983d91685011e08c80470c2e3b8c12b8a6b00fa2044540407d82e601040b8407b9dc60f1cb558172808f1c8c12b825d008e01f40af881100f50a1e1a38f5480f70f0425c811926a2185c1e38ee30c2a5114b5985e12d6a4b9c4da84bb091a122c36086710d06151c44f89e700f6228c4f384bb08ee0e84b5e81b5050e13a42c74287acae255c9e78287071a0e4c20e8d62871b2d345b98bad1dc22e9a143c3bd0e1d01ee23b8ca30972230446596d500f6342c6888d0911d6) (ReplayFast.packedGroup 6 0x1c142718e7126120a4441c95c530361db44458831105a19545d08a7b0976129425c8aa7019a0d4c1ab852b16d607742a493508a5739c4984876d0de21a84295951132812dae271847b2612571409286f10d4252d4c3e800d057e43ccbb589a31946071c5b54a7b94f613aa5d0c44729ae627a53dc6ef09c625449c293a1112a234c35c94270daf2b440e38b0a855f117c15744f589c612ca0e2c68310ce5512092c4e30966138c5d0826d024a148c6b0412589c62e8413686a1141a1bc401286d7038a13d409290290de21a8438286372d7e18e451798a70452076426c412588c214c413686a1141a1bc401286d70c3e1c1431b8437024a40a4b5f8639145e629c11481d914f513d637886a1004a2834382863709c639c49848291140a13d429695c53036219c41884370456401496b932d08824c4c23e806b078e584c07b84b8838b2e840e28bf9098e32525d0c4e30d42283437880250dae09945d096b119022e84b5893d9044e071430f84e32d92342c6d84ba184ca138c3508a0d0de2009436b8ba109ae3e349a84ba1844e09940e284e30d42283437880250dae187cb648ba11a1636c433286389b63194cb3984a509720d6c6d84d0b89762fe6c4f84eb1a762ed420e8d6c9743627cb6481c52cbe089c35086f1004a28343828e7126122814a7e852d10725714c0d983704565444014931300d6096c25d988f32b221cc34d8ba0838b138c3508a0d0de2009436b8bf90a4607146b0826c838b138c3508a0d0de2009436b8bf92d6209940e28c8189ae22649a841c589c61a8450686f1004a1b5c5fc81c52d611b5e33586d7044e3f2c1364bf999023ea45fc81c58316089c13296c908fe1a8430f86f10e0a18dc0e284bb0cca18e40d8981b0ca659ccb5684a50b821fcc48c41c5b13e1bbc2758951270a4e84a42943d161633f40e28b8297f33ea411382651902627cb6484e30dde1a8430f85930de2009450687050c6e39c49848a0529fa14b441c95c5303660dcb39822b1a16169ca8880292626015c401806b04b612ec275895112a64e149d0869d1342224c44a8661160e1ae443e87990e9608d441483a10972123419d8361229a1f644e1903116162e0c5fc8d1ea06300d40e3819115a2287c06988b49f533204c4f8fa903162dcc816c6ef09d63da44a88843270a08cc10c8c649f533204c4f930910722dcc7b4c4eb129e25444a9931d0d3a268458395db1ed1320637886a1004a28346408265044e135c9a8866b1f1b13d444cc5310cca226408f44f58de21c14738930909ea14b4ae2981b0455320637886a1004a2834271826d19023f2c36b866a9903138c13686a10c3e1bc40128a0d0e0a18dc6408531205a5afc31c8a2f314e006411481d9024a136421b8a7b8972124424680f707821fcc53d86d902de0dd42c483071f5113667c6886909b140b627190298ca63586a7c84b8991364242754c818dde1a8430f86f1004a2834382863709c639c49848291140a14b4ae2981b2ce6219c418822b09ea4b5c80284bb086e4c4c220932d00d6111c23e84eb078e25440b7938501a203dc1cb8217046908ae115858b0ca913d637886a10e0a18dc9848291140a219c41892d709e903166ad8d61018a3552501cc891902031464249e5b0be280c4f2502195d64dfc58a4c5588a6117c62a501da8ea2c2a4b0c9a12c764ba433041c788d2210c0e381990d721a744b089db160d09ae1359404a02718dcb58828f106213da802c6372d6228142a698309feb06b4b014fcf9072651c1194549871a4c4a1dec3bd0a924cca7e5c6210de218dc2c383bd30c608a43ea98e726653ee6068956c9f534b742204fa58fde3e7630d8f9597d2660a14bd4fd052d35f6311934c99e71c1c4348cf28fc321a43f04be98b165ac4291861b035a2fa2497c92f252916162c28d7c852f074412e93b5052d09d610f827530d509e60ea8279087d3e4e0e8825d2581322e64180c51915252e377894a9f1b4c3410a87469ed71a744a84f6996ba06646324f5787f244227a3d26d231e0ff49224f23a26e435c1fe911c9dc3442488c83fd21a138d671a8b349d0b20e49af4e359f3211226dec3a7194536de0f186170bb9368e3e799270d8250249ed45d58c4617526bec5e92a6535eeab7865a997b06bc50248eb8a7e32f49c2866311d5359e0e0940e9acb633c4d440759b022ed46da8ccf1a76087c376807496fb655c5be46658cca4b42522c0db1489358e9c293a1271a509a6a6c0732dc534ceca28f471f3234c44d4818b0d7214649d098f5112934c606d99451f3226a435b89732571349617d8d3a9a474ec4ca24d19a61a54b2089c113008d251e4a38d189a3706b4be64d1992a213aa191cd7f064633b22a9d6b10aa64f62688cd0729ea34ea685c1e30e120a0ca88868e93ef1bcc4fb4d098e02568a681ca61008d33de37d98b899af1aacc464ccb8316326a42ac855310d332649f8c9f891a124c21f4c9b813e621a634c06f0885317e26184bf1a892cae06f8b2a988b3e946834995932a326a61ac3ab07462bfa5f6cd6b0556333247cc8f9293525c64b893ca976316940804baf823266325c8c06d237d2dce26384c318dd27060e98089042501be344879300dd26de44f907c932b068c4ca49b385060a0418a499590961a72497ca7d12a1220612e958c8c0f181ca71483fa5a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c03983d884db087401280cd0dd221041368c6487c3516c439426d8d52033413095cf1276036c3598d07298e12ec1d598dd13da13b210ec02504362b1c5da83ab08d2066c3748691290613c433481bf038625444a99571270a4bf49f294a1108a08bc47c81e70ab22a5210dc0cd11de2e0a072cb5d11de3252012c0251a6a033601280cd13de138c0f68aad166a512c066c8ad04da0334271821b01ca12ca10dc025191e1ba4a3e9443131a1ae44f8943d19290396354802503a20984a6494c709760394a3e899312b21fd2072c4e3166a3704960884303163dac3fa40cd915a00940f6947d131a27c44c988fb0d221ba40d1884908be103449b81b504da138c42b90bd08fa11ec25984b90582104423f833b290a420c072943d0b262ce413280cc81cb510ccae821b043a00dc07288d5121a24b47ad872107c109b613688c9115a14940128daf191e036c012885708be09846e083ab108624bc88c8faf06ce33aa464c26d004a07b4292d0cf32b909b6012826d0a4a1ba4a3e9443131a1ae44f8943d115a1aa47358c948a4b1aa4ae78261191d09b622f802509c607b434886e903462124a3e893728866574206898913264bf44c682170d6e1ae406880d9079a522446488fb13b627c4a1e89b7115a09b226cc4d708f509b614481b50de6164c093870510ae422c8418e1b096611f423d826d058228bc0ee84d726a2041c4fb81e31b7654e450c8da7218a1a9c29284d92ab2285a4fbc58713ed1d06119949f0fe908c61e7823080cb18dc39a87410e7a21ac344806b00ca6412012c8ad09c600942594a4384ba290a2ecd30f0bb129ee1638f3694971774b5a4a4581de35f2519c74b2eb528862198cc0930700cc4c14433869a10ca501c1472b69147e3a7851e91db02d447649c3967e28824b0c2d532c524ae1ad8ba48faf00c43eb48198b3e20621aec145146504161ae810491f31ba45b148998dfa304a443c6a519791db63078ab68daf5b6cc9d4639804e65b206ac02d01a9176689d83348a5b1a046a4437387e60dca27ac767283503163778a4a804b009498f862b0a5a009427a93ab018a131457544f589ea14b60628025263e18ac59c44f5804a4c7c06284f50c56408227ac0c5004a4c7c35084f52b7a041cae7862b0c4a184cb278b0b12762ca4599869b0b0a221ca0544f5818a009498f862b0dad0abeb169803025e3b5a092c1011415031627a852d004a1a84ae7931f104e184c31285e7018a049c501812116620eac81240cd8c722ed2062c025263e209c30986250d42573c29681270bce1bc49d5812503a24dd4bf384bb018a61f4229818b019a25449c290cf045d049627182af08f60492296c4f50a5a0094262931f0d42138cae785d911a64dd4a648a4d0976254427587f50cab114c67e452d804a131498f86a10a5a4eac2ecc5e709c6573c31286131916234a296c02509c611ecc4f931f104e04961d5910a80eb21a40e2402580ea00941308c9504d6512c59c4075804a0984135852d004a0984092826b00e91526418828e80eb01d45be8190824b0094130826b024a14b622f8f90824b0094130826b03223e3c0928cc484f34adcc5f4191a03a2baa092c953134225449d08933270a009409281d5082211fc377826125de1bc435087050c6e138c7c78a4d108650f449d869d1126198435c887b10fa062c0c887d10e961e64c6182350fb239c4984828f2d6203444e1852d30ae5714c0d8831105a55b4495822b04f2401434783e109764c2cb30840b26763c946254125824a114c22f8cfc824b00941358261204204947c7886326fe210c26183ab282261e44a8869b0d3a2934641818b2d6224ea03ac07518ed14ae1d58b1880eb131c03a412598de2dcc03ac2190dde13ac9be895112a6198c334938513423f3c4394025824a00942958bb50c720994092802509c614ac1578bb50d4234ec59c8d8111a615240cc8075043e1bb441c9561299619546a68da68a5714ac2ec81c71a0e614c63245d9b2122e0c4218f69172613045ae452b84ca14ac0e38d0716fa2c2a295c26509c62e4c4698b8315a2036c42186b2804b0494012852b0bb218e62718d3b192a6294469452b804a0abc09282650a5620e48ac86390bb119562718d3b1672234c6dd9995148918e628c84e31a762ce446999950dda0eac47c45d9804a2ed2295c265004a14aa2a4c4e31a762ce446981993312556406d97028a570abc5da869f1a762ce40cc998907562c1ca4140cd8fea56a2012c0253212033441c88432612062c148902c819b0094c848f69019a071c148c4c718c9033601299091ed2131c5ae4025b2121bc42a48639024a0994066818b0a56210c14884bb25a2456432a85290d425afc5c18625044e099437886a1004a283438284e311322adc68686d30bb2129425c835d06a607343cc87b112c2328c4a994688cab14ac42186f1019a1a8409282650a6262fc32a84d726a21db44cf88990c26138c4698d1f1dba2c2a3b6c52b10862e0a148c4e305224e1411788d301b62c2a32ac6a10de203342a49159024a4fec1b5872b26ba09944cf852b108611840c584e308f60afc18d8ca3074e13c44a989a127ca2e0c34f8c01297658645884549b21220e4295c0cd03161a744ed895109e223a4ccb826507562b42148c951191103361138265024a1bc43508025141a) (ReplayFast.packedGroup 6 0x67a0c8c6170321198e3318721875a51cc2638117075a117c34b80f1327e31da32ac3ad135e26c44ac87210ee6195439047e1b2be05ba390c721022e0eb407887e128d630fa3f0c45f074e0eb434b80f1327e31023a0c3a10e820eb44d789b112b20e84c2c4741875a26bc4d8895914d6045c078897918ad1c861d689af1362256453580f10e8262dc61f41919a2e3484c368d2a822f0eb4292864303221c843f089af134e4c7426389f9020e08644d8895913524e1453a8a710ac2571cbf68d2f1616336c30b83c7013e05bc06880f301da5cec08b818b2c051f864d789b112b21dcec398ca28e831b8c34b84c72a6d1c8632a81908e2311cc3528855287506460c8866381e231920c8c191075a26bc4d8895914d603c41d184ab18a506460788c65075a26bc4d8895914d626a497e947d28e603c432193850a4a325464794510d4a51ac1d594852e7e332c0c84655a94a0eb2321c3ad0c8626bc4d3931d258633f41d694a50c870eb44d789b112b203c462a8b7309d5139e35286f92a8e662a1d6c0250caa0eb4a1a446793de34e21d6c3ad004a2cdc292821d0c86195423383c7098e11cc07886a51a72326c22f818b09ce0e8c676845f004a131c10c84eb0e82253c376931d127615849c88db889cf009427184e7244e254426f9385095612341178ced1b3e37fa233c025199a119c0128b370432131c1d3943309ce043c4a78db9263a08fc33194a30f321e843888da48e031eb43b946438c861952374c0a131ed195601280f11925190e012986e875b03c4012944b192508c60f181191dc503c629280f104620eb427183df867612ba1d6c9af136225641d6998f09765fb21d6c3ad135e26c44ac89a9270a0cec0e88c3514d60f7c58580d912ca08bc2fd818b3102347a1d6c9af136225641d6833b194630d45354615a3966412153c0d9165509d608086f7216508c607880250a4a08c422f8d3884630cec0128231064645046bf81d130d609d44a886af10fe4e145428dc314462cdc49d825d0fde0cc46f24231844e009456282310e4629043804231804a34e422f82a7044e2b14560833b03a21c2459b80d932ba36fc31b86a50c2a4d4411884731112297c37c8d9f21661b641c695ed0d121f844654615804a34e459b80d932ba36fc35282a705820e8c6b584c32f7e25449c2822f0316185437c88a327b5185622f802515862afc3748dc2854f00946668467158a2b040e884e31a720a2c49b8dbf054e097439193b508f24b1a153c025199a119c69c828b126e36fc352863707460cec38484e3166e0f2c06c82a70462222437c8d9f21663eca153cbed08f22e420a1d453035a2482078c61501e214941538643135e26a49c286e30caa4f2c0c586ad04ba61fc25f81428d5b1a5c585845f327d19564d789a925fa07445468a8b1a0e2c64a39947d04ba12ec51a89308c8726bc4d88959198a3112153cc5f28e6341c1538cfc8c2b03c429286430e4626bc4d889590c2a30d45358cda8c8703c429289af136225641ef9411075633f458a872128e50f7e535865509e1067e371869728e654dc1d58b0a82871b8c34b94731b7a54da078c525033e220c321802519da35fc8a08025043e34e4a218dbf0d4a2b1456081d10fea03c459b825d14860f0452393b5199a4b1c1d384212212228c88c911707fa4b4c86840f192a24e14012821f288636fc37c86a50c6e1fc45628ac103a21c24a13893b110e3e946d281431b7233cc2c3971f0c12538caad81c501e2088cc21868882870eac4aa88dd12a625b44a79489004a087ca218dbf0d4a117c08694790be254e466681430d5a01cc1ef8970910714940cf8643004a35fc8a08d391b861bbca2e4643846200942558cec8463135c39182270e12009459b8d391b860eac22f8843132a1bbc2788dbf12a218dc35293a11ac61a7444a893b031621e437b93dd28725b044339012833f00946b58525033e190c12e802509c6136c6bf9141046234e20cfc643033d21f6441832b091121ee1dd8478908b1bbca1f419f804a35ac59b8d7f2282114c1d584e7129e25444a98939128a4e1449989a1004a35ac5618abf033e34e2380c0251ad6114c560963d03a209749da84e31a7255346df86a52396511c7c946e98dde254c4d089512742253c49c8843287a63f4449866110fa21ec34d947f0e961df44cd4643804a33b427184ab1165188631187ef105114960128525176626bc4d8895917060e8c535452596ea149430a8b930d2e6424c9f461589560872292c025176509b61e080f731bd087601298a284370f745ab40e5970e146c5c440cd8dd209b2012c8ad004a033469d402581ca009410e821b09c62ab40668b0a81cb0874066852501ca2c2c63293eb12760094066861513e62644aeb8da90316514c68f461590823442072c525004a23bc420821d0dd21a443188ad101ca2e4c30a821f10fe634c25f8bab13d627cc38089451a12265c4c8955d1276160c3218b750de6188407b95f0881b114c2064525804a149406686911082279467e47218976663a292c02511de033429294c918c9149610e802515a250bc072440da632617a10ed44b043909b60cd8469272a19a4ab8421d843a1aa41368c9504c2103406d95cf1275103601286e9081a36045c58a0e881b5324ade8d6d020e0eaca08895112aa4e1446e822f027a)) (q (ReplayFast.packedGroup 6 0x34e213cc10b047a22c417f84ad1b8508f60858065004a3664689819903820864012846505fe2ac4b658d9b01a2239c47486f5263a4e1411986ed1b1e1fdc30386471b25042e085823d19d909364578cee847b08f4032810b049a119c37e424d847a042c032824d176609e4238982884f32ecc13c8d388707612456782ba84f360a46bf88af1b86210c42289eb263a370ca20818b287609a42a28b36849b129c11e423f8d4a15249ed423d8216079a0e6c3c101ee6322085c8ad0215071e31b827882170194458832b004a338408581c6838b123c24a843e821700945ce802515462a846cd88432f6e365c0e2844708e632ec0e68d8f0fe6187c443810b1f2a35d46c587a1087907362238025155a2c8cbdb8d9710861aa437783d71ac6364c4ed86130cc262f498f87991b16080cb1541c5804a366c5568b232f6e365c3788637108607543548705038a35d4a2086b30316034406d828f261239c46c7882d1062148c3f98607124d07160128d9b155a2c8cbdb8d971086075435486ef15462a8410c810b11a60f5c06d8d63284e364c47f89db11ee23eca61861312ea27d444a86b5039a362c11f87ab0a523a5a085c63703aa1aa45518aa10e0a187c443810b29865c7c0e2930d077a1a220e6d31f155a2c8c6cd88430d3617dcc5e85a1197614641dd8e7103ee0424a9895cd0479042e55187f31542187c4438f951b161aa4ae78637155a2c8c6cd884303aa1c1411d8d93021609342f88cbb0776048482b906b2b8a606c4019069039a0e0c45e868f2085071e0129897038d1076379836906ce181a1d6c52d0425071e10c80251b362e746a881c710862ab4bed8b232576009447f89010d3a29344d0818b1b1e21ccb58869b1b15019603288af004a2774032c3ad116234e403283ad076f22c417f8dc2875b01940128d131b360bfe42181990d3a276c474955880cb01944578065115a079a126c96f317908fe30781c50a8101960328ced00ca00946fb421d8d4a075414793db10ce20c421f406580ca08fc10e8bb303ce324c23881d504be13549dc9931276e5a349b9853304b261241db82b1052218e404d99752e325ba40ff981d009e4dbc18f833904990a46352979532e908765d9821d03cd08fe148823f05fe0e16458832b804a344a17fc8b1004a31fc0128d75004a366c13088451dfa27ac4f98d8f29122644a3e8d97263e189413586131b162c8ca5c8d92852308fc45894c9037d08fe45880f080cb01940f6c1ed1b8635fc69c8d6b079e1324421894a83db07b40328bb3043b5ed464941ed80ca079e0128d9880cb0194458802501e231fc26d88b904fe1aa413086c50e36089436881d10e0a3bf4bea862b0c4a209c309882131b6047ccba806900d6017c23c868907b20c64c1b98391309071e01297db1a2635446cb81c3889a5532032c8b101e201940dfc02518fd01960128d51004a01942268d12833f00945914065a98e09840e895bd1dfa089c01297db00ca0644aa68d12832300946cb40658c6e124438286a92faa1bc498f97e70db2184c06480650b2103c65ce802581e262ac01240cd90d214e2012c02501e211a406681913302067c1484191837e06440ee81e6837f03c4234961b037a079a066c025019a31940cfc9af136225640e18a6b0746314a066c0f108d226bc4d8895903860334cce8cda832326bc4d8895901e211a427883a3038603c42288cd0819b089c38489af136225644d48933270a26ac37181c301e211a40f0961b2b0a51cc0cc8a6b037a07b425d8aa52c7608bc1d0825b00e61e64066821d11123a1caf684a5079a1024144976f0632108c18f40cd874203c40cc82270e12070c23481e109c611ec0c888891d0e57b425283cd08120a24995976e804b009464980f103c200940cf81ed019a212469c419f833e06fc9a8802509c603c40f093ab04ee045410e888909ae089cc4a81110462070c3848e872bda12941f1802902a6051c0aa81dd038e070c01283a319d9071e37c863701e211a427882ff12a62684bee8799114a20a411f852f31a1070e271802501e207840e38271065606ec63281c309c6009407881e1038e09c419581bb043a0bec2558c768657070c19581c3038e03c42348291120e5064572432b935e26c44ac89a9270a1b8c0e3821d01e211a46b3819905f629ac552822f026a12ac57342ff81e21a7c01286691df634e211fc7091185071e10e81c703ba12ac0e181e781e21a7c234993f03ce03c42349981097626bc4d8895909e226a49c289a729121b8c683961b03320e1c1c286670466085c35b825b0ba604646bc41e7935e26c44ac80f108d213c429586ad05f631120e1c21d095606fe012914101e211a40f084eb129e25444a98945270a26849f28d7f1a722afc561821f27ea0664a2782ff2ab207b4b1d81e7045e521437681bf038620e4423883d005a12246d9832906564f644ce879b1b49071e078821d08d2067ccc084ab18bd067e07880251ad65044261841d1a7106460c8819f1ada03c4c048cfc833f1ffc0c8c0251b8603c401281c71a71045e047820a81e3198c10c87210caa1d0432183ad135e26ac4b689a925fa4e144d3931d0dc61a5c0788525004a138c2638561047e27e43338107033e027c08b98d5141e4f2c068818b02de584cc4087110321045e39081171a0d067e33183ad098e) (q (ReplayFast.packedGroup 6 0x208c05c860707960d4c2e58f6d1dda0e5479c45cb916222b44088823104e02e430383cb06c20d4c2e587050d4e15fc34286830cee01bc78e82c907370e541cd8f2085933b9c1648ee48c0f0f0425c46038f42009461146018b36187a2ffc02517b9172e3d08d8a817302e46d642e185c20d141a190188ab7486c7ef834f22d50b868da83471f7d02e64138823102222c41e0836706a60d8405c855b05c223d459142e1a0de41a47c1903f026e0b84576455b8676156c4748b228ab70e54591855b20ce04dc7bf455b8ab640e41708cba8ab7156c09b8f7505c21d4432387d681730d841a9836707820cec4138823103a204438580250b9602e490c916b05c223ba05cc5ff017223d430091ad25421954807460180b218047df901500620b842ad8e690fad180605c802d0c0e236446389870c024a9c8d987570b361ee43ec46018ab61954301859b236917fe83790691f0640fc05b81370ca9172e012882710462074408870b0b960e5401288271046207438585ff0c02198c7ba8f7f05c22bda331c02d016e038446a88d9121a231c4c3866320da40ec3ab975c8cc71f5c2ad903d0b36180a300cf7d2072419c05b86548bff208c40e85ff026e3dd47bf8f8105c21d2c3bb8fba8bff009441388232072419c1708bdc8b9723a433188f70b9617fc7d88fdb05c2156c47345ff805a181c46c89870c0217fc2ad859b242d23de8b3920f016a3f62331d04f209a412c7bb859b0cc523d60988129201d23be90d90511fbe484c476916a91d323a47ec81311eed23a609481372095239e57792e715e5237639587350ff117a62f485f50bd6361228fc0330a3d23369688270816b02d432a48c9aca205d2461c18507d522f602080fb112a14c4b5848b983ae298244ac0172c21220e00883ea8bd336242f48d9090cf19ec1084855828e01a4127983e8fbf1e44ca941a7801a069a3edc33b06691c7e3ed871f0fbd211e0ac9678908b26b402d8e68905b012c63581b1150d0d6606083592c111ffe34a8a508fef0d8cb0447f5867603ea3e9c6c51f591f2ebb488cc8f93016c04047ab85424ce439696388f371b14ace477983a2096a3b9c77100a60a941dd8dd28c870034321474180d21e0a390c2b70572005cbbf40e3816a04a4071471196a201dc61141f3840a07cc34446f5a6ba1de49ad46ed8dda0eac1d38ad486d71bdc1b546ed97a20ea456c46b7aa22096a359c72b10051ab696b844081d727645ed40e781ce000c0754067818e047403389c4810300b40404087981e303460880871131019e033811c8d1f1f241aac3552bf1198e3a58a330c3e2724001934701cd195601897510fad191e489894d1cc9190e39582ba83530b240d4969f2c0118e601c81390b32579c075461f81d64d24bad40e38e96167c071460f8ed255ba303c0b5025203822e9cd4f055632e22d0d85d1b3115262a48c0509922fda2b0cc170abb12fc6054549897e130c5fa45418a8204240878b1e8a832ba40868c788a7330ac61185e9186114ae5df8bbd0a362f0a294cc2b0a36308a292d36f0db1139eb448c16895b22dc3e54467869a41da228c0d901be2cb221ed10722320cfc7d7441980164522207ccab15660cf456443b7801641fa085c04900862602032c065004a042c0f38dcb0ab9079e032810b1a720cec45884b8821701940f38dcb021509061a68fa08217042c1db81e780ca09040f343d786922c121dec4132672013c105438584c64eaa198c72f2785073e0e792c686470a2c231840e85ff1a94a6c8cd302f90bae30585872cea50e2147cfbd07fa3fda11ecf971f5e1e041fe84931f3d08760c196e883db009406c80df1639042e03281ed021608745d941d381de4b1c0e781d30fa908760128d99115e34e40128d990432019419d8dc30dde210c10e823d166e0a3c37e8857034639f4a3e8db31326263447d89f1046e224c06887d1069e63441e494d92dfd0a3e3528d391b86210c0128d9900ca0cec1e4828f1b6639fc3e98da513e2268417f428f804a36643528d391b86210c3778ac100ca0cec51586f7110e369417582ff13b64e1411b818b051e195c5438f2f0e6e2fec666828b08c61e84281919485ff1a6cc5e95b3199a64ac6b542eb8c46210c068898131d601cc666828b08c662f43d089db13c24e8448e8893069a0baa11ec8430dde2b1456080251b32086406c98c328861acc47a88fb0dfa35fc4d089f50c6e1a943e98893112a36cc3e8800b10f21bdc44382791b4a1a6cc5e95b3199a35ac23a81d51fea3bfc268808f09261264014843f0b16477a10ecd391b86210c3778ac5158200946cc821900ca0cec1349443166e1bf406c98c30d6623c447a88fb1afe52244d089f50fa6224c44a8db30fa21ad443c86f704f2369434d98bd2b6633346b58475078a134410e81f7047909e64438f9c847b221c37b86371a72370c4218ac515821a6cc5e95b3199a35ac71782b126660424a1c95391b7107b60f683851a7107b6032810b004a36646498bb32f6a35fc0f686fd03464e744578dc283db01940858bb3004a36646498ac515820cec352823d03da2b0456286a5047a35ac22697b51afe0f3c12f81d106460cc426484831292268449e92cb0832139c5f693cd08ea47ca11ec25f03a24fca085c8b104810196032810b047a33b466d829d20f908f611e82791162) (ReplayFast.packedGroup 6 0x4fbc33a84a719b634ec67e8a71286e07ac53e94d50dfa062c5028d28831b4fb44d593e5134226a49d089a7128a24e434c86e31a7633f46838a7314de21fc10f84c9034253d496d8897091221f40c6819707aa1d4c1944099a7da26a49c282630dc64ee410b93f704c65a7408384d5276e0e149f689a92742269ca4486990226078c1e488af1a76341c6978a712bfe19840d094f50b1e034437e818b1072026432e8d1f0a5e161469446859706098c08983c9115e1b8c11888ff0d0a134c5da8b8d143a2eaca6a869731fa4e043484685915e2ed45c989351719044e30b89010d0a075c089490182324ed468148ff84622e0c1e48263115e1b8c1c296d7176a2e4c50e8bab0b1e1a5ca1f92f30d2123ee0128d132b4a354247cc0251a260bec6ba48f7a7da26ac9f286992b4a0becc048d4291eb00946ba48f3804a366a478c10d0be61b8c06c83a52e2123be4d497de89731b8425c488b8a2e222a43dca9f10f510ce1a6843291d3627c5c246e98d561ba23cdc2630f3506ae1a681aa85530e8415446138dfa184a307c5b90c1d239ecb78a688487090c0d8422b8e5a368a010c021045522b673d977091270e847a0408b811653c205fc0bf0bc1223609b89429117221c5f4487b910e3e9229ec63d0a7920fe16a8ef69077010c73b4215911a08523eec403160510ce41d84328faf09745ea47438e8632b21c6c67d07190b4e16082d28f37135471147958b3e1f7238dc2c71e4d0aa61548a088e33115c7a8413d952a04f22afc55f13551c5e00591328e2b17d458d4711964617e46c746ff8b0e182c9ac96910fa91bc615d843a8ddf1fcc07b86230f351b9e6a7802517fd06fe0df8bc88b6f16dc1cb46a98c322eea353c02518151a8603788b28d3f200c414469b8a0e376225ac33b09691876c03971b185618746114691b00e5c6c5d4861d1745026631480988cc31a34330466398fa00945e2458f84c6163a330c19b034118ae9da823128390686cbb96468177087c43f86ff11d660bcbfc89a7135205e498e89450c5606840c995db09124b6c05d8c750392524a32ad0a72476190492046478d1a5d4a31ac2ab18cd18c68aa91db069e3f22277cfd11fce0e2c7e244598dc213ba1f4c4c9043e21fc4d389a9128a4e8496d887d277a225c1ea8a1086530ca4a57863508b227a41f4462b8c621b9c4b446258bf617e46c145ad899a4ef411085ac8c3308ecc8945cb8dde23ccbef44c3b0662a0225cd5c12fbd11a6005898f1bca0de48994453afbe29f44d441c390c6070a206c1ed19c10f869a8883e84ff34a45d4829d190d09861108c0480df22c4037807304fe009413083e117922ab45a88469038218643ca43e184c209fc01288ad187a1894037942f28b259dc6018c3708a6130c34888412c6a2a44206851907460e9c5f18bdd29f2027c05198fb3029098613f8025115a30f42e5827f004a2b8c4568c3d0c4a22c403784b917e6210c1f08261298e532425d8c0307561034348869b186e576461143e1804a22b461e8bf31086117c1138ae300e61c145a88a4926ca30dc60186a10de24d2c9d59351302e1c641dd83e08c4b22c445684b28c334f944a994248c2731ec0128bc28c1b2ba40128ad28c0f1f542e0460383762d6220ec41d0469156e10c8c7085c30b842ad45f7885e448c20390d28abb44347d181351e0d142e7828fa10252409a274cf0515363e82262cbf107262d3a248d5ed0db11076b4c88f087d3218ca6f43d9893613a2135c0250ab9071e1f484a480df01bc13f40c9900a1772037c02500de22c445687050bee180c35495cf083a13145e488d303a20f64abe84b309722fcc967818b088e56f4a6482271086123424896772f0a30dc31b826b263e1bc436c81c70c4a184c40d80c90b220dd439e850a8c0717dc012806f116222b45a886030c4a18ac61193fd15c5180e20e802516a211a42628bc9263e30dc25993ab2cee63ecb1a45ffa286446409d8f0e8bef22b42ff8261004a17da2ffc603017222b4458806f0e321c5c38a85ff04ca009438284b3044e2b8c303935107c30eac0128bf3108611a434f84f107c225444a98669274226849f294830f2a224c330818b31f61c443e8879910e218dcb58882911165eca303c02517e6210c57184690d3e11ecb3b8c0307c257f49b283b3186e1c4409a812f02762f747b387b10af64174b6f8ffe8c0722b420e45ff804a22b42fbc41d0b972f24a3a8bf2883b009461e439b826604e476a4287826e3de2037c06f04ff22c4456870b03ce305a03cc2871db501be45888ad0c0e22b445883a100de11a401284f112a626849f284b907762f745718c3d2c3252340c58669160e585c41c9309186d01be0378827104622c4456807901721aa40e882610e36084c362827f096612e426b887a80f3048430684b9077610740128bdd15c6308c469860300f217da143c2871e6901be03783bb1b590b260128c02817300945a8406f8b96009445688b11022208c41380b90c0e0e6c38b806f17ba0f2c1b382c88bef17dc7b142c9804a180c7b18eed1dbe04b4571406f804a181c3828bdd0afe19dc3418685079601bc1a9836105910e6e2ff86070736180c785439ba63e1c142bd86a70afe186434286830cee560c1cd461f804a2b8a1cdc3cb00de0d4c164cf1d07360b2477645cb916232ec45688b11022)))) (q (q (ReplayFast.packedGroup 6 0x62c28c955286472c8c11bc22703a209749da8723258e290495f861482db1b8c6994143993a5fba089c21f01361b8c0128113028608dc0b689fd135e3e644d48a93270a5fa4b58416d846e050c04d87090132044c14a816d043e3e6446942958d5621ec30d86f70a464f6444585bf2ce6520413a425f813653120e1d3e30f09050e04c82370d4a009404d816d0dc626bc4d49385150a33844d589a103861a5c10f81d12fb6050c689966b27963e6411a88f30316363c06886f90fe2196432b956d10721464ad988731a96111cab594b08387009404d816d0dc626bc4d49385150a33844d5896d1342026411b86a5043e097c2fd81c32cd64f2c7cc82350316034447986f90fe2196432b88390a324fe414a956d296a621c6594295831632ec6c9888f310d097e012809b1b1508de08981c3135e26a497e821f28fa38d20e1c09b065505b6012809b02262c8a0a1c0251b15044e10f809b01320744371802504ba1a5c0a1811328a6070c0c5806d152e05b4549980713524e1411b95972ba105b6a29806d14ca062c050825d2c665a549ec826d14b61e6441c8ce12f7a58c4191406da8a606b405095491e22074412e91cb0d4a4ed403641138132050c35286370d2e097404d81d10e120094089816d04be006c39d8283050a29945478a93152e1534c038689134e26ac42f94891342159452d83c70b9d097e04c814304ba044c0f18a4302da11fc04d86e3004a136c0f18a4304ba07449da92c7088e1a9431b86970e121c2c523842108560a5c34481fd0a76185452086c51b1e17a438689ab1b1632ec3d0887682db026412e811302861a9431b847f0136074438486e3004a05b400d873b14ca2a3c54b854d2e361a244d5885f1342159452d809f04da12ba0b6c0990286097408981e31486188c0e893b5258e1a9434b821f08fe026c371802509b6108414b818b03fa185408a816d01a208dc9c289a90e1a362c2f78d928287026412e809b03a2097ca2981c30316050c0128d97004a0a54689946329fd0a560128d8e84bf050c04d819101320974089809b004a363c34b86e30e1600942f4870d2ffa26a20a1c47f01322de404d84ae80db290c0a1825914c610a403642598052248452a423384ba36820e1c11921b1026e4578295115e1b8c04d809904b2087c4d789a9270a08cc0c589ab13421a5c23a84470386097c0e8832d01e259ac59c98c30dfa597c6778f990d4a21cc1df806d10724f7466194ad1ab50cb64d789ab134226a49c28697043e1b8ccbc8b0b10ea3e64542832d1a7629cc5378ca30f3a0fa212cc8af04b20a5604d80992f6a0a5212cc21f0132097c0e886e3135e26a49c282330316083c35286fd034608c6c728d3a8387026c04c97b5115e0a5404c81c308ea026c45789af134e24e419684c90462333c69d83cf0e3108c64d789ab1342070c2238697013622bc04c832d10c621cc93884f304b1070e04c809b115e5ed40e18231052b341c6a283dd1b01070e04c8127013e070a118c099013622bcaa4825f046207449da89af065a0a54b3598e514e24b1c37e432d99fa59ac6b642598d4a18dc12f8113046211d40e887092e1e096452186c5022a1cec3a2985710d605f434485670a9a5a5412241c3915e026412f820b03a2084c35286fd03165ed40e185691632594c4c689f129ea2ce20e1c09904be074410582130d4a026c37e818b26025ed41ea832d273a070a1eacd4507aa087c9ce898119f6034473743d59a8a4e7467d8d552ff6356a0e1c1c31a0d0cb60e18d3a852b26ac4d08ccf2b26369a148c00d0032090a036c7092ec2107c0364217916e1b6204dc09904be4ee40e884d504b24edc23899310dc622bc14886fd257a26a49c2853304be074426a93732d1a11c4c9897b50fd2062c107809b0ffa60720cbc25f09aa5a34238993103a218ac3cd85330416012402783c32f4902660cb832d11d2085c14a81990e160264012827708f641ec2988461036a1a6437193ed05f659ecb0d8aa513562c3c69e81bd0cd201cc03b89a110ea5ebc6a387992d9a047a196c1970e16026413b8295275623e214ac025032e2e7210bc32b032f22bc0cb93ed13524e1410b8295065a34ec0cc889f094e33ba196c29501322ce214ac1973012085c14a8d2908a60cb214ac19727da26a497e8217052a50dc37e8a7114ea089c3358d2f11e20cb62538cda86531ee4992832c852b065c04c98091615085e0cb82171a4a360210bc1970132085cc0493ed13524e849c286990dc6341cb028cf503422a14b1794f50dfa34a40c58cdb01a220e437b85530cba1fccab68d1f0a322abc697421796320bec58541eb8c6e1dea0cbc8af1706065c5da83dd1719065e5c18197044e02649a8810715a22ed414a89af28a2210c37e89a713521ae435a88790d3a18dca448f9903162ea437b96b128722e8ca9c8baa832f2e4c4578b832cd62ed20c6d2ff0df903c60d186e327364f2a04cc18d013203c434c93ed13564f9447d418d81321c24371802501e24fb44d389a929124bf40c6822726a2041c08c832b0332065c4448d932c1e1654bfa86671b2e20e4a838e871b1e160c9ec97291b15065e01298091b350636078809911f103c6078809984c61a140c6809927de06f4b074099813222bc47b418d8d0a02649f689ab27ca26a497e82630226078c457818d09a6) (q (ReplayFast.packedGroup 6 0x5de443484cc89231bdc26899310c6e0ab40ea86a5077a5f9ca7b8f9b092209e4b6293d8892313440ea8f9b2b5e083cc9882ad2a2e5fcc6ab867f10d210ecaa7844f0f02128c25084908ac7142464f800b1155154e2848c9f1ba10f961f28f9b094a154634089188a8b14fca429451189914eeb6c8a148a67536429186c30d8a14bc32d853114ae4ad40c198ba8a5f606cc06965b2c721292291d4d9198d1456231982089ab124c3ef843a853b314466a829d16e1133e566980915f1133615684b70a0e327c0e28dd10f7a132e2d58dd889930304aa744c38d321a545a244ada96e11020b6cce902da2bfa078c21919b603c45ba44a790820b3e6118abd185508c60398230859b0744ad542c3a3aa48bc16182cd059e466c7ac92e52501115e22b846317c9122610c890729d62dda242d6bd2d7e076421f446d9342299a229c06517dd10b637b817c883735b464a84cf083510ae5a8956917e5107e008802703061ab220dcbb5120e325209ecc0b16a259945f9410d88ca5a0c09e4109821204345e0440d947e035c56243e997e6026469c43d58d4a4b4cb6a980102f90efe0328ade855b22bc15643a997e2031469b439f895a0ce2195c0a514a639e41054323811e2eb20c4c1ad0311007628a851703c600742f2421b9806086c60542318462302a174c06518750ab645884a7055a01cc03242ad855a30f41188c3a855b129c60580731afd03ae156807301d50a565ee8245818a333211ac88321ed08c6b358bf2843724d45f941e9a3d248cc1ca905483970aac5dc41c99092106a0dec1211ad1066e39783ee83270ae415b873700320fba0c6c5510bf217d4593417998060f745f9414396ba31bcb3f8c64827f2f341ee8bda827b026409e869901321b8c38789ab134204f40cc961b2cf619a453f8c6c827b086c5ad4113899e33f2069c3e52fc502ee9c288ee80e702ec0c68113017604fc09e81430d2e066c03981792cda034c5844073827e02ec0898143027a066c1228073099659b40e5819280e704f4134813f048a02ec08981430336035c37186970d4a355426685f50ffe544c38681bd031626ac500820d12da32a403987a10ac5066e693966d1ab5050e089821f017604fc34b8db50336050c59c419b817604fc08986e31b6a1a5c09e80d703920bdc9c28da713524eb20bcd525162504f608980bb0279044e6c080bb822602ec04c966b18c9044e11880bb8176078408980d70c7e02640cd97df2cd660cc38e81788337035c0f0863f08222a0a05dc0bb022602640f440bb8822044c34b966b099a02ea089c0d703361a9410c813f013208d4bef8295134e26a44d593851342044c1ee853f03160ba40b68b0c85d3210c1228d3f317a3cbc4ec423581ae066c352813f08e25f7c4d493850a7e35dc11a818b04d250ea14acd0107ba350211ac16d1631068698b933f015608420c9c7ff1a3904fe0c98d810326068409f80d70dee0a5410c86e3135e51442e589a71352505c66f93851af21fcc7dc8234852b341c0c9c1930341097e86983f721a907a6b3598330e3a07a20d0c099034231da0c9cb7f027f04fc6c0825f027e064c58c8697305e26ac4d089a9270a269c10c8295022663f46a2429584d2035c238990284bf08c409fc0d703261a9434b86e3034260bc09f89a713524c749c29579167235b40e4c26908e25fa4a1d41a18132325406b81930d4a1a5c09f4193834236040d08193172606860d093ed134e4c74af281a105f6097a0d0cbb50d2e035c31f81a1098660ba0d0c09916b9066e5c98193b012341a09fc1a11d0a5fe209ed917176903c635d93ec81af22bc06240ab803202aa062c6fd25fe0312069c1092782227426788db120617ec2f98d27124634746968cd71a1e066c65040c59a761bf434686e301e21c3c12f89a7263a031406993c119f9034e34686e30e1e26a49c2821901ae26c446f89ab13420784012841114de29cc08492f11082548ca8e818b03262c1c33481c910de04f4651846d3102250468f88b50bf625dc069813e83371fec1cf413d87521e7c3d082e90279063604c8c94818b1bf434680f1031a4af40cd8295170226a49c280c5094e2db214ac18d0dfa1a3407892bd0336269c98e85451725066e4d593e513524e144d3931d0432066c0e0952732d261d20c6c0990dfa2d546318a4e81e322bc07886fd0ad24e6458580f1831a1bf414a92bd134e4c7410c80f1257633f2078c8af07921bf414a92bd13524e1410c80f10dc60c8c13481d5094e11c429f823503160344797959f1bf6327c6ec8cda864762a49788d3a852b1bf404c88af18c64e6412fc09918c9044e98e842c81e303c437e8231115e0864089856d1a0d08c604c8c7681e322bc37e80f1046107a64838b768177241c5da8a1b143e02ea089d2ff1a09036e20190728133009404c809b077e044c06d8baf044e1a9431b81d10e122a8c550825f1a2619ac34b89af11123a1c6c78711135226ac2c6832b134220e4428884f2b661d1c6798d5081b70c8c0938113044e02641df86a501361c240128aa104be364c4d786f911123a1c2f989a71352160ca448973090a362c14a8d8f01b607a428c865703161cca191c1e3022602641df809b004a2a8419143bf813600946cb92ff1a25044e089809b11e90cb60d195148657009419584ab08190cae3528659222e) (ReplayFast.packedGroup 6 0x3fd4156801d005239cc40d8805089e11443de992d0e66292c0c640af81ae142435282ad138611c424881010941026e1568891013603145f180af01361bf444880c501760e140cb813c817703c404d80ba82db18a429440bb8dfa224405d40f1813603c444886fd018a21043708bc90b5a302a078c0af05ee09a4238809b0dfa224406282ad09a2215c42082cf0c4603c4c958f2f31d60874c0e40f197e62f741de980a815f224405780d301361bf405dc0c50175034e15697b5096d02be1568891013603145f1809b0dfa224406280af01774af44d492fd085502be057809b0dfa22440628857108227340c59881257a26a497e95b1134e1a3422c8ae31792308c29494170bf630c4304859c815f11c404d86fd1122031442b850710822b8c5ee8bf308c60ebc917409b91220ab4069809b00e62f84b358bde813702bc069809b055a02ec43280f117c502ee06982ad17c602bc23780d30136134415680bb01e326bc4d493850a8a03c466d819916a502be069809b055a325c05794d91386104c99c8b3f2dd65c34990865d0d4a1a8c02586f70a2a2f8c14e816d0792140c933850922160b9c782416d8e1609bc31984ce81370ab404d8be2817707547cd86a5112205b405d96c0815f141c26880af0a060ab40698c9717c6076428a86e50a120ab464b994b221620241c3912e83b30ab40ea86a504d20762057c2ad01a62f8c28180d3055a325c38581ef135e09bc28a84cf1352652c86a910b270a208416c854522523c140c585f9015e5ac414e41ef81a6142435281d5055a076610780bb831602ec2a24109905a0402069c89104622a2428482ad0212536406983c508de134444881d903de14cc3398675303a171c1f1980d1aba0bcc29d86f70f7a158c40d88c883b3134423782ad0d4a64ac17f84b92b5d0426284810903b2034c1e2846f09a22244156812508d20cd6c1599311d02282c6e88e730936124c2ef944d303a57b419a8a6303be1cb4c0d892b1af511a6c1599311036201440a8db7062e0c7c159809701464ccc26183e50fa21b84266964701a20d7476389a9149625cc9d08897185614e42d14125824a09d67408a0b1ba2126c249981d04e9049640d8805102a177418b831f05661322084c50909a2034c23781d51f361a94c9581d932620f141568109024a0754352820f035e0c8c7fa889129ee39cc01441098d4a56bcb0e81d5019a64c4448881b100a5b142ee844f2f1e05f4360810115c61ef4c9685e1021240947b981392055076628481d883bf18dc37b80f5315907660ef80d3078a11bc2688891055a0764091c1ef09a20f14091846883df536424c849b092614bcc0e865b0a624ad419a4123855a5364268846f078a206cc029651100a20542ee800f008a0c740ba82b303de1ef437b812307c9076631b889103b23a045058dd10932126c24980c1289a607419a82750e5a606c10a8a630dee4f846bd41d9b262224440d8805102a177418b831f05620acc264809701464ccc1f284f52bbe13349f0865b0d160764b2344cd9bb264b40b843e5b26218dc37b87eb0fc6113c98683e4899313243de84930f8607bca26981d0ff2619c44a44c9b26218dc37b87eb0fc622f4227930d1bb215447cd41df8a121344069846f03aa1a94c9583c5055a083cad781df05fe12e66ae86f70876124c3de41df8316077c13fca0b099237420efc7d12fbe359425c40d38a06034a0ecc9a914fa09fa069c50901a60f2426882ad03be224426880d3099a07641e482ad09aa07145ee84cb1ba2652c2498ec1104210ec54e817289ab2054ca58bdc899b076406983c909a222441568269077a11ac6e881d50d4a0ef44e08ff50c6e201440a8db7099a237415d82d317b913367cd99310faa113c701886917ba396463441d98a12034c1e484d1055a07640efc9c326725bac14f981d326a242a0ecc1df01a6076426883c932620ab4265971509aa13346e88493018210ec4ad92d689ab077c06981d9055a13442658f13079213346e88553092621a437844cd912215a2265c4d107920ab4505869b1036124c0b88485953a10ea0efc0d303b20ab40ea86a5077a083c0c581de88d71a94ad781d50c6e124c64f843b0cfe29620efc89103be0344b13822e83bf13441e482ad14161a6c46e881b092605c43da843a83b313441e48891055a1bdc2358521038b13441e4863703b219bc3398675303a071464f8553092e132a0ecc6f70c461344c988637055a283426686810d0e077c0ec84850faa606cb3989190d35133650686f70c460f2426899310c6e0ab47cd8871021606c4ca18183087e19fc4348d19089e0dac6e884d5105111ae31199311122075435291cb1fea27041de94f700521f540b880c71bb1034e28480d308d61594266446b8e1609bc5ee8ae316a211ac1d7992e8acb1424448849081a70ab438580d302021594137850709a2224415687bd092660744e18a0b0ad32054ca58a288acb034c28484cd855a1a944e181011122128628395af03aa083c26882ad0f7a282c24987c31036513421d87f930ce52da069c5090dee134444882ad0922128433a868713861214c0d80d310e25b14298954f066a1e02250c8910a0e13447cd84910dee18dc00e84a1303a10ec21f887110d218ba250c4d11f3664c4249849709423744251c29f1215128615696eb089e))) (q (ReplayFast.packedGroup 6 0x39741a08e46870b395472b86d885cf0ab417343839c8a0f6c6ef436986920d3c92083fd24450a3e1af828f07fa0d2c7f1435fa0360d2c7f74023855a008c090433590b2224c73183d7200e0ff47db4333a30a46bc1fc919285cf372c09042d9995e3caa169d1b9069a3f0a167c7f102410ade1428aa1004a28ea142c5090a0e0ab4090828505023744281850705020a0c40a831705a62972148c6530b7d09be255812083c70054142960681930a0c06482b68037006c04480fb0415063e23a809f1366032613482ad08ea0f0c797809f01f6032487997f70b6903ee00a80170521032618e99010629008e6e584b6802b008c4518014804f09cc3c0401585b2008c37c8513002a009c0c78d9c80470b3c55182ad05b2078c2898015004609bcb8a80fb0dee182c064897a84df0b640f185130a2e0b9c37b826e85cf0ab400a873f0e621fe46e9829d8a0e0a7216cc2cf05b222c455142d9881a2a8c167c025147d0ad62cf8dae8567103c92683ff24710a7615681210a12282a13ac6dd0d261174a3b870e84df18242df424da2de45f41ff90888463212c55e422f89ba238c88641ef86be53ba0eccd731ade146c6b841c58b121f042de41c398ee131c6ba4189897a0f3c0c484ea83431a5c25e9407079e06264a78957128a4f3c0c4870e824304845f181e717c600946708099034231344578be3004a338400e8099189e0f7467741a197c60094670801d19ba50345f1412182422f8a0c6c6df2dcd062635886af090d0516aaa852680ef01dc5cb85fb0abd048601290dc8203253c4ab9489279e197a062c0c5028a0404090818d08e612ac2a1873b0e721cdc39a8188831b04840a28543018a1cec39c87370e6a063462d8189056602943d4831a831361c40c4418d895604020c4c6e9079504862548101828a062417b801d08e20ab431b86a503aa539c36586c70e0a1c240628cf30e761cd406d86f910f60ccc0908ecd0202033c0c68657042250ec2b784fb1d7e0efc700812d1bdd0636434873b0e721cdc0ea81ad307a5d2a0c4c1450a861cdc39c87350e7661c437486370d4a0754a738cf30e12137c09097451c025d542a04145838a06340a280c5079601bc0c481c5031a0514352863703aa33cc39b84ab307a0fc432c80ab29d2068413984210cc906260e2818d028a0314352863703aa33cc434873b0e72036c0e184f7088a1c2436386cb056a04840c483cb00520d9c1a980ce838707140c68145018a0f2c0e280c50d4a18dc0ea88690e761ce439580db0df212ac1b3836909be1c24344854b1146209c32c817d035a070c9fd41c5831a051406288690e6e036c0ea86a508e2076427d81c51dfe12b451341d988e206340a280c50d4a21a42869516838b13ecb578a26831b0314434873703aa11cc15980cd0882063427d96af2875063606283bb0319065e9d583f0831b11cc43481d505661104066848b095d051637c80c50e56036c45188a50cb205f40d693fb10d21cec39c88111046291401482b50f2d04f6434873708861104245983c8217310c0128bb6818b1a9431b81d510d21cec39c872b01b61be4062847108e60f5408594e70d12152c451865902fa06b49fd80290b161cec39c86f90c6e226c45292b70db24ccc0658375095d042e45186f9018a11cc1ea847101b619644d281ad03fa22943ba84110216387c7108dc91c7a3a043ad8a7a82470d6cafc410b8e761ce43c882b50852108c0148123021648d41ce410b8d961b241ba84a5095d0316434873b0e72036c0ea86a50df218dc06287930f220ad4159878b0e120f5474988a30cb206b401488a50216048e06080bd1bf9042e08581230956137c1c14123895e332464b410b855a372c64b40c590d2075422187370882122cc1e80c481e303c409581331ffd03c682e81391ef5037e04c806481b706bc062c8a30cb102ee6f39774815f589cc6b409b8566609a04bc0db20f50076457801c80e70ff486a401d803a01cc05d401d915e0ab404b94d9015e11bc04d801d070a031467784d1027a14cc345981d187a0f8cc0686e31a7614ec38786f713522ed49c281990a7e08bc06f8c84812f142404d80af08de031409e801d078660ac2689931055a33bc19a881b100a205469d8db7063e0c5c04b82b3099a4ccc1f2963727c213d47a487dd21aa101483940af803a0f24281809b018a0ab4677813d015e4ce4b7589c3009619cc33a850901e102be04d80c5027a02bc00e82ad19de14242689931055a652c26581c510422054b8a8f131d8e39cc6e880290926121403e40c5803a134404d870b08e209a417b993102462194c958f2f018a1bf41d4981d179628dc61083e304865fec0858c28824700741e4801d0136048c1568cef08e209a41de84d10996075431b86a508d63bfcbbc8dd1028a201452c8d68827b031437e81b510ae1312092d6eb094502be0578bda8247031461e401d915e007405dc09b1879007604d82ad049a22bc00e850701321c2c13780d709a20ab405d846f0246049205dc50301321c2c13780d709a2026c15680af0176270c08496eb0ce619d4078cc9f121502eeca5881504e902be04c8ca1189264a45b4401d81360ab412688af015e14241e280d70d4a11c426882ad2b5e007425c8522803b035c238943b035e062c1e284d10d4a0c8cb0e81d5019a026c04c8f9b3262) (q (ReplayFast.packedGroup 6 0xcecaf6453b8676596a29cc33b1c5d14ceaa581208a5f1fb4090423f847e0482296c33b2ecd14a619d953a8a4b0cec9934523867656d2290c33b2dd5146e19d965c8a2f0cec9f0451586763d92289c33b26d9143619d933689f70cec99a44f786764c8a279c33b26d1135619d930e899f0cec95a437186e204821b2c36502410a6614c8120899b0cec6e9436186c204821b6c36d02410d6e1ad812086c70d8c090436786ce04821abc35702410d4e1a98120865f0cbc09042a186760a82151c33b0545132e19d933887970cec1e543c1878204821ddc3bb024113263f98120898b0cec3fc433786760cda1bac375024112de19d84b687730ee409040ed81da0482079c0f3024103de07b8120894f553c1f98bcb0dee4ada244c15b26c111c660483cf17fd09fe156827f0241115e00590de858f0b1c8af916d07f245821b4c3f921c50a3e2848dd083bf0da414740ad88c202b200ac01503bd0b3600a82cc852f005414b40f9802a03e212cc01504b108de00a82368837005437f42eb802a0baa206c0150d6d09e600a827880eb005403a4021802a00821eec0150fa9022e00a808a8787005452143bd802a24921d6c0150fad0ea600a96aa86bf00545a04295802a5442142c0150a5909a600a86d684cf0054c384245802a2a62121c0150f5d08fe00a97d28437005496b41e7802a5eb20e9c0152ab5073e00a9718831f00544424179802a53520a1c0152839044e00a89d6820700543f240eb802a1d1a014c0150051025604a88b11b8630f404c8023003a106a04ac8b105d2008c04a801d171a0f745c14095812a0054011801d0dc21a5c15b982301d62f246018bf30436098cc7e84d304ce278ca6a8c3107924f3c30e40eb8132050a04ac023003a1b84b5389a7263a05e4c0481130911008e01180952df60074174409580460f0c0c74089a4722ae41fc924c804722c44578023052a0a1400a8269012a022428181d28113005404a86f7110e1a9431188b1115e0f240118269130205c4044810308e207f49ee823f2ce60a5c07593332f9a078c27984a4820709a404a89810112188c1e48171110e0ab409081031bb2005406381cf03c5025604a88af0dfa09a41e482ad1cfe22c4011824517b6129c5ec40958a060f240f38095020709a415683bc812b09a415681211ce6282c081936d0129079e281826907920ab473f86a5115e079c04a95df0cb60ab419896c483cf0ab4457833106be079c958824283cf22bc00e81e68487005428186a5056e06b4bd688af1162008c07584f9002a1a9413489c1056e06bc99983c9055a39fcaef81ad048622bc19888dd09ea21ac40d880502fa2e9c35e86c10d8620ec252854d03c61782081c2ad024239cc0818a0a86bf008c5ee42f78cda19ec109428b802a056c07a83ac824b0ab4505812081930054303407d86be5bfa011c8af055a12dc011801d08e20bdc0ea88b1115e0b0413482ad024213441de8f9b00ca2fbc61c8c1f05161e842318843232a4d9c8cd4023855a13142668023017a54ac9b685030129008e00a81250792008c26284f9055a048420682c1115e13341348e7f0192132c2678ec70ba20fbc0ab8f13056e132403e845726661ecc25287610d8648e40be83a888af005420681250046131427c84cd058203242658789055a0f2445782691cfe3b1c2e883ef0f0e3c4c15b807d02e64ccc28184a51c7e115c361883b0d4a52d2267c8dd326d03261568f13019113361e482c104d2188c26781732ec20f2426784c5024a10344d18015056e22bc1348503099a074c42b44cb8792132a267c2c10792103404484c50142032409284cb099e1ecc3b084cc899f0f24092840d0112131406484cb115e5714266c015056e22bc1e48269055a0484281881503a60ea491c44cb8a0620ba262c125081a1312243c2ad090d049620683c9058209a4156812502411326410815d1345103600a82b7115e0f241608269055a140c1de801b08ae13244178821081a05c40ba80c7039e5072206c01503a61032264c2ad05821c8222bc85701ae115c1d482c1240e399c16143a98dfa21241d444c5855a048413483c91bb1130e0d881b500a2445a25ec273012f025c25e84011d1912f6898840721a9097e25e88a104bd12f683c907b07ea41ca04bc09721050cb60378025097a32e465b832d196112f603780251972009422497ab188512e60be88e8895f0df492544ad86fa4a1a255c4a91c9a3aec1fe8e9a895312a45bd8e5e89530fd42018ea889471424156869b02411286250900707fa3fc2250c3f508063fe2248ce912622384206bc0d700c90ea603786fd10820ea2243cdd9024111d67958c731c060fd41fb8474890b08e429242c7858e480c1fa91f6858f100c1fe91f2806300c4163884488ef140c23b4475a10e0cfc7c4446f8a6a11ac1a0834710b50906120910a88d30ffc898443388d211ac1fb8433213111ae6788fd288d333641a0834707ee3f8a22cc4590a69113e29a845107ee113a215c42b08d249241ff928488d310ac20283f724bd116622883f92482406c19f921c88a3488c7fb833f23e9113e66c909e8857432c85883f92171104e0328bc4881b24ac760820a87cb101491c435f86be0d3c920834906bd0f6e201840721710ebe1d7908687af0e748b643afa1260d1c7c4439da36e0d1c7e043879c86) (ReplayFast.packedGroup 6 0x5d1a126c24d08b6428c1fe90a888b70fec724445388b6114a0cbc0c32d1a065c1f7432d85460cb42e645d58bee5e34841435586aa17340128c4311fa32922e6cbb7019a2f422cacf171dea101c7ac4587847212aa039d13100e6446a2c1c833307900e601c82ad15fa19044b388d901d200942248d948adb450c894840321b5159624a818707d5143603784c889ff122c26e4401880242448d784052325100620090c9080642da200c401080e49f2276c8e309ba4a2c85f8407233913260fc8270898349441fe928e88b7116c8d283ff2301116e20383fb24a9114e856908f07fa4302206c40d235e46141ff9090881b103492d83fb219104ae8888fa7025640aa217d28b233a0ff4927440d87fa101c85743858db20e1475183fd1d9d0ede367950509490e9e6af85f90e290d6660880cd17810d560378c47019a32e2122c2a32f561122087c367078e091427f800b01821fdc087430b8a821cb409142eb891a2bea122c3c7056e0d9c1ef80b30b1e36ac37d800b06b2030424c848d0926043c24482eb2e02091409182a3042a5a3c703842f1c550bae17a836707be124c2468499018202cc6d586fb08f615941aa84450cf61a0410a42c9a2b642141ff915084433bc478a410f86ce0a8c005825f092615b2081d1ff24fe0d1c80040cd820611fc27184b307be0cdc11084c1004a4f5c57180cd09da24144ef810f0dbe30c42ca8c2a819b0094081822127ae2b8c16482a326f62d440ea8a3d147211fc27184b307be08ec26f840d066e13041d38bdd08e60334167830b08be61ec1db86db0dbe3ab49348eaf107a274c615926b05d6187480f43b7866e040c11084c10546117c34b897e86170cdc08182a308be213213cc405076d040e012810306150706c7f84408207103416486a703820094151845f187a633434b802509c60adc95e97390e1e30dc36f80c514be24ec0818279184617bc5cb8c3105d62b8a206c4c726760a8a1c0d2bd275e1032164c3810591114644884b2883b116c15141c1866e02e426381c0881b648415143e98f821da426241c185461a640e0845d2c4106b60d680288703626419bc025061701bc61d42a3854601bc22942a38546344c1568dcb012a2fcc19b8b0b0616319410c86e3055a036420e4337803a33f2185c06f07d10a8e0128bf2852b1d2c3be82d50f4509b653698f302523faa132c29514aa00a2131d89f16862f9c2258bf684a70cdc113840c848748c48e2838b23dd074e10a859c839b30b45a4839317d505266719241068e3fba064d1e508a20d1c7f1407b8e6a16240e9406180c2154496980610292188c1e080f702de073412e826505e20c1c1ab80df055a01ec5a18be708ca0e0203dc3e908be0e02030cae10c4601843f7814900f6090c37d8c610b7a1624266872b0eca200c310407b8fde188c1e3850d053e1702030c62300c20f1c286807b01925b8455487d2819301841e3850d103a634203dc061078e1434311828103b6075c40e80c880c3052431182810166098c45c817102e60184311814904860a0403d82530a1a09b43e9406180c20f7203dc62302e203bc03d4243809601140b7407b917201ea0a4c1490df61bcc31f41c78e561cb434f4149838e052496985508293071c121801104da088c31e81190c461c2428682a30b820714395876502921a7a136c76b05461322121c111022a188c140802907ba014c2e0881d0c460a0408a83dd022200a402980450c6617020e3c111022a188c140862f038e00a402980c8838f0a0431783c70c46090c41487a70eca17542c480eb0daa1b4c18583091176044408a8011099a1544136935b04ba093c0e382ad0da6213c1378743116e23a406f85338ac209a68fc926b06fa489a121c6230b0e1fec31783c70222045414085d50b0619241568299052a00a432987a70f221e34299968d0116099412e831d1166111c23d844504d2037c60b80df0ac20464275894f291217341218c3718762d44ac283e88b9b30ec61185cd186114ce07b82ad0232188c25d824f00de63ac29980df182e30ec5a883e9184630c42f787128ca7188c2c381191005071e15684b306ae071a324c1190c462b842e086b30a81175631185d515c216f22c3c111022a1f1c3e285868c5f13243f783c70c4659449df804502ea0994317463f812a22ca319c17504ca098c3f788b28b0f1c2465a828100520f742c3462f84c622ca2c3c0530b7d129e3a785550eee363220dc74f0ab220fa175c2b70b0e165437d87ef1ec20f7c20d80f5111218f4175433b8676129a244c33b09110cc619d83308c570cecb844121b23a048207cc0f9024117562ea8120855b0ab409045b7867616da30ec6ef0241185619d87aa82130cec08441a78676069a305c33b176116d619d85b485ff0cec17f46098676316a303c33b2a9d07360e6812084db09b409045e9867664422f2c33b1ea505ae19d816a8bc30cec73f45df96f204822eec33b1189176619d97048b9f0cecc8045cb86762b5a2d6c33b2c11168e19d86ea8b3b0cec48c435d86760d722cad3910241163e19d8c6a8b0b0cec487456d86765dea2b4c33b1405159619d85d88ac70cec59f455f86764c822a9c33b32591546a7c812089eb0cec27a454b867619221cbc33b072d03fe19d80fe8a8b0cecb69454386765c322a0c33b256509a613481208a7f))))) (q (q (q (ReplayFast.packedGroup 6 0xa1e0128c3684db09b414342c59ff63d3c9328f4324c50a4e04c8bd084a702f40348028839f073c536829a83ff3a9c1fb8e18835307fc0d484470b9614ec28d88a3301a215cc0d80b3096e094c27a8887140a608c268981c84a7111c00782a30fb6113a0ffc4b103fe1dbc3e881a90a360a8c2e5843305ce60320ffc8a30a76003cc0d87da835306a425841f78ce662720d4c503096214242e581a9048244b20f8cdeb164a3ada0e9c66d10cd06a645481a900de142445941cf94da0e6a0d5c8a909ea1bdc42b41a99152150c160853b00562b842e597f1066202cc2c988051036140cc8f9129224e44bc253912a82ab0d04169837f1fad03ee11383de81df0c1c302405f88be113402f409b8bca1772040c33b1b55017e6a7809917ed017613990e280af2c8404c8ad8802b0f7c01b83f9000601bc02b8015275623a200ac0b300de000c01b83f9002a09dc02e8169114a5bfa02ec06f04ee02cc223908b036a2224001803707f2015c1138e870df214c400a84a900ba229479f839d02a645b4292848d2d660f6202ec4472116162445283f9056e3cfc1ce85c102a645b4028848d04a5015e13890e2802b111c84584a9056e383c059851707be11840da994311121bec19d80150b6e16ac2c493d10972279c04d8a2f0e0203aa01bc003088e422c01b805700ba017c07d815921a5017e0aa805f00ba015c01b800300de111c84584a905b23cf4040848d21a6154c4668b6681032aac04084b480bf111c001805700be422a040c4fb2a3d017e0fb90d280bb000c02f800300ae01740b290d280bb015c00184472116434c037862e80af000c02b805f00ba015c223800301de0ccc78a8037211602cc1ef888901021bec32f833b2de614fc2e14081888e36ac319813703da2b742cd881d2311017602b865f00ae000c869815f079200dc05996f3114e00dc1ef80b3111212a40d44057888e000c07783331e2a00dc8c6908b0952216402b80811c1e0174926892b02aa02cc1ef86fb111206a624681638932074a0aac0030a12434a02ec05d02aa145a02ec2e30b2616e48c187590066155c28e896711a2017481a856921a5053e2a5892a8103111c16c8f3d0aa605ba02bc447000603bc1998f1510b204ec1718037231a422c25480fb0c660b6479e8aab00ae02048c196590c9e22941f440818b32223418f8af080af2aac016813b0b261fbc25b849b0b4e460c3ac85570a3a17f44b385c911a20204cb28057102e40d207dc6071b562f2c29880c127b210b4307924c81df000c22384a9211600dc077882710363cf2077c2b7029e058c0b080fb01de24ac28b924d02ab008c1b940ef82c603bc2d885a50b660f74926818109aa1b620a7c6071b562f2c29885af0859017e28290d2806f111c01b86330006111c1ad82c706ce21641bb915106f60de481a90d310aa460201bc003231a00dc2238003059e017c16380d106ea053c406918a829f0e541c79035265e454202fc003059e4624156918d00de111c845835310b2017c8c5886d230e117c0aa88c71252053c093813521a618bc78a41558f6e46343a9908b0fb206ac2c9859b23063894199414f876a0b04165838922a2519c81a405f80064634404803790da461a001c447000618cc0f782cf1fd21d5c15683f50806422c2548037244a0d4c16387b9016e055482d805f1e9a0b744d6890912264d5c4638f2925aa11fc228405f8776017c0a7804307ea100cc0b975903e207fc2a78455239a0b140d486110bee49643d2857282ab100c1fa82cf1fd200dc91283f50806055416f88230bed0556476839524b6204c9304037806e1d5c15682d71eb624449a3815505261e3c0e780250bb6416a149c06f026a448c3178f4c839f1d5c16b8f5b12224d1c01b82ad00de1e3c01284e501ce448c92a859b03ca496a0aac75705ae3d6c4889347006e049c3c7802501ce176c891859b20b6055492d400383de0fd4201844721160d9c1ad8859058e000c0e7837b20b6051c89141cf923e0dec82d400383de0b3c7f4844706b60b1c1b3885905ae383c8458757055a0fd420184a9056e164c00184b311221bec4e889c7121a0dec149973320b649647a6805f0b52073c44d86d88007111c2c982cf1fd20d6c16387b906ce216416b875708fe1f6419489c70006243450941ef87ea100c22384a90692383c244885906960cf492f91f703de152e555934f093616aa244c3f50806122428291228913100c1fa844721160d24707854b20b612a405983df1112197c7f4834523ee229c060849912561a3c1cb84890db2169493092591e9a260c92d45e58df217921a4c3f50806111c3198349069e489432f925e8cc3198420183f51d55198673083f91c9518ce25086328cbf229416780b30a0a197c20183f52245197e282865f07f2434a32fc50521c5196e75e83fd1c9d0d261a484a08caf086437193870545194e0b2815906e9192670f8e2d07ea38aa31fd2111fb2167c90446398d4a05f49fd93da85cb077446142dba33e0b6c17282df22e50b6e8c782db244d064e21881928c673ed41fc8fc08c5f07dc13b45fd8b3217f2311c1dd09ae1112310c1fd03f205d230ec2ad096517de1fa840324b90b3e15682cf0d4117be2aa874f0c7117b62f6910c897f04cc0968ed884db04c41364287b1e604ec143445b81be1bb20e1c1c3097e) (ReplayFast.packedGroup 6 0x244019850f0e96232c13d877d00b6018c68a841101263f543dc838b064a3fec15184f701063fc2049c02d01220b5429a8347007e258441391fc812314d44658091068e1dcc8fd40918a6a232c3b98ffc80c7246c4a68559052900b629a88cb2402400c13e80b7054659143b9807924e61564016850f0e9e018c942911f0a360b0417690b923a6016c048891701aa257c0ca851e8123016c3be827d1a2a104419384f32492020e1e883d31339018e3b992730e9e0a8c41c80630ac60a8426590b908561cac006910f0336257420889151a2a0aec8e940638546143c13e82ed23a61df4424883d0a3e25741938728807f15644de89bf12be233c39280dd0f9100ee03783be807318dc04186fd0072018c01d830302b6355c3fb403b80c6012c01d809102be01bc01f82768123018c1f9803b05ee018c1b1881d010618dc04883c72efa0cec1a440918076018c1b1804b103a020c17b8637069215c419d4063903a020c31b803926b618dc36686bf0b8a36bc41380631be237d42cb8df28107207431b863d3216024c048803b0c6e00e49ad863b0c7a19e433d8361010658fc59783ef000a110c1a382ed1be2375c2a186411bf1024e31b803926b618ec01781410365024601d80911d6e3a9c151836103fe0fe428d8ed28123024404982ed06a2001415183610ac6447c1a3839a812718dc31e990b2c8a1b3435f863700724d6c04885c506c200ec0e986790cf6110431b803926b60a8c2a280931d6237ac6e78e131d66167c2ac819d173d024e049844b021e03946f4410f87ee105470640e58c6e00e49ad8ea11b9a3a942cf8559173d024e31b803926b6024c087819d07ee0394750410f8c6e00e49ad8e151c2e371c2cf85591aa5024e31b803926b637c46eb819d01c902461f98363009618dc01c935b010614ec0d94083807601bc14f9645021e074c2828500807700ec180829e80770c0401d82a306c2447cb2285630abe020c0498091019f0a8c31d863d0cee19e433d866d073658fc24583ef084600146f6838b1bc5024e31b803926b618ec31e8ec906fe37540d98ed107de108c2ac8e6d05aa32fa048c30106c2132c0078f310e5a0d1c3ed80048107158c151863b0c7a0fc4617837f07360d1c002403b8a420d9201cc03900a6020c31b95830d9a1afc57092d3007a0c1c01d408380724b4c01c86372b0619dc3368083060a0c0c0a64083812218dc01c958305022b841b682cf0126020c18e40938d9a18f435f856f012603e42e140918c6e00e4ac186770cda0bcc178814c807700ec090403982ba0d9c0178371008a00e429d93bf01de0a8c046c1f1078a0eec6eb84051bf100e6140815d06e2011433b866d25ca15dc1ab808d000a0b3c0bd806f055a00bc2a786d10d9e1b3431d863d0cf219ec1b983e9054a1cac1e480910052033c01c820303ca12941f787b5038100e603782cf0071023636886cd0c7a02340a880cf00510f2615683c887d30ab405280a3079309dc01c43718cda19dc2be87650af20a041e482cf06ae0dc21b9c2cf055a0a8c31d863d09660fc4448837306fe0e6c3dc879487b33a3c22043c98f62157a1e2c1f11c32101476943bb8fa20d340f88e11080a3a621cdcdd71bf20ffc6f4437f9c323b4c1ff8ea686e73b2c70a83ff1d410dc640587a528250da64f3847d1c263aec1ff8e9a86cf19dc33696450afa20942bc40399bb638dc719859f0071057602586770cda05742be87b132fd057633b866d25ca15dc0ae83671b560db201cc6371bb638cc71d8e05016e00e21b3c61b0d9a19dc35f866d0b7a16fc2bc85770a5a0dc21a4c6fd173200945a541058a120412198cb4d0bd62d22153c2a7184e037456f42918c6612847db4105855a04143e188af098a1dac3b38290853745fc725803685230ab415184b70a06124c114c0730c9207bc1b4803682d705ac60c85fb15b905ae2fc85f515b50416283816b020a121a0b5c105055a14849df83c5008a08a43de817502d6185cbc44229915e0ab49df80110ed60cc426284b70f7e134c11393ab0c890416b2888af059e0a8c25b8dab0046145c281822909260414845428f8baa0a8a114d65101e9063e3b396c52b7616ac19840f5855a142434d818f004603d428185090546141c15697791e92025c02481b1030601cc1fc8036831f03d414785030a120a8c15684a31b56163c2dd85b9012e181cb74817d0a6103d615682e7096e0a3c281881b0a1213e415185070ece5b1c18888572b8a06ac14d818f094a1b5411480f506920a4423a43498d96176412f40f5855a008c6ec825f01ea06c2147c507051e0ab2174c06f05d10cf638b90ef0716379219dc00b302101c6338867500e1066e26582a10022066a020c0410092082a023c11904b64b4411280468667307c61997e5187101ee396807a8653007c20f42df8596305a119c023046508debda823685bb140cc9742cd8066106a141c25d0599076e0ed8a54831f0adc0c742538506094a16bc93f06e90a6e27a82ce847b08f4151414580463e4a009c00f002600440a2419f985a17c460e4133a56e16b2096c19f15c503c60788fe520a604b4914412b825604cc7b98139204904ce0998cf8825f201c888902b025e3c22136cbbb0c261c0c62c41cf84da0a6c0e782d685b3268c5ee42d7897e3ba2169c1bb16750b2e27184c7037d)) (q (ReplayFast.packedGroup 6 0x422c19a981d1256383c060836b0fea008c0da430384e201ca140c5d70a99042e056830303aa042c140802503221d8c3b08765054601bc04b830504e625f441084010d42367403280ff048a5eacc77430581be0a02181c10b050206443b0876505ef037c146410b8502064441187610ebe1d9439782a300de042c06f8271055201ce03981ff21c60fd43308036857b0094151806f18fa2d644d784653161042e0c58281004a1d8c3b0872f0e5a0adc3cc82670f5a1a84453817d00ca037c32394d1054609b4231810a85030a041518c1708be1d8c3b0806f0f321a846ce82bd186d0a061408c170ec61d840378799031622cc453817d05eb0a8c22f806f186e30ec170d52f283e57aa146c2a300de09c404b42818546305c22f8191015a208c3b187610ebe1d943a4872f104220243d686a105c206d42008c3710920e4c942919b245e49d49438281167a165c14683b30c022b445a380f7200d0b866ce911708c219cc33a83d9307a3bac64f82d683231e640c8844704f60a8c03782bdaa5e278c9e792bd1875064628187630ec21eb4350847d114e05f40c88c3683ef19749e881f7055360f42498eeb05ad02b605685030f5a11e213dc703054508a615685090451072e32d8e9c829b23a404f817d062a04fe73a82be815b208c15187650ec21cbc17a92b110b21d8c3af87490e5a1cac15b880904ce1eb417b80d5039600640bb82bd16de09ec17080ab055202b415c80df17b902b603780ab055205340c0826f015a04fc68d832c85c30a8c06a8181002201bc08c88b2815b0a8c06a806f015a0aa40a6813f04e201ca09fc2a3013204fa08cc5510546229c44d826f05721c2411981b511ce4f4408c867113690ae626e88e31e8d09ee13d82a310b202cc1ef8ab90282398c140847f091a0d2c4158f472322466420b850f0efe1edc4dc41cb8e5a1cbc95882f705460b840e580b3066a229c67f817d2dd1072e15180d50e5e4ac40c5872b056e0c0c67f96e906b61a940f3817d222e1b0c36284b3094a12ec15c81ca860701bc45988a704de0c0c0be830e860714c429742e185461cac396872f25620bdc06a806f06060c1445988a704de0c3c0be82e0861f2f2c297430585460354181885919fe5ba41ad842d058e200448f82bd14590c0e19a8ab91c1e03043fa42f785460ab419a82f719fe5ba417cc023085a36aa17bc2ad003e1f6c07a42f590461d843af87650e5e0a8c84583ed09261eb407a82a32116124c03780d515720aae13788b28397072c5b7428b82be0a2a0e5c35500de072c2e982ab11d618d2155c2ab17ed072e01280cd0395020e0378bd901064ecc5eb42f18a0e55da170c27700e50a7e22389ff080a0fe4857429b8422621c46142938682459a140d19b06964a120ffc40307f20a6a0fac1f5080a0fdc91241f5a1520fe485141f1829210140f2ccd92131070629a845910b60d04672846a836706cc7fc83f7200d06ce20283ff1fe104c692090a707fe488a05dc1a9054602ec0988cd906823c6c245837920110656184855e82ab108c177819a826306a405d82a31fba338c7c583ff080a3f4c29a848b0262066c211815482630bbc0aa40bb85460cfc1a680ba81ff0a8c0378c7d17764bfc309407f81fe0b5c15882f905ea00b49a8813105ae127c28280b302a62c8c083806f104e229c03f956d191a170a098c45f054503fe16b850507bd02ee90e80ff213e2b8490587590ac6173c90b97d915c2482c07780bb1e7503fe570920b0eb210141ff920123ea03bc79d80bb0abe066c90b84110846443c8de895d0efa0b5448a974281770b0418482ef242e46f401fc5590efa00fc3d140279fc20d1480d400987960c043c083cb060201bc05983df11462044170882705ea0a8c13b81f900121034318848b07322382004c0b31146229c037827703f2081c9ed83cb08e607d418083df1112209c01380df15c603ec05d830f061a0a8c07f81950012122cb798ef1026204dc7b883ff1f090656037802701be03ec05983df111255041c6857f02f705ac61d40ff80de09dc0fc820703ea111cab685c30d9a162c07f848b0cca55041f7838d1066592a07fc2b729fa129429384bb02c502461e5830f06020c3405983df1112111c151806f034e36ac37d8811104e024438480fb010262e43c19351146211ec25d848b0cb24e7c206820702c615fc33b80fe82c7037c571806f033e038c9d98c3a8123069c139983f0121057600582a308ae1e04203808120fd02f606380bd05ad032e065931a82b706ec0a8c2a300de198c3098f011771053665c802517b1050644482a31d723adc8cb88a3114e4a141ed83fd2492124c0c1849511960e5c04d96e9085a33fa090c48d0926058a05ad1a3251a402c7af80b520c5043e56c8b1716422b4402b991715d1040e25b861c81bb07b406e40ff8d5615ec2bf867d01fd037656c80dd181d039633986830af25372071c07900ad035622f8463089a3292049c08304e502460058de508320e548174083852632e203fc0df182a653c60740799ab2018e2fd972280b712142c2403380de36ac05983df04e6182cbd8402d9196040c29a802d2c8a01e2016c02d012214d446580330ab2016c0318347103246ec4b382ed11a20a8c2b182a1213a1cac3da904902520164071819900fd018e7e382ed0542190c265405b805a) (q (ReplayFast.packedGroup 6 0xa2e151810b09560a2a0a0c2a304de042c25582b70282136c1de828b8f9a137c36c824900e50506339826f0546042c15b8139077a079c06f814083cf05442a48f4682730a8c1a9885906b60a4408584ab21160adc3e6832f0db20604313872701be079c5718561027210ba142c1230d41094687c910b06fa44ba00dc2b7003608fa125c2a300de0c0a116c6ab0d4606d20c8c191157108ae261828c8427061403a88c303aa130a035c25100d60a020f7c2a300de09dc04b41d782165d2426e8140839f0adc1518e0f0509050615c88e303fe00dc1fa91a481cb0a8c03782731c7a387c2018e2c81670a8c26f81c31ca63abc2018ec4813b161c15140758546422c46182e503aa0a3202ec1d1316500f60eb81d10e4d0056137889b114e0a8c811848b091a005455c88cb02820f2c0af800a802b0a8c163810b09560adc037801503fe07bc91c839d00ba0a2c04d40318b2a425c84680312171003e059812300de0aac9728075015a4b4c059803d104203941b6991f042665c40088835009e003c1b08103046a08e41f888a703aa1cf42e8809d0d56536c2bc85910cfa1b641169453048e037c0e7421380ea048c23e8213007a65c400692d301660d841b692e5015a01bc41080e502de05d40038271049622cc747826f088608d2109c07501660d841ab812300de09dc23e89e721f2523c88541d984ee001c0b7407580de048c3d8807501660a6418482f3007a0d841b682cf06ae4b9415188b31146229c13788211012076406f8213045609a4141827702de001c299428382ea0b72134c45f08ca2d0a115d887041622042e3824f039f073c571421383ba0adc0c18a570372214c141817d0d4a2b8c37a821311ae073a0ecc06f024602cc459826f0f6201d418482f3007a07640c1858314ae0754b8541d980de048c05988b304de229c45187b100ea0c2417981d904564f6a031c175004a019459180630fcd0766059836106da01bc091882125ca09a41388175061222cc13787b126b6647c162802500ca0a7c6b88b2303b234c2162c06f04e205d41518ae309d21f9c22f83a7181d09a6037812325ca0c2405988b304de1ec403a82f3310e08ae26f85c681d303a41514075807a159418482f301660d841b6835725ca048c151806f1166228c453889b04de208440493cd07da0fac39e801f00ea561c14d86a5041626ec9ad991f0b22178c11584dd11c609cc13480e9804a019407481a3053b0a7c6b94269854605440fa90b524da498c320889884570a8c06f8233049e15240a882c480eb09bc134807482ff18340668b22807b048c037803d116501d603788e9053900f6059826f1136228c01e804f32e20bcc056899906c20b3c1ab8123056e01bc03a8a57036a05fc40487b1045623a413484dd11c609c4892426981be09a2115d827088208ac1de426991d2152426d826885bb13a4571429d84e2442c87c837721d10656b1d94be82a3117c2268bf680eb02cc137889b114600f4027997105e602b44cc818b059e0d5c09182a3104220243d8807502a2009403280df0d2e534463382dd18e105460918c17024602b40598357059e00f44cc804f32e20bcc451889b04de208440487b100ea15243d3818b05120adc151806f0f32117c0a886a5045603ac41b885f09d625444a989331342102443a869708e10546151845f019a013ccb887b1031602cc1b6812300de06e49ad81510302647c119967712762b8cb248d23186501d60c582b705461e640ea843b304e110425d8075077a08acc9380e905ea021e44c8849010d03a6012806501be23ac07f403d82461a844518123032a0c2423e803d088e1e6406d80e9004a09ec6cb40e98246305c0918195061211f401e80db016609bc969836d323e2084223836106ae4b9449d80e903ea2b8c14e8c07179e0ecc718429d80de30ec2fc8d231fe612047ec41f5819a05d412e8bc881d31e640ca844706124b4c059836d024611f4c8f803d01b624ec448882100560d84167835725ca03a4151806f186e30ec42486dd218e1664a8440e9904203a405b859b0c7d03a607488d9118e1e6441088090e3e167c2cd923724120df494b40e985121e6407080e90b3e166c4109237026a3c620cac1f5054602cc167829d0206228c215835719ce1ee41b681b311220d840568809064a0bcc3c592d30f66117c2a783050f2a065493a43258546117c1518305032a47541c79286853f0a8c10f829f18f64af497a9496853f0a8cbd58d9683eb0a8c0598357053a040c4518ce7059e10ac1b681b311220d844108809064a07d414f84630272166c1da88bf0e3d0c961518305032a12b4917430f84f61124032419587fe0652182c4af24410b76208844d079e13744719244853b02cc091806f05550656852837d217502ce09180ad054606542a280b307be173c26685410352229400781f1157610ac0d9834d03ea29da0f8c1a903e20a8a091c0ad05460ab428182e70a0e040c40a8123092608a42e78541035207c629a80bb03e108a61738103092603d20c8c3e5081d048e40a8507055a06449b381a90e7a08a409180f484530ab40d4829c8323205428385030a120ab405682a30322173c2a0842b03660d340fa82dc836706cc4fd41918546140c114410b8cc2072a056c2a30eca1d7c3b08823015a064408582ad05ce13e408180f50926) (ReplayFast.packedGroup 6 0x4401b8029001e048c3cc801f01be238c146865901d1007e2b282a300de05442a48b0109fe08cc60b84eb12a62684b3b97dd10ea1a5c5a64011806e00a42b295051136229c0078123015a0a8c03d8031279a0fac1f688c303de196400887371066010429b88211046100400f805501be2b8c0a8805d02761654102809680bb45c443090a480ab0a8c03784bc803f004400f82a300de083c344853d04e631842eb80df01fa2b8c0a880f0808307bc02a80748063048c007807b1136229402080368053226c4528037001e048c018807b00520106137849310460a8c0c8808105ad00a602e87b100ba003c04e812307be00c403d889b114e229401b82b7054601bc03c873d07ce2084411808f014200a4020827704e6036c06f833906ea03e410e817b0801028695b80ca80f71c240724041811e0adc15180410052036c03d81ef2a7e009406f856d1646046c403408f85620c54047899f03dd01ee151800d01b609a40f7953f1dd60a0a020c3df014201040da81ee8083010403d40a1856e06e4014811703dd01e602e800f013a048c1ef8031006e02b4151983d07e207bc32c801f0022061c29b80971136229c452800f024602b415b974f0db220843d380eb104607143e680fd06e9017601888a7114a00dc0078123015a0a8c03788211012208c02e818307ce07bc200865900f21ecca6e80ab0f121e2c105843504e612ec12785e301c6117c0b140798246003c01b88a5114e208c02e818303de061404e82b700de099c02a876d041e01d4139933d0cc9017604e83df07e21cdc39e88330ba20154109805d00ea01e4980974f0ace05f45e5821d00f70ce41ba4079808615cc2884075a606083c2b5974f03e5017603c81ee80ab08b435581ee8063229c4528037001e048c15b807b014202cc1ef809d1046208401887370e7a20cc2e883e700ba01d438482e501be159c03c81cd0aea0464079805482330b941ef82b7054604f40768259032604620e6c7090d1202c42b5823f06ea05bc02a81e280f308b43934075851a08b41154031814202cc4048823001e027409183df00f6226c4538037015a0a8cc1e83f100ea007c0088187006201e44be8659019a1ecc29b878b0aa20734196861310920b0a0e6c709029a1b62018c03701660fc40c3801f0032003c0508821054660f4200812300ea2024411809d07be01ec093889b114e229444880ad056e01bc146870901be073c36c839f1d1e15841ba8b0101ee4cf40a687b30ace03ac2a78d9d0eda00c40e6825712760cc42f5819d0665053639a878921da1642059c07b114a00dc00780b2814301ec4528037001e0284059c26f0926208c55c40a180f6226c45388a5006e003c09182b705460f7c04e83b930560284059828d00ea1c2406f814d039e08fc1d480cb81960dd20e7c709003e061c1cf83750ca637120a6c315086204662b08b008143048c007807b114a00dc41083df0772027c18a8431054605345808881038501ee45388a5006e003c09180ad056e0a8c3cc80a10f62208441187a7305604641ef809d029a073c04f86591102326cac3866f038603a40eb83f101d6061c03d954308be021a0ebd82b0e7a0f9c11f813c839f0a8c17b8268829b60ac15b8183307a02cc11f873d013e04f63f0837482330adc151826f092628bc1f1819105ae0aa410e83dd0c7102ce1dc8eeb307a14c4c0c83748143048c151845f13ce01e644d88a7114a00dc0078123015a0adc15188211012208c03c826f09261254517819105ae0fcc10e817d018a0e5c07586c70f9d01e615b82a30f320f7c02e85d10f6653741f8878b018a004421a85370aa2137c06f83ad010d017604e83df03aa25f411694212a9202842c194db00ba0dd40b789cb1d6a110a02ec1d512fa160c0c1954907be0adc10e823f016613f201bc00f024602b415b82a300de0a1445288a3114e226c255810b00ba04f4137882310b20b5c70792b71042202403c811901ee05340e797cf1182075c0ff803708be279c1fa80a1235e3c7c171973683af0a8c42c82c703ae0a8c26f81c31e8d075e151908b2a921184747837716dd053615180d50299046615182d71c1e216484582b7255a649c08c81cf08b60ae20e7c3bd0436110441b878b01d5046615182b701aa279c1de81d5088222b421f4079850a2024410889b0546003c45184ab0216229c02e88a510460b5c95b813d2116048c05682b700de1ec43d38119255a649c07588370d060ef442e81cf03fe00dc22f83f5164601e48d741cf854609bc0a6c2b901be136c0f341198f4e1ec4142880911460a8c02e800f114a208c16b8e0f027a09bc845889b114e048c05682b701ee055c0e780eb106e19cc1de9117029a5ba40c08118839f0b5c15182c70e7a230403980f7054612ac08592b710b2211c0a38315039e092c06f826906f60df483041cf8546042c255908b039e07ec12e81d70a8e10e40e1837d24a505060c096e8827b0a8c14288a3001e0174452882301110176151800f050a228c08584ab1136229c091805d027304841ef405d8546003c14288a3021612ac845889b114e048c05682b704de20840a0883700ba04f407587cd065e04e436c981d0c4e037c0f3413d85461e9c3c5843b03ce035406f82b880bb050441b826f0546422c15b84db051603ac3c5813d0652609c02e803d0455)))) (q (q (ReplayFast.packedGroup 6 0xc408188a71136010423d85650466011a020c23907be010402e8709014222dc242833880bb015c1ef835b0206111c037802500ca01740df865700c6188432c40478206070c02b802500ca01c402e404188461094081844705ae01040e1804700ae0194038c1bf004a01bc32b88eb03161964031c2710c05015e0df804d819a305a023c2a300ba03340e4861280830f7c07980f7056e0a8c037804701be05e42b0865304ba051c77581132f8601c4c3e80871876015449d40318032208c40a88090052007c0088447001e048c0568799092e124c16b80310d4228bc453826f15ea010402b804d26a2051c9d5404d85be09ec02640578846015cb5f81f70d46055a02bc6590c7207e42f0404d8596365a020c447056e1e642c9992701d61e9c23e998f018a0b7c17482cb048a09b2018c815001e208c01484930032007c0088447024601bc3cc847b331e22cc1378af505be0b2c13d8d970082196200cc06300ae00c4411881510122084014801f0022003c09180ad00de22cc06f88a7113600641378493092a28c416b8523034e36ac0268cf70eb90066384823905ca006403a85d108fa3264103819680eb108c20883df025a01bc189847304ee17fc2b0913321d6435c89a8f070ea61c6a00cc2e504721c2423c847b0aca0fb41f587a70ef2095441980190502592a031c0290022048c210848b09b5015e4118815104200a400f8011001e048c02b8479062613fc037827302fe17fc459889b00c609bc2498e8102b9018e15193cd045e238c276813b1e0d015e037812304e600c44118815101220840148011001e02b435084250846108445380571ba209bc0e185ec80af04b4037827309260f7c11c835b1ad202f402b87072ada018c1898ab51931018e03782730fce157403180250c4a0192031c16b09ce198a02bc06f04e64a4c0318ae306b21f9c2f885f3183d00c64118815101200a4008800f024602b43d887a508fa11e40ea86ab0d42108c21388a71136015ca6d803100de09cc0de40318f6211e4213847d03aa1aaca6d80df0f6211e423e8709084e1aac058842100621b6424a822500ea047c376856103d101d6112849526de0ce202bc2b70c7a18ecb1f94128063108421386ab0d9a1b540588779017a047a014c031003e003c09182a300de2054411802904e6175403a88b304de015a03aca0b1ce6181a02bc2a30386137c79140299046208403a8031003e00440078123054601bc01481f904060934206806b0276187c02b406b84423bc47a684071de500a609180750062037c5718709104620544108029003e004400780ad056e0a8c77085d503fa01e423c87b10f4e03ac435812f017a01ac006996f040101ae151806f1166037c453889b15c604bc08f954300d63c8c9ba854880f311cc22d4075806200a400f8011001e048c05682b7054601bc178847d04ee11ec17e83130baa1184298882110121e9c35080eb114e226c03a80df27562b8c0978561023e3c8c2c680be80eb046c6b44037ab022fda018c823102a20244108029003e0044223800f024602b4151806f0f3222cc453889b006200dc13885d5031601d40378619057a2eea03ac18b00de09c401282d305be065201bc0ad0246003c008801f005220844048815104601bc45988a7113600c4223803700ea01060fc804080eb09bc1518799049a19641d1826d182e0194036c245043202ba02ecc1700ca09ec14e4037824602b40078011003e00a44108809102a208c03788b3114e226c01882a30386137c01b4031888e0adc037879901be00c43d8847d28a601b40c58c3b01be0a8c1708c3680631c2415b803108fa11ec17e83130f4e03ac02e822709ae188c33c821480bb0774384806f07be01741ba816f02ea07641978247088a19e41cf405d87be037c037835b01ee23042b08c3b11a6305c02ac2a314f21c4c5a84031856e09741d681d1276a00c43d997cf08f21c8c1ef833906ea03143cc806f01be30ec1ef81d104ba4ed438482a30bbe0534043893b14f210340a083848063097415b847306261e9cc75817301d6045401883df0466088c11f40318e120adc151826f331e123492692392826649c1ff85dd081d00a600f8011001e048c05682b700de1e6431d873d102a22cc453889b1042202441188370ce61a0c1de847908f60bf418987b1005200c41378055331e08dc246923901be0a8c4248c3680ab09bc014847b0cfe19cc223805500ba062c31081f90136164c03a9117072e12642478af480eb0c3c0ad405d8546138422940558ce60a8c0378041099209349ed81bf019a16843239047028e01f40ef8f3d05920ffc20b94d117ed01060dd81be806311ec23c83df00621374471847b054600de22981f91e4500c615b823304ba05140ed8181047e63aa014c47b0d0619fc3438673054601bc014803101be2b8c2a48c3b006e07e4206816b0bf617cc42e8c1a806f0a8c26d8f2280630a8c03784dd11c609cc791402984de00a42ce82d680530a8c03780811b560934206820d10ba09cc07180df07622b8a00fc12300de228c4594011806e004441893668023048c03788b3006e003c09182a3114a229c44d80292a0a1594008801f03064f3413784931012208c55c82d701aa23a410e8049013e05f429c839704a637f200fc8a5006e003c151801f04de124c4118190803f) (q (ReplayFast.packedGroup 6 0x3ccc16a803e800b0f7c0028019051200bc01c80bb011a3a5201cc02f0c7619b41ef82a300de18ac025856900720d041bf848b2a0a0f841398c9b04e100e602585690c5600bc31d866d07be0a8c0378e111d3210141ff8e8b1d1203bc061950507c2621c1384019800a0a8c16b923907e6103c2038e5b0682391200ac00905ce229445182a3002a0f7c249801907e600bc0ef838280330b9c00680151136229c45180b307be124c15181210e1214340854015802a168c00a93710512002445288a711460a8c00c8039011a0dfa01cc01511462b846ce82e71136229c0168709024100b6036805680330c2c00ac00905ce229444d88a711460a8c1ef8493049a026c1a58e091c160482004c009001a0b9c452889b114e228c00783df002a00f401c802d0032054c12e935111d1006600788a3114a0b9c0068009002a00f4453889b00720064b22802d01f60f7c151806f04ee0f2c30482ed009a135c06f8150809b0744151806f094a643410885c700bd006601680fb07be0a8c0378019080607fc202848b075e060c5b380690796013418d807f076d01a60a9825d04b619d4261404d8e1209dc1e58a3103a207ec18d806900fe5aea01cc0fb0e120f7c151806f02be36ac13b83cb010200e48118a3106ba0c6c0e994390e8100e601c8132807b0b9c00a80fb0e120f7c004889b114e228c01e8039024100f624684930e120a8c255908b042a145412d86750079005617383df00120034452889b114e228c00782a300de09cc0af804d002a00b42498091095601aa048c06f04e6057c30a802c802b0054026800d05ce01bc139816502be05a400488a51146003c151809101622b8405640b18546006420181ff080a0ebc0c181b900a202b62bd84630659024602682e707be002445182a30926185425582e707be226c45388a30121005600788a3114e226c45282e700120f7c037800d04e6057c026863704e20bfc035865903161a9400a82a308be024447082df05d2587c63f40918546124c330812080d70a8c016849303960482026c00d05ce01bc0354009801a0b9c037804d001201ae1e38272806f226401b8c1480130034056825d05ce03ec452889b114620440048dab0122069c67b82eb102e1de2004c00d015a0974173812d104e0f7c0fc8709009a0c3418088a51136229c45182a30012124c090806b081a04dc1cd40ad85ce0f7c00682e700de09dc0a9805da6a211ea026c00d05ce0f2c0a9805d009a09749a88476809b003417388a300de1324138865900da173402680ac80db0094032806d01fd02b603786630c260e045dd404188de00b40e083f9069a0522006c2e707be0304056800d114a229c4518041011a00e470e408d8d9a18dc151838315c21714017808d019e0d3424882b51d210106060800d114a010400580b1141602ce26780b2817f0a8c05d814901920ffc0f240b18162124c44d88a7114602fc15140418162124c44d88a711460a8c02080bf817e0482020c0b1008202b444d88a70242387c1e38562818b165c149917681830b9c1ef88a711360034056800b0182387470f812081830034185800a817f38ac70383ff1c7902be88d846920f5010600688a305460104057800b0182181c2d685d4815f0104056800d1136229c005937109264d4c70f84fb0909010600682e7114a229c4518041015e0f2c17683012c8a2b841d082a300164dc405f8d9d0366082c06287cd0b8a07b4151806f184a2b2c06e8275054d0316105806f0a2a0f7c246843b146205fc28580d904c502fe267800b016701c43ed40af85ce02b4006889b114e002c70e8e1f027101064528a0b015e228c453889b114a00340568041099e02c46ed8ddd0b3902c6005800c815f228c453889b114a00340568041015e002c267834d1c52389c2ce40af914a282a020c04114160d34151800b26e2119c88c83ff22110106020800b05464dc47d78f9f07fe3e1a020c2a31f8237841c18a211f120ffc0208fb4815b00341a282e7114a0f7c057800d068a22946f280ad05ce0f7c44d88a711460a2415185d507e6048471e83fd1c5502be2498de4815b0b9c1ef800d069e0a2445288a3047902ae24a83de8137026c055925f07f6432a055c40707fa42c204dd1b721260ffc8c4408fb28605f4472400d801a0b9c452889b114e228c151914b1c7238dc86f840707fa41fc890808f0f024adc10e80870a260f7c3259906811f0b9c24983de810f08740be8eea801b229445388a3001e2b840069145227a021c8968301060e0bbc88a8f0d21de0e941664087a2962b84151840507f241fc890804f03060e4203ec5c100f75ecc41440759eaa3dbc2028ef880e314c43048bca801b0b9c452800f00e200348a240718c56181409383cb222a3eac09a8f0c801b01743158563114a228c00782a3001a124c0cd848b00e2108c19e4071805a018e13c914a801b229445182a30c0a158c0238ae100b6156415087490e56132c015800d057620fc877405d85ce0f7a02dd29b21860ffc92b40479ede3be41ff8f4a8083124c27d805a80632d0c04c8b9a805300a410f855a805309845dd4027835e06b200fd34901cd00661eb802706860d3c90e4011a2ea469c1a09164801f048c00880290032003c2108a250916159411984fe801f0064411881510122084014801f0022111c00781230f32) (ReplayFast.packedGroup 6 0x14649ec8c3b054611740668025037e308c03080770259002634c8188800f062c002826f05ce228c32c8009050e0b9c002826f1146062c32c8009004a01bc61d82a3000e0b9c002826f1146062c32c8009004a152422f93b280130a8c004801180de0062003c007000a228c0c5865904de0b9c037801905ce001c15180098346305a003c8a303161964173806f004a002400382871876009495e89b112b210745ee40079146062c32c8287000e228c173818b0cb2002415181a5000a22941ba92d305ce04b42a882a3004a228c448800f109200448068fe1202e1d5496a89c72686004c5e987a10a39004e2cb816d20210046012800d0b3e166c91e9299241a203c1be929c801b007c38f4009819a11cc1438009025a22040df40098546117c42483ab245d001e451818b0012196400388a5000a0dd417382a300de00340e8914b080a44b4009913d0c820a1c0084013a5a64d6c239896a8023226404c8d94801b228c0c580090cb2001c452800506ea09bc173800f054601bc7d5914b222a00d4202912d001a44f432082870c2622646ca8029037638d2004c007114a00141ba82e711460a8c881914b222a1014896847d05de0ddc877400783162294002837500120044173800500de09c4a7e8277114a0a8c451842b02620adc23e847b060e0bbc14c8013000e0764407898a80270774222868304ca076c08881128023062c45282a3114610ac78d813105ce080c0238135025a228c0c588a5054610ac101844704ba0044451818b0cb2001413782e700de005406682870cc6238c9d940118546228c452818b085611cc969805b1146062c32c800505ce15440088013182d004601280cd03ea18a42954009914a00141ba82e711460a8c0048fed23de490413e80b7080a48b4008802d0066108427f4033914622941519241080a48b4002826f05ce48c44718423048500b645282a311464904202922d04063d140c5865903c200d4007923f000a09bc173806f04ba00b49188033084611cc8e292d305aa195414380928067228c0c5865905461014002826f05ce00540128548805b10844e7824f046a05dc82c82c1025201646538a07272d004645282a311464904202922d05ce11f4bdd82ef0842090a004c8a5000a0dd417388a71146003c151806f00120044016827704e2062c0198061321d00ce09380350316095c012845f24024a1493f80b701c223549a180612b0649cc2f7910f24f2059c03a402d8316001413788a30cb200b4969935b0d56029414d402d9146062c32c800504de0b9c007806f005a5a5c0198037003335cc00c8898806f0b9c45288a3001e0a8c0d18849181a4874954929b0aaa0df4951880f255500ce451818b0cb2229401982a2805b228c0c58659114a0a8c0168033804a117c94292730c8230da016c2e7114a228c151801311322f4442484632509004e002826f05ce0a8c037802c802322940028375001200d41e6818b051209bc17388a3054601bc22380111b3a004c0198037005a226401c8c14806f228c0c58d9d05ce0a8c0378025019a00dc01c8bd70c260ecc12e812c80734af44d489331092102a01bc02517b22f141d9825d15bd00ce451818b1b3a111c002826f05ce0a8c0378473002a0094019854909d64ecc4a9846d0dcd00ce01282a300de2ff461981a1180d0056002826f05ce0a8c0378015005b068c6b980199b2a026414f4015854601bc01b40139146062c452800506ea002401a80111b3a0b9c1518257004a0054173847b000a09bc11c842100250056173847c80270b9c002806f04e21c2413b88a506ea226c453800f060e004c0b7824700f9004e002826f05ce2294407856125220df49024011800a0b9c45288a71146003c03780530ee20034138827700c2258a006d2d305de0c1c16081e10cb24d6cac1854f001a487479d91bd242e04d43a6883e801b164c05b800d06ee3cb2006c1350f960212004c00504de229445182a320363f742029003001a08d41778008801b229415188a320361014801842300130ddc7e64005802a002400682e7114a226c45388a305460f7c002801905ae00e400882b3009214340fc856903624d4451292d08023228c453889b114a0b9c0048015001e00340028019007248e416b83df054602ac245803d081e101c01f8659005a080c151840705ae01bc0088641002609cc3098161019a15ec44c8d951b0e09142fa80c52355004e103844700de1de412e81070a4600cc6d5812d0026037ca1c88991866067c6168101252900fe00a80091146229400c800d05ae229c44d82e7000a00e41ef806f04e209dc0a3805c807b07e47754039a4720b5c151819101122ae40558087080600b61c3839680330b9c00a8009001a229444d88a71146003c1518ae10032013c047802d007a00fc0fc8038807f0f7c1518a570306129426c802e807b0a8c037850d04e200e6304990d005f010422c402d803216d439588a3114e2b8417383df009e01c40478563001e22940068009002a001444d806f0c0e144c043816102b250e42de84a5005e15ec363850d04e20c7430481fb086e04fa00ccae1001e228c45388a505ce00340048015000a226c00c802d005f012c38492b70bd201842d6402d85ce228c6ce802c80332b841ef80bf017607c4245814901de055412184ef0ea60d1c8f591b923da))) (q (ReplayFast.packedGroup 6 0x124c000806f0546007400a80731072004a006c0050002002c00385070a12140c00686370046000c07a849b09260ab415180730c9209fc0d5981b0b39000e002800b09f21424156800100de16d4397801700064ac400e8412802f5a340698a568007001428382ad03522b840008003001a0be415680950211005600b8c908007002c00282ad06de141c0d480070a06003c151802f09361264001800b009e0dbc0028507055a06a45708509001a4f6421689d503d61184c688aeb01520474157400d81ae2f22001c00f000a0ab428381a90a06002c1b782a3005e142400188290a5205c40958aea8007001403785070a12140c209801d00160ab42b1804f0002003c151880f001a000c00b88430029005e5e3810d16b500561518013979218b45ae4003856e004437e832b0005004601386a5064500360378413003a0ab40d4836f054600bc2da872b002e031c15f8d688017001428185090a0e0ab400082a30016201400981a92ca200349b8843d04a2101483b801120e9004e04b96c704bd002e00285030a12141c15682a3001608a412f400b854606a400693710016018c720401186fa4202006c0af001a420c1fb9122801b0fe4202907880130024006834d04823e7c1fc8fae801b44848a583f92259002688c8f572215001e0008102800b00043504003992632546418231190d000600082e7000e305a000c2a308be000c01280010742001413782e7114604b419b84f112ae4f3c95e82870ac20062001c0050782000600382e7182e000400380cd17910006003800500020d5c13782e71136229c45182a3000615240048c17001a00541f5845f1e8d0036223800705ce001413780030a9200041908c170d4e00344a38482801b0a8c1e78c0280130b9c002826f09b6000e002800106ae228c15180030012003424e842900e500360008003000a0d5c17388a3001e003416089a3105e108423e82b7054607f4104824d052e01e2006c001000600141378009116e001c1ab889b114e228c007800d17ba11cc18b400d97ba1c2418b831908420a3c02181b716bd0026002826f0002000c45b84bb0e12001c1ad835705ce229444d88a71146224400782a300de272c12486d91d0e19dc11c809d088e10a4004808308e60c6460b8277036a028c7418337024e0dfc1cd805500190026451800504de00041ab809d047218f4173800f05460b044d18b6704060da2001c007000a09bc17380090022000c2b082c1000a00041ab82e71146003c15182db002611f2001c0091146229c44d88a505ce0014137800106ae001c0ee801b048e08942b092e1000645cc81b83892345000e0048005114e226c13780010022005415182e7000e158445183570e1222940ee801b0daa089419c848508a62d9c970824706b62244007806f000613047a38751002650acca181270056014405a95030eee244c463894d0f761e8c94485591eb9006e38482a304b602f42b088b706721b642428e9f1d860ff472840158e1218f4111821680231c24002800106ae09bc452889b114e228c008809d10a60284111839e80230044004800705ce01bc00a827708e62f7200ac00903ba0014000835705ce0adc007825d08fa022c18c401180120014000835705ce003c16089a3105e080c23e400983ba1c24003800500020d5c13782e71136229c451858104aa1b54151856106721214791400781be0094002826f05ce0a8c003800900c9001e012800504de0b9c45182a300220194371800504de00941738029284500060008007002a034406f800504de0b9c0148c5d00c900460c581a30cb2004200ac2e7000e305a004cb9d1aea0bec60b4007800a09bc17388a3054600940038009025a0cdc5a8845d2b0a007c61b40098002001407b802504de0a8c037845f127609ac2758957279e063461d4007819a0094002800106da09bc17388a51136229c45182b7001e06fc00a801b025a097407680f301ee0024003817908e610a40a182d880370014137826b066e0a8c22f88a300324ecc1434015800a09bc0128c0b066e0a8c0d08c02802707e4214842308a5001e384863d000d002607b825d0e120db404e801b000f088c45c814b00f500060378013004a30ec0098007114a00141ba826f05ce003c00a800100121a5c151845f12761b7c38789b112b209ac2754009819a00940308bc880030a8c22f837505120024208802500de09dc096802d009e118401882c1075613c4885911325da43d488a895705de0c1c05b93cf21ce3c0c5cb994500020a52018c47d014e13a2016d0771f0e41ec09a847d060e3bba004c025313e1a9c6018025054600245a84015819a0094002826f05ce229445382b7001e00b401883d5002a2f22018c025054603345e4803103ea179ca7f8c3680630adc1d68045013e0d7c0e382a4805b0a8c22f800504de0b9c451812d103e0a1c00fc26b0033009469184eb12ae4f3c6158b9727b2308a00ac6a50786097452384da8027001c00982e701be0194b0f81be80270b9c60b4007914a00141ba826f05ce229c45182a300de062c003801304ae1974c8785190b2600540cc803116b22e3c5cd8b950c320b44568401591464f64002826f05ce0a8c0378c15168609a46068077021e018435440138546004c0ce80b8802700945a888a3114e062c01282e7186e0094037865d321e) (q (ReplayFast.packedGroup 3 0xa8c48593710011000e00180050a12141c000800b012a09fa001c005000608ec07a8001001e141c2848503020a206c3f18aab000e040c24d849300461fac15682b70546002c039994b0c920c4442b86510c9a5714982818f28720084033801102562bda003c0051036000c07a85030a12141c000800b0206124c15181b50c6e001c324814e800f0ab42a982a302e204ac568803b32522b8a001c0050a0613e428485070002003c151800b000e000c006968d01a64eac5b28cff063e037c009881b16c20a0a009c001000a000c006800b09f2034c284968d19fe141c092400d800a001c03785090a06104c006800301ea) (ReplayFast.packedGroup 1 0x1428185090a0e0ab4000800315c206a4005836f000e02543038dab0a6210b45e540078352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38832 : (runProg 6 (evenMask 217) (s38832,get4 s38832 0) p38832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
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
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h78 h87 h90 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z2819 120),Z6996,(R u1 Z3 1)⟩,⟨Z607,Z4016,Z7593,Z607⟩,⟨Z1321,(R Z5136 u78 78),Z1321,Z1321⟩,⟨(R Z2074 u56 56),Z6140,(R Z2074 u56 56),(R Z2074 u56 56)⟩⟩,⟨⟨Z164,(R u45 Z3124 45),(R Z7185 u16 16),Z164⟩,⟨(R u113 (R u65 Z866 65) 113),Z4494,Z7761,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1477,Z5283,Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z6436,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3463,(R Z7327 u16 16),(R Z297 u78 78)⟩,⟨Z1026,(R Z4828 u90 90),Z1026,Z1026⟩,⟨(R u94 Z1663 94),(R Z5600 u90 90),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z437 65),Z3690,Z7436,(R u65 Z437 65)⟩,⟨(R u23 Z1154 23),(R Z4989 u90 90),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1889,(R (R Z5752 u63 63) u127 127),Z1889,Z1889⟩,⟨(R u49 Z2590 49),Z6897,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u120 Z2883 120) 128),(R Z7054 u16 16),(R u65 Z29 65)⟩,⟨(R u45 Z634 45),(R (R Z4120 u63 63) u127 127),Z7633,(R u45 Z634 45)⟩,⟨Z1387,(R Z5163 u78 78),Z1387,Z1387⟩,⟨Z2090,(R Z6240 u16 16),Z2090,Z2090⟩⟩,⟨⟨Z185,(R u128 Z3196 128),Z7225,Z185⟩,⟨(R Z931 u90 90),(R (R Z4586 u63 63) u127 127),Z7834,(R Z931 u90 90)⟩,⟨Z1509,(R Z5350 u90 90),Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z6506,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R Z350 u87 87),Z3521,(R Z7349 u16 16),(R Z350 u87 87)⟩,⟨Z1042,Z4863,Z1042,Z1042⟩,⟨Z1756,(R Z5625 u90 90),Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z6793,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z477,Z3739,Z7464,Z477⟩,⟨Z1201,Z5027,Z1201,Z1201⟩,⟨Z1965,(R (R Z5795 u63 63) u127 127),Z1965,Z1965⟩,⟨(R u60 Z2648 60),(R Z6922 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z2958 60),Z7085,(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z4190,Z7683,(R Z748 u16 16)⟩,⟨Z1410,Z5197,Z1410,Z1410⟩,⟨Z2175,Z6298,Z2175,Z2175⟩⟩,⟨⟨(R u65 Z226 65),Z3325,Z7270,(R u65 Z226 65)⟩,⟨Z989,(R (R Z4706 u63 63) u127 127),Z989,Z989⟩,⟨Z1575,Z5391,Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z6620,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3581,(R Z7383 u16 16),(R Z377 u16 16)⟩,⟨Z1099,(R (R Z4908 u78 78) u90 90),Z1099,Z1099⟩,⟨(R u107 Z1815 107),Z5655,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z6823,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3800,Z7506,(R u43 Z519 43)⟩,⟨(R u120 Z1243 120),(R Z5066 u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1992,(R (R Z5862 u63 63) u127 127),Z1992,Z1992⟩,⟨(R u113 Z2713 113),Z6944,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 (R u43 Z3007 43) 60),Z7134,(R u65 Z116 65)⟩,⟨Z810,Z4338,Z7730,Z810⟩,⟨Z1427,(R Z5242 u90 90),Z1427,Z1427⟩,⟨(R u43 Z2213 43),Z6344,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z268,Z3401,(R Z7304 u16 16),Z268⟩,⟨Z1005,(R Z4766 u78 78),Z1005,Z1005⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5472 u63 63) u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2332 45),Z6729,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z394,Z3635,Z7413,Z394⟩,⟨(R u94 Z1132 94),Z4940,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1861,Z5691,Z1861,Z1861⟩,⟨(R u113 Z2550 113),Z6863,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z565,Z3862,Z7561,Z565⟩,⟨Z1280,(R Z5091 u78 78),Z1280,Z1280⟩,⟨Z2046,Z6044,Z2046,Z2046⟩,⟨(R u120 Z2762 120),Z6969,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 (R u120 Z2871 120) 128),Z7012,(R u1 Z12 1)⟩,⟨Z611,(R (R Z4048 u63 63) u127 127),Z7612,Z611⟩,⟨(R Z1328 u30 30),(R Z5143 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u120 Z2078 120),Z6174,(R u120 Z2078 120),(R u120 Z2078 120)⟩⟩,⟨⟨Z172,(R u109 Z3141 109),Z7190,Z172⟩,⟨Z883,Z4546,Z7799,Z883⟩,⟨(R Z1490 u30 30),Z5296,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2241 107),Z6450,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u23 Z308 23),Z3488,(R Z7332 u16 16),(R u23 Z308 23)⟩,⟨Z1030,(R Z4836 u90 90),Z1030,Z1030⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z5608 u90 90),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z455,Z3707,Z7440,Z455⟩,⟨(R u23 Z1158 23),Z4994,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1924 109),Z5756,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z6902,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z2889 120),(R Z7061 u16 16),(R u65 Z34 65)⟩,⟨(R u109 Z663 109),(R Z4144 u78 78),Z7646,(R u109 Z663 109)⟩,⟨Z1391,(R Z5170 u78 78),Z1391,Z1391⟩,⟨(R u120 Z2094 120),(R Z6248 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩⟩,⟨⟨Z189,(R u94 Z3202 94),Z7236,Z189⟩,⟨Z936,Z4628,Z7844,Z936⟩,⟨(R u94 Z1549 94),Z5361,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2275 107),Z6526,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z354,Z3551,(R Z7356 u16 16),Z354⟩,⟨(R u23 Z1056 23),(R (R Z4875 u63 63) u127 127),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1771,(R (R (R Z5631 u63 63) u90 90) u127 127),Z1771,Z1771⟩,⟨(R u49 Z2505 49),Z6800,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z484,Z3759,Z7474,Z484⟩,⟨(R u23 Z1207 23),(R (R Z5035 u63 63) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1976,Z5821,Z1976,Z1976⟩,⟨Z2664,(R Z6927 u16 16),Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 Z2962 60),Z7097,(R u65 Z66 65)⟩,⟨Z753,Z4210,Z7693,Z753⟩,⟨Z1414,Z5206,Z1414,Z1414⟩,⟨Z2195,Z6306,Z2195,Z2195⟩⟩,⟨⟨(R u65 Z233 65),Z3339,Z7281,(R u65 Z233 65)⟩,⟨Z993,(R (R Z4732 u63 63) u127 127),Z993,Z993⟩,⟨(R u23 Z1583 23),(R (R Z5407 u63 63) u127 127),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2320 109),Z6638,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z382,Z3593,(R Z7392 u16 16),Z382⟩,⟨Z1107,(R Z4914 u78 78),Z1107,Z1107⟩,⟨(R u107 Z1828 107),Z5664,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z6834,Z2522,Z2522⟩⟩,⟨⟨(R u43 Z530 43),Z3816,Z7512,(R u43 Z530 43)⟩,⟨(R u120 Z1247 120),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1996,(R Z5968 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2720 113),Z6953,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u107 Z3045 107),Z7160,(R u65 Z126 65)⟩,⟨Z820,(R Z4448 u90 90),Z7744,Z820⟩,⟨(R u60 Z1432 60),Z5252,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2224 43),Z6364,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z272,Z3433,(R Z7310 u16 16),Z272⟩,⟨Z1009,Z4774,Z1009,Z1009⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5487 u63 63) u127 127),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2336 45),Z6736,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z399,Z3649,Z7419,Z399⟩,⟨(R u94 Z1136 94),Z4950,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1870,Z5700,Z1870,Z1870⟩,⟨(R u113 Z2554 113),Z6872,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3868,Z7570,(R Z587 u16 16)⟩,⟨Z1299,(R (R Z5119 u78 78) u90 90),Z1299,Z1299⟩,⟨Z2050,Z6058,Z2050,Z2050⟩,⟨(R u120 Z2771 120),Z6975,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u120 Z2875 120) 128),Z7025,(R u65 Z21 65)⟩,⟨Z615,Z4084,Z7619,Z615⟩,⟨Z1360,(R Z5150 u78 78),Z1360,Z1360⟩,⟨Z2082,Z6186,Z2082,Z2082⟩⟩,⟨⟨Z176,Z3158,Z7196,Z176⟩,⟨Z905,Z4556,Z7812,Z905⟩,⟨(R u94 Z1496 94),Z5305,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6466,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z328,Z3495,(R Z7337 u16 16),Z328⟩,⟨Z1034,Z4840,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5612 u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6779,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z465,Z3713,Z7446,Z465⟩,⟨(R u23 Z1162 23),Z5006,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1939,Z5769,Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z6907,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2928 113),(R Z7065 u16 16),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),(R Z4156 u78 78),Z7663,(R Z693 u16 16)⟩,⟨Z1397,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6265 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z193,(R u128 (R u120 Z3310 120) 128),Z7244,Z193⟩,⟨Z970,(R (R Z4647 u63 63) u127 127),Z970,Z970⟩,⟨(R u94 (R Z1567 u90 90) 94),Z5373,(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,⟨(R u45 Z2301 45),Z6542,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z360,Z3561,(R Z7360 u16 16),Z360⟩,⟨(R Z1089 u87 87),Z4887,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1778,(R Z5638 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2509 113),Z6804,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3764,Z7479,(R (R Z506 u78 78) u90 90)⟩,⟨Z1215,(R (R Z5046 u63 63) u127 127),Z1215,Z1215⟩,⟨Z1984,Z5830,Z1984,Z1984⟩,⟨(R u120 Z2673 120),Z6933,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2989,Z7104,(R u65 Z70 65)⟩,⟨Z764,Z4236,Z7707,Z764⟩,⟨Z1419,Z5214,Z1419,Z1419⟩,⟨Z2200,Z6318,Z2200,Z2200⟩⟩,⟨⟨Z247,Z3359,(R Z7295 u16 16),Z247⟩,⟨Z997,(R (R Z4750 u63 63) u127 127),Z997,Z997⟩,⟨Z1599,(R Z5431 u90 90),Z1599,Z1599⟩,⟨(R u109 Z2324 109),Z6674,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z386,Z3615,Z7400,Z386⟩,⟨Z1122,(R (R (R Z4920 u63 63) u78 78) u127 127),Z1122,Z1122⟩,⟨Z1838,(R (R Z5671 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z6842,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3830,Z7526,(R u107 Z545 107)⟩,⟨Z1257,(R Z5078 u78 78),Z1257,Z1257⟩,⟨Z2020,Z6006,Z2020,Z2020⟩,⟨Z2734,Z6959,Z2734,Z2734⟩⟩⟩,⟨⟨⟨Z139,(R (R u60 Z3074 60) u64 64),Z7167,Z139⟩,⟨(R Z826 u78 78),(R (R (R Z4466 u63 63) u90 90) u127 127),Z7749,(R Z826 u78 78)⟩,⟨Z1445,Z5258,Z1445,Z1445⟩,⟨(R u107 Z2228 107),Z6404,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z283,Z3451,(R Z7317 u16 16),Z283⟩,⟨Z1018,Z4791,Z1018,Z1018⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5587 u90 90),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z6749,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z403,Z3660,Z7424,Z403⟩,⟨Z1140,Z4958,Z1140,Z1140⟩,⟨Z1877,Z5709,Z1877,Z1877⟩,⟨(R u113 Z2558 113),Z6884,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z593,Z3876,Z7576,Z593⟩,⟨(R Z1305 u90 90),(R (R Z5125 u78 78) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2056,Z6074,Z2056,Z2056⟩,⟨(R u120 Z2775 120),Z6982,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2879 120),Z7031,(R u65 Z25 65)⟩,⟨(R u45 Z622 45),Z4116,Z7624,(R u45 Z622 45)⟩,⟨Z1381,(R Z5157 u78 78),Z1381,Z1381⟩,⟨Z2086,Z6218,Z2086,Z2086⟩⟩,⟨⟨Z180,(R (R Z3184 u30 30) u64 64),Z7215,Z180⟩,⟨Z921,Z4568,Z7821,Z921⟩,⟨(R u94 Z1500 94),(R Z5342 u90 90),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2249 43),Z6486,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z335,Z3505,(R Z7341 u16 16),Z335⟩,⟨Z1038,(R (R Z4858 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1731,(R Z5619 u90 90),Z1731,Z1731⟩,⟨(R u128 Z2481 128),Z6787,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z471,Z3721,Z7450,Z471⟩,⟨(R u23 Z1166 23),Z5015,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1956,(R (R Z5782 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2628,(R Z6918 u16 16),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2946,Z7076,(R u1 Z42 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4185 u63 63) u78 78) u127 127),Z7668,(R (R Z697 u16 16) u30 30)⟩,⟨Z1404,(R Z5185 u78 78),Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3319,Z7253,(R u1 Z206 1)⟩,⟨(R Z984 u87 87),Z4688,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5377,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u45 Z2311 45),Z6556,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z369,Z3572,(R Z7377 u16 16),Z369⟩,⟨(R Z1094 u87 87),(R (R Z4903 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1782,(R (R (R Z5646 u63 63) u90 90) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z6813,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3774,Z7489,(R (R Z510 u78 78) u90 90)⟩,⟨Z1239,(R Z5061 u78 78),Z1239,Z1239⟩,⟨Z1988,(R (R Z5846 u63 63) u127 127),Z1988,Z1988⟩,⟨(R u49 Z2688 49),Z6938,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z2996 u90 90) u124 124),Z7114,(R u1 Z89 1)⟩,⟨Z775,Z4266,Z7716,Z775⟩,⟨(R u60 Z1423 60),(R Z5237 u90 90),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2204,Z6332,Z2204,Z2204⟩⟩,⟨⟨Z261,Z3380,(R Z7300 u16 16),Z261⟩,⟨Z1001,(R Z4758 u78 78),Z1001,Z1001⟩,⟨(R Z1619 u87 87),(R Z5438 u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2328 109),Z6719,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z390,Z3619,Z7408,Z390⟩,⟨Z1127,Z4927,Z1127,Z1127⟩,⟨Z1853,Z5682,Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6846,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3858,Z7552,(R u107 Z554 107)⟩,⟨Z1275,(R Z5083 u78 78),Z1275,Z1275⟩,⟨Z2038,(R Z6037 u16 16),Z2038,Z2038⟩,⟨(R Z2757 u56 56),Z6965,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨Z160,Z3105,(R Z7177 u16 16),Z160⟩,⟨(R u49 (R u1 Z840 1) 49),Z4476,Z7755,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5270,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2233 107),Z6422,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z292,Z3456,(R Z7322 u16 16),Z292⟩,⟨Z1022,(R Z4800 u90 90),Z1022,Z1022⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z5593 u90 90),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 Z2361 109),Z6760,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3680,Z7429,(R u1 Z414 1)⟩,⟨(R u23 Z1150 23),(R Z4981 u90 90),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1885,(R (R Z5737 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u49 Z2577 49),Z6889,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z603,(R Z3980 u78 78),Z7589,Z603⟩,⟨Z1311,(R Z5130 u78 78),Z1311,Z1311⟩,⟨Z2064,Z6094,Z2064,Z2064⟩,⟨Z2785,Z6990,Z2785,Z2785⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2839 u87 87) u127 127),Z6997,(R u1 Z4 1)⟩,⟨Z608,Z4032,Z7595,Z608⟩,⟨Z1322,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1322,Z1322⟩,⟨(R Z2075 u56 56),Z6160,(R Z2075 u56 56),(R Z2075 u56 56)⟩⟩,⟨⟨Z165,(R u45 Z3125 45),(R Z7186 u16 16),Z165⟩,⟨(R u113 (R u65 Z872 65) 113),Z4506,Z7763,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1487 u30 30),(R (R Z5284 u63 63) u127 127),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2238 107),Z6438,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z298 u78 78),Z3464,(R Z7328 u16 16),(R Z298 u78 78)⟩,⟨Z1027,(R Z4829 u90 90),Z1027,Z1027⟩,⟨(R u128 (R u94 Z1664 94) 128),(R Z5602 u90 90),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6767 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,Z7437,(R u65 Z440 65)⟩,⟨(R u23 Z1155 23),(R (R (R Z4990 u63 63) u90 90) u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1890,Z5753,Z1890,Z1890⟩,⟨(R u49 Z2591 49),Z6898,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u120 Z2884 120) 128),(R Z7055 u16 16),(R u65 Z30 65)⟩,⟨(R u109 Z657 109),(R Z4124 u78 78),Z7639,(R u109 Z657 109)⟩,⟨Z1388,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1388,Z1388⟩,⟨(R u120 Z2091 120),(R Z6242 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩⟩,⟨⟨Z186,(R u128 (R u94 Z3197 94) 128),Z7227,Z186⟩,⟨Z932,(R (R Z4588 u63 63) u127 127),Z7838,Z932⟩,⟨Z1510,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z6510,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z351 u87 87),Z3540,(R Z7351 u16 16),(R Z351 u87 87)⟩,⟨(R u23 Z1044 23),(R (R Z4867 u63 63) u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1768,(R Z5626 u90 90),Z1768,Z1768⟩,⟨(R u49 Z2495 49),Z6794,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z478,Z3741,Z7465,Z478⟩,⟨(R u23 Z1203 23),(R (R Z5028 u63 63) u127 127),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1967,(R (R Z5806 u63 63) u127 127),Z1967,Z1967⟩,⟨(R Z2651 u56 56),(R Z6924 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z2959 60),Z7089,(R u65 Z63 65)⟩,⟨(R Z749 u16 16),(R Z4202 u90 90),Z7685,(R Z749 u16 16)⟩,⟨Z1411,Z5198,Z1411,Z1411⟩,⟨Z2176,Z6300,Z2176,Z2176⟩⟩,⟨⟨(R u65 Z227 65),Z3326,Z7274,(R u65 Z227 65)⟩,⟨Z990,(R (R Z4707 u63 63) u127 127),Z990,Z990⟩,⟨(R u23 Z1577 23),Z5395,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2316 109),Z6622,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3585,(R Z7386 u16 16),(R Z378 u16 16)⟩,⟨Z1101,(R Z4911 u78 78),Z1101,Z1101⟩,⟨(R u107 Z1818 107),Z5661,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z6824,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3810,Z7507,(R u43 Z521 43)⟩,⟨Z1244,(R Z5067 u78 78),Z1244,Z1244⟩,⟨Z1993,(R (R Z5868 u63 63) u127 127),Z1993,Z1993⟩,⟨(R u113 Z2714 113),Z6946,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 (R u43 Z3009 43) 60),Z7149,(R u65 Z117 65)⟩,⟨Z811,Z4348,Z7741,Z811⟩,⟨(R u60 Z1428 60),(R Z5245 u90 90),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2214 43),Z6350,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z269,Z3417,(R Z7305 u16 16),Z269⟩,⟨Z1006,(R (R (R Z4767 u63 63) u78 78) u127 127),Z1006,Z1006⟩,⟨Z1625,Z5473,Z1625,Z1625⟩,⟨(R u45 Z2333 45),(R Z6732 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z395,Z3637,Z7415,Z395⟩,⟨Z1133,Z4942,Z1133,Z1133⟩,⟨Z1862,Z5693,Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6869,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z573,Z3863,Z7562,Z573⟩,⟨Z1292,(R (R (R Z5101 u63 63) u78 78) u127 127),Z1292,Z1292⟩,⟨Z2047,Z6046,Z2047,Z2047⟩,⟨(R u120 Z2763 120),Z6971,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z2872 120),Z7013,(R u1 Z18 1)⟩,⟨Z612,(R Z4052 u78 78),Z7614,Z612⟩,⟨(R Z1329 u30 30),(R (R (R Z5147 u63 63) u78 78) u127 127),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2079,Z6176,Z2079,Z2079⟩⟩,⟨⟨Z173,(R u109 Z3150 109),Z7191,Z173⟩,⟨Z894,(R (R Z4550 u63 63) u127 127),Z7806,Z894⟩,⟨(R u94 Z1493 94),(R (R Z5297 u63 63) u127 127),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨Z2242,Z6454,Z2242,Z2242⟩⟩,⟨⟨Z309,Z3489,(R Z7333 u16 16),Z309⟩,⟨Z1031,(R (R (R Z4837 u63 63) u90 90) u127 127),Z1031,Z1031⟩,⟨Z1668,(R Z5609 u90 90),Z1668,Z1668⟩,⟨Z2435,(R Z6774 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z459,Z3708,Z7441,Z459⟩,⟨(R u23 Z1159 23),Z4996,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1925 109),(R (R Z5760 u63 63) u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),Z6904,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨Z35,(R u49 Z2902 49),(R Z7062 u16 16),Z35⟩,⟨(R u109 Z664 109),(R Z4146 u78 78),Z7647,(R u109 Z664 109)⟩,⟨Z1393,(R (R (R Z5171 u63 63) u78 78) u127 127),Z1393,Z1393⟩,⟨(R u120 Z2095 120),(R Z6252 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩⟩,⟨⟨Z190,(R u94 Z3204 94),Z7238,Z190⟩,⟨(R u23 Z941 23),Z4644,Z7849,(R u23 Z941 23)⟩,⟨(R u94 Z1554 94),(R (R Z5362 u63 63) u127 127),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2277 107),Z6528,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z356,Z3553,(R Z7357 u16 16),Z356⟩,⟨(R u23 Z1057 23),Z4878,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1772,(R Z5632 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2506 113),Z6801,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z485,Z3760,Z7475,Z485⟩,⟨(R u23 Z1209 23),(R (R Z5041 u63 63) u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1979,(R (R Z5822 u63 63) u127 127),Z1979,Z1979⟩,⟨(R u120 Z2666 120),(R Z6928 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2965,Z7101,(R u65 Z67 65)⟩,⟨Z755,Z4220,Z7694,Z755⟩,⟨Z1416,(R (R Z5207 u63 63) u127 127),Z1416,Z1416⟩,⟨Z2196,Z6308,Z2196,Z2196⟩⟩,⟨⟨(R u65 Z237 65),Z3351,Z7288,(R u65 Z237 65)⟩,⟨Z994,(R Z4733 u78 78),Z994,Z994⟩,⟨Z1584,Z5410,Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6646,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z383,Z3596,(R Z7393 u16 16),Z383⟩,⟨Z1108,(R Z4915 u78 78),Z1108,Z1108⟩,⟨(R u107 Z1830 107),Z5665,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z6835,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3817,Z7517,(R u43 Z531 43)⟩,⟨(R Z1248 u87 87),(R (R Z5075 u78 78) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2006,Z5978,Z2006,Z2006⟩,⟨(R u113 Z2725 113),Z6954,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3047 u124 124) u127 127),Z7161,(R u65 Z127 65)⟩,⟨Z821,(R Z4462 u90 90),Z7745,Z821⟩,⟨(R u60 Z1433 60),Z5253,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2225 43),Z6372,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z273,Z3434,(R Z7312 u16 16),Z273⟩,⟨Z1015,(R (R Z4783 u63 63) u127 127),Z1015,Z1015⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5498 u63 63) u127 127),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),Z6742,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z400,Z3653,Z7420,Z400⟩,⟨Z1137,(R (R Z4951 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1873,(R (R Z5701 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u113 Z2555 113),Z6874,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z588 u16 16),Z3873,Z7571,(R Z588 u16 16)⟩,⟨(R Z1301 u90 90),(R (R Z5120 u78 78) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2051,Z6062,Z2051,Z2051⟩,⟨(R u120 Z2772 120),Z6976,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2876 120),Z7027,(R u65 Z22 65)⟩,⟨Z616,Z4092,Z7620,Z616⟩,⟨Z1361,(R Z5151 u78 78),Z1361,Z1361⟩,⟨(R u120 Z2083 120),Z6194,(R u120 Z2083 120),(R u120 Z2083 120)⟩⟩,⟨⟨Z177,(R (R Z3180 u30 30) u64 64),Z7198,Z177⟩,⟨Z906,Z4558,Z7815,Z906⟩,⟨(R u94 Z1497 94),(R (R Z5306 u63 63) u127 127),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2246 43),Z6476,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z330,Z3496,(R Z7338 u16 16),Z330⟩,⟨Z1035,Z4847,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5616 u63 63) u90 90) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6781,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z466,Z3715,Z7447,Z466⟩,⟨(R u23 Z1163 23),(R (R Z5011 u63 63) u127 127),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1943,(R (R Z5773 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6913,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2934 113),(R Z7066 u16 16),(R u1 Z39 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4168 u78 78),Z7664,(R (R Z694 u16 16) u30 30)⟩,⟨Z1398,(R Z5178 u78 78),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6266 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z194,(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7246,Z194⟩,⟨Z971,(R (R Z4648 u63 63) u127 127),Z971,Z971⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),Z5374,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u45 Z2305 45),Z6550,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z363,Z3564,(R Z7373 u16 16),Z363⟩,⟨(R Z1090 u87 87),(R (R Z4888 u63 63) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1779,(R Z5641 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z6806,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3765,Z7480,(R Z507 u78 78)⟩,⟨Z1218,(R (R Z5050 u63 63) u127 127),Z1218,Z1218⟩,⟨Z1985,(R (R Z5831 u63 63) u127 127),Z1985,Z1985⟩,⟨(R Z2678 u124 124),Z6934,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2993 u124 124),Z7108,(R u65 Z71 65)⟩,⟨Z772,Z4246,Z7709,Z772⟩,⟨(R u60 Z1420 60),(R (R Z5221 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2201,Z6320,Z2201,Z2201⟩⟩,⟨⟨Z249,Z3373,(R Z7296 u16 16),Z249⟩,⟨Z998,(R Z4751 u78 78),Z998,Z998⟩,⟨Z1601,(R Z5433 u90 90),Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z6694,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z387,Z3616,Z7401,Z387⟩,⟨(R u94 Z1123 94),Z4922,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1847,Z5672,Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6843,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3847,Z7527,(R u107 Z547 107)⟩,⟨Z1258,(R Z5080 u78 78),Z1258,Z1258⟩,⟨Z2022,Z6008,Z2022,Z2022⟩,⟨Z2754,Z6960,Z2754,Z2754⟩⟩⟩,⟨⟨⟨Z141,(R (R u60 Z3075 60) u64 64),(R Z7173 u16 16),Z141⟩,⟨(R Z827 u78 78),(R (R (R Z4467 u63 63) u90 90) u127 127),Z7750,(R Z827 u78 78)⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨(R u107 Z2229 107),Z6406,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z285,Z3452,(R Z7318 u16 16),Z285⟩,⟨Z1019,Z4792,Z1019,Z1019⟩,⟨(R u94 Z1652 94),(R Z5588 u90 90),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2357 109),Z6753,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z404,Z3672,Z7426,Z404⟩,⟨(R u94 Z1141 94),Z4961,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1879,Z5711,Z1879,Z1879⟩,⟨Z2574,(R Z6885 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z596,Z3878,Z7578,Z596⟩,⟨Z1306,(R (R (R (R Z5126 u63 63) u78 78) u90 90) u127 127),Z1306,Z1306⟩,⟨Z2058,Z6078,Z2058,Z2058⟩,⟨(R u120 Z2776 120),Z6986,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u120 Z2880 120) 128),Z7032,(R u65 Z26 65)⟩,⟨(R u45 Z625 45),(R (R Z4117 u63 63) u127 127),Z7627,(R u45 Z625 45)⟩,⟨Z1382,(R Z5158 u78 78),Z1382,Z1382⟩,⟨(R u120 Z2087 120),Z6226,(R u120 Z2087 120),(R u120 Z2087 120)⟩⟩,⟨⟨Z181,(R u128 (R u94 Z3188 94) 128),Z7216,Z181⟩,⟨Z922,Z4570,Z7828,Z922⟩,⟨(R u94 Z1501 94),(R Z5343 u90 90),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6494,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R Z347 u87 87),Z3506,(R Z7343 u16 16),(R Z347 u87 87)⟩,⟨Z1039,Z4859,Z1039,Z1039⟩,⟨Z1742,(R Z5620 u90 90),Z1742,Z1742⟩,⟨Z2483,Z6788,Z2483,Z2483⟩⟩,⟨⟨Z472,Z3722,Z7451,Z472⟩,⟨(R u23 Z1167 23),Z5016,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1959,(R (R Z5788 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u60 Z2636 60),(R Z6919 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z2947 60),Z7077,(R u1 Z43 1)⟩,⟨Z724,(R (R (R Z4186 u63 63) u78 78) u127 127),Z7669,Z724⟩,⟨Z1407,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6286 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3321,Z7254,(R u1 Z213 1)⟩,⟨(R Z985 u87 87),(R (R Z4692 u63 63) u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1572,(R (R Z5381 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z6562,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z372,Z3574,(R Z7378 u16 16),Z372⟩,⟨Z1095,(R Z4904 u78 78),Z1095,Z1095⟩,⟨Z1784,(R (R (R Z5652 u63 63) u90 90) u127 127),Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6814,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3793,Z7491,(R (R Z511 u78 78) u90 90)⟩,⟨(R u120 Z1240 120),(R Z5063 u78 78),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1989,(R (R Z5852 u63 63) u127 127),Z1989,Z1989⟩,⟨(R u49 Z2694 49),Z6941,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2997 u90 90),Z7126,(R u1 Z91 1)⟩,⟨Z776,Z4274,Z7721,Z776⟩,⟨Z1424,(R Z5239 u90 90),Z1424,Z1424⟩,⟨Z2205,Z6334,Z2205,Z2205⟩⟩,⟨⟨Z262,Z3392,(R Z7301 u16 16),Z262⟩,⟨Z1002,(R Z4759 u78 78),Z1002,Z1002⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (R Z5442 u63 63) u90 90) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨Z2329,Z6721,Z2329,Z2329⟩⟩,⟨⟨Z391,Z3620,Z7409,Z391⟩,⟨(R u94 Z1129 94),Z4935,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1856,Z5685,Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6857,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3859,Z7553,(R u107 Z556 107)⟩,⟨Z1276,(R Z5086 u78 78),Z1276,Z1276⟩,⟨Z2041,(R Z6038 u16 16),Z2041,Z2041⟩,⟨(R Z2758 u56 56),Z6966,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩⟩,⟨⟨⟨Z161,(R u45 Z3111 45),(R Z7178 u16 16),Z161⟩,⟨(R u49 (R u1 Z846 1) 49),Z4489,Z7756,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5271,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2234 107),Z6426,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3458,(R Z7324 u16 16),(R Z294 u78 78)⟩,⟨Z1023,Z4803,Z1023,Z1023⟩,⟨Z1659,(R Z5596 u90 90),Z1659,Z1659⟩,⟨(R u109 Z2363 109),Z6762,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3683,Z7430,(R u1 Z420 1)⟩,⟨(R u23 Z1151 23),(R Z4982 u90 90),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1886,Z5741,Z1886,Z1886⟩,⟨(R u49 Z2578 49),Z6891,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z604,Z3984,Z7590,Z604⟩,⟨Z1315,(R Z5131 u78 78),Z1315,Z1315⟩,⟨Z2067,Z6118,Z2067,Z2067⟩,⟨Z2787,Z6993,Z2787,Z2787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u120 Z2868 120) 128),Z6998,(R u1 Z8 1)⟩,⟨Z609,Z4044,Z7608,Z609⟩,⟨Z1323,(R Z5138 u78 78),Z1323,Z1323⟩,⟨Z2076,(R Z6170 u16 16),Z2076,Z2076⟩⟩,⟨⟨Z166,(R u109 Z3137 109),Z7188,Z166⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4510 u63 63) u127 127),Z7764,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1488 u30 30),Z5290,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u107 Z2239 107),Z6440,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3465,(R Z7329 u16 16),(R Z299 u78 78)⟩,⟨Z1028,(R Z4830 u90 90),Z1028,Z1028⟩,⟨(R u94 Z1665 94),(R Z5606 u90 90),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z446 65),Z3694,Z7438,(R u65 Z446 65)⟩,⟨(R u23 Z1156 23),Z4992,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u45 Z1892 45),Z5754,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z6899,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z2885 120),(R Z7056 u16 16),(R u65 Z31 65)⟩,⟨(R u109 Z659 109),(R (R Z4138 u78 78) u90 90),Z7641,(R u109 Z659 109)⟩,⟨Z1389,(R Z5166 u78 78),Z1389,Z1389⟩,⟨(R u120 Z2092 120),(R Z6244 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩⟩,⟨⟨Z187,(R u128 (R u94 Z3199 94) 128),Z7228,Z187⟩,⟨(R Z933 u90 90),(R (R Z4618 u63 63) u127 127),Z7840,(R Z933 u90 90)⟩,⟨Z1518,Z5353,Z1518,Z1518⟩,⟨(R u107 Z2272 107),Z6514,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R Z352 u87 87),Z3545,(R Z7354 u16 16),(R Z352 u87 87)⟩,⟨(R u23 Z1045 23),Z4868,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1769,(R Z5627 u90 90),Z1769,Z1769⟩,⟨(R u49 Z2496 49),Z6795,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z479,Z3756,Z7466,Z479⟩,⟨(R u23 Z1204 23),Z5030,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1973,(R (R Z5810 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u120 Z2660 120),(R Z6925 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z2960 60),Z7091,(R u65 Z64 65)⟩,⟨Z750,Z4206,Z7689,Z750⟩,⟨Z1412,Z5202,Z1412,Z1412⟩,⟨Z2177,Z6302,Z2177,Z2177⟩⟩,⟨⟨(R u65 Z231 65),Z3327,Z7276,(R u65 Z231 65)⟩,⟨Z991,(R (R Z4708 u63 63) u127 127),Z991,Z991⟩,⟨Z1578,(R (R Z5396 u63 63) u127 127),Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z6624,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z380,Z3589,(R Z7388 u16 16),Z380⟩,⟨Z1102,(R Z4912 u78 78),Z1102,Z1102⟩,⟨(R u107 Z1819 107),(R (R Z5662 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z6825,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3811,Z7508,(R u43 Z522 43)⟩,⟨(R u120 Z1245 120),(R Z5068 u78 78),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1994,Z5903,Z1994,Z1994⟩,⟨(R u113 Z2718 113),Z6947,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u43 Z3015 43),Z7152,(R u65 Z118 65)⟩,⟨Z812,(R Z4430 u90 90),Z7742,Z812⟩,⟨(R u60 Z1429 60),(R (R (R Z5246 u63 63) u90 90) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2222 43),Z6352,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z270,Z3418,(R Z7307 u16 16),Z270⟩,⟨Z1007,(R Z4771 u90 90),Z1007,Z1007⟩,⟨Z1630,Z5475,Z1630,Z1630⟩,⟨(R u45 Z2334 45),Z6733,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z396,Z3639,Z7416,Z396⟩,⟨Z1134,Z4944,Z1134,Z1134⟩,⟨Z1863,Z5696,Z1863,Z1863⟩,⟨(R u113 Z2552 113),Z6870,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z579,Z3864,Z7567,Z579⟩,⟨Z1293,(R (R Z5115 u78 78) u90 90),Z1293,Z1293⟩,⟨Z2048,Z6050,Z2048,Z2048⟩,⟨Z2768,Z6972,Z2768,Z2768⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2873 120),Z7020,(R u65 Z19 65)⟩,⟨Z613,(R Z4072 u90 90),Z7616,Z613⟩,⟨(R Z1330 u30 30),(R Z5148 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2080,Z6178,Z2080,Z2080⟩⟩,⟨⟨Z174,(R u109 Z3151 109),Z7192,Z174⟩,⟨Z897,(R (R Z4552 u63 63) u127 127),Z7809,Z897⟩,⟨(R u94 Z1494 94),Z5301,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2243 43),Z6456,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u23 Z310 23),Z3491,(R Z7335 u16 16),(R u23 Z310 23)⟩,⟨Z1032,Z4838,Z1032,Z1032⟩,⟨(R u128 Z1671 128),(R Z5610 u90 90),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R Z2457 u16 16),(R Z6775 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z460,Z3710,Z7442,Z460⟩,⟨(R u23 Z1160 23),(R (R Z5001 u63 63) u127 127),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1930 109),Z5762,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),Z6905,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2921 113),(R Z7063 u16 16),(R u1 Z36 1)⟩,⟨(R Z665 u78 78),(R Z4150 u78 78),Z7648,(R Z665 u78 78)⟩,⟨Z1394,(R Z5172 u78 78),Z1394,Z1394⟩,⟨Z2097,(R Z6256 u16 16),Z2097,Z2097⟩⟩,⟨⟨Z191,(R u128 (R u120 Z3304 120) 128),Z7240,Z191⟩,⟨(R u23 Z954 23),(R (R Z4645 u63 63) u127 127),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u94 Z1560 94),Z5371,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2299 45),Z6538,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z357,Z3557,(R Z7358 u16 16),Z357⟩,⟨Z1067,Z4881,Z1067,Z1067⟩,⟨Z1774,(R Z5636 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6802,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z489,Z3762,Z7476,Z489⟩,⟨Z1212,Z5042,Z1212,Z1212⟩,⟨Z1981,Z5826,Z1981,Z1981⟩,⟨(R u120 Z2667 120),(R Z6929 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2971,Z7102,(R u65 Z68 65)⟩,⟨Z756,Z4224,Z7695,Z756⟩,⟨(R u60 Z1417 60),(R Z5209 u90 90),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2197,Z6310,Z2197,Z2197⟩⟩,⟨⟨(R u65 Z239 65),Z3352,(R Z7293 u16 16),(R u65 Z239 65)⟩,⟨Z995,Z4736,Z995,Z995⟩,⟨(R u23 Z1586 23),(R (R Z5411 u63 63) u127 127),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2322 109),Z6658,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z384,Z3613,Z7398,Z384⟩,⟨Z1111,(R Z4916 u78 78),Z1111,Z1111⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6837,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u43 Z532 43),Z3818,Z7520,(R u43 Z532 43)⟩,⟨Z1254,(R Z5076 u78 78),Z1254,Z1254⟩,⟨Z2017,Z5986,Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z6955,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u60 Z3067 60),Z7163,(R u65 Z128 65)⟩,⟨(R Z824 u78 78),(R Z4464 u90 90),Z7746,(R Z824 u78 78)⟩,⟨Z1434,Z5256,Z1434,Z1434⟩,⟨(R u107 Z2226 107),Z6386,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z276,Z3437,(R Z7315 u16 16),Z276⟩,⟨Z1016,Z4789,Z1016,Z1016⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5502 u63 63) u127 127),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),Z6743,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z401,Z3654,Z7421,Z401⟩,⟨(R u94 Z1138 94),(R Z4953 u90 90),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1875,(R (R Z5707 u63 63) u127 127),Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z6875,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z590 u16 16),Z3874,Z7573,(R Z590 u16 16)⟩,⟨(R Z1302 u90 90),(R (R Z5121 u78 78) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2053,Z6070,Z2053,Z2053⟩,⟨(R u120 Z2773 120),Z6978,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u120 Z2877 120) 128),Z7028,(R u65 Z23 65)⟩,⟨Z617,Z4100,Z7621,Z617⟩,⟨Z1362,(R Z5152 u78 78),Z1362,Z1362⟩,⟨Z2084,Z6206,Z2084,Z2084⟩⟩,⟨⟨Z178,(R (R Z3181 u30 30) u64 64),Z7200,Z178⟩,⟨Z907,Z4560,Z7819,Z907⟩,⟨(R u94 Z1498 94),(R (R Z5312 u63 63) u127 127),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2247 43),Z6478,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z331,Z3498,(R Z7339 u16 16),Z331⟩,⟨Z1036,(R (R Z4848 u63 63) u127 127),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5617 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2477 128),Z6782,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z469,Z3716,Z7448,Z469⟩,⟨(R u23 Z1164 23),Z5012,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1949,Z5774,Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z6915,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2937 113),Z7071,(R u1 Z40 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4172 u78 78),Z7665,(R (R Z695 u16 16) u30 30)⟩,⟨Z1399,(R Z5181 u78 78),Z1399,Z1399⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6269 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3317,Z7249,(R u1 Z195 1)⟩,⟨Z982,(R (R Z4672 u63 63) u127 127),Z982,Z982⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5375,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u45 Z2309 45),Z6552,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z365,Z3569,(R Z7374 u16 16),Z365⟩,⟨(R Z1091 u87 87),(R (R Z4893 u63 63) u127 127),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1780,(R (R (R Z5642 u63 63) u90 90) u127 127),Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z6808,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3767,Z7483,(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1227 u56 56),(R (R Z5056 u63 63) u127 127),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1986,(R (R Z5837 u63 63) u127 127),Z1986,Z1986⟩,⟨Z2681,Z6935,Z2681,Z2681⟩⟩⟩,⟨⟨⟨Z87,(R (R Z2994 u90 90) u124 124),Z7110,Z87⟩,⟨Z773,Z4248,Z7710,Z773⟩,⟨Z1421,(R Z5235 u90 90),Z1421,Z1421⟩,⟨Z2202,Z6326,Z2202,Z2202⟩⟩,⟨⟨Z251,Z3375,(R Z7297 u16 16),Z251⟩,⟨Z999,(R Z4752 u78 78),Z999,Z999⟩,⟨Z1604,(R Z5435 u90 90),Z1604,Z1604⟩,⟨(R u109 Z2326 109),Z6713,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z388,Z3617,Z7405,Z388⟩,⟨Z1124,(R Z4924 u90 90),Z1124,Z1124⟩,⟨Z1849,Z5678,Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6844,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3848,Z7529,(R u107 Z548 107)⟩,⟨Z1267,(R Z5081 u78 78),Z1267,Z1267⟩,⟨Z2032,Z6014,Z2032,Z2032⟩,⟨(R Z2755 u56 56),Z6961,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨Z158,(R (R u60 Z3077 60) u64 64),(R Z7175 u16 16),Z158⟩,⟨Z828,(R (R (R Z4468 u63 63) u90 90) u127 127),Z7752,Z828⟩,⟨Z1456,Z5261,Z1456,Z1456⟩,⟨(R u107 Z2230 107),Z6410,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z286,Z3454,(R Z7320 u16 16),Z286⟩,⟨Z1020,Z4794,Z1020,Z1020⟩,⟨(R u94 Z1653 94),(R Z5589 u90 90),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2358 109),Z6754,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z405,Z3675,Z7427,Z405⟩,⟨Z1144,(R (R Z4965 u63 63) u127 127),Z1144,Z1144⟩,⟨Z1883,(R (R Z5716 u63 63) u127 127),Z1883,Z1883⟩,⟨Z2575,Z6886,Z2575,Z2575⟩⟩,⟨⟨Z597,Z3879,Z7584,Z597⟩,⟨Z1309,(R Z5127 u78 78),Z1309,Z1309⟩,⟨Z2060,Z6086,Z2060,Z2060⟩,⟨Z2777,Z6987,Z2777,Z2777⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u120 Z2881 120) 128),Z7034,(R u65 Z27 65)⟩,⟨(R u45 Z627 45),(R (R Z4118 u63 63) u127 127),Z7628,(R u45 Z627 45)⟩,⟨Z1383,(R Z5159 u78 78),Z1383,Z1383⟩,⟨Z2088,(R Z6234 u16 16),Z2088,Z2088⟩⟩,⟨⟨Z182,(R u94 Z3191 94),Z7217,Z182⟩,⟨Z928,Z4572,Z7830,Z928⟩,⟨Z1503,(R Z5344 u90 90),Z1503,Z1503⟩,⟨(R u43 Z2251 43),Z6496,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z348,Z3512,(R Z7345 u16 16),Z348⟩,⟨Z1040,Z4860,Z1040,Z1040⟩,⟨Z1754,(R Z5623 u90 90),Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6790,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z475,Z3733,Z7462,Z475⟩,⟨(R u23 Z1168 23),(R (R Z5020 u63 63) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1961,Z5790,Z1961,Z1961⟩,⟨(R u60 Z2637 60),(R Z6920 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z2950 60),Z7078,(R u1 Z44 1)⟩,⟨(R Z746 u16 16),(R (R (R Z4187 u63 63) u78 78) u127 127),Z7671,(R Z746 u16 16)⟩,⟨Z1408,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6288 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3322,Z7255,(R u65 Z221 65)⟩,⟨Z986,Z4704,Z986,Z986⟩,⟨Z1573,Z5382,Z1573,Z1573⟩,⟨(R u109 Z2313 109),Z6564,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3575,(R Z7379 u16 16),(R Z374 u16 16)⟩,⟨Z1096,(R Z4905 u78 78),Z1096,Z1096⟩,⟨(R u43 Z1789 43),Z5653,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z6816,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z512,Z3794,Z7497,Z512⟩,⟨Z1241,(R Z5064 u78 78),Z1241,Z1241⟩,⟨Z1990,Z5855,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6942,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2998 u90 90) u124 124),Z7131,(R u1 Z100 1)⟩,⟨Z808,(R (R Z4310 u63 63) u127 127),Z7725,Z808⟩,⟨Z1425,(R Z5240 u90 90),Z1425,Z1425⟩,⟨Z2206,Z6336,Z2206,Z2206⟩⟩,⟨⟨Z263,Z3395,(R Z7302 u16 16),Z263⟩,⟨Z1003,(R Z4760 u78 78),Z1003,Z1003⟩,⟨(R Z1621 u127 127),(R (R Z5453 u63 63) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2330 45),Z6725,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z392,Z3632,Z7411,Z392⟩,⟨(R u94 Z1130 94),(R (R Z4936 u63 63) u127 127),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1858,(R (R Z5686 u63 63) u127 127),Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z6859,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3860,Z7555,(R u107 Z557 107)⟩,⟨Z1278,(R (R (R Z5087 u63 63) u78 78) u127 127),Z1278,Z1278⟩,⟨Z2043,(R Z6040 u16 16),Z2043,Z2043⟩,⟨Z2759,Z6967,Z2759,Z2759⟩⟩⟩,⟨⟨⟨Z162,(R u45 Z3113 45),(R Z7183 u16 16),Z162⟩,⟨(R u49 (R u1 Z849 1) 49),Z4491,Z7757,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5272,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2235 107),Z6430,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3460,(R Z7325 u16 16),(R Z295 u78 78)⟩,⟨Z1024,Z4805,Z1024,Z1024⟩,⟨(R u128 Z1661 128),(R (R (R Z5597 u63 63) u90 90) u127 127),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R Z2381 u78 78),(R Z6764 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z429,Z3684,Z7432,Z429⟩,⟨(R u23 Z1152 23),(R Z4985 u90 90),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1887,(R (R Z5742 u63 63) u127 127),Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z6895,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z605,Z4010,Z7591,Z605⟩,⟨Z1316,(R Z5132 u78 78),Z1316,Z1316⟩,⟨(R Z2072 u56 56),Z6120,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z2808 u56 56) u63 63),Z6994,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2869 120),Z6999,(R u1 Z9 1)⟩,⟨Z610,(R (R Z4047 u63 63) u127 127),Z7610,Z610⟩,⟨Z1327,(R Z5142 u78 78),Z1327,Z1327⟩,⟨Z2077,(R Z6172 u16 16),Z2077,Z2077⟩⟩,⟨⟨Z167,(R u109 Z3139 109),Z7189,Z167⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4512 u63 63) u127 127),Z7766,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1489 u30 30),(R (R Z5291 u63 63) u127 127),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2240 107),Z6442,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z300,Z3467,(R Z7330 u16 16),Z300⟩,⟨Z1029,(R Z4833 u90 90),Z1029,Z1029⟩,⟨(R u128 (R u94 Z1666 94) 128),(R (R (R Z5607 u63 63) u90 90) u127 127),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6771 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z449 65),Z3696,Z7439,(R u65 Z449 65)⟩,⟨(R u23 Z1157 23),Z4993,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u109 Z1918 109),Z5755,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R Z6901 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u120 Z2886 120) 128),(R Z7058 u16 16),(R u65 Z32 65)⟩,⟨(R u109 Z660 109),(R Z4142 u78 78),Z7644,(R u109 Z660 109)⟩,⟨Z1390,(R Z5167 u78 78),Z1390,Z1390⟩,⟨Z2093,(R Z6246 u16 16),Z2093,Z2093⟩⟩,⟨⟨Z188,(R u128 (R u94 Z3200 94) 128),Z7234,Z188⟩,⟨(R Z934 u90 90),(R (R Z4620 u63 63) u127 127),Z7843,(R Z934 u90 90)⟩,⟨(R u94 Z1547 94),Z5358,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2273 107),Z6518,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z353,Z3546,(R Z7355 u16 16),Z353⟩,⟨(R u23 Z1046 23),Z4874,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1770,(R Z5630 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2499 49),Z6796,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z483,Z3758,Z7470,Z483⟩,⟨(R u23 Z1206 23),Z5031,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1975,(R (R Z5816 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u120 Z2661 120),(R Z6926 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z2961 60),Z7092,(R u65 Z65 65)⟩,⟨Z752,Z4208,Z7691,Z752⟩,⟨Z1413,Z5203,Z1413,Z1413⟩,⟨Z2178,Z6304,Z2178,Z2178⟩⟩,⟨⟨(R u65 Z232 65),Z3328,Z7279,(R u65 Z232 65)⟩,⟨Z992,(R (R Z4729 u63 63) u127 127),Z992,Z992⟩,⟨(R u23 Z1580 23),Z5398,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2319 109),Z6630,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z381,Z3591,(R Z7390 u16 16),Z381⟩,⟨Z1105,(R Z4913 u78 78),Z1105,Z1105⟩,⟨(R u107 Z1827 107),Z5663,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3813,Z7510,(R u43 Z528 43)⟩,⟨(R u120 Z1246 120),(R Z5071 u78 78),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1995,Z5962,Z1995,Z1995⟩,⟨(R u113 Z2719 113),Z6949,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u107 Z3041 107),Z7158,(R u65 Z125 65)⟩,⟨Z813,(R Z4440 u90 90),Z7743,Z813⟩,⟨(R u60 Z1431 60),Z5248,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2223 43),Z6356,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z271,Z3432,(R Z7308 u16 16),Z271⟩,⟨Z1008,Z4773,Z1008,Z1008⟩,⟨(R (R Z1646 u16 16) u30 30),Z5482,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2335 45),Z6734,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z397,Z3641,Z7417,Z397⟩,⟨(R u94 Z1135 94),Z4946,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1866,(R (R Z5697 u63 63) u127 127),Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6871,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3866,Z7568,(R Z586 u16 16)⟩,⟨Z1296,(R (R Z5117 u78 78) u90 90),Z1296,Z1296⟩,⟨Z2049,Z6052,Z2049,Z2049⟩,⟨Z2770,Z6974,Z2770,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u120 Z2874 120) 128),Z7024,(R u65 Z20 65)⟩,⟨Z614,Z4082,Z7618,Z614⟩,⟨(R Z1333 u30 30),(R Z5149 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u120 Z2081 120),Z6182,(R u120 Z2081 120),(R u120 Z2081 120)⟩⟩,⟨⟨Z175,(R Z3153 u127 127),Z7194,Z175⟩,⟨Z904,Z4554,Z7810,Z904⟩,⟨(R u94 Z1495 94),(R (R Z5302 u63 63) u127 127),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2244 43),Z6464,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u23 Z320 23),Z3493,(R Z7336 u16 16),(R u23 Z320 23)⟩,⟨Z1033,Z4839,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5611 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6777 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z463,Z3712,Z7445,Z463⟩,⟨(R u23 Z1161 23),Z5002,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1931 109),(R (R Z5767 u63 63) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z6906,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2924 113),(R Z7064 u16 16),(R u1 Z37 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4152 u78 78),Z7650,(R (R Z692 u16 16) u30 30)⟩,⟨Z1395,(R Z5173 u78 78),Z1395,Z1395⟩,⟨Z2102,(R Z6264 u16 16),Z2102,Z2102⟩⟩,⟨⟨Z192,(R u128 (R u120 Z3305 120) 128),Z7242,Z192⟩,⟨Z960,(R (R Z4646 u63 63) u127 127),Z960,Z960⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),(R (R Z5372 u63 63) u127 127),(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u45 Z2300 45),Z6540,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z359,Z3560,(R Z7359 u16 16),Z359⟩,⟨Z1078,(R (R Z4882 u63 63) u127 127),Z1078,Z1078⟩,⟨Z1775,(R (R (R Z5637 u63 63) u90 90) u127 127),Z1775,Z1775⟩,⟨(R u113 Z2508 113),Z6803,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z500,Z3763,Z7477,Z500⟩,⟨Z1213,Z5045,Z1213,Z1213⟩,⟨Z1982,(R (R Z5827 u63 63) u127 127),Z1982,Z1982⟩,⟨Z2670,(R Z6930 u16 16),Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2978,Z7103,(R u65 Z69 65)⟩,⟨Z758,Z4232,Z7706,Z758⟩,⟨Z1418,Z5210,Z1418,Z1418⟩,⟨Z2199,Z6312,Z2199,Z2199⟩⟩,⟨⟨Z244,Z3357,(R Z7294 u16 16),Z244⟩,⟨Z996,Z4743,Z996,Z996⟩,⟨(R u23 Z1589 23),(R (R Z5417 u63 63) u127 127),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2323 109),Z6666,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z385,Z3614,Z7399,Z385⟩,⟨Z1114,(R Z4919 u78 78),Z1114,Z1114⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6840,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3823,Z7525,(R u107 Z542 107)⟩,⟨Z1255,(R Z5077 u78 78),Z1255,Z1255⟩,⟨Z2018,Z5990,Z2018,Z2018⟩,⟨Z2731,Z6957,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u60 Z3073 60) u64 64),Z7164,(R u65 Z130 65)⟩,⟨(R Z825 u78 78),(R (R (R Z4465 u63 63) u90 90) u127 127),Z7748,(R Z825 u78 78)⟩,⟨Z1444,(R (R Z5257 u63 63) u127 127),Z1444,Z1444⟩,⟨(R u107 Z2227 107),Z6402,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z277,Z3439,(R Z7316 u16 16),Z277⟩,⟨Z1017,Z4790,Z1017,Z1017⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5508 u63 63) u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2339 45),(R Z6748 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z402,Z3656,Z7423,Z402⟩,⟨(R u94 Z1139 94),Z4957,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1876,Z5708,Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z6879,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z591 u16 16),Z3875,Z7574,(R Z591 u16 16)⟩,⟨(R Z1304 u90 90),(R (R Z5122 u78 78) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2054,Z6072,Z2054,Z2054⟩,⟨(R u120 Z2774 120),Z6980,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z2878 120),Z7029,(R u65 Z24 65)⟩,⟨Z618,Z4114,Z7623,Z618⟩,⟨Z1371,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1371,Z1371⟩,⟨(R u120 Z2085 120),Z6214,(R u120 Z2085 120),(R u120 Z2085 120)⟩⟩,⟨⟨Z179,(R (R Z3182 u30 30) u64 64),Z7205,Z179⟩,⟨Z908,Z4562,Z7820,Z908⟩,⟨(R u94 Z1499 94),(R (R Z5326 u63 63) u127 127),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6484,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z333,Z3500,(R Z7340 u16 16),Z333⟩,⟨Z1037,Z4849,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5618 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2480 128),Z6783,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z470,Z3719,Z7449,Z470⟩,⟨(R u23 Z1165 23),Z5013,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1955,(R (R Z5778 u63 63) u127 127),Z1955,Z1955⟩,⟨Z2626,(R Z6917 u16 16),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2942,Z7074,(R u1 Z41 1)⟩,⟨(R Z696 u30 30),(R Z4184 u78 78),Z7667,(R Z696 u30 30)⟩,⟨Z1403,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3318,Z7251,(R u1 Z200 1)⟩,⟨(R Z983 u87 87),Z4676,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z5376,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u45 Z2310 45),Z6554,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z366,Z3570,(R Z7375 u16 16),Z366⟩,⟨Z1093,(R (R Z4897 u63 63) u127 127),Z1093,Z1093⟩,⟨Z1781,(R Z5645 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3773,Z7484,(R Z509 u90 90)⟩,⟨Z1238,(R Z5057 u78 78),Z1238,Z1238⟩,⟨Z1987,(R (R Z5842 u63 63) u127 127),Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6936,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z2995 u90 90) u124 124),Z7112,Z88⟩,⟨Z774,(R (R Z4252 u63 63) u127 127),Z7714,Z774⟩,⟨(R u60 Z1422 60),(R Z5236 u90 90),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2203,Z6328,Z2203,Z2203⟩⟩,⟨⟨Z258,Z3378,(R Z7299 u16 16),Z258⟩,⟨Z1000,(R (R Z4755 u78 78) u90 90),Z1000,Z1000⟩,⟨Z1610,(R Z5437 u90 90),Z1610,Z1610⟩,⟨(R u109 Z2327 109),(R Z6715 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z389,Z3618,Z7406,Z389⟩,⟨(R u94 Z1126 94),Z4925,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1850,(R (R Z5679 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6845,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3854,Z7550,(R u107 Z551 107)⟩,⟨Z1270,(R Z5082 u78 78),Z1270,Z1270⟩,⟨Z2035,Z6034,Z2035,Z2035⟩,⟨(R Z2756 u56 56),Z6963,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨Z159,(R (R u60 Z3078 60) u64 64),(R Z7176 u16 16),Z159⟩,⟨(R Z829 u78 78),Z4474,Z7754,(R Z829 u78 78)⟩,⟨(R Z1460 u90 90),(R (R Z5267 u63 63) u127 127),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2232 107),Z6418,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z289,Z3455,(R Z7321 u16 16),Z289⟩,⟨Z1021,(R (R Z4798 u63 63) u127 127),Z1021,Z1021⟩,⟨(R u94 Z1654 94),(R Z5592 u90 90),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2360 109),Z6758,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z406,Z3677,Z7428,Z406⟩,⟨(R u23 Z1149 23),(R Z4979 u90 90),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1884,(R (R Z5731 u63 63) u127 127),Z1884,Z1884⟩,⟨(R u49 Z2576 49),Z6888,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z602,Z3881,Z7586,Z602⟩,⟨Z1310,(R Z5128 u78 78),Z1310,Z1310⟩,⟨Z2062,Z6088,Z2062,Z2062⟩,⟨Z2780,Z6988,Z2780,Z2780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z2882 120),(R Z7053 u16 16),(R u65 Z28 65)⟩,⟨(R u45 Z628 45),(R (R Z4119 u63 63) u127 127),Z7630,(R u45 Z628 45)⟩,⟨Z1385,(R Z5160 u78 78),Z1385,Z1385⟩,⟨(R u120 Z2089 120),(R Z6236 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩⟩,⟨⟨Z184,(R u94 Z3193 94),Z7223,Z184⟩,⟨(R Z930 u90 90),Z4584,Z7833,(R Z930 u90 90)⟩,⟨Z1505,(R Z5346 u90 90),Z1505,Z1505⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6502,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R Z349 u87 87),Z3517,(R Z7348 u16 16),(R Z349 u87 87)⟩,⟨Z1041,Z4861,Z1041,Z1041⟩,⟨Z1755,(R (R (R Z5624 u63 63) u90 90) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z6791,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z476,Z3735,Z7463,Z476⟩,⟨(R u23 Z1173 23),Z5021,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1962,Z5794,Z1962,Z1962⟩,⟨(R u60 Z2643 60),(R Z6921 u16 16),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u60 Z2957 60),Z7079,(R u1 Z45 1)⟩,⟨(R Z747 u16 16),(R (R (R Z4188 u63 63) u78 78) u127 127),Z7678,(R Z747 u16 16)⟩,⟨Z1409,(R Z5195 u90 90),Z1409,Z1409⟩,⟨Z2155,Z6296,Z2155,Z2155⟩⟩,⟨⟨(R u65 Z225 65),Z3324,Z7266,(R u65 Z225 65)⟩,⟨(R Z988 u87 87),(R (R Z4705 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u23 Z1574 23),Z5384,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2314 109),Z6608,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3578,(R Z7381 u16 16),(R Z375 u16 16)⟩,⟨Z1098,(R Z4906 u78 78),Z1098,Z1098⟩,⟨Z1807,Z5654,Z1807,Z1807⟩,⟨(R u113 Z2516 113),Z6819,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3799,Z7502,(R u43 Z516 43)⟩,⟨(R u120 Z1242 120),(R Z5065 u78 78),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1991,(R (R Z5856 u63 63) u127 127),Z1991,Z1991⟩,⟨(R u113 Z2712 113),Z6943,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2999,Z7132,(R u65 Z115 65)⟩,⟨Z809,(R (R Z4312 u63 63) u127 127),Z7728,Z809⟩,⟨(R u60 Z1426 60),(R Z5241 u90 90),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2212 43),Z6342,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z267,Z3399,(R Z7303 u16 16),Z267⟩,⟨Z1004,(R Z4763 u78 78),Z1004,Z1004⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5463 u63 63) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 Z2331 45),Z6726,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z393,Z3633,Z7412,Z393⟩,⟨Z1131,(R Z4939 u90 90),Z1131,Z1131⟩,⟨Z1859,Z5688,Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z6860,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3861,Z7558,(R u107 Z558 107)⟩,⟨Z1279,(R (R Z5089 u78 78) u90 90),Z1279,Z1279⟩,⟨Z2044,Z6042,Z2044,Z2044⟩,⟨(R Z2760 u56 56),Z6968,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨Z163,(R u45 Z3115 45),(R Z7184 u16 16),Z163⟩,⟨(R u49 (R u1 Z850 1) 49),Z4492,Z7759,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,(R (R Z5276 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u107 Z2236 107),Z6434,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z296,Z3462,(R Z7326 u16 16),Z296⟩,⟨Z1025,(R (R Z4812 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u94 Z1662 94),(R Z5598 u90 90),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,Z7434,(R u65 Z434 65)⟩,⟨(R u23 Z1153 23),(R Z4986 u90 90),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1888,(R (R Z5746 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6896,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z606,Z4012,Z7592,Z606⟩,⟨Z1317,(R Z5133 u78 78),Z1317,Z1317⟩,⟨(R Z2073 u56 56),Z6124,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 Z2816 120),Z6995,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38832 ok38832)
