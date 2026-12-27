import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s24727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 123159530176596) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 747687708834709540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13503521126143666995278)) (node (node (lf 110512261111941) (lf 1116982328389730334) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040386703) (lf 950349691261059092) (lf 16040386703) (lf 16040386703)) (node (lf 1728711) (lf 6789149506826970382372) (lf 1728711) (lf 1728711)) (lf 139104933028053)) (node (node (lf 82814444134824463330082835) (lf 7084261376612771282968) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136902151184537) (lf 130856045215854) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843423) (lf 1044938479454978096) (lf 1843423) (lf 1843423)) (lf 9335178535360133824700)) (node (node (lf 10478164980977407000588) (lf 1144052852273938460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 855771899526365196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3260711))) (node (node (node (lf 1409359877) (lf 3277175) (lf 1409359877) (lf 1409359877)) (node (lf 97318121808009) (lf 8265042170506912530496) (lf 97318121808009) (lf 97318121808009)) (node (lf 123709085573321) (lf 792727003643379754) (lf 123709085573321) (lf 123709085573321)) (lf 62129856946281)) (node (node (lf 7453250302387237781643) (lf 14227767331) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974449) (lf 950350791846445092) (lf 1974449) (lf 1974449)) (node (lf 5973286937) (lf 855787294299766820) (lf 5973286937) (lf 5973286937)) (lf 17114783987)) (node (node (lf 117108257235091) (lf 139648178307096) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126003272882405530) (lf 16376389748) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 876645) (lf 8560226100085774745656) (lf 876645) (lf 876645)) (lf 3252619)) (node (node (lf 10805829785) (lf 8855301933377975222302) (lf 10805829785) (lf 10805829785)) (node (lf 57729796874249) (lf 846773496364531724) (lf 57729796874249) (lf 57729796874249)) (lf 132506789404873) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 1925291) (lf 9372062998708729348180) (lf 1925291) (lf 1925291)) (node (lf 679955) (lf 11812470832) (lf 679955) (lf 679955)) (lf 132507192107217)) (node (node (lf 13892706439) (lf 16912449571) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 14966620196) (lf 16443138213) (lf 16443138213)) (node (lf 614427) (lf 8560118003799113007142) (lf 614427) (lf 614427)) (lf 1121531563521802424)) (node (node (lf 10671546515) (lf 1144001175226662940) (lf 10671546515) (lf 10671546515)) (node (lf 2089151) (lf 6125057697579801018376) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 15839232108) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 1368227) (lf 138549740404776) (lf 1368227) (lf 1368227)) (node (lf 1695947) (lf 738678309348737038) (lf 1695947) (lf 1695947)) (lf 9150666052579048063144) (lf 3342661))) (node (node (node (lf 9740061028098481635332) (lf 548892) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879669903) (lf 1004396184787566604) (lf 11879669903) (lf 11879669903)) (node (lf 729159) (lf 129754989854828) (lf 729159) (lf 729159)) (lf 2007157)) (node (node (lf 10805682313) (lf 1135012670153392192) (lf 10805682313) (lf 10805682313)) (node (lf 1098981675520786580) (lf 950360688390766642) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510321749) (lf 1044938479052324906) (lf 6510321749) (lf 6510321749)) (lf 2089211)) (node (node (lf 7969822190145161576596) (lf 1116998268757737500) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1614019) (lf 882808890184990728) (lf 1614019) (lf 1614019)) (lf 15906676933) (lf 3440925)) (node (node (lf 15503515783) (lf 131954281152576) (lf 15503515783) (lf 15503515783)) (node (lf 15906611341) (lf 792721505279934484) (lf 15906611341) (lf 15906611341)) (lf 1941613) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 139652204838996) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 103365100175396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192058063)) (node (node (lf 110512261243017) (lf 11274838056) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731336846) (lf 14966489108) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023623) (lf 6494019616045590200356) (lf 2023623) (lf 2023623)) (lf 16712114389)) (node (node (lf 1220629) (lf 7379454317788934766616) (lf 1220629) (lf 1220629)) (node (lf 12819341483) (lf 14161526846) (lf 12819341483) (lf 12819341483)) (node (lf 1843297) (lf 12617908272) (lf 1843297) (lf 1843297)) (lf 14093884496544902398014)) (node (node (lf 1302559) (lf 105563719991326) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 10738565132) (lf 13893181639) (lf 13893181639)) (lf 57731273269289) (lf 3195179))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 8855365002464456196160) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948559) (lf 882798996190953514) (lf 16174948559) (lf 16174948559)) (lf 62129856913457)) (node (node (lf 1155211) (lf 15033172003) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 950357388916310052) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 1062952877159186468) (lf 16711885013) (lf 16711885013)) (lf 66528440393785)) (node (node (lf 14295441557) (lf 9150449835259330035736) (lf 14295441557) (lf 14295441557)) (node (lf 2072765) (lf 720654014831771656) (lf 2072765) (lf 2072765)) (node (lf 1925349) (lf 1044942878306795588) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 15100813471) (lf 8855446048566051340318) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877768) (lf 101164465455116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108608430249) (lf 3375425))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 2885984269) (lf 950349690455752712) (lf 2885984269) (lf 2885984269)) (node (lf 1728659) (lf 1044932980823097394) (lf 1728659) (lf 1728659)) (lf 132507057856689)) (node (node (lf 10671480971) (lf 17046986878) (lf 10671480971) (lf 10671480971)) (node (lf 12416491669) (lf 116011094556710) (lf 12416491669) (lf 12416491669)) (node (lf 1810635) (lf 1044938478783889446) (lf 1810635) (lf 1810635)) (lf 2056315)) (node (node (lf 31337759301641) (lf 1008898681950502940) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738356228145) (lf 8560027915313891016712) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 129756331606096) (lf 7047258149) (lf 7047258149)) (lf 3178773)) (node (node (lf 6778331173) (lf 8855301938875533361192) (lf 6778331173) (lf 6778331173)) (node (lf 14027415749) (lf 103364831592462) (lf 14027415749) (lf 14027415749)) (lf 9150666052578913616040) (lf 3244369))) (node (node (node (lf 9740205152083657170950) (lf 109964249595932) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040468647) (lf 14161117196) (lf 16040468647) (lf 16040468647)) (node (lf 974931) (lf 12751994942) (lf 974931) (lf 974931)) (lf 68727597867109)) (node (node (lf 14027071629) (lf 1008922877850550356) (lf 14027071629) (lf 14027071629)) (node (lf 66524816023577) (lf 116011094704184) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241820701) (lf 12617859114) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 1135017065582231580) (lf 1269787) (lf 1269787)) (node (lf 46734143692805) (lf 12617580552) (lf 46734143692805) (lf 46734143692805)) (lf 15369543845) (lf 3359007)) (node (node (lf 31338833174565) (lf 116561655005256) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298791052) (lf 936836693356052500) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 139104396091627) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 139653010145376) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192783) (lf 11007164452) (lf 62128917192783) (lf 62128917192783)) (lf 16175194319)) (node (node (lf 2885787659) (lf 900827139132686376) (lf 2885787659) (lf 2885787659)) (node (lf 7583834161) (lf 14966816928) (lf 7583834161) (lf 7583834161)) (node (lf 6510288981) (lf 6789194542823244169252) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618513108)) (node (node (lf 15944596496389) (lf 105563317338136) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819194011) (lf 1062977069569114216) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457348688) (lf 127555160834096) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555360443547838)) (node (node (lf 10551960982613777399822) (lf 123155906297886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 7231862344203410636812) (lf 1646665) (lf 1646665)) (lf 66527500509225) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 8560118009301034123428) (lf 9150593972437638709312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16175079633) (lf 1098971778305130538) (lf 16175079633) (lf 16175079633)) (lf 62129722499121)) (node (node (lf 43432789794823) (lf 16107044899) (lf 43432789794823) (lf 43432789794823)) (node (lf 1378164161560985618) (lf 122608164306980) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272217) (lf 127554355527716) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466033208)) (node (node (lf 1677910035) (lf 8265096191712208519192) (lf 1677910035) (lf 1677910035)) (node (lf 174826644299806) (lf 747685508200841224) (lf 174826644299806) (lf 174826644299806)) (node (lf 1990887) (lf 1062963873886077008) (lf 1990887) (lf 1990887)) (lf 3227913)) (node (node (lf 123708011454617) (lf 9298275992726942973982) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595131529) (lf 1062952875548573708) (lf 128106595131529) (lf 128106595131529)) (lf 136904835899593) (lf 3506497))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (node (lf 7315267621) (lf 1004403881100640264) (lf 7315267621) (lf 7315267621)) (node (lf 102762089264516544363790356) (lf 936849888300892216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8892402629997261095088)) (node (node (lf 10805698701) (lf 927847081589604387) (lf 10805698701) (lf 10805698701)) (node (lf 16443220133) (lf 1004399485335765034) (lf 16443220133) (lf 16443220133)) (node (lf 1826971) (lf 127554489745446) (lf 1826971) (lf 1826971)) (lf 8523833459)) (node (node (lf 10330573028832560988168) (lf 14227767324) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926222979120) (lf 8560036922513145774088) (lf 175926222979120) (lf 175926222979120)) (lf 7852564549) (lf 3326229)) (node (node (lf 1026913085091496068) (lf 8855364989270316662824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906463885) (lf 846770197963816974) (lf 15906463885) (lf 15906463885)) (lf 8255299691) (lf 3424597))) (node (node (node (lf 13490004103) (lf 131954482479132) (lf 13490004103) (lf 13490004103)) (node (lf 12819194023) (lf 1004396184921784334) (lf 12819194023) (lf 12819194023)) (node (lf 581655) (lf 13959954512) (lf 581655) (lf 581655)) (lf 13724918087124272316500)) (node (node (lf 14027202697) (lf 1144037463741677664) (lf 14027202697) (lf 14027202697)) (node (lf 12953526441) (lf 1098994319904112696) (lf 12953526441) (lf 12953526441)) (node (lf 16980386013) (lf 846774598292095024) (lf 16980386013) (lf 16980386013)) (lf 1711436585663037532)) (node (node (lf 2080595987) (lf 1135020364117164060) (lf 2080595987) (lf 2080595987)) (node (lf 11953940565910645915652) (lf 720657313635139596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449927719) (lf 3490079)) (node (node (lf 26940786663433) (lf 138551887888456) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806735) (lf 846766899831537684) (lf 61028331806735) (lf 61028331806735)) (lf 16980517101) (lf 3162467)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 138555109113976) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448521) (lf 828753601639153702) (lf 14027448521) (lf 14027448521)) (lf 16040911055)) (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (node (lf 1450153) (lf 127558315409512) (lf 1450153) (lf 1450153)) (node (lf 6510288969) (lf 96768029491236) (lf 6510288969) (lf 6510288969)) (lf 13798732086666477846630)) (node (node (lf 10182728842672787832836) (lf 123155503644696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 855787295240175770) (lf 1071986467847127148) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1013431976714764448) (lf 12617924658) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162371)) (node (node (lf 8191210140627843104918) (lf 139648580960286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874309) (lf 6494019602851450667020) (lf 57729796874309) (lf 57729796874309)) (lf 108807751456828358694338600) (lf 3227955))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 9298276011418640646208) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15101206729) (lf 103365905481776) (lf 15101206729) (lf 15101206729)) (lf 13577312605488510795824)) (node (node (lf 10671480971) (lf 16643981347) (lf 10671480971) (lf 10671480971)) (node (lf 12416606373) (lf 1062965521542905892) (lf 12416606373) (lf 12416606373)) (node (lf 761931) (lf 846773498109362214) (lf 761931) (lf 761931)) (lf 136905641238713)) (node (node (lf 2080563207) (lf 756691601501437980) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 103364831543304) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 1071984267280367720) (lf 1990851) (lf 1990851)) (lf 3195149)) (node (node (lf 319523) (lf 116559507521576) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 114358605185036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 136905372803241) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 1080971123154092056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351139265060618252) (lf 14966390792) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 8117540287063797563540) (lf 104466222415934) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8255348851)) (node (node (lf 11879440521) (lf 1008913531800387648) (lf 11879440521) (lf 11879440521)) (node (lf 1098981675520901284) (lf 122608164405296) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1663131) (lf 846777896424374314) (lf 1663131) (lf 1663131)) (lf 16980599019)) (node (node (lf 101715631349909) (lf 16912449564) (lf 101715631349909) (lf 101715631349909)) (node (lf 869299194305118368) (lf 8560081958509419560968) (lf 869299194305118368) (lf 869299194305118368)) (lf 16443580645) (lf 3490073)) (node (node (lf 10847144904496058220550) (lf 109964048269376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906513037) (lf 1062952875682791438) (lf 15906513037) (lf 15906513037)) (lf 16846282987) (lf 3424599))) (node (node (node (lf 10268778629) (lf 10940039198) (lf 10268778629) (lf 10268778629)) (node (lf 16040583339) (lf 122608164126734) (lf 16040583339) (lf 16040583339)) (node (lf 1827033) (lf 1099009161700474990) (lf 1827033) (lf 1827033)) (lf 16712114419)) (node (node (lf 936845490254889100) (lf 10200776728) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 16711622825) (lf 114361826435152) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 101166881374256) (lf 794719) (lf 794719)) (lf 1139548161054703836)) (node (node (lf 1302683) (lf 1144030862041055260) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 792721504743063564) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3309861)) (node (node (lf 57727112241161) (lf 131955220676686) (lf 57727112241161) (lf 57727112241161)) (node (lf 100948774286038799349235726) (lf 1062952876085444628) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574799) (lf 3309923))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 131955623329876) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 765702107344224292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735787)) (node (node (lf 11342651529) (lf 1116999920575774750) (lf 11342651529) (lf 11342651529)) (node (lf 855780697633505422) (lf 950360686377500692) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 2023635) (lf 846768000416923684) (lf 2023635) (lf 2023635)) (lf 16980582645)) (node (node (lf 10403094675) (lf 9371657641756916432920) (lf 10403094675) (lf 10403094675)) (node (lf 136901614182553) (lf 134154580099188) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827023) (lf 1062952877964492848) (lf 1827023) (lf 1827023)) (lf 1139544861982818492)) (node (node (lf 1279072873654468628) (lf 92369580261406) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 5302198343) (lf 1044923083876270092) (lf 5302198343) (lf 5302198343)) (lf 9076870068535266164902) (lf 3309863))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289445) (lf 8855337980866691924032) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448521) (lf 801734202898137130) (lf 14027448521) (lf 14027448521)) (lf 62129856946257)) (node (node (lf 1155085) (lf 14228414548) (lf 1155085) (lf 1155085)) (node (lf 12953460905) (lf 1004393987374891044) (lf 12953460905) (lf 12953460905)) (node (lf 8120901657) (lf 882808892064038948) (lf 8120901657) (lf 8120901657)) (lf 17114783975)) (node (node (lf 14295408787) (lf 7379562404179991855128) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372394033306) (lf 720652915320127496) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 942183) (lf 1062953978281427006) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 106113677910169) (lf 9150449838557864919070) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485877828) (lf 8707655913298387664908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789404841) (lf 3211583))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 3288686629) (lf 9298276029010826690656) (lf 3288686629) (lf 3288686629)) (node (lf 1745107) (lf 828760198708920370) (lf 1745107) (lf 1745107)) (lf 132507192107185)) (node (node (lf 1302671) (lf 16912449603) (lf 1302671) (lf 1302671)) (node (lf 12685090981) (lf 1004399485067329574) (lf 12685090981) (lf 12685090981)) (node (lf 1007643) (lf 101166210285606) (lf 1007643) (lf 1007643)) (lf 9187586568371679461560)) (node (node (lf 10671546503) (lf 11274616860) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 6493992579054663139336) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 15973449838) (lf 7315726437) (lf 7315726437)) (lf 3293455)) (node (node (lf 1400995) (lf 139649252048936) (lf 1400995) (lf 1400995)) (node (lf 1925323) (lf 765699907113009166) (lf 1925323) (lf 1925323)) (lf 8855486620552901755048) (lf 3424585))) (node (node (node (lf 9740205143286557491204) (lf 1597468) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040468651) (lf 1004399483322499084) (lf 16040468651) (lf 16040468651)) (node (lf 974937) (lf 130854501482606) (lf 974937) (lf 974937)) (lf 68727597867123)) (node (node (lf 11879424137) (lf 1135014321366990912) (lf 11879424137) (lf 11879424137)) (node (lf 1515577) (lf 116011094655026) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 1062952877561839658) (lf 8389402717) (lf 8389402717)) (lf 2056435)) (node (node (lf 7969822186296669536392) (lf 1144019866924613660) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630403) (lf 936852085713534984) (lf 1630403) (lf 1630403)) (lf 15906676901) (lf 3473693)) (node (node (lf 1035920284480454790) (lf 136352327729216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970472298791108) (lf 801728704534691860) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 8389501035) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 57727649128457) (lf 131956428636256) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 855774099891798052) (lf 1712209) (lf 1712209)) (lf 16175194343)) (node (node (lf 7379454317793297612932) (lf 13087604776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 122606553661476) (lf 1450033) (lf 1450033)) (node (lf 1630359) (lf 846770199440212004) (lf 1630359) (lf 1630359)) (lf 16980549861)) (node (node (lf 15944596496403) (lf 7822176175558769311768) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685041835) (lf 14966833214) (lf 12685041835) (lf 12685041835)) (node (lf 12986944728738600517712) (lf 7674701315354766327856) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102)) (node (node (lf 34636696870927) (lf 109961766567966) (lf 34636696870927) (lf 34636696870927)) (node (lf 13490512007) (lf 6272631652368769122316) (lf 13490512007) (lf 13490512007)) (lf 66528037642313) (lf 3391789))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 128105521225897) (lf 9298086860234290741312) (lf 128105521225897) (lf 128105521225897)) (node (lf 15101206729) (lf 936842191719497770) (lf 15101206729) (lf 15101206729)) (lf 62129856716849)) (node (node (lf 1155205) (lf 15033720928) (lf 1155205) (lf 1155205)) (node (lf 168228701880338) (lf 950360687451242532) (lf 168228701880338) (lf 168228701880338)) (node (lf 14564368537) (lf 1071960076413943844) (lf 14564368537) (lf 14564368537)) (lf 66528306077753)) (node (node (lf 14295408773) (lf 9298023787849274884120) (lf 14295408773) (lf 14295408773)) (node (lf 16980123837) (lf 846754804398145544) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 1062957276816310340) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 123708011454623) (lf 9150593953745941037086) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485861384) (lf 882808890453426188) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905372803301) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 7315218469) (lf 1004392885984198664) (lf 7315218469) (lf 7315218469)) (node (lf 1744981) (lf 1098976176351641650) (lf 1744981) (lf 1744981)) (lf 132507057660081)) (node (node (lf 10671480967) (lf 17046683715) (lf 10671480967) (lf 10671480967)) (node (lf 16443187365) (lf 1062965521677123622) (lf 16443187365) (lf 16443187365)) (node (lf 2056413) (lf 1071960076548161574) (lf 2056413) (lf 2056413)) (lf 8523849851)) (node (node (lf 31337759285257) (lf 12885426204) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223028280) (lf 90169080578056) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 130855843250256) (lf 7852630117) (lf 7852630117)) (lf 3195157)) (node (node (lf 10773348921001831055364) (lf 9150449844055423057960) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906513099) (lf 1098966279539032078) (lf 15906513099) (lf 15906513099)) (lf 7449976939) (lf 3293521))) (node (node (node (lf 9740205152083657170948) (lf 116559171977244) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819243151) (lf 14966423564) (lf 12819243151) (lf 12819243151)) (node (lf 778311) (lf 13154648132) (lf 778311) (lf 778311)) (lf 68727597867093)) (node (node (lf 14027202701) (lf 1144030866671910996) (lf 14027202701) (lf 14027202701)) (node (lf 66524279021593) (lf 936849883133509688) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369885) (lf 114360618450986) (lf 8389369885) (lf 8389369885)) (lf 1711436586065756268)) (node (node (lf 2080612379) (lf 954876376337989660) (lf 2080612379) (lf 2080612379)) (node (lf 11953868501719538221060) (lf 114358336749576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7449944167) (lf 3408159)) (node (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970471896088716) (lf 1044923084413141012) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16175177963) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 136355548954736) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192777) (lf 765703206855852070) (lf 62128917192777) (lf 62128917192777)) (lf 17114718443)) (node (node (lf 1812062219) (lf 954855490918711336) (lf 1812062219) (lf 1812062219)) (node (lf 62126769446953) (lf 116011228725310) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385289) (lf 846773497975144484) (lf 5973385289) (lf 5973385289)) (lf 2023543)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845889707) (lf 15570108499) (lf 16845889707) (lf 16845889707)) (node (lf 1585320401457315920) (lf 129754184122416) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555359906676926)) (node (node (lf 10551960982613777367054) (lf 131951999451166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259987013) (lf 8707601870102859120652) (lf 57729259987013) (lf 57729259987013)) (lf 108807751488355205487820872) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 9298167925027583557696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1843409) (lf 11409817642) (lf 1843409) (lf 1843409)) (lf 62129454063665)) (node (node (lf 1215988393071165446) (lf 16107462768) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1466515) (lf 950367284521107492) (lf 1466515) (lf 1466515)) (node (lf 16711885001) (lf 129753378816036) (lf 16711885001) (lf 16711885001)) (lf 13872496543862660726840)) (node (node (lf 2080579607) (lf 9150539907251877609496) (lf 2080579607) (lf 2080579607)) (node (lf 174830805057599) (lf 765699906710355976) (lf 174830805057599) (lf 174830805057599)) (node (lf 1892547) (lf 1071971073140834384) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 15101075617) (lf 9372080983420424912926) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443769540) (lf 1071960074803331084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136904835899561) (lf 3522881))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (node (lf 7315267597) (lf 116011094310920) (lf 7315267597) (lf 7315267597)) (node (lf 102762974726248130400632852) (lf 1044936279357980728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1085498367919390896)) (node (node (lf 11879440525) (lf 927847081589628992) (lf 11879440525) (lf 11879440525)) (node (lf 16443220117) (lf 14161362986) (lf 16443220117) (lf 16443220117)) (node (lf 1728715) (lf 846773498377797674) (lf 1728715) (lf 1728715)) (lf 8523833451)) (node (node (lf 88520954929301) (lf 15033171996) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288670369) (lf 91268592222216) (lf 106115288670369) (lf 106115288670369)) (lf 7852564517) (lf 3375385)) (node (node (lf 1324080283297005574) (lf 8855446054063609479208) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15906513093) (lf 846773496498749454) (lf 15906513093) (lf 15906513093)) (lf 7449960491) (lf 3490133))) (node (node (node (lf 92919001325703) (lf 138551552344092) (lf 92919001325703) (lf 92919001325703)) (node (lf 11476983951) (lf 1004399483456716814) (lf 11476983951) (lf 11476983951)) (node (lf 974871) (lf 1099005863165591656) (lf 974871) (lf 974871)) (lf 13724936101522781798484)) (node (node (lf 14027202721) (lf 1144050655733727352) (lf 14027202721) (lf 14027202721)) (node (lf 12953526425) (lf 14161477688) (lf 12953526425) (lf 12953526425)) (node (lf 1810645) (lf 7674647272159237783600) (lf 1810645) (lf 1810645)) (lf 139105067245805)) (node (node (lf 2080595979) (lf 1080980466318344220) (lf 2080595979) (lf 2080595979)) (node (lf 14295834821) (lf 846758103201513484) (lf 14295834821) (lf 14295834821)) (lf 16040927463) (lf 3522847)) (node (node (lf 57727649128487) (lf 139651399532616) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 846767999343181844) (lf 61028197556295) (lf 61028197556295)) (lf 16980484325) (lf 3195235)))) (node (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 139654620758136) (lf 128105521160359) (lf 128105521160359)) (node (lf 15101206735) (lf 103365234393126) (lf 15101206735) (lf 15101206735)) (lf 17114718415)) (node (node (lf 13624254603) (lf 13422362659) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 1310803) (lf 16174686377) (lf 16174686377)) (node (lf 8120967257) (lf 846774597486788644) (lf 8120967257) (lf 8120967257)) (lf 16712130803)) (node (node (lf 10182981044251920580612) (lf 131951596797976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1126004373065187498) (lf 1099008065611399276) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1013431976714698912) (lf 1044938479991849016) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3187075)) (node (node (lf 8191210140627843104910) (lf 7379562407478526738462) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 44535120437257) (lf 846770197829599244) (lf 44535120437257) (lf 44535120437257)) (lf 108807751488355205487591464) (lf 3309875))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 9372062987713613070400) (lf 1400875) (lf 1400875)) (node (lf 16174948553) (lf 936845490254381104) (lf 16174948553) (lf 16174948553)) (lf 13577312605488242360368)) (node (node (lf 1171595) (lf 16644333688) (lf 1171595) (lf 1171595)) (node (lf 16443187379) (lf 1071972720797663268) (lf 16443187379) (lf 16443187379)) (node (lf 1007709) (lf 8560081975002093977638) (lf 1007709) (lf 1007709)) (lf 136904835801273)) (node (node (lf 10268893331) (lf 10603446300) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 936836692550746120) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 15570796648) (lf 1990819) (lf 1990819)) (lf 3244301)) (node (node (lf 352291) (lf 123156577386536) (lf 352291) (lf 352291)) (node (lf 8560262142083443769480) (lf 127552744914956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132506789159081) (lf 3227973))) (node (node (node (lf 1122313) (lf 1144021517937393688) (lf 1122313) (lf 1122313)) (node (lf 1351139265060569100) (lf 1004380791624548364) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 9003002018649834406036) (lf 107764757299268) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679219)) (node (node (lf 11879587983) (lf 1080969474624847936) (lf 11879587983) (lf 11879587983)) (node (lf 1098981675520901268) (lf 11811840048) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2056347) (lf 101166478721066) (lf 2056347) (lf 2056347)) (lf 2072827)) (node (node (lf 101715631349897) (lf 17046683676) (lf 101715631349897) (lf 101715631349897)) (node (lf 869299194305052832) (lf 96766150443016) (lf 869299194305052832) (lf 869299194305052832)) (lf 15638241477) (lf 3522841)) (node (node (lf 1324114368157466630) (lf 113262583201856) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15906611397) (lf 12617629710) (lf 15906611397) (lf 15906611397)) (lf 16040943819) (lf 3490135))) (node (node (node (lf 11342520453) (lf 10603749406) (lf 11342520453) (lf 11342520453)) (node (lf 16040419471) (lf 1062965520066510862) (lf 16040419471) (lf 16040419471)) (node (lf 1777863) (lf 15973220462) (lf 1777863) (lf 1777863)) (lf 16980549875)) (node (node (lf 936845490254889096) (lf 864774695634042904) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 16711622809) (lf 116012436914256) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 855787295105073200) (lf 778319) (lf 778319)) (lf 1139548161054703804)) (node (node (lf 1269907) (lf 1080987063388209180) (lf 1269907) (lf 1269907)) (node (lf 15369674949) (lf 801728703997820940) (lf 15369674949) (lf 15369674949)) (lf 16040911047) (lf 3162407)) (node (node (lf 31339370061861) (lf 136353267253326) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465358) (lf 12617678868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826438324303) (lf 3342691))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 136353669906516) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 792723705108496420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194347)) (node (node (lf 13490135177) (lf 11274616867) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731369638) (lf 116011094409236) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728663) (lf 8560036937906308562980) (lf 1728663) (lf 1728663)) (lf 136905641205973)) (node (node (lf 12013707411) (lf 92369177608216) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120665752) (lf 1728700) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 2089183) (lf 1071960077219250224) (lf 2089183) (lf 2089183)) (lf 2089087)) (node (node (lf 1279072873654468620) (lf 7084306415907579953182) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 6912860231) (lf 1062937482385784844) (lf 6912860231) (lf 6912860231)) (lf 1908841) (lf 3326247))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 9298059838636526469184) (lf 101716168319113) (lf 101716168319113)) (node (lf 132506252353743) (lf 828755800662409258) (lf 132506252353743) (lf 132506252353743)) (lf 62129856946225)) (node (node (lf 1946263563) (lf 14227767363) (lf 1946263563) (lf 1946263563)) (node (lf 16174686377) (lf 1004396186398179364) (lf 16174686377) (lf 16174686377)) (node (lf 15101272277) (lf 936852087592583204) (lf 15101272277) (lf 15101272277)) (lf 1144050661371822310)) (node (node (lf 10268876933) (lf 7600923333064909127704) (lf 10268876933) (lf 10268876933)) (node (lf 1581245) (lf 846753704886501384) (lf 1581245) (lf 1581245)) (node (lf 106994141370981130044981282) (lf 12752224318) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 123705863954585) (lf 9298023791147809767454) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135164195684672269221896) (lf 96766418878476) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136904835915977) (lf 3244351))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 3288686605) (lf 9372081019704308629600) (lf 3288686605) (lf 3288686605)) (node (lf 1728707) (lf 855781796473192498) (lf 1728707) (lf 1728707)) (lf 132507192074449)) (node (node (lf 13892837519) (lf 16913031292) (lf 13892837519) (lf 13892837519)) (node (lf 12685090965) (lf 950360687585460262) (lf 12685090965) (lf 12685090965)) (node (lf 104576584825608356753915930) (lf 882808892198256678) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531562716496056)) (node (node (lf 711652314142883974) (lf 864783491727163420) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325151) (lf 846766899026231304) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 16376103028) (lf 7852597349) (lf 7852597349)) (lf 3326223)) (node (node (lf 1466531) (lf 7600923341861002149928) (lf 1466531) (lf 1466531)) (node (lf 1663115) (lf 792721504877281294) (lf 1663115) (lf 1663115)) (lf 9150634525732254580904) (lf 3359055))) (node (node (node (lf 9740205152082650513412) (lf 105564055535644) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819243175) (lf 116011094343692) (lf 12819243175) (lf 12819243175)) (node (lf 729111) (lf 1540256) (lf 729111) (lf 729111)) (lf 66528306159701)) (node (node (lf 14026907785) (lf 1144019869408149568) (lf 14026907785) (lf 14026907785)) (node (lf 35737953443865) (lf 1062965522482430002) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321693) (lf 1071960076816597034) (lf 6510321693) (lf 6510321693)) (lf 2056427)) (node (node (lf 7969822190145161576584) (lf 927851479636181020) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1663171) (lf 1044938476770623496) (lf 1663171) (lf 1663171)) (lf 16443547845) (lf 3490077)) (node (node (lf 1384489) (lf 138551351017536) (lf 1384489) (lf 1384489)) (node (lf 990906280788394124) (lf 828750302298963988) (lf 990906280788394124) (lf 990906280788394124)) (lf 8389533805) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 136354475212896) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 1062939682751217700) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735759)) (node (node (lf 1138699) (lf 864783498371137576) (lf 1138699) (lf 1138699)) (node (lf 4362477609) (lf 122606687879206) (lf 4362477609) (lf 4362477609)) (node (lf 2023575) (lf 8707628904894762926116) (lf 2023575) (lf 2023575)) (lf 16980549845)) (node (node (lf 46730922074131) (lf 8264898033328603856920) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684976283) (lf 1062965523690389572) (lf 12684976283) (lf 12684976283)) (node (lf 12986944728738600517712) (lf 8560226095687728234544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884494345342271550)) (node (node (lf 10551960965571011592206) (lf 113260301500446) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503843527) (lf 6493992581253686394892) (lf 15503843527) (lf 15503843527)) (lf 66528037642281) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 9371900858127027437632) (lf 128104984289417) (lf 128104984289417)) (node (lf 16174948553) (lf 1044928582776586282) (lf 16174948553) (lf 16174948553)) (lf 62129722695761)) (node (node (lf 1171471) (lf 15033172035) (lf 1171471) (lf 1171471)) (node (lf 168232929878050) (lf 1004403882979688484) (lf 168232929878050) (lf 168232929878050)) (node (lf 15101272265) (lf 12617809956) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466164312)) (node (node (lf 954846693886673028) (lf 9371810764144247308312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 720657313366704136) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 13154877508) (lf 1876131) (lf 1876131)) (lf 3178761)) (node (node (lf 12953329817) (lf 9371954882630858309662) (lf 12953329817) (lf 12953329817)) (node (lf 128107132035269) (lf 936852085981970444) (lf 128107132035269) (lf 128107132035269)) (lf 132506789388489) (lf 3440961))) (node (node (node (lf 1543626759) (lf 734173610880778264) (lf 1543626759) (lf 1543626759)) (node (lf 7315218445) (lf 1004399483054063624) (lf 7315218445) (lf 7315218445)) (node (lf 64327135043605) (lf 11946688562) (lf 64327135043605) (lf 64327135043605)) (lf 132506789224625)) (node (node (lf 13892837519) (lf 17047249022) (lf 13892837519) (lf 13892837519)) (node (lf 16443187349) (lf 14161330214) (lf 16443187349) (lf 16443187349)) (node (lf 1810587) (lf 12617826342) (lf 1810587) (lf 1810587)) (lf 8389615731)) (node (node (lf 10330573011789929414664) (lf 13422362652) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028272) (lf 6494001586253917896712) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693637) (lf 130857453863016) (lf 7315693637) (lf 7315693637)) (lf 3277077)) (node (node (lf 11342749829) (lf 9298023796645367906344) (lf 11342749829) (lf 11342749829)) (node (lf 15906463941) (lf 846766899428884494) (lf 15906463941) (lf 15906463941)) (lf 7315742795) (lf 3342673))) (node (node (node (lf 10268778631) (lf 116561319460892) (lf 10268778631) (lf 10268778631)) (node (lf 16040583345) (lf 950349690858405902) (lf 16040583345) (lf 16040583345)) (node (lf 778263) (lf 1044949473497514064) (lf 778263) (lf 778263)) (lf 68727329300565)) (node (node (lf 11879587977) (lf 1080987068958376032) (lf 11879587977) (lf 11879587977)) (node (lf 1405189058732695592) (lf 1044951124375568440) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 15101305045) (lf 127554758180906) (lf 15101305045) (lf 15101305045)) (lf 1711436586065756252)) (node (node (lf 1946378259) (lf 1008919572671741980) (lf 1946378259) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 127552476479496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7047274535) (lf 3440927)) (node (node (lf 57727112241189) (lf 131954818023496) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298741900) (lf 1098966279941685268) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16980484331) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 128104447402149) (lf 138554572243056) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513262256791076936) (lf 792724804620124198) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16040943823)) (node (node (lf 2885804043) (lf 1008913530189774888) (lf 2885804043) (lf 2885804043)) (node (lf 1369155863667154984) (lf 116012436684880) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8120901717) (lf 8560081973902582349860) (lf 8120901717) (lf 8120901717)) (lf 8523817079)) (node (node (lf 46730922074117) (lf 113259898847256) (lf 46730922074117) (lf 46730922074117)) (node (lf 12013887643) (lf 15570985064) (lf 12013887643) (lf 12013887643)) (node (lf 1013431976714764496) (lf 130853695766576) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1148553160883421374)) (node (node (lf 105014166282391) (lf 136350046027806) (lf 105014166282391) (lf 105014166282391)) (node (lf 40136939708425) (lf 90169349013516) (lf 40136939708425) (lf 40136939708425)) (lf 108807751488355205487820840) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 9298239982621621616704) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1974481) (lf 801737501433020464) (lf 1974481) (lf 1974481)) (lf 13577312605488510992464)) (node (node (lf 1216014781350232070) (lf 16107044931) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1990835) (lf 950373881590972452) (lf 1990835) (lf 1990835)) (node (lf 14564270233) (lf 846770199574429734) (lf 14564270233) (lf 14564270233)) (lf 13872496542763149099064)) (node (node (lf 1677910023) (lf 9150593950447406153752) (lf 1677910023) (lf 1677910023)) (node (lf 174830805049374) (lf 792721504474628104) (lf 174830805049374) (lf 174830805049374)) (node (lf 1990891) (lf 13960183888) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 1008911880453079192) (lf 105564391079976) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7969930299079227113608) (lf 1098981672567603212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108474212521) (lf 3547567))) (node (node (node (lf 11208417415) (lf 878307490654584856) (lf 11208417415) (lf 11208417415)) (node (lf 7315169293) (lf 1044951121154342920) (lf 7315169293) (lf 7315169293)) (node (lf 134704470204565) (lf 1098979474886524984) (lf 134704470204565) (lf 134704470204565)) (lf 1085498367650955440)) (node (node (lf 14026924173) (lf 954868685058244672) (lf 14026924173) (lf 14026924173)) (node (lf 16443023509) (lf 14966669354) (lf 16443023509) (lf 16443023509)) (node (lf 1728667) (lf 8707655929791062081578) (lf 1728667) (lf 1728667)) (lf 17114833147)) (node (node (lf 88520954929289) (lf 16107044892) (lf 88520954929289) (lf 88520954929289)) (node (lf 7121298999747529801888) (lf 846770197561163784) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 6778560549) (lf 3408153)) (node (node (lf 1324114368224616482) (lf 9150593959243499175976) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 14027366541) (lf 882808890587643918) (lf 14027366541) (lf 14027366541)) (lf 16040960235) (lf 3539285))) (node (node (node (lf 110511187370119) (lf 139651063988252) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040419495) (lf 950360685974847502) (lf 16040419495) (lf 16040419495)) (node (lf 103367511432038938879508502) (lf 15570567272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13724936103172250566740)) (node (node (lf 792721504878035080) (lf 1144050657881211000) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 16711688377) (lf 14966784056) (lf 16711688377) (lf 16711688377)) (node (lf 16980353237) (lf 846777896827027504) (lf 16980353237) (lf 16980353237)) (lf 139104664527069)) (node (node (lf 10671579283) (lf 1117009263874179100) (lf 10671579283) (lf 10671579283)) (node (lf 15369576645) (lf 738678309214519308) (lf 15369576645) (lf 15369576645)) (lf 16577798375) (lf 3178789)) (node (node (lf 31338833174537) (lf 116562057658446) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556239) (lf 846770198366470164) (lf 61028197556239) (lf 61028197556239)) (lf 1135039063399416036) (lf 3228003)))) (node (node (node (node (lf 1089541) (lf 3342709) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 139654889193596) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948559) (lf 1044926383753330726) (lf 16174948559) (lf 16174948559)) (lf 9372026984762366017742)) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 1581233) (lf 1728672) (lf 1581233) (lf 1581233)) (node (lf 6510288921) (lf 8560118002699601379364) (lf 6510288921) (lf 6510288921)) (lf 17114800375)) (node (node (lf 10182981046450943836164) (lf 136349643374616) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004373065187482) (lf 15839518828) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1013431976446263456) (lf 1062952878501363768) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195139)) (node (node (lf 8191210140627843072142) (lf 7600923336363444011038) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 48933166948361) (lf 8707628891700623392780) (lf 48933166948361) (lf 48933166948361)) (lf 108807751488355205353373736) (lf 3326259))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 1342130965958639626) (lf 9372081002112122585152) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 16175079633) (lf 1062946279820984368) (lf 16175079633) (lf 16175079633)) (lf 13577312604388730732592)) (node (node (lf 10671480967) (lf 16643981379) (lf 10671480967) (lf 10671480967)) (node (lf 12685041829) (lf 1098994318561935396) (lf 12685041829) (lf 12685041829)) (node (lf 761883) (lf 96768163708966) (lf 761883) (lf 761883)) (lf 1121531563521933528)) (node (node (lf 10671562903) (lf 864777994168942620) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 1044923083607834632) (lf 17114341567) (lf 17114341567)) (node (lf 1597603) (lf 1071986466303623276) (lf 1597603) (lf 1597603)) (lf 3162383)) (node (node (lf 417827) (lf 131952670539816) (lf 417827) (lf 417827)) (node (lf 8560262142083443753096) (lf 129751768203276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136904835670185) (lf 3260741))) (node (node (node (lf 22541666164743) (lf 286748) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879669927) (lf 122606285062156) (lf 11879669927) (lf 11879669927)) (node (lf 9002984002601856041108) (lf 114361827065936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662515)) (node (node (lf 14027071631) (lf 1080969471201927232) (lf 14027071631) (lf 14027071631)) (node (lf 1098979476094877844) (lf 14161412144) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9224371956932425629850) (lf 882808892466692138) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816755)) (node (node (lf 6789122479188201341064) (lf 954868679756480540) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 869299194036617376) (lf 846777894142672904) (lf 869299194036617376) (lf 869299194036617376)) (lf 15638241445) (lf 3375389)) (node (node (lf 11342766215) (lf 116561118134336) (lf 11342766215) (lf 11342766215)) (node (lf 14832672909) (lf 747685509006147604) (lf 14832672909) (lf 14832672909)) (lf 16040943787) (lf 3359067))) (node (node (node (lf 13490004101) (lf 13087522846) (lf 13490004101) (lf 13490004101)) (node (lf 12819161231) (lf 14161133582) (lf 12819161231) (lf 12819161231)) (node (lf 2023641) (lf 16375873652) (lf 2023641) (lf 2023641)) (lf 16443662549)) (node (node (lf 936845490254872712) (lf 1116976278524887064) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 106115288604825) (lf 127557510332520) (lf 106115288604825) (lf 106115288604825)) (node (lf 1040479) (lf 882808892869345328) (lf 1040479) (lf 1040479)) (lf 1139548161054572732)) (node (node (lf 1269899) (lf 1117015860944044060) (lf 1269899) (lf 1269899)) (node (lf 14295801989) (lf 828750301762093068) (lf 14295801989) (lf 14295801989)) (lf 16040911015) (lf 3211559)) (node (node (lf 26940786647049) (lf 138552290541646) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929432590) (lf 127553281785876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438291535) (lf 3178857))))) (node (node (node (node (node (lf 1106053) (lf 3195245) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 138552693194836) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125265038) (lf 801730904363253796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203907735783)) (node (node (lf 13490266249) (lf 11275624488) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176731369614) (lf 1062965520469164052) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1826967) (lf 91270471270436) (lf 1826967) (lf 1826967)) (lf 16712114405)) (node (node (lf 7748434236364146507923) (lf 7084306412609045069848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341491) (lf 1827004) (lf 12819341491) (lf 12819341491)) (node (lf 1826975) (lf 1098981674983522352) (lf 1826975) (lf 1826975)) (lf 14093884496544902529118)) (node (node (lf 1279072873654419468) (lf 8855193846986918133790) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302181895) (lf 1098966279404814348) (lf 5302181895) (lf 5302181895)) (lf 66527500755017) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 8265069192104676802624) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101206735) (lf 103365502828586) (lf 15101206735) (lf 15101206735)) (lf 62129856913489)) (node (node (lf 1206980094170578948) (lf 14228676692) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16174817457) (lf 1004399484933111844) (lf 16174817457) (lf 16174817457)) (node (lf 14564368585) (lf 1044938478649671716) (lf 14564368585) (lf 14564368585)) (lf 2039929)) (node (node (lf 117108257235077) (lf 8855301930079440338968) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980123837) (lf 7231754255613330292744) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 936856487249707076) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 12953329823) (lf 9371810767442782191646) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527523827993837576) (lf 846774595876175884) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 136904835915945) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315267627) (lf 950340894362599432) (lf 7315267627) (lf 7315267627)) (node (lf 1990867) (lf 936846589766008882) (lf 1990867) (lf 1990867)) (lf 132507057856721)) (node (node (lf 1695887) (lf 17046683683) (lf 1695887) (lf 1695887)) (node (lf 16443220153) (lf 1004403883113906214) (lf 16443220153) (lf 16443220153)) (node (lf 1810643) (lf 936852087726800934) (lf 1810643) (lf 1810643)) (lf 1121530463204868280)) (node (node (lf 1253401) (lf 954855485616750620) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 7231862342004387381256) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 127557308317776) (lf 7047258181) (lf 7047258181)) (lf 3391763)) (node (node (lf 1351717) (lf 8265006128515753967656) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 828750301896310798) (lf 13893197963) (lf 13893197963)) (lf 9150666052579047833768) (lf 3457359))) (node (node (node (lf 79791760605869319544422404) (lf 107215269134364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879637135) (lf 122608164110348) (lf 11879637135) (lf 11879637135)) (node (lf 680007) (lf 882809991307231294) (lf 680007) (lf 680007)) (lf 68727329415253)) (node (node (lf 11879587981) (lf 1144021520621748288) (lf 11879587981) (lf 11879587981)) (node (lf 66524816023593) (lf 14966734898) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369941) (lf 1098981674580869162) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 1008916274136809500) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1613893) (lf 1071960074534895624) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3522845)) (node (node (lf 26940786663461) (lf 139650862661696) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963874826322060) (lf 855771900063236116) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 13429788193594314408036) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 138553498501216) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843434569) (lf 1071946882005975076) (lf 62127843434569) (lf 62127843434569)) (lf 17114734831)) (node (node (lf 1006739467) (lf 878307491728326696) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 122607358967856) (lf 7583703081) (lf 7583703081)) (node (lf 9076798002143725928598) (lf 93469494558756) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16443547861)) (node (node (lf 46731190509587) (lf 8855193843688383250456) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845873323) (lf 13959323728) (lf 16845873323) (lf 16845873323)) (node (lf 1585320401457348696) (lf 114361021104176) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443678942)) (node (node (lf 10551960982613777399830) (lf 116558836432926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893165191) (lf 846766899294666764) (lf 13893165191) (lf 13893165191)) (lf 62129453998121) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 6789194545579406164104) (lf 8855446067257749012544) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712329) (lf 1062942981286101034) (lf 1712329) (lf 1712329)) (lf 62129722695729)) (node (node (lf 43432789794827) (lf 15033983072) (lf 43432789794827) (lf 43432789794827)) (node (lf 1378164161560985618) (lf 116011094540324) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 16711950553) (lf 114360215797796) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466164280)) (node (node (lf 1237015) (lf 9150485864056349065240) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 738678308946083848) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925351) (lf 1044949475376562256) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 15100813465) (lf 9150666011339979096094) (lf 15100813465) (lf 15100813465)) (node (lf 114912455598217) (lf 1044938477039058956) (lf 114912455598217) (lf 114912455598217)) (lf 132506789388457) (lf 3473729))) (node (node (node (lf 2617368583) (lf 878288798956634136) (lf 2617368583) (lf 2617368583)) (node (lf 3288637453) (lf 950360685572194312) (lf 3288637453) (lf 3288637453)) (node (lf 102762974726248130400632900) (lf 103366442352696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367919587504)) (node (node (lf 9597722761) (lf 900825489529700416) (lf 9597722761) (lf 9597722761)) (node (lf 12684927125) (lf 14966636582) (lf 12684927125) (lf 12684927125)) (node (lf 2056415) (lf 8560226090190170095654) (lf 2056415) (lf 2056415)) (lf 8389615723)) (node (node (lf 10330573028832560988180) (lf 13825064988) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 846767998537875464) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693605) (lf 3293461)) (node (node (lf 15369314469) (lf 9371810772940340330536) (lf 15369314469) (lf 15369314469)) (node (lf 13624713357) (lf 846767998940528654) (lf 13624713357) (lf 13624713357)) (lf 7315742763) (lf 3391829))) (node (node (node (lf 11342520455) (lf 123158389325852) (lf 11342520455) (lf 11342520455)) (node (lf 16040468623) (lf 1004392886386851854) (lf 16040468623) (lf 16040468623)) (node (lf 974919) (lf 1098992669026058320) (lf 974919) (lf 974919)) (lf 13724936103172250681444)) (node (node (lf 14027071625) (lf 1135030264486920288) (lf 14027071625) (lf 14027071625)) (node (lf 1405189058262794264) (lf 1062965522885083192) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843421) (lf 129753781469226) (lf 1843421) (lf 1843421)) (lf 1711436586065690716)) (node (node (lf 1946378251) (lf 1080977167783411740) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115941660810297348) (lf 846754804666581004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986864231) (lf 3473695)) (node (node (lf 31339370061863) (lf 136352864600136) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 10738630676) (lf 1695823) (lf 1695823)) (lf 16175177957) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 97318121824393) (lf 139654083887216) (lf 97318121824393) (lf 97318121824393)) (node (lf 1513271052884099144) (lf 801732003874881574) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 17114718439)) (node (node (lf 10403029131) (lf 12886237248) (lf 10403029131) (lf 10403029131)) (node (lf 12953460905) (lf 122609506451536) (lf 12953460905) (lf 12953460905)) (node (lf 5973385241) (lf 8707655926492527198244) (lf 5973385241) (lf 5973385241)) (lf 8121147495)) (node (node (lf 46731190509573) (lf 116558433779736) (lf 46731190509573) (lf 46731190509573)) (node (lf 16845791403) (lf 15571083368) (lf 16845791403) (lf 16845791403)) (node (lf 8302034753247350751392) (lf 134152230699056) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9408965512754617893054)) (node (node (lf 8191075032088930599054) (lf 138549069316126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259986953) (lf 846767998806310924) (lf 57729259986953) (lf 57729259986953)) (lf 108807456308923179341512744) (lf 3195187))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 9372026958916594040896) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 132506252353737) (lf 828759099197292592) (lf 132506252353737) (lf 132506252353737)) (lf 13577312605488510992432)) (node (node (lf 1216014782356905990) (lf 16107724912) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12685090995) (lf 1044951123033391140) (lf 12685090995) (lf 12685090995)) (node (lf 16711884953) (lf 6789194543922755797030) (lf 16711884953) (lf 16711884953)) (lf 136905775456441)) (node (node (lf 2080563219) (lf 9371954879332323426328) (lf 2080563219) (lf 2080563219)) (node (lf 1581247) (lf 828750301493657608) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 1062977068025610344) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 303139) (lf 113260972589096) (lf 303139) (lf 303139)) (node (lf 8560226109437932765320) (lf 12617613324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136905372803273) (lf 3178821))) (node (node (node (lf 13356032135) (lf 900827138058944536) (lf 13356032135) (lf 13356032135)) (node (lf 1351139265060618276) (lf 1062965519663857672) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 9003002018649834406084) (lf 12349341752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1085497268139327664)) (node (node (lf 10805698697) (lf 954870336271843392) (lf 10805698697) (lf 10805698697)) (node (lf 846777896962130068) (lf 1004403883784994864) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 2056395) (lf 846774597889441834) (lf 2056395) (lf 2056395)) (lf 16980599027)) (node (node (lf 88520954912905) (lf 16643981340) (lf 88520954912905) (lf 88520954912905)) (node (lf 869299194305118384) (lf 846773496096096264) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906709733) (lf 3424537)) (node (node (lf 10847144904496058220550) (lf 9150666016837537234984) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15906611409) (lf 1044938477173276686) (lf 15906611409) (lf 15906611409)) (lf 15906726059) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 10603487262) (lf 110512261111943) (lf 110512261111943)) (node (lf 12819193999) (lf 116011094360078) (lf 12819193999) (lf 12819193999)) (node (lf 1777875) (lf 15839002732) (lf 1777875) (lf 1777875)) (lf 139104933028083)) (node (node (lf 936845489046913160) (lf 711652306021744664) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 12416524441) (lf 116011631607876) (lf 12416524441) (lf 12416524441)) (node (lf 2072797) (lf 8560118009296671146032) (lf 2072797) (lf 2072797)) (lf 139104664527037)) (node (node (lf 10671579275) (lf 1135023662652096540) (lf 10671579275) (lf 10671579275)) (node (lf 13490495621) (lf 765699906978791436) (lf 13490495621) (lf 13490495621)) (lf 15638257863) (lf 3195173)) (node (node (lf 57728185999399) (lf 123159127523406) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465414) (lf 846773496901402644) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1957999) (lf 3260771)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 101716705222821) (lf 7600959383852160712768) (lf 101716705222821) (lf 101716705222821)) (node (lf 1712335) (lf 1098969579281874982) (lf 1712335) (lf 1712335)) (lf 1974385)) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 16174817457) (lf 1826976) (lf 16174817457) (lf 16174817457)) (node (lf 8120901705) (lf 101166076067876) (lf 8120901705) (lf 8120901705)) (lf 16712130791)) (node (node (lf 10268876947) (lf 138548666662936) (lf 10268876947) (lf 10268876947)) (node (lf 1126004373065121946) (lf 16376291444) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 843877) (lf 12617973816) (lf 843877) (lf 843877)) (lf 3227907)) (node (node (lf 8191210140077751713934) (lf 7822284265248361283614) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 93467883945996) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803303) (lf 3178809))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 1400971) (lf 9150593983432754987092) (lf 1400971) (lf 1400971)) (node (lf 696403) (lf 1098975076840013872) (lf 696403) (lf 696403)) (lf 132507192107241)) (node (node (lf 1171591) (lf 16644595832) (lf 1171591) (lf 1171591)) (node (lf 12013838485) (lf 14161313828) (lf 12013838485) (lf 12013838485)) (node (lf 1007691) (lf 846777896155938854) (lf 1007691) (lf 1007691)) (lf 1121531563521933496)) (node (node (lf 10268893319) (lf 1134993975837704220) (lf 10268893319) (lf 10268893319)) (node (lf 1564831) (lf 1098966279136378888) (lf 1564831) (lf 1564831)) (node (lf 8929278100447367282850) (lf 1099008064067895404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211535)) (node (node (lf 1351843) (lf 136350717116456) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 720657313769357326) (lf 1663051) (lf 1663051)) (lf 9150666052579048063176) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 1335324) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243179) (lf 1004392886252634124) (lf 12819243179) (lf 12819243179)) (node (lf 9003002017000365523092) (lf 127555966599272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 14027202703) (lf 1080971125838446656) (lf 14027202703) (lf 14027202703)) (node (lf 1098981675118133396) (lf 14966718512) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1810525) (lf 936852087995236394) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 7969714099905612644488) (lf 1080969471201902620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 565315) (lf 101164197019656) (lf 565315) (lf 565315)) (lf 16443613413) (lf 3391773)) (node (node (lf 15503532199) (lf 123158187999296) (lf 15503532199) (lf 15503532199)) (node (lf 15906414733) (lf 765699907515662356) (lf 15906414733) (lf 15906414733)) (lf 9224444023324234301610) (lf 3391835))) (node (node (node (lf 92919001325701) (lf 864780749256523806) (lf 92919001325701) (lf 92919001325701)) (node (lf 16040583335) (lf 14966439950) (lf 16040583335) (lf 16040583335)) (node (lf 1777815) (lf 6494001601647080685604) (lf 1777815) (lf 1777815)) (lf 139104933028069)) (node (node (lf 3422724115) (lf 86871619387416) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184553) (lf 129756533588076) (lf 136902151184553) (lf 136902151184553)) (node (lf 778271) (lf 936852088397889584) (lf 778271) (lf 778271)) (lf 1139548160517701820)) (node (node (lf 1279038238836817932) (lf 1135043453861691420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369543813) (lf 103364831576076) (lf 15369543813) (lf 15369543813)) (lf 16577781927) (lf 3227943)) (node (node (lf 57727649128485) (lf 139651802185806) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 130851816718356) (lf 131405666967695) (lf 131405666967695)) (lf 13503584177088541573222) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p24727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110c22d4ead8d623a6e74d88349d5737cc3d5416789fa059a74ec4a31d393a1e74386b09bef13f46fb4ea98cc21bf2749c43f02263a4a753cea505b619f4347853e9d4b04ac091801a9d47162c1d44ea189ea1c0274fc3c109b939be27c84e30d9639ba74ec14f0eb21ac2631c5f918c53a6e41b88249d3313a408981331bcd059e0b3818e9cef141473b4e978996133418e4e95887e3a4e33584529d23162c31d4e8f89d6128c3358e149b97063c6e5834e9d1b04240c14e8b895638e26b6c0851ad93a262808e6c9d0f16744124e8580f201b400d4e8389f2126c2718dd89d0320943584e7f8c2639ea73ec3830faf210c3eb84749cf71a84351853e9cf3140421b84ad0a291ece3da87b28f8f205c3e34e778daa1c4273ac68d09ea1bf2739c113029d39c624d84e50a1d39be3848e050a1d39b621e851a9a9f141c1a18d4e88b704a422d4e6b893e39a62c586b28a171264209850a9ccf03146af4e65888e1372731c5790b85026e04d801a9cc313bc72fc4310a29391e1938e469cbb11c40a64e598a0e396272dc1750035396619c8d4e9caf031c6af4e1d89ca37e23b4c7a90f62210c3f687690fd638740c74db5888636d272acdf902661fbc0c787738f6a1dca729c4ef0866145a728c4e5093a37e40a78e4f8fce393641487569c971a7c34d853e9bcb210c6f24e4989e2391e36d86fc9c8b1ea43d888430fda1da43f5818f097a143a6e6cdcd031d390e283833f1a9d390619f8dc29c1f383c3b44e3f8dbe1b7429f4e3d888e1b7432f4e3b8a0a1b841a187169c73110c279845a9c6f110c22d445786e6115a71ac41f07820f92719c5570be938c605181849c5f110c22b4e2d8fda1faa715c1830eab374c3aa4dc782d604cc6e3818e86370c6c0a74e298a0a0d1430787149c4f14141a287109c4b13c437e4dd78b56375a711c769108638863d4834c8e5315cc2ab87289c3f17dc31d4e1d88ca143a70dc6130c2e14fa70cc6790d0e14fa70bc60f0e1d38560898ddd887e3772709c6030c0e14fa708c4b702c1383627e8e0c9c1f210c3f14de589fa3792706c50f0fc6210c6f2c769108237926f4c4fd1bd105de0bb80b9032d379e24b843f1bcd382e5a38e0986961fac3f687b09c0f0cdc1ac4e058fc6380e42188409c031b6c6ffc4f70be21bfa6fec7e3168d37ee120853e9bf312742874df78e12210442187a9069537d619784ff1bd3138c6e48de9106a118c41b87e50a1d37ce41b88349be31f945a34def8fa61fb441e86ec9bdb35945a347d190521f426f5c4e9087e12442298d6b168d37a627e86cb1b921c2441a88371089379e229814f0f9f1f3c41b87549bcb063c23987089bc70d043884de18dc21a746efc50506761c426eec4530fa220a43b081829bb715cc3874dd98dda143c6b2cd651069375e34e85050b3e14fc36f86030e1d375633b867f0a7d1dc63f687709ba720dc3af4dd189e214626e7c7eb0fda20aa6e6c34b1b971da442187a89b931b2c3764dc7830637163b488430eb9370e09e8d4e9b0f14046c34dc18d1212a43604dbf89e60dcc22c4dbd85d2128c0a8477b80ca16063bd882f0e5915fe2c0857f091d015e0e0858100ad1d6641587ed0eb136ee3ad87749b73155c2e04db78c92155c2bc82190b8136d6276845a9b6715dc1da437186be0dc26d8c3cf09b91e1e3c387748f7f1f843df4daf8efe1dd26d6c3d107c2137240ec38b00350dbe1af844d06dd1ca631f85c280af015c0f146c78e52207235fc6bf08fa1b1a400c81f100136ae2ea85f49b5305f40bd801a9b4f0cdc18c473990621ce26d2c4f70df91c6638c80049b4705ec18e471d8e3a00126d0c5630be9367e31485949b3b364c14a4d9b86be154422683708f2b0f6c1e684dc8eb720bc3ca472b82a21c0e395875a8df71bec26587029b3315cc2e14d978ae617026cac35f06e219cc40dc7bd0e37203440d42af81fe196c0de87b70e361e54157477f905e1dea390c7210efd1fee29287290ff5364e3bd882f0f1d1e2641887889b2303fc1554d8f8dee17d26c6c795105e1e7a3a7c361008a15a41c041d58ada06e40ea472582361c943a74787905e1e1a3cbc77d077b20c43cb4003837a07dc1de8003055d0fb623f86c287cf0fb426483e69b171cec3ddc81f0f7536260df80450ad207423fac7210fea14926c3c4ed094a145a0ebc1bb009e075a6c2c8430ed1360e2ad85be9b030b9c17489049aff0bac4884d7d80960ef26bdc237045e15742df4d798cba15643484d778d2a1acc1a78d75904e20a43d645c98872145a2e3c5c90a4e171a5a4c1f303ce2d226b9c501095e14626aec5031ab917662ec861c9ae31b94371853e8bb735540cf817700350ef62b681d8876f0ef423d83b68bb3176c2ec84dc9adf12d40b14d6d896a05926b5c7e50b3b20dc3e7459b8b3a147c2cd4d698fa220a43b04d678ebe359641b87e49ac70bdc6b0c12902c511b6239846d0e11357e28183890782106420144218a0210846aec389080d356e37087128857140421584ef0a29356636d870086371da4421875282cf1c243b887ed109105760b3847f02b90c6618d84db0631355e2b585d30c0135560a08175033d354e2ac85be9aa317b42f9853e9a9f05e40cc4b918c4e188c69b4b4789f21244270850e8137025c04d84dc964f2d1c0148023164d2d1e5c8801f168d) (q (ReplayFast.packedGroup 6 0x3cfe250866108be0d9c1d58f3f0749389e36a8e269eb31b2c7a7c6951e9d3d5e34482f90d813d561a28f538dc21c42767c6611d9d3d4623986b09e9f17e41fe4f4d89ae0fa41f1803f07013d2e25f83fc9e93130c3844f47847e0c7a417c4a5105d37be36584eb0cd637bc7494f458d963d0e34a83fc9e8305e40cf4f3f88e21aac0a84f3d889a1ab279dc6950e113ce61c484029e6f1b6437e4f358d2a39ba799c55f0be93cc61e184dc9e5f12bc28a4f2d826605ac0c64f2b8c2210126b5c4e10cd62d1c6b5844e9e531394287816b0fc636140c64f278b3a1f942874ea387063a8a792c14100353c8634a8f198d961c22773c4d908113a061a28f1a9ce30a6407a4d7d896616f46be83b89ca320e43764e458b0a1b0a70ac4970cd6139c2298de70b3a11cc7404dd78a1a35ac22947238e461f6a6c8ce4d0fe2128c773845a87471fc41d18d9106ce198422f4dc78e321d226cacdcf0a2536462c586b487471f0c3f8858b074611bc3594d7f89ca3c826bec4890d85358e1e084028d3313040c145258d3214925a4ce4f1c39210e01a803908b120de1bd8e2e90630a8461d482f89da1452414c4fb1e31209e25b8dd6904313e4728481f89f2391240bc4ff1b8d203e2748e148ed313e43b4480d8aa236522edc5070bb5202627c8e70900f15341b8480585ce35fa3fcc1f116911fde0de8d908fdb07e46be470b8956358a0c8c4ff0321074e0dc81d28a2713e428942ad837a0ab2158c1bd05610aae0de82aa83b706e40ed423d837608f21b6c35f06d90dae1af836a87f313ec1fc4453887e114a227c43f089d144627c85108e1313f4384418d89fe06320c9c4ff03251c1e27e870a87fb13f438343fb89f60ff21fbc4fb07ed072e27d83fa836f06dc0e547278fda1c9a3b2c7ed0ec91c7e40f871e8e63207c39847d990621f6238ec8310e391ee641887b88e9720c43a5477790621dda3f9c831100d1e3640b878c88eb20a423a47f19052209a3a3c8370e8d040641b81008f1720dc3c544c5908613123d3c7a7101d1f863d388048f9b1e9c3e647c18f4e1f023e5c7e10f951d0e3f087428e671f843994699901a1a623d0c80d0f411d36406874c8fbb20bc3ee4719905e1c623efc82f10111cf6417873c8d33208434c45258fee14923eec7f10a491f6e3fc85248fb31fcc29244c58fba13123a3c7df098911d63ec84748e4f1f6c23a41018e8e0402002c72700091c7e38f80049e4715b40ecc1b903b1142e27c850a831f13fc0c74f21893a143627c850c88af129c27984568e1b13f43864ddb8a0a376a729c5011ca53c7e36a8ec09e3b06cc7444dd18a0a37426cdc02f1b35356e2828d5a87030d841c0465f888e197a083c449020d07460df81d083c707040f1451b8a02146a28cc5010a31145e28085168a2b140428a445f8886117a22cc44308b11176221845c8807140c201451d8a021472202c503080910062818400880f140c20344098a06102238bc5050e2d1c3e282870e8e271414389419d8a0e06720ccc5070331066e283819a8e23141438847158a0a1c522e4c4ad0b913c6e36a8e729c7b1a8471e442b895a10aa6aac5071aa9067e283819e9e33063426083f89e2f0f041f4472b8e561fba78ac42f076920d627186cb0d2a20d26edc6a31bb53c4e2ba85c49e23140c1c4848e82ef141c0bb4f0f86ce3c362f083e68b93140427785c89e1713ac7834f098fa620f2730c5011cc13c1e0b581829bf31a743f54de38d9613ac3764dd989f237626ebc69d05f61b0436286791bad1fae28286e11bc51d5e27c8df90fd61f9c3f6882910561d5c77c4e1d89f23872749c4a309d63a4a77cc4a305d6017c2c88ef89a9f04f46a7450f89f2143a41ac49b10691d6625182eb00be16440a887590d65370e28081a51b853c1634a86cb09d6125433588358d62209441b88350dd93c0e41286ac9e0313fc099818e9dbf103476f4eff882618ea77ec6830d813b462c886b28db31b6436b853e8f8720a43e147b59da21afa3b3c7b50ecd3bee2788e6c9df33b9c0a84e7989e239e270bc6d51c2d3bae36a8eea9def0b1c16981609083210c27e88410e113bd62808dd09dd714143078eea9c2f141470b4799903e1e62779cdcf0d653bc617186c09ddf141434e8e169c1b3834232846302cd3bb634182fb0d7d39b628081a91cd9065e25581969dd70d143894ee98156006a228c43f08a13b1676283509cbf140472f4dcb89fe372a773c4730d653b966e987aa9dc7175473d4ee189d23ac276fc383075137762748ddc9dbb1a743604edb854203e2391c0050fc21c8a769c6db1da53b66272816b1cab13fc72a41978d1a065a76bc5570a7d3b56099814e9da70d047604ed18c7e1bea767c43f0212114a3afc7e5106e1d7c0c24ecd8652319275ac82710523ad23e9c7ed0fa51f1642187c49d971b6c19486830df93b262b9861c9c8314040d28e409d8314147604ec7898612ec0c14ec5829e39343d644578886115a6dfc4431b7d3b0e3d9835086eb0dd41f34ec18c1e1c4a40ac81710293afe23f848d0d813af627b85f10df13aee34f859f0d793ae627b86f89d6b1eb41a84e738a0a1a74388445b892e39ca0cbc44309ea116a05cc13d0a0e06840cb816502c202e475a4eb789ee1bfa75ac11f1d093ace3f587ed0f620d42758c1130305373627f8dcc9d5f) (ReplayFast.packedGroup 6 0x292e5288a4b154e08045264a4b840e07ec5254a5195ae2ab40fe8a50a0fb2bd41048b1682b305640da507b81c2058a0f0c53303c2006a563c57903c52b0e56f8a9f1582056c0fe8a5895472a8c56b8aa703d22b0a551d07b154607ec563507b83de079c55650798af241de02881e2a0eb0ae418e4d5787e2355a839c5010a0e06d2838c04900c136be6d7905ca0df1b2c706506d81ae058a835ce8502c541a60a381b4a0cf012c829506580960762831c62920c315ac2cb505f836a2a4282ec04f20a5416e02781d2a0b3013c0ec50578efe074a82ac5730a0614142ea863f0c39414e2b881d89e47013c791505182d613940c0504f859e41360b181b4a0971b14360859f1c313e8e2488fa2a09307642cb90478fc21e12822c4b10a31362e015836d1b16029a821c06520831f0439a4e53896206bc7294f8f870610341fc4f638822072a779c29d035a0d52304c4a909ea1a04717438d8c120e342004e7f89e60f0420e85ef06f60f8a1d8c3b10ab600e41c04e77893210342864c9b8932144a5d3c46108e21434707818e87fb10442fc8ba707fa118c237850d1ec60fda5d3c84710921f1c71683f708c214325a1cba11926095468143598b661b0a154c4f70daa0c9c2828c9b16860d9473b848309ba0aa41ac83151a310d6636a832719362d0c37e800d0a560d640e882cb1f1d0d6636a83270dfa2e9c7798e7f06b13bce07383571cff0aec18c4ba78daa0c9c64d8b4306ca1bf41b082a907ca2e9c7ec82bb01e60d626ffc8150fd1326e0e18327038a0c625a6c6d51bfd2d0e19386d5193639fa5a0cb4303fe07cc1058b4096872d0c10281ed1699335e66b8d0896873bcc5a14cd7995a093c5db4baf994e2ebc1278d00993713dc2f986fe974f326c66b8249174d40d681a8caca07f32941248bac9cff39dc36a8e7ea05340fc8148b9b04962e3a814c24d205140fe5d88ca90492338a007c007001e04b2008c6a303c6184c0084e999d2e1bfa154c6d50e260aa41938e9906ae098c18c4fc183da07cc6494e9985e60b8c36a83271cea0aa418e83191d2e05e40e186fd1f8221f433088a710a63a64431503d8c7e36e267dc2f11f1d004600880131cf5328667d8ca104a2348a81dc0372073158c0e85037911622dc0c388be9baf12446eb5035976e40ce1248ce8a063162c69d502f83623bd2816cfbd0b8140ae6528bad049e33fa814c2551915409e64c8b9504a632ca812c07300353bce0fc8c7e830f126c2c68ef30a1d05fe0bf84bd030d408e24d850ea04312e4286501f821236fa734c3731fbd365624d84131b2a39a280ec5a30c16195280dc4a3029d406625284ed0a3112fe25f83f6a02f132c266831ea02b10ec2dd83baa027077c2c145db9aaa404c0cf85db09b20e3c20150138916050c20183c7878e006a808c407080a122c26c819e9b7f129c6df500f8aae08ca806c0bb017e006a805c07b00de006a804ce3f200f1c4473fce7f0e25401624e850e9bbf1b846ef5003834e39627d6cfad0b2d400626b83e29fff05e40cd4ffd88fe122c1dc4ffb82663f227fcc36d0f721cfa060c38f0182100a7fbc6d30bf60ff27efc0871fbd3fd613d819e9e4f13847934ff3887603f274dc6b11d361bc27f8c59700ca3fbe39988029d3b198474e4fed8db60c727f5c4d70e253fa62fc870c9e4b050c792451b89de146a7f3c33706b53f9634a895a8e4f1c9c3594e7d89f639f2743c66b1d0d3a262778e889fc705ac7804fe18fe21aca28dc4330a353a1e743844e9fbf16ec21d83b69fb33f647f08fdf19a53f86121824f17353f7e1248ba09fb3324c7ec8c8a9fbb090c1288ce29fb7092c6814fd9848a2e3a498c49b12610c6e099831b1e013f5e25d850e9263125425189309fab15dc2ba848e947f138422949339266127451f4fbd8ab23ef2784cf091b913f4e34a8a089fa31a545084fcf89461fc472686b308e6053a7e6c13313293ed624d8d669e0f13947834f4d89ca3ed44044e799cf213c421885f11e9a37fa7e5c4f70be20f8a7e4c11310413f1e33586b08b6f12cc2db83b29f8b19ac3764fc3886a03da7e0c6d5064e0cec7718e469f7f0db43e080049f7b155c37d4fbb8fba1eda198c7d90f460cc27dcc5d71b413ede08984e91c3a3ed63f28dd31e0d109621286110ca93ece1b284dc9f630bc411b4faf8c1e1c527d6c7e100093eae19d8fa98c1e356a7d3c29f1f4b0cdc1ab4fa389c214327d0c60d08013e7e2c2863a8b6b15cc71f45a98b5216d429f4f9d83ba08ba771c6ff0abe39dc77187129f37157c7ccc5d50a7d1f6e3ed87bf06d93e5e370831c9f2b0bac2c686b49f27177429f4f9184820c7a7c7c29706ad3e360e88579000e078a7c5c1fd19f13e262dc86be9f0f05ac0c747278e4e20aa6eec4950cd637726b3cd670a1d3e16716850e9f070e242004f818d36197a7bfc47d091a057a7bec5f1086a195a7bdc48d02c10c0e25b85b906061b12793cf2708a53de60cf8f778192032c00d4f2b883a0f047954f758db60ca438045cd8b9a13127b9c69d0d893dc63fe85949edf077402c4f6d810605727b5c6d50e1f1a743874f6988f6122c0b14f678b6614fa7b2c4b70606058a6bcc2d71af20b827b1c7c70fd13d8630b86131ba93d7e24484089ebb3a1c22946e99e121ba27adc611080139763e183a487570eac1d4844d1cb9))) (q (ReplayFast.packedGroup 6 0x376c2df508f8e421cea846c5850cc21ab2210c6951c063cbc210870ca117163435750899ae21372843c32f1e413ea63f88f508b0f161c3fa4db586823ea2252c4a51b6920761b1881ca10b37cc37550838d2a3d9a840c7390e5d3c0617484a30d2a0cbc7804421815a17dc210507f8cc22b0a83ec5bb0ca141ee1218caca0f3155c2df5075865e28423bdc7ed00961dea839c28d06a141b6345867b1c353ce66c28e031e7141a602f81508d4b14cc29c86a51ce9417e29585330b7d2a960288aa4a09f0ee432383b49ebb12547ae4ff3810a3fca826c58d051e3442816cddb20593c0635888231b0a380c7a48f009f2b0734170451986763e5428c503f922e0bac4dc503d892a3a52817c1dd046514d629485350d213f6e2b384789f5f0cec6ad4adf95be3eba7e5c33b06ad3e8634a8a169f3b22cc45b801a9f2b11f47a94f7b837e0b5a7b7c1cf05c1393e76a8e4f200935de1978dcb08ca35da7abcd851c063d5a7b3c32f1b9a130c6fb4dcb8d2a0cbc1a78dcb0f52130c4204f57865e3ce679d84c31e013cbe6c28e030322130c79d4ef589460ba43594e7586c611142474107856604ec0834e5988fa3dea72ac13f00b10e2e05f838b1edd38fe67e8d07089a2fda71ec38b00b121b614689ba90d721ac436801a8d6b218c42f801a80d704a4713406980d2000403546af8d5e118c35a4e2785ee3db2709c87910fa006a707c33f1ffd383677a847d1c4d375e0638dd188463ce20cec19d033611fc26685169b77128c7ca41e1838207826b5c4e11bad34861218fda926724c44994d0d892235aa667c4a91ead0406220810088ab159422a4b598ae640f25a8c4af1db9201e0158806834704f40d14a6b894a29aa5a0c4b1205d2c862788f2e962f1b6c585c3291ce92bd615a8e3c880f1b2c1978e0c878f388c0c8438f880e10141c783c695cf142c20987e9102a18f20d1c1a31cb12b7e35186a11c7e384c3894ad9881a0e0c1fb4ad782f2141c36d84f709b92b560d0813d02ca05dc74242a9867a0aa2568c29d01f92a9e1b083630a6614ac2538aa6959f10d41f24ac3894a13b47174ab186c20d94277843307c52ab61b083630a6614ac2568439154f0ecc1da80870b812a262178a88954b348468681ef199d29e611081d08ff32d0453c87f9190a07f45a84a99a07e337a548c473031d2a2e21a8a8a951f0c4426e4a8d8db61372545c36106ca3f2a544c36106c6021425a83b494ff10a41b283631f4129e65a08b59192a07ac65d45b786c20d8c2db4a7384461dda538c2e920351ba627386e908a529be2c2864e94d713b422c445588aa0e02407c5a71ecd1bc624b880e8dd71bac25d86f094cf179431c4a6389623742530c5111c1e064252fc4bb0986395252dc38107c529660378f9c8c0b182c302853e899f0afc18e425f84be2c1a190c27f046d09ae0e281c30641097e12f8a59099e2a3412f8347153e2b7c5859073061209ac56a82cf04862b02267ca5b0a02133c1a382f70a0e417a3f6c1b90fd9297626884870566041a52dc4cf03ca2972267c4cf04be29660738a9e949b0adc19144cf94be298c17d834714c2296c267825f158207f452c80e11499298e52d84cf14be0d1c5618304899f134426782c305720c74138832094c341cc5474a5b94b6297e5838a5d955a0b0c1628ac1005a2a2252dcacf15be079c0f881f3158229646c78b168ef300f481c47778aba11e601e81d084d7121c23c907b02c1099656a824914d5097e1328a7f0eee2a7c12f8265068e2a6426884cf0ef2296c06b826b2099296e28084870a0e11e4167906d03691dde54f80db04ca29fa135c2bf04d5097e1328a7f04be296c06d8ac114d6093c56f425f8eee0adc52d825f09a2133c52e8a8b049e0c8c1308a8e8eef296c54880db0eed296e12f84d1099e0b0c83a425f84ca097c1618a7904be0ae416184d1099e09ae13b832084bf09943bc825f04d629ba12fc2650ef2297c52d824904be29c252fc26504d61de2525c65b05611de63bc8a4b14de2a9c12282771549292e127824914e609dc568477994b6298c52f824304ee29823bbca671562093c56c426594d61ddc54f877915be03b452c801f14962c1c1618ac104ca2b3c0f58aac949729ac0768a59003e292c5838aad85860b1415b82c715822a245738b210cb603fc2a982b1154736ec0db4a4b960e03b452c84d1099e0b0c15b8ac1064607ac12e8ace8ef329ac3bb8b070586093c5604777953e1ddc3bc8b0706122b7c535824515a91de654f80ed068e2a7c3bb8b071546292c28084870a0e11e40da814702c60b4c5358b21158229642a980290ef206da551c4d1099e2a8c076904d057e2b5a525cb070eee0d1c5258aa304ca2bd456081e9159d2a8e28084870a0e11e41678aac94970d1c2808507209e06d48348aa3043a292a834c48708f20b3c6c78162a09f41f456f4d8f8aba363a826c501090e141c23c904c9b1f08a458ec03703a1087610e907895af097c1904aad836a03b40b1477794d61ddc54ccb0b151b2b7c1a48af494a3020c0da477980922a343bc477781da2c1c5288af500520d1c52c820100922a64030872f0eee06dc12a82490a8215242a98b1d15aa2c5c59085d70c92363a54cc5010a0e41a2546c73300c1294656083470a02121c2838479209d29360f28a8b03ce07fc54690791531) (q (ReplayFast.packedGroup 6 0x47c083503d865e256a786c49b1e19406e72787eea02f3a3471b4f0d8f521ec474dce031c5a3a6a750c2911a113a563d58dd31d8d393e3d990b29aef0a4c2c68d769c6307c48334e27869230e263ac1c503860c62035cecd00d503d63468ea080d70d3c4f2834f01ea394c4ef80f51e1a393c0b5806b092a19ac273834f168e34343f283671ba616746f98e311d2a042471386eb0bc20f9c2178c749e1b393c07a8e5300d60d3c4ef843502d619ac2738b471a1a1f941b38f0c80d70d3c07a89dd069e394c80b89d909e612ac03581291c6e11641b389df0cc2127c1a790a70fce406c2c889b4a0371f0c3f8849f0d5e1ab4171846f2125405e0948dbe9fe7140c1e08e7f071a35c426e8fc7818236a27bfce871c713b9624d90a70fca374c783405380a6078a63acc7513b13b6e2b0855f1c5d3a1e0848f0681eb03d47434ea3807604b207ac34f13ca393c0b58e8f069e277480c80f49ce315842fa40f581ea0d3c4ef40f59c9e05ac0998e1d0fc636140c680ad0fce1f0c3f28dd309ca128c1a786a71c623b6c73882eb13c226d414c80f49ac7107c6b140f581f203d4205841f085e016c4ed8ea313b139c60568e1d0fce39347384edb9c9e05ac2728e1d0fca374c76d4e71828e054462b805b1ce20c1276dce3102661f8c6c2818d015a10d476d4e87869e2442727c34f129531d635385c718ea162c2c889c893fb14bc2fa483186fa0f923fbc42f06e60f923afc4e31c9d137e21783ba884312547e3434f85561fdc3af834f214a108221bc34d1dca0612210d09b086d0d3e3af834f0fee0cbc155828b08422564743816b0962389c041843d021203ec07e8517015a028c26f8f2f0eba0602210c7f70d2a0aac84d84211ecd1d7e1a7875f053231023afc2ab0fee283c1978c6918ca0c244ac8c3302d6202427282450ebd10de6e584218266247a1a7c2ab149a0aac4e08f7f0fee0cbc34a82ab051a0d3c6bb87a90b2216347018f2f142a27c43868437084227f41f888309eff0aac4e082e705561fdc4e0832f051a0d3c6e587a90f6211947018e2d141e3a6e7eb8f3a820f05ec0834a4d85ce27023fbca4d05561fdc729909a8fef293415587f7143a394c74d82ab123e04cc1a887ad1c9a116c80c8a069d370aac6da8e8785222852526ca4d180f0aac5074a4d8556287452687f7180e0b8c74387ea980f1fdc5268c070fd53a1e8568e58980f1a4c40487e70fe2126c15586b3215a39647bf82f71382164404289f0949b0aac84d849b0fee20243f387f1123e04cc7e48ed910421b84503832d02121c4423e86930d62198471c47f792b20aae28d82ab210e212471690b112a6421c42587b3108a37cc6e986cb065e05ac2758185069a094c37742ab8a361fdc50887f70556146c603816b149a04240948ddd9bba2802526c2ab216e146c15587f7180e05ac5268a01212a3a1c17b90849d0f26ec335849509d63a1c3588e9b06ce209441685e11ba61ecc0c2835101460a4c5058f0f886a0f9a526c51b05561fdc45788ab095629343478f0e9f533ea41a54f0f8fd60d0472c8e7b05760b1c1208318949b38dc26686e10fd60d0472c901b149a405a603c7f70a36254a3fbc2ab0936429c3f787b30fee256c7a681091c4e270c17390728fef3c3c7a68109216e138c787816b0936429c3f28dd3030a028c7a681090fde1ecc3f387f106a21fdc3f5828b0d26396435886b305ee19ac4dc82930b22280c7f989e88fef009c084849b028e112c39284ab0fd61a4c72c86b105ee198422e8d89049e301c15b8c088e4b1fdc07f87249e1f126c85387e50b3a138c7878109025240f44a84f0f9e1e42de17190859cb21faa787c49b214e1fbc3d983510fd6396417b8755851a250a155c51b1e1e1d541558918a03711f445788ab048239ec61dc68f1c711d5678784eb02d61d5424d90a71e9a1f8c3f287e7021236146e987f1030a0aac490901b1b02028c0b58435054a03f407c8087015a244c0c883491876031c2068914a0371fac23e86930d6219843358e39122d3c3e28d895311f2256c24d90a70fce39341748ed50212126c85387e70fe21fac23e86930d6219843358e3912a10dee347837b08bd2a8e78786ea8eab146c3aa866b18fa42e428d8aa28eab1d54551895512a2128c09982e909e6254c85387e71c9a406c0848dbf129a104c1d14aa391f21d5615589191236421485b42ab98ca0d1c35382e90946315c3aa8305058e0adc16181110216079463e8c4d18220aac3348aa2a16f13ac48b89191236126c8538f4d0bca0a443f287ef021237cc3d98dbf0dd60d4485b8912a1730ba462b82c718c93f3e0848fcea10b126c85385e50cd642143f250b78d562b9a392c7250f353c366e98df3030a1bac0518f0ca16b0a2c1a650b385220d42711ce23031d3c2e3ad87f68eab3b543aa8f0a9eaf126c197869502663d5c52f84bd8fc612f40b350b18936429a253c48109b901c61b984a7103a01c41da50af85d20c6a856c1091e9942ae6d484dc9cbb39743f350a98a7e17ac1e1c3c30482177a25ec4bd0a1d429e271850ea14b13bc8224f5188ca3d42851c29114cd3ea67d48dcca1430ba476a4fe188e63f827d4c7ad08ca3ea284fc29306a142767158a70a1370ba448f50998bc2194a84bc2e71375425634987eaa1270e9c02d815c8d171a2c33d853ea123) (ReplayFast.packedGroup 6 0x1f9c08487f108420b8c72c8163035a3b444f044df93263e1434e8a1309361a4c244848d08fa25540d689e110121f9c3f88ed12272058c17182f70d6626f42c2859109be27b289cc955215a284a89bcdd31d0d3b46042808313da26f41738ed0a26b020c0b14f858d3a284c7c2806a9b9704cc1748dcaa267030c70751319afa26f23fbc29d06b501c61bb84d9099a10bc6df87f7020602a40388ea486ef1364266842f06ee02ac1f2407d86ee01f41da512fa0a23f76801899295ab151c56a422b8456170a786c1d9208e1652386c6950e192c9e0128b269c930d14066871709ae136c204848b033d382611c8237039a07747a34dcd85f23e2269ece091c3934e61948e48864707140e183229913093464449fd8a4e27f229ac5351e65026e09d809a9a430cbc0b586cb1bee32a62398dcc99273c341a64b9199262e4469786211a61324e6998d390c5a34f2645cc8b1fba34846694c8b992632a41238c8aa25b35143558d3aa05b1b548164d4f8342353a7c0c53f0b8235c433c82b51f0136361778d8d149544ae34a850aa2530c9419b8cfaa19f13ac8674f858656319279ac49b1e693b8e7c2834c88c3118427886db1dc535de1738d769e633cc429f4f4985f6384240fc7a9103e1da470184631e9115d637e86bf0d8215d436c51278d2a0ba46fb51259a8232b473cc24b19d1159621885f109e21bfc37d8e7909ae1592710c32f0e0e388272ec5ef0a7d389e24c83831cb93166061819e8fb70d7c3ed4c4f98b2389c62751238d3a1c5233ac5510ce944862ad838090370e6c1b6451d8962147218ac3151b5919d6226836f103619d288fc44d06de206c338511d8c46446e1f88416a23311fc02a4b7f8a5e170a247cb7f18c20934613405580ae078c02a848e9b5f36bc0db5117849630ca88acc3304963042233cc411712093c233511381fe046a016c553005a06da004c00903a1205e1978816a223156c2e2510f887241162568514903b06bc8224075896a207400d80750769443632485c68e9b046c3a68370901b113432d880c823303fc08c510b83d607f465e510996d20e7c696504189363ca2530c16b14c13fd61a181791ea6356c2468ff49e971dfc3ad90650a460ac2757c547073e01a46e7d04106d9142e24d858b0a16373c3564d479a8e34443138d0e9a8f18ac3148d469c4b012464ec01f00c932462a1856d074218b42cb44b98a8e44143f6446f897211ba267c2cf099d0526250847102920ea254bc4ab1d5d2a5654a8a9709b92106365832f02d6388c1a684731081072e3e28e0303952e3e27390fc9687128c17486b0903312dc360418b9c0613143eb8709031601340594467980a119c6064811992232740f98c80897312e45a1824f176112e612a8251174111be6548b8f1685119e1298b7488c31b5471243f7902220643e28e2d0a22144c25c846107ed0fee1a3806a87e7119c1f9874683970fec0e5846f1e95441e2ab85c4a20b1df43dc836ca207007c2a18ad5873e0db205cc2fb017205d456a43038d3a0c0a880c113063543fe272850e9e7f04240a58f3ea1fb044c40b4193865e380c6c28192906f138c28846858d0a12a441b438b810e0e2a87dc3271c013b0619e8ec0947f124451f50d1892243421d5c4a10755101e27184069ce339c41f250f99ebe1c526f2c65507a6193a30cc32f0bf21c1a30ac3411e35047e30c86151baa047a414c32f141111b61978de4832706440c984c308d90fe63f183f90f8a20a287bc3410e2943d620890a2a1e716e4362484190821ea2383cd851c061c1c38684c315213f5e2fb90d6903f0cbc3d487b1103e380c7168fd708d943c62c78ae6971f094c5c750ef8bae17d2876c36506c20faa875c6cb0ddd43a61288caca1cf186c86b4375885e0dd2870c3fd1229028611f80a0a17f0a8487044199abe09bc20c4a1f943e42fc5114a1f8826287a52cc29914b13dbe1788f6ea1cb12a471c475f893a1d7a871c05b01ed438680680f68acb15941f150df893a429a86ec55b0ca13ff617a835694bf02247fe482b893620aa25eca5f0266126c34a8f390979422617b9088a1b702bc2fe87228b5b16b486d4ffd896a3ff40b150db8b4214fa7d9c4451f65422e173908a972b323c659824d1729341e69f8ce7048e341a86cc4e31b913dee0e28f7aa1af031c86ac41f21a70f042024d659aca1bba3a6c74d0f794346270844e894f0f042538408a19f179437750cd8bca350272ac1dd1ca942260448d6e883b110c28183c1083a0e348444e9f8a063a7a7e7c37d08b13a766df845702123a721d1c49b0b16425420987e71f9e0e8a865d04306d943261b690218f721ffa7c1c2eb030d10661e084191f051dbe1a0900687f31dbc6c287c70fc640841fc50899cfe4222732c53f1ae2399272ec40d1cba39da85fc413217d359e2728d6720a1287e2088a1e8137121409f809a9e8f36a47a3801aa18f044c22950c582263c1a861c37d08bd43061e080c0a17f10345144e959bee3a541a550bb86520a6485d50bd8efe07626edcddb20f2354c37c50bb852230e285cd0791aa642de27b8f7488ab010c22a509b85220d3284ac4130a253a6e27b90849057208c74d882aa12715a41c04d939b26074a843c7a70f093bfe2c58efe9fc33f841a54f859f0a1ec27f0cdcd1fc21eb2842c5f11ee9047e6a88700820f)))) (q (q (ReplayFast.packedGroup 6 0x1f946e98699012502ce09781331fb9024e026891b12aa10346bf87e51ba61f8c3e2838309ca12743e8845106d228fc2a88ad91f1e1f5404981b10165024e0478093030102ce21f895509ca13e4026891b116a22c438f874102de13b43918659016513b627284f90ba202ce262816b016505be24e84f90ade02cc099847482db013448d8955116a22c450a84eb017a280c089849709da282c85387e30fca1f9c3e28dd30b3a37cc7268ec71e0e060c0bf84510dde13040b6816f014600ac1b385e107ce107c21789f913da3e3c3ea871f0e8202ca3eac049026a053228cc66b1e4d13b627780bd14062854026891b12aa146450986c913c21f540d4899309da2e3c50b832d104b1a747a947d58a3235cc50946c9836635ca28cc955009a246c05e8a0302262854275866b1d261f542ce87d10e06209441c8ba713c206cc28c8dc9142d13b64aa84eb009a246c276881682cf04cc0b5832f02cd02f605e83c9886620ba05ec4f30179062e026891b1c3a255205ec6c91416013448d8955142a127485387ef0f661f8c3e283c113f20f1426c83bf09d622cc45b818b132637ac4f083c914260ba469e832d017a36fc4f68f8f015a067c23f8fcf1e4902f60958ea51e4a02f40cf43c9878227e41e284d9116622dc254868908da38bc22b812b1d4a0d9c1e783c913da3c9405e8e27033e016c19690b501ed062e026891b12aa285424e90a70fca374c1e089f909ae0efc275816b0316284c746846c8317013448d89551db20cb4099849d1e5202bc05890a70fce39343f887e30f8a13e427588b5116238444de82991ca2042408581111b7e1c6438f89ed0f1e1d041c18ad90bee1c4c50b8fa11eae1b2c0c5829515b53946026891b14e23942708c04d1236255477c82eb13da407c41046c9942a013448d89551416127485387e71c9a1fc43f28dd31c22264c783810908da36fc50989ed1df226f43648e3708fa013448d89551db20cb47a98a171eae394689489e08d93013448d8955093a429c3f28df309d622cc45b86610d1e1bb486c86c90ede285a708c04d12362554505849d214e1f946f9844309d6141c70886610dda1b240bc84dc9c2322cc45b817901860cfc7a0847f028638dc75280a9014137ae0d3832518c935b627b8eca9acf13a48634ba785d23d4453847f58fa2130c728458989e23b2a276c4af009a246c4aa81090226280c27686891c6d137e7f590f888db1a24872418189d2044c0c043a989d2374c2ce818108a205b40b785511f7d0e3e3308d38836305b40c141658d3a3d520b0cea51c6d02360b58406809b058426f8a17071e102c0d8895509ca14443f1804d015a064c772404d92aa06c426f8a1714c2264c197816b009a101c50a404d832e280c24884df142e06c44aa84e5071e102c28887e70fe21f942ce87e31b0a22d445881070db60ca4530899302d62e9c0c9846d031e1c1c02686d30da204bc2398137011a03bc0b28109022e0e9450983a90d5a43442b585470fea436c4058600875319846d243a5896e0bec0b14165892213946f58d6708a200ac047855121b61c7c3a080b4811b137c50b895502d606c4272838f081614443f1846d0da21b4c24887e70f8622cc45a88b711620fec50984b705f605946b68e1100b6020c74289ed021226f404683a5075237ac2a883690b121c8a649c6931031298609e833f1e810e3e1c789930a3b068489940b9896e02e21c7c9550362147450584df142e22cc45b832f02d6101c50a8107032e0ca45018b470fc6064c38380ad0bee29841c789f907e234d2530c51d141625540d884df142e05ac2038a15065e065c5018b470fc636147c3812f032602b403c80ab14c203dc509828b1925298617d84b700f204940b1451d835e147217ec16b065e06143ae8d851c063e1c2398f188363278409d81b082c3394c505413b8276278426f8a1705fa374c6f981ad14c2284c1798161142a3cd4196829d06b9058617e8dd31be629844aa84e505e6284c0d6816112aa060c0848f6d02ba26f404289ed0b8e16441958c5e94c312dc18081ad12aa13940b084df142e298450a86cb0dde06140c190d904a60954084866102ba3964361829d1b1e3012530c301064e381a03fc07f02c512d67468dbe85fb06b43f2895509ca143c2888499081627b4042829d01f505864aa816b0346264a09dc9e1015a255427284df02760584509849b1f423d8428689ed0fce1fc4061899314c20cb40c682e305fa1acc2c889bc831b0a740d6835c82c304ec0568ee512aa1394288895502d612dc18081ad0fc61f946c28dd3031a04bc74381608277102c09d89ed081a031c4fc413b835a22cc45b84b5010a3d8450983011ada0574245813b076a010c8064f61810a12d40d680ad12aa126c0d18993208243fc09787e5226e057a772c0c313253ace40482e71d65137e6a784de9da30d04230c32908c1298e277851489bf264c76889e109be282c0d78a63069e37e45094ed189be06c650581b12149371e7b08f6a89bf137c3f542ef851a0bba6b0cdc70235137e4c984df14061a745098693091a11f44aa8d6113c23b4408482a91dca2852768c47d091a1a4c34e8a131ac227840d682f31cb1358624d895510121f9c3f88ed11ac21ac43308e39215a25526b0c2e31ac1137e34e8a1309361a4c246847d09be285433590b11e4e) (q (ReplayFast.packedGroup 6 0x93488b8451004a148c25c8b7501c62cba25cc523042e15b40f2854d049a091c10f822105a22cdc25c8b3f03ae1aac276452383ca15341268247180a2cd416882130a96089461f8c15186e1aac2b684ed03ad11466328067048e445c22885230ada164c6028c150422084c1688c37166a01a461f459388a215b42918c65222e085c2c9821f041e30641688069183d164e88b84510ada15ac383445183ca31942a68067049a091c88b85950b261144602854b182a12e410882d1186e196461f44518b2a164c0f28c650a9a166433784508b33445c2ca85931782099c600459583ca1654632854d00ce091c88b81d7219207942a685990b2e188438d8c05182a08441688c370d5630fa38dc66f0e0f30041348c0e8cdf087c1078c190d560b4460f4217842e2cc41078b2e842f085c1108c008b2b153488245938712019c1268247222e12e42a5822101c62dd22a5cb79019e2f1225ccb351646034c59443a98efe41921c4c39f004a12e208dc02f0a9a0dbc33a911f0f7e179429188030b2501a6355854d004a08341b687bd0f7e1c6c401866f0bca166a033cc2700ce30a42a6811b0722445c0348c0286df00bc1b7406987520b3c0178bde80cf046c1c89117180615a46c481e500d230940338b331b1e17441098c2d1842304c2a1862f0ada165c61387fd05a20af43bf875b1862308c32d800280cf01a461291171806019c61882d1184d01a688b8c030586309a033d117180636240f2811b0722019c609820f042a3084616862f0d56309c2cd82cf10062f7c399814b00d1019e88b8c031b12079408d839100960e245ef80210296019c396845518460af4613445581fe3d2a1c4d1170a96300a08dd117180617842ca8b3302360e240f28223041e087c6168c13184a1c1c614854b008a15a422a8c310d560e042798a9717be43940a5892f074230ac1ea848f057a308c384c0ff1b19115602285690702112c22a82c117be308c010814b01fe444c7a587488e0f046c88b8c030712088c61685950a86309c599839f004a0ea232cc6ab0b321ffc3dc840487530b3c1688bdf18620ea41b74389a22e300c2f08d8918520e24616855d0eee0744247804105a22f7c61883a91b350e2688b8c030712152e1678c2687131654599911718063624614839f004a17845ef8389091e2ddc88183a985a21c1c61843899b1230a42a68fdb18620dbc3838c26823716545999117180617841d48c210712309c08d87771b1230b461482cf05860e7c1058bdf184a05740a589088237445c6018c27059e046a202c02515a9046e0f29117180617841d48389007a309c1688c310a9616545998bdf00421964614909308960af41618c23184a03fc32d814b02361d243a88f4b0d8e304c33882150809196688b8c03184e0b4461886590e0f0abc15e8c228cb3445c6018c2705a2366c6184595a22e300c2f08d8f185a150c32c83a918420e243178c2705a230c438381e5042608946098c250ada1aac2ca87fd0efe41640678bc28e0f0b446188d8918520af41678c2317be0abc6cd4659a22e300c2f085d10ace15a46188c2901c6123c5bb82bd059e196237cc1ed0ada013c82446c18432398a34cc0ff14951a062b68f0c8cb32f7c611844d055e201a2e8c03714f115ee6198249182113b6823859889431cb4230c77f0fd911468648598880b1aac61643a98752094c1268c20875330bc1228c3c87132de45c2824716ed0e160d7806a86d3044c70a431b815a028c87142a3865e1c1a0d8c16b1c460d3423987a90f56380c6e98ec70e1105be089845082db13d422186810c121e5437c40b3836a01aa049c04d12362554049816d022602ca049c093141605bc4f0818b8366146a0b7c093141605bc09a899282df024c505816d02de285c45988b703160cb4230418b92aa05ac026891b0126282c0b684f102de285c88789ed09420c6c85782e314261a0c5a8416f92aa013448d8093141605b40b78993026605ac197818f0eda39345388589142505be0498a0b026b06a48994131865e3b62049c16d012602ce58b8a028127013448d89551692013448d895501261f9c70e4093809a246c24e895509ca1f442288367012627e4059845b029a016c09889ed0712108c1da847f0966284c53882eb1c3a27844de87e50546374c89780a3200603dc4c980ad1e5104c64aa84e5009a246c24e845106ce05b445988b7073635fc27b841f07821f9406083e51ba6028c05580a920a2006c4c9844915ad02ce281895509ca013448d849d08a20d9c0b688b3116e04cc4c980c509ee107c1e08405080603041f283e30af6120405580a90be61b6472d84dc8127013448d813113c202cc0b78a17012627b43e88a3f12aa1394026891b093a11442a883670cc210fc27c88b51162116c0a6805b004a04d450986650d52408c17584750fc60e141c38e0300ca1cb47fb87dc826b0b8c25986c109123c52098c09313da2554272804d123612743e8845106ce28fc330813108b6053453882e305ca016c8988a128263013448d89551c3a1f946e984e5093a1f442288131005605fa098c04d123604d409887e50fa228fc4aa84e5093a11442a888b511620ea41b687b7014a1c620b7c7d1147e19840c587e51ba605b436a8955116622dc27b86f90be617b473d8f071eaa264a049c95509ca013448d840d1afe) (ReplayFast.packedGroup 6 0x2262364c8bf0d9210ea3b8c50106ca11142788a8c835f22fc21d84af10ea227c006853700320054299801311d23e7443388cd0c3a0cbc28081af10a6051409986931fd221243b88858835f17e40d78c7a832305ac0c8443b887622ba43ac43b226606a4457486989de06a46b948679bf222fa42dc0851add21660068019002a004c7c386b48c130c947fe443b887622fa2dbc40d152910ee0068019002a004c35a843b1ada231221dc5b70a1218246fc889f0876233436580930822144431ac7e51be6433a21dc8cd086a10ec046889d113210341928d348b6f16dc42b435d87ee024c46290a311310c060d6830106b916de8998365088a2b5c0bc889f0342069c42d88690d3a1b841a18e3b132617dc2798c5908fe04bc31a88c50a1218242db885910e221561fb90a28b6f16dc3f4881521ea024a31ac86710aa238c46f88d70822044c6b58fc907ee198417186c30b0a179431a486990b6227c29b85330c3a0d942228ad7118a003400c801500261ad446686cb0342142430485b70fca37cc37785e110a6233443480a3166d21a60d0800d003243b4279812d114e024c0898b3090b705941b081a10a1218241b2844515ae227c59c8f0f0bc221d42db87e51ba637cc46290eb0dde216c4348ec68b6f38742db48758a121824439885910ea20dc59dc6cb1ac92ce60d0800d0032005400980a310a61ad459bce1d0fca374c0bf8109022611b4453418d85e6063259ac4e51d612cce17588b4966317e45ff4b2f83663a22596c58b11392ca61b0868d15852c8e0898bfc95b7103c7484ad599662ef41248cee951333a468482471a8129e625886a4942f10f40d48d8693f314240da48eb8dda37cc781486f8bf2350a434c3610212044c4fc88ea90b310342088869087621c2304c85910de13ac274860890d72a2444e485989c621aa42bc00d003200540098e128b6f39dc2888857081610442db885890d71394270886a91df13c42578e5e91d312bc730443b887616da304c36111de1824474486b86c2003400c8015002621ac3048872942b0b9484f4a13801a006400a80130d69282e0b58e2b1da9280e36d8992869f06d41a749f989521a2422e49ed8d121c6a4dec10908b312ac22c49938a0e05e47d945198936042428c49558936146238dc4ab0e3524be24c8ede92371b6c74c490989e2145225cc5cb097122d6272818708e62082459c27706ad118e85384631e3122c62fc8c7a907307ec65e47dd865238023dec6d51bb512fe1c1840f0bf212fc7a1478983d233da3b6c1331ecd1d3626c83e28e3704a422e4711854637f2384c12908d91c1e25790f28d8b0ba41b442af865e0aba118c1c1037e08c2337c2e9055d19660b586f08b6b05ac7838dc5031d16662fb90988b2b1a7c2cf86c48b27195c7cd86548a9737ec14345238dae36920a2c0130032051473a448f998207fc65b441d8d3a448c2da8710855f05ac24b9100843f13cc20e4217886220ba0eac4e921f901a62ab863f0be9019e88b8c1100d231ac157821f00ce091c88b8c410ad20af46c481e505a20b3c12685d10446075424783d516462df45c18b8716e2085c5bd448f98da31446238c6f16d62fa410bc6ab091d07566c4820f044615a42e882bd03ca0b3c0ea8beb18922cf46298c1d0296008422a804b0e5a01820eacd89041e15a42e882bd03ca0b4416781d5042e19bc5ee8c1f182e3064247c14b0e110756316854303ca15b42308b37167e1aac0ea8f7088c3118464842af80d2019c12385e1091e316c61c85691b1217440f28223041e2ce462f8c1b0ada012c1ea8c5d192242f43fe421f80d2019c1239117055e302462d8c39043e36220ebc56d03ad13b62b5859708c311843fe41d78b2e411c0eb44b98c4615c41f880b50c021e9c3a24069a22e319403482af85863042034d11718220abc0348c6509da0b3c1688c7318a600945f5814b09720af462444b9889a153425c44ed855e0094632854d00ce093412382cf0a462df45b8814b05a20af45c384ed16f5148e16780250a9a1ddc1688223057a30dc5f08c3f186a052c276c44d097303fc3a642af80d23194033824d048e44541578b35164629cc59e42af9b1e0b4463982cf057a2fac2768c4880d33194033824d048e445c034839f07320abc1678c0509722dd2228c78904790abe034839f00ce093412382af165a2dc40718be083ab1dfc0f281d5042d0abe88b8c1100d20e7c6328067049a091c16882af187e2cfc0718b86855f113463282bd005e01a41cc839f0a9a019c126845109720abc5bd44ed889a00bc2a682ae8973038c0758b3a88a31134017854d00ce091c61a82af855e0dc2034cc6500ce091c88b8069180a0b4416782c3187e2f8425c8c3680d3152c071911518ca11442a582c3057a0b3c7ed84ed166e01a459f44eda22a3194228854b05860b3c7ed84ed0712148a276c451222a152c7ed8c65059e0af416184ed17da01a45f244ed88a244542a58fdb18ca0b3c161826709da0124033809504d2009415e854d06be06ec2c98c4b18aa31e407f820d0c4215ac7d64593a22a319416182bd059e1534034836f18863c2c3db454b80ce319488a824d059e0b441618b71170e12e45be411b8296083448440698d56046c5968be30cb601a2291cc1917ba12e460f44ed97962efc5e384b98d56046a228cc6500ce))) (q (ReplayFast.packedGroup 6 0xae413983e915c629dc57b81bd01fe023c024835f089a1c643db8806915b0b441658a53040e2ba21f4c4d30886131c3a783ad07d11e860e18447088a175c2b1853e8f2f15e43cb820704162bb41618afc8f2f15e43cb8a550412227a3cbc52703ca2c72004c24515a61e5c0f28009148e081c54182c3150900260e18445089200dc028801b0012158c1298a868def175c76b42ed8dee0bb43cbc24f15010bb61228ad304f60bb23c0c1e711590ef60f98f2285db1bdc1228ad305da09d41278aa085db1bdc176824515a62bcc0e183bd049e2adc44a886a877b236415b82c7077a093c53643bd849e2aa41de8abc8def1bdc16182cb0572091456981c30bba1e0413d827515c62c0c5428afd14ee0ef456446f7848a2b4c0e185dd0f020bb45418aed15d20c2c168827b04ea2b845788a75158a0ef607f81f31e461e5c52542ed848a2b4c13c86f705da0b4458242ed848a2b4c13d825311c607bc1de82ec8f03111c22285730aba14fa1dec78115fe29ec5438b1b0616416c572877d01fe0ef452547818f021aac58f47818386225458a42ed83de29f4584834920b60bb43d0878091c709d456646f785c6091456985dd0386236418582dd10d6111c22286f70abe181479948d9849e2aba15ec2bd056e2aaa462c029004e2a0245bc5490a8a2af2458c56b04121aac6cf48ad83e62ada44fca4f0586294a1ddd0210b2d0ee6240847707720f541dd489d8a9207b42b68596912b15cc22384450aae3e62448c04900c921ce2b8905d10e3421c300486f9a062e841268cd28487090c1278253048a3232121c86f1726090c5ce486f848e09445c5486b849e094c55c485985ce260a42bc8ad0e450c4e1898a8e8973013c04784b8820b0414096485582f23e5a40fce051e8919d6197881e805f00bc33a476f891a4462235c6e10edd0fce23583f2903700947574811803e41c2364c4910d911fde27590ea8f1301cc72a416f892e05ba3b8c54d103501a62ea80688e27016c59346b5892e359a1b7c55106dd1a1627986848d5f29fc008411f89ee047a253c503094d186624c90948a6f021c80a453389e63f3a247c2551749080e1018533102207bc0fb8c94840714dc24781fb040632ea29bcc8118fe0824642453383ce07b43c441998a0e137424281988a272ee46a48255195d074e39081d289f726944cf866b1345137e80c84ef0b92296a21dc61b1c910d3e0418f64835f0d1430d80cd09bd06ae50282e92165067630d813d068a0334724819f09123b9a026c1a90866067200ac41110a900460d588c5035e284c44f8015035600441a78899011a2334370834100990da61468eb2809b0134389435d85ee44d2026c3690bee183c026841106b90da60c489f900d50d3e0d588c5002222640d78a1308760d3c4c9885306d2229a1a7c1af002a284c27581ab002210ec1a7816b06c229ac56181090cc2060c3b087f11c9a2e9c429434f83120d3c46c443b915e06bc00a83850023004405ec2f3064a06b47034011913e06bc00a81ab142610ec00885130a66214c45781330946233440487e50fc6380c82084e502d613ec34a80bd118a1b2c7a2832507e60fc43eb843515f114ce0d781ab142610ec00886e10a263b0405e40118876284c0d581af0022144e42c893110a6229c36488ae802310ec0d7861f0d4e0034299852b0026144c19d83251bbe3ebc67d86930022170414e835705c614dc596808b1a2233445b681f1112a36544484537835e1a9c2178aa68a270cdc29b861f0a6618740d583250a260a74192800d0a6e14cc295801319f6078c14485f503a203442374513866e1fda21dc1ab165e14dc295843a897f19ac35741ab951612fc1548015035601ac0d744bf835600540d783fb012614dc299861d0356227c25f88b111cd12fe44f81ab0a6e14cc30e832718c623320d5c015035e06ac25f88af10c622dc353800d00322ab41c2905f113a2ca4429812d0b162c8c45344bf812612fc0d58015031206bc4fc889f119a22641a08d5b0bee126c20885130fd220541488adb10d512fe0d58015035e126c44f88b70822144c3f18619113106ae00a81af113e14dc29982a90c3a06ac25f83270d6a21bc43846b5835a0a742728695064e1a9c42984bd065a0d5c17182f1206d12fe15488cc835714dc29982a90c3a12fc0d581b311e112fe0d988ec8357227c2fc83271a8506562c6828f0c75005625f81af10ae21cc4719133091a05e43b8819503563d4c42988c5119a0ba42518361001a006400a80130d6a1b14424907f114d264e1748852835706ac44c48e390ae06a4721885690e7215c28381af0d4e04f44398a79097f12fc457487390ae12fc1a18dc3115d12fe42b8deb097d2166453866b11891b260898f26897f215c43a88cd10b2238c0d7889f097e1b243f190b1101221ca364ce0306c214cc00988c51e6a3d647a28093065a17dc1508fdf01861b2225fc4bf1139238e27a8a02897f227c0d7840d19361f8c70187c5097e0e0c24d869502f213ec19f8c59025e1f5c58784350125216642c847f11af05e419f8c5890b321d40d78863114e20243f38e4d0a0e1a9c352812f027a21644294875868605e43f5848d18b1219e33586ea90b3044c538889890931a547568de2835f21d40d78856887717d455841af887613bc0d746c983c60a220d7c6c9035e) (q (ReplayFast.packedGroup 6 0x12340a8809307ea06bc71d89f50bee43d21fac09312a2281c50483ed8bca1fda0a8c1410286123409789dd1146229c0a889b9053638a44ee8a071412378c3fb86610bc2072c50282e91e8a3f4c2fb8a6f0d650546172835102a20a2c02d8338877325444ee8509036a263c09882ab141237e4502433981863f0c195c0a91dd1072e246847f05f216e4361405d922e281c6f5805c8337433c049405d893a429c3f38e4d0fe21f946f98dd312a2229c1a3898f02663b6479480ad039628241998de11f561e8c502809300ba179478386eb021219840cd405d8266127479480ad114222944dc903f1df222d40a889e90222042c02e8d5f0e3a02bc4fa41cb931e04cc24e89511e5202b40b58337214e1f946f987e31c06138c19284f90d96072c049829f1e5618244fa8a051e8a0fc41fa843515f213120e5c6cb219e25420d5c48b1e81066e14b8617064a291c19b8af51ede386c2a541998332254448b84f71c3a1fbc3d989dd0652066c5048b4d01263b2c0d5419b86521b6c4ee8e1d0fde1ecc3f387f109ee04c44c787dd0126066c50286951d522d0a0cdc1790db6228c4ee88a709ee1a0c7ba85f30bda392c859909b113e0b8c172832d1aa226e42d383ed18b10666154832b14121b6c27b85091d96111c87d8917034e0ce40bc819b033202b41df83c10e0225cc4ba896b0bf210441dc81cb0f8e1f8c423850d09763d3a380c0ad1c3a1f8c3e2809313ea0ee62fc8f6286570aa4504850909ee3b2c22390fb0db60cac48b895109ca38743f287e7114e024c4c788a3140a374c3f881331db23ca434a832d015a293c14e82f107723a1c285c4f70db61c0416d82e105660ad40e68f471aa201bc0ee8e090ae60a221dcc8a3114e198428586ad13d21614043842f0472382407b83b9076e0b5452e817b1b61293e81f81871371292e7a282e91d86212a524c06f205d291e0e181c51b4d284e138890a94072edc6a089f9849a33a24d2c57f054a402c07d4611867e184480849a385e21de24c9c04b0ada3fc2499cd9d1e4515fe1b2857e92630e7c36e48c59a1220e64628ce883f715e402941e9926207ec10e81e919f2079c66141e983d220e2498cc9f1932081c0f78b4b043a321a0fdc93116be07ec5ad493184023e2a290c5210c01242e674907b1a1110061b1836508020042478c2270eed23b61598da291c70d8c1b2801108523d6a2d0c60b0b42195246cc6530ae6195a2bfc3630afe004200bc61100221812005c00b002e04b47bd48c5848a2eda437c86f118a23641228bb091b3338c462c253048e2e6a45bc5c50ca915fe21484028487090c2bf481189ca22da2bfc8110afe0954644457f971a092c5cc42038afe3f54101448f891e344a45bcfb5030922c635a89188d470a2c8138251049e2ef230bc6170d4643da456c6db06523d1a44fc2b50cbd1dae27984a91c5d0146275884100a20bf43b58df304a61fda028c16b00a121ae2798a968d9f0be40438d7c8b9b1b3c2e686ee90ab13ac84e48118486325c66a8249174520361a687a90f62118e7018e2d08c5201e7838f4d1ba637c450247a192860b9c4ab47978dee36043c0c2e5123901fe17b807e8ef712dc17d8efc8e930d0c42a46f7936a36044df458180c2160483346df84922aba36ec1f90b0519c633b865e8b07007c3bd44d380ce2e1461782491819131e2ae82230b85120e2ae82230b81120627b83e488ef0044804861c88ab1a3c71b4447926624c4248849712690d6636e86df1cf60d621d1c4131e7e0e8a142c1c103860a12222cdd31d190af615e8b4e87d3156c2ac8e2e8763398404943af84c633a21b7c1b518c90af615e8cc882bf3a140af43599c361c52176c563201d0af61028c82837b0a440494051865e00e65488f1880130be41ac40038006093c55f4003960a00e4176824515a60a2c051848109060b441618253000601443d09013001101460288b108013120424185630f4207442c1803704e60ca47e18fb8800711dc01c82d109060b0c3618009137e094c16182d1048a2b4c185803900120bb40de8b11150e2c645728b1b15de196c2a288b10ffa200c3bf875b0e66000c5658273042629ec52b814b102106f601c8483048a2b4c176848120261e82028cb1b0d562bba01cc009048a2b4c01c8b0506160b441618d8f04a611dc242816301460fa42218a8714ae2c345728b1b15de009c226814b2226242c3a4821508aa2b2a01cc24515a6028c26984c70f4200e42d186471b120f9201cc24515a63ee41948b04801300240f78253007221ac57f82c315dd00e600481f103ce07bc0f2824515a6110c01c88c515021e045558a4911b20adc1638aa9157a0ec42ab85d70146134c2638ab3101a1b9c56785f4807340ec44f4009959a091456981bd001215e443581c3088e111437b400980a206f400482ed048a2b4c3cb824f10d60a3c1398abb156e29b41048aab057a0b1c5548abd116e03fc32d8a4b0f361e743df87cb0d8e0dbc559856100710dbe1b7844d0b2219c201cc44300720e041c883af22362ad2028c1bd00a215e455781ff15f91e5e3cb81ff03fa29523cbca4904162ada028c1bd03ca078c0288aaf03fa294a0dec1e50f2e41dc1228ad30f2e1e840de825314ad06f6456824515a61e5c3d08009040e082c0de82c304a62bba0dec02701462bfc5818ae915fa) (ReplayFast.packedGroup 6 0x19b6274866c8d2f392c722863c8cdb1bc43fa86b48c2717e44fb45cd84c233a22b7c6131331096e330825a8a4b07040df822e88a73c2422944ff8aae1b020a9c1531ca602bc0a984ff143a247c08984e9026a205c4cb44ff82a613fc7298525037a2102292c0930d9604d447f856f13060b94292456f826a23fc24b81130d9613a414885e5219e1ba441e883b0cc21d943e9881502fe05bc05183670d9e13bc21983e513160f044c685f9081e299a292c71d219d13fe0a98e53026a02bc4cc8093015e24840b584ff015e13a421f8113092e19640ea813303061984333866d1196231c3ae87610ec61d9c72687d1102a20fc76a814d02de1734171834905ca016c1b389c31afa27cc1ca839b073e1f5c31d856f0a49054e057809302a613a434b86ed065e1e043c3c67521351e06507829110811bb65088b470fca374c7838a1d021223244668df3020e0bec2f286eb0cc2028475f8e8507491a5e309832f03aa246431ac08d123d184e3098fb71241184e83a81d5126d054e0a980931322265c4cc8505968e0d76365863482a71474049815304b713a412d8505107a130c1ae41538cc2054c46b450589d21bc412d891f124220f46e443f58986130449090e112310d763768a0f0d92247a12dce2d0fa62d1c4584153825e3afc171829106a21eb43d88e4d1c5a116c5a38918815f054c72980ae847b11f4246835c836f19ec57a4153836e02bc6fc84e9141a124428787e50fde1fa43d988150c2e0d040838dd3047a3c7c1948c7502a622fc04989bf132a0a448598f0705c6042487380a113f63a14208825b02c6216c23e89ef0e2a163c70f425b8a0a11fc242848d00aa1c542fb869682a70d041948c751e3e185c08386e105ee020c14c8c4f02a622fc4ca8e091e0e042484490b882a70bdc1a0832918ea185c083848d027e054c38a86130c360044456868b1f2908f61a081071be6374c3f5847d091a08f412d860f0d5e0a8414289bf132a0a34783835102120284171906a84b70d046ad85f70c36096604989fb21ea286211ec08305320d7403f81091d8e3c1c0bf8881110626c4051900d219e03dc21a89ae836f353c05741259a4a0d2468f407f824a01fa057cdf9123a36d441b8df9104626540b588bf11763f340898497068e13a47688a1903061d8472687d11daa05340b787810f2e016c0128b8f0226125c0b584e903061d847268ed506921d746c28f2d015a13fc21f80930ece20fc2e687630f1a19643368df907ea27ec2f28299086602bc07b80a304b2096c11e8787036d20de09a8822905713bc20d8f16904737e443a891d141a3edc4ca47cf98820d2463447c78cc21b223d1c4e908b61f3c0b740d981da03647ff47698dc23bba393c61b0022386a392c10907491c8e49780b48e1b2e3c50746978c7608340fb8b4f183603bc66340c5818a4352234c0c51ac50c6e2198a62816302046da8a05122e02c418d8a0908d20f1469c86611e02263a18dc46901620ba418d8a06816304d41e24081940a02041e280b11c82263a058c619070902060498917140a020409a80b0868b06a470640b1894611a417480810162263c09983451fa628244148dcb1e723f8c41187731dea212c314870c868b263c27f84f10682356c7a9861b0d26443c4fa89e90f7a0e0c2c58b130e4d02060498917140a11a41748a012036387203ec42f02f23164050847f091601f47924077810201dc45640b1940a245c0498a0708d20f1417480b1026a0c6e5048d21131d02c609a898f026605ac45088a509d60ba421990e713ea02c44dc829921661ea43d587ad1b0a374c7268f2d030a0c6c6de404d868a0132234c61913b904463f5847d14c5042e1bb8da8816304cc42a8111021613fc27582e9052616341a887a90f561eb46c28df30fe23cb46dd8ef5015e02c4334866308d21a5c2e687228e3b3aac85947018212208226bc4d709b20c7233fc4d70df918661e2851b03660f12026c0c300990f1602e8a008663132c26b83e482fb020c7e1413b8d2a3e0a02ec05d12a102ee2fe85fb0cd2198c19840a181520f140be80bb0141017602e813b0a3a263a30ac5eb1cb9152e2d88f80860315742b386c28277017409d89dd0602152c22387eb08fa12345028f4d02120d741b489b88a970c040b584e5028e13dc36d854b0c2e0d047698107065231d44538a05012620243f287ef1ba61ecc14890b31e9a061475982e3004e26e4873872501060a644fa8cf11c12104415a8cff1aa210bc6a98f748a9705ac27288290ed2281450488091fa620ac3f182a30bee102424d84f70be23dd433086ad0b0a0a8421a865086030c046fc8446898b073480644479412023450343018c2a05ac27288290ed20c04414816b09ca1da4204d09b01250c0636d85f115163af433f8677069a0a2c1468f7d086a16e432988930c0904ee09d805c831b1024008413b82760c04504833b03190fd61e0861b1ebe43da1dcc42d20f90c061808a07140a3cd4196818c86030c9c0d1c33705e63bca09dcde11412068c4c783011ada0d1c0b5813b140e1b2c27281ad219e20f47168765106e18640c2840b13d2028c0428ad086030cdc14f8300835f0b948394199886a2baa0a8c7e521fd01760cc891700ba1274503895113ba38743f187e50fce1fbc3f48e031be61fc472687b3102a0ee40bc833f18b2))))) (q (q (q (ReplayFast.packedGroup 6 0x247450c814f86ba38720a2ca0d023f047c257831a823f047c58b812d80fa0f1208fc3a50e120e9408f812d0ed205140a78347036a1a246e6898305420a346204145823e0e9409687691322059c177907502d632a40a242ef85de24620b3cccf0d2605165078a1112321b2c0b34127824e14ca096c3a50e1210941d2811f028a04b40a7c14f123e04c450e414f811a125c490412d91fe024c2728689095238743f28dd3025a1fbc3d9825f142a260c667869f0d3621f443c814e828b047c21283a5028a125c34e868910a211a224bc689095238743f28dd31efd051634e83410c2e12a412f81450d122bd437088ff09ca12a470e87e51ba604b4191814e884b0e942128709092e41d40b58093123204cc1488e22892f1a7434488ab08d31a1422ecaf5088f1c9c87b4425823e26420a8cf070b6a374c2328150874b047c03e8df91402111c4c741ab867e03340d5840282c312a4344816086c305e419f83231ef1053e221868509e635c4798411f90d201f41e2811f074a235c0a186890952214442983fc825b13340b49016823f01f42128e1d0fde1ecc3f38e4d093a0f1446b848d023e235c09786890952053c1a8810908ba0d84148812d0125109603e83c5115622bc34484a911ae050c1fece3901423a92096c50701860cfc150812d11ad0e9609e81a102523d2219cc40300210bbe17289ba82db141c0bc86db02d90abe27980c301420cfc150857f1e8235540a181d50036210c19c41d58382070c14141939d4a14ca08fc2e31b8102be008900c80fb02bc729807c815f064c057832f03aa047c48e419380fa047c09a899482ff0cbc4ca41538d9e0b6203ec07d02a602bc5a387e51ba61f8c6c28491023e13a42258995117a22e4403816b065e04c40c98f87022e043c0c28ee31c16023c09c87190f3e0bba03ec11f117622fc0bc8153015e2d1c3f38e4d0fca374c3f187c509220d1c28e80c3067e247462c8d5502262cd4097848b02861304410814d0f2e016c14c807d067211a44f7809313f617e456c4153823e2832057c0af1436047e08f88e9055e047c0a9817f084a0cbc0b583fd05f613a424b84a709222d1c7058ee31182230c3f187e50fce36140c98dd30f863e1c7838185025e04e409b8109022e023c1a783a510b61c7c4e0805b13e21d041048722894f0ff4507449789d2210417e8051108a37cc12990ea884b0bec25b859507fa13a424b842510fa21e44cb8b470fca37cc6f190eb0cc2178435f88190b561a6c72586051ae20f0a24bc3fd132e0bec4c884911bd239bc3308c92855f02bc08f815302fe0abc1fec6db0d060bec3bd8eed06523b2c2d587b50df613342f4864704d6100472542af91d20aba17cce4b20950abe50e899909d22844248816b214e1f946e9818501463c1c08488c9119a041c05082a11d0a3f0c1d28231815a04bc794417f823e054c0bf834707f905fe1188153015e05fc49088ff05c6348448f417f84620b8c0a980af092e0abc08f88e90462054c4c882f902fd125e24b811305c613a450589988463047c0a9834704620ff647781b51d9908c608f8153015e08c41fe84a702ff2d1c3f787b30fca37cc6e984e90b12265c47f898321d6044c172817f06a1129e057811f02a6129c1fec56f133223a41fe4589811a04c448f4231846202bc08f81530ade2d1c3f28df30b3a374c2c485930c6a23fa2c9cb470fca37cc6e984e9022604c44cb880d21d605fe129817e8b1313a4197899711fe43ac089816f0bc20fd60bf836707e915be284856e8a171f3c62b4231815e047c118811f02a6129e474842513221c3448c4425865e2642118c5b9053608c450884af1f121c1c212843d0b2a1a6c008859287fb41d44d68a45171e24da0a9c51d023e23a40a987dd023d0fd60518f0e84b717ec2fe87fa82a702bc08f833f11ae141c06182a10afe096c096c48d090a11fc0e58ebb0d7a1dbc2d582830512070c3028d71113d047e04981530b12054c096851d0d0602bc1fa83fd09d2129c248811f065e0a44771411f8a160ca436d887d10f2047c86b450b8db61a6c15a8670894f26441488fd71c410ff62538b470fde1fa43d9881507fa0cbc84d43fd931a10442fc829107fa18e2253c9910522184c71043f594220fd45a387ef0f661f946e984e90d060bec19484a7133205ac78381850212028c1708d89038d129e063868305f60ca404182990a4a26644668f0721360424196850a87eb2d1c3f48815092213a4008868305f60ca425b82911dc60cb463a89ff082213dc7ba85e10be617b434b41c789ee38d2096c153015e16243768291025a071c27488ff065e246433a834c83630cbc0d841c789d2044c40b8347036a26445a387ef0f660d4417290bb130504b62748179067e235c245812d12322d1c3f287ef1ba61e2c3d9835105c60fd408486db06521a0c18f823b05c2071c12b83fd8bc242da1fac18308d20fd2096c8d702821234097847f01860cfc0bc8113092e3b1417286db0646112c1948683113e04b427489bb11162d1c3f28dd303063b1c26083fd136e13dc08f84a6825b0ca414c86e917ee003409646e98db60c8c1948683113e0be437446ed8ade05e419f88d708fe04bc24686ed12411ba618f86e90d851bb636d8323142223347e483290d06227c17182e5063e1b0c4e186e98482203a367cecf05ad) (q (ReplayFast.packedGroup 6 0x2940cb838f036206741948051068e01ac197829906f23a8404943798532013445588af0652041c17b85f105460dd42628ca086eb0a642f882a301a209dc43742a38532020c27b85f11f8635641958a590f120b547b441b180a206c402690968363065c1c78051065e05ac34a804d1bee0d2c7b38e951f5212ec36986d10f521eac232813702720a8c7978dd31fc206142a2856b004e023c0d8419d833a013450741b19152215a0cbc379071e06c40cb82991da6024c1948ea0836f06dc30b84f71aa23dd483683c30d15065e0528197009a014484b816b023e0d040db8ed3065231d4040849509d226ec43680930b1a0d443d587ad0f5e374c3f88815030a1acc051869321ee111c2fb861b0c7618dc4fb840f0bc20dd44f54379809a0e3c1bc81b1141e05ac052804d00a21fac24683b110d90de6026838f02d60294508804d141e01443f5848d06f20ec6041823d0e1604246ee4379809a1fac3498051141e22ac457909706a21eb43f8842114020ec4049846b1cd61a3c4f583790e350ec623e808c871f01341498990860f301c4c842938a3a02920d8c04d1421057e2b881d9210e17fa09ec6ab1a0103d63308e8a819b255404040a580a20d1c02680a5036a04f2052c051014a1a5427e811f11ae11fc097848b01ea126c1a183690fca1f9c6f989050532033404982911a120ca41f6891e819b14dc48980cd122a0e0c23a843f055e02c2066c429019904f603588fe825704ac27990c281eb013448c40a590ea2482026c293086604f4028815f009a35dc197869507f60f2408f8347070a02c4274816b0a120a4484d8e2103620f1c71184370f521eb42fc8117021e11c409c80a51c061fc43e180b51e761d043a286d10f321cc43e682b100c203d420a8b6b01da342467983071a1501361a3804d00a2057c2788385027a187c08f8329071e443c48987bd20610e3e028834702be0e1449042938792047c028834702be0e1405884e902d611ca0d2c1bf1fb1057e729804d026a057c278910f1315057e09e81a5026a01440af8292827b04f40494293893e01420d2c1a5009a13c440e41a5852604d41d8804d023e0f24040843d071e069221ec84f109a3b421d8c13513310a4e026843d121211f470b804d1df626620d2c4e9034a014209ec7dd009b013409e832f033a01441e4811f068e0e140588293123d04f609e8135132d04f609e804d1c8212c436584eb00a21a541e4848505c621644c784950cd6129c6f188eb021220f42c287d3089e0d9c52f898b0b160ec2242c485131d129e24a866b08a504f602683c900a2047c0588485026a057a026c051068e04f41c2804c827b04f425384e9009a05ac25440f5892a162c79e80f4852719bc028404d827a265c02682928953247c239c1131c56014424a811321410a4e50e813d80a204f4149834707090a4e09e816b094e12a46da8051092a19ac1b084e90792047c0498293120a0a642f286eb107a1d943e98185089e028c1b3843307ce14d41488d1685270a4c239413d9ca604f42538361009a23fa260cdb50125069608982e9034911ce1738eb5211506966f384731eb904f626084a700a219ac4cc84b1027a069463e8ef718c913062538a1d09530d8449044a7823e0f2405884b11cc2020224fc6951cd6393c4164497869635d45a144878ae21802004c68700110f0e37283c2819b033430844859e0a0142234c6271aad1096759805087d312143b743a783f232421d2c6e3113d0d86362805082df13a40b7435d804a1dc21acc61912b9049e255812686872024028411f8d4e047a17ec6070c061834008853e833b1b2c2758051065e3c844228df30dde0674129884085df149470442d398ea3d1a142c43309bd06860fc84ec833b13ac17e409b890e026a0c9c84900a101f6433807c82ef152437c41679e9a01420afc2e911fd05166df82d308ad04c66b88605215104b61f8887281eb162c24f83a68197014434a84eb05d20d4452587ab0f5a37cc3f890eb0c423bd2028c05102890326792836080a30f24028408d8542183c1a082850d42185c35786e109e610d430a83c30ca20fa473d40518196047c0288145032e03240468a0c8197047c50d8db501e903260288131025a041c530870500a212ac09e825f023e1a9406588bb019104c60288107023e01f40988a4111ea23cc2558129027a06840bb815e826305141a181790dc20c8c028813d02623d020a2c11f00fa2812098c10700a212ac0ce80cb00220322028c11f123a047c0a2805102ce04c44ca4051828a059c03e811f016203d44d58133065e3e1c3b9884b00a2290c27a868d210905160a282ee82ff13d434688ad025638da064c0c903263dda0b3c8d708fe047c03e80b1055e03d20a2c0f5028a21d41a381b509ca047c48e8e1d0fc61f944ca8d851ba60a840b58f2d030a02b4051843501f103d6049811f01ea059c177817f028a13943c38994811b047c4ca808d143103d628e80f484b30d64803416781ea0d043f58d5b0d4201f408f8081025212ac08f88bb18761c9a07ac16701ea051408f891d023e09640988a1a84b3047c4ca40f5823e24740a2834101ea356c2fb861b1c3a1fa440a811f04b103d61a0832918ea01f408f80810dc203d40db8617117e35420b3c11f02ce01f458b808085df047c50d4167823e051443a8a1b0126) (ReplayFast.packedGroup 6 0x147c0ec41199a12350408c82a384a62eda08ccd41056e2da46848a8906d234d408c827504f233341518d3b0fda411c1d342a38eee23c467d819d824a252a08ccb6906d234d43188d430b9604646c481e5058634ec2a183a105461ff4401877f0f9638c488e819c858707944788215199a38c4161877f07e21e3c5ed829504ee04921b4c1bf16d20f5469681191a86177413a8279199a0e2469d855d0c8a15cc20f8476823334b42a68b69023234ec1058361a212101481082a28233172c31280250a9a0d7c3bb88f1042a347c66681b91c6215c43be87850ff61fcc3a587b90f4e179c1b683710bfe199c1ce84e71a8a114c160814b0232346215bcb69066a335c6848cad03fa008c1ec83df1a6a34b42aa839b06da242c3e08735112201945ed804b056d06f623481bc805f1b9c11184c7090607446c483910d4e1a0c0208d2d1a8a00bc5fd41b18c5206c21a6c0db18c90d265db817f1a810d0e5db8d4104a6342206ec0dd18c90cd668490e91a8106760ce8ccc864718cc4994307825a2f6a17ecb691a5a4424012854711223fbc83142c39c62421c24342b784e63332151c62120c10a6e1348d428527158c2e84197811e065a0dec26717b506de1cc836c8363082c1228ce9003e0e7c2a390631326200c66687331c4a06761398bda832f0e640c7c5471b150246048808f031d064e0688c64832303cc632418f8b9a2f6a0bfc255195905f635b805482eb41dc5b441678bf2256a0aed1091a7505061248bb6827309a4666413781ce3192093c5d71e65047e0f88c86822f009c4da40f5883e0f047e38e9e819732ac5d9824919c902ce01389e2814b24441c289e281030d4c632407d804e2782028c02713c901360138988805b2444013c051005a01340138147068e011e0c480b2805b011c01680510102009c1748d3d065a3c7c08b4047808e014401382e906861fbc3d990b3012600b43f5869308fa014403e802705d2265c046815c808f013403e8027028e011c0284081809a01f44c8402d809a009c0a3834700fa06d402882e918ae319416382c5056e0b0c63e8bef189a304432d81130d32154c3ce875b0d8e1dd4339802d06d20a344d68c4101960a844d4407d80a2009c1748147023e235c09780a501ea3f2404080b109ea01f207ac33f014a05e446b81410286122c097847f10ea1b6c191802700a2128c1748147009a047c7e88a11115e13f40bf80b1087e044c22d87a31d8a1d4c3818291051a1f5c416809313763bd429b839313d50296013805105d202941a187ef0f6642cc0498027028e047c02882e911ae04bc7e480b1019b11fc15740a580a20134013811f028e235c24687eb028611fc25182e9142222ac4578a0f03260d8433083fd016102260a0817518b102060138147023e198434686c9016101f6028802705d211fc09787011c6d011e1a381b5060d009e01380470652029406682f71a3e0d2414c8d08808f029406681970112059c0848127032e047c05280270112059c08480470686024c19787e51be628742f2807d0dd603d40404089808e0334013832d027204dc1a480888273011c149819706861f946f98093132e0fb44cc4137808e065c08bc3430fde1ecc0de8350808f02940668197022e059c0848047024f08f43f54047832e0d0c3f28dd309ca029401380cd022e05ac0c280a302ce0424197810700a2287446688c9010610d485f81cd008e049c1b38d0d1051045e06680a50526009c0cb83430fce1fc43f28df300a2139424d81370e0a1fac349813910f621dc4cb8335131e1e944aa807d1f8a343433587bb022e15342f186cd0d5a161c1b6415d86861f9c3f880510842017209cc129047904de066829b0526065c1a187e51be61f8c7018051132e26647a287f7086a1662066c0cd032e04dc0288369004e0cb41948c75065e04e444581b6819b03340138137065e065c1a1832d0fd220543f787b300a2024c09c82911ab60d4421285f70c36293487a89b6819b009c0528107032e014409b832f02723b4c3f5815d08fa12340b382e305ce04240b1888b110e03320aec197068604dc013832f027205ac3f787b30fca37cc6e9805109ca0d440c287eb08fa0da412989c100fa02344dc4139833a014209bc197052606c40284027804e065c1a187ef0f661022013c0a5020e065c1a187e31b0a009c17b829b026e0ca409c8191015a020c2bf8525054504e609b83291da60294013829b05ee041c0cb83430fde1ecc3f28dd30fc6380c02884e50526020c292887d13323cec1a684c31d8e0614084825302ba17c41ba8d22826f009c14d819706861f946e987e31b0a1394052813702d606440c280ad014605f209bc051032e009c14980a5132e21e479a899906821fac17e823d0a32263a013c0a5020e065c1a187ef0f661f946e987e31b0a01442728293004e0ca41b4834b069a0b8c145885902d606440b38185015a04240518f7b11163f0c066c0a11d09009e0cb83430fde1ecc3f28dd30fc6361402884e505260d2c1a6885902d6063c0c88167030a04dc09c8027011e094c02882e7032e0d0c3f28df3149a2214444807d1ac1022604980a505ee065c1a187e9102a0144149811f132e356c7a985f7091a3bfc4c580891ade1c2c08480cc85fb12ac09484f31c7208f422a867d05fa1c520d8c369130506761b489c2832f))) (q (ReplayFast.packedGroup 6 0x2edc096903282ef36241f340ff823200a46a080ff1a7603c40c78bb681e3150c1318ce90376173c0788cad036e07947ed8d891a8a34b41af8269199a15b40bb41b7843a09a466681b708c234d20dbc3d503430e2469640ff9a8200a408c80ff176e0464014818f84c627e2096c11904c600a207fcd4114e632b4078c2631cf100c60148269023100a608c8d4301fe00a41498b69006234ec0788ccd03f204945db8091003e0dd483341258ad62da41ec83df1a6a34b488486270a8e0eec20240f1806234ec08c80ff00520a4c10787791b122edc69691090122063a018c11901fe00a41498b690ac6350c5398223176e07446c48091008234b45fd835f006233a40dd85d301e233342b884510efa419c0fa8d1f05960ae46a28d190aa204b2078c02901fe04642b182231f1900c601480ff0232088c5398bb70c920a4c5b4826104ba3ee45ed8ccd09ee1b6c76586fd221a0b2c1c88d1f03ea09c2014c0ff1a86046465680f11a760494666802917b609846748249176e0f641ef80311a6a34b43df86270732200c44e4029995a03c469d8125199a07b42a480ff1a8641743be87b900622edc0148dae806315241ec83df1a6a34b401881b6824b350c0788d3b195a152407f8119024a33a41248bb707b20f7c69a8d2d00620e641b687b70fbe06f2078ccad01fe350c08c81a1199a03c46748249176e0f641ef8d351a5a06e410ec0e316d106e62aa803103d6012c1cd910520a503c608c80ff195a06846668d4304c22f6c02781b9176e024401480a70e761cdc390873d20ba02d40f583f116d203c469a41b9823203fc1308bdb1a860f6469a90d307e2253a0d0c5570c92350c13386c117b60e4412e8ce9049202545db83d907be34d469683f1006215541b687b70e7a067410e8b68833b012405a40ff9a8604646a080ff034233a4126819c834335042e581a10442363c2e8825d1b1234ec2a08567199a34b42b582611a8a06e41af8bdb009e07640bbc1f71a3e0b2415c817717f507660dc86210ad6172c82986810efa1fcc3ec86630bcd06866a08cad04aa06760718bb681ff350c6a085cb02322da40ec80ff19d206ec1268bb714e634ec2a1856b0c4206846969109033a00943ed81e5041a3f6c68f8d450572196c68c41a194e634ec6c483d5041e34d466683a1034103fe5b48d410b96046412e8ccd01fe34ec2a1862103f206741838bb7003e08941bc40ff82320974666804b037229cc2ae8223176e07446c4801f008234b45fd835f04c22f6c04780a70e761c843dd871f20ba366c07f81f51a8a346415d8d1e83b32da465681d9056e3332183c3d504c20c1c69a42b79a8607ac6a0824b19d2008c2a782251b5e2f6a112c261023107666a08cad04960494674419d96d20d8469641779a3204b66cd865b1f75049612e81199a120464096819d1a6a0dc40bb80370ac60adc69d863303a207941098225199a000469683df107209ec5ed83bd0efe1e3c14a8279024900062b686330a8e0e642cb87fd0ffe1dfc3dc81d900020db215bc2b702ef0dc40ce8d35025a3424656838f1a7618cc66b890b04ea09ec1ef8ccd17b634b41cc8176871f04b41b885d5033a2c1458385570ae618fc66b890b00d209ec1e883e103860c4c36d84770dfa357c2018d5306c637521b8c19d1a6a04b408c8d091a860dc46c78655070b18ac04943719a8634245828b07195a335c48583df1a5a00c42aa83711a7607fc1cc836d2042418a1b8c3e107a20c4c10e80cf0511067609681191a120f4c1ec8d2d176e00ac1b880370ac620e46c781d11a76084c666819d1a8609ec5ed808f06ea0ef20cec11906e204b42b1803703a2084c66681e507b22edc1e98d2d005606741bccbdb011e41741bad08f014d067608c8371025a158c01b81d1044a0f646848839116609dc0ce4371825a074e1ec8cd6825b34246a082a306ea34d46a083711a76150c684862f066a046409681d3199a07cc2b68a8904f62f6c13c83bd0f0a1dfc3f0878f0b2e0a541cc81251a5a08946c441d384ea2a22096c37106ea195c69a8d091a8234ec31781191a86172c54481d3199a07cc09680cf17b5074e6a18d3504e6074a1bacd411a12046407282a286e30cd415bcd8f0231074e5ed90d307e225ba0d8c2511a1104666848b69056e04640d88d3506d22edc41c81d31a76082c1d0827117b609cc2c18ccc84e3007c0478e252102029a0e9cb691a120adc08c81b11a6a0da45db801f107209c4666804b03e20dc46a1827b17b6023c05381d30e750dc60f8804b06d22edc00f862b1c621df43c1877f0e721ccc3c780a7193a0a54047839b17b634b413b8d89044e0492138c5d70ac606fc2bc821506e2362420082710a7e0ad426b8e9707c90da61ef87791a5a0794012839b06d234ec31984050a8e206c4c987bf199a200c108859b1a3e44b40a582d517f506c62b181bf07a60f646968bb7107200942eb81b11a86190413d8bdb0092023c053873b0e6e1eec39e84051a7615cc05a83ef04f211da0d8c5d707b22edc1e98d2d004a0f5c0d88d3b0c8e38cc1ba8ccd009607c471887830e66019403083910db61bf416a8bfb0296347c11386b90b8d0dd62eb8e330af208547658db886e318fc2b985d50ac606fc14082150e52357c13f847686d300940f28215199a012c161c0650e5a1cbc3bf87b906da) (q (ReplayFast.packedGroup 6 0x13dc0db420d999a03541068b691a120004126817f84f6242c0bf8838849b0004126827f1a6901960008c9d00ca2edc0118779195908365b48d0903e200a4013800117b60bfc69d8557041a350c718829b0f0634d4399826d0b8627f41ec83d7036e335a17fcd0916d207c4014802700020ef419182bd8f0634d439983d916d22edc66b8e251b124422106c0010baa1ca42b98d5f041900961c881f1075a09b4696872d0e5e00943bf87b920b2147c1b640d5852e0352114c3a1009600043f683890f0634b439983df193a2eda06ac22903ca2da46668029004e342406a8d3505470a6c6a1827f9a12000413d890b06d220e206ac0011a1208a40f28ccd16d200a401380d51a7608cc0bf827f1a8638c43148d9c84ff09ec46240d59a1200041ec8cd701aa20e2126c5d507fe15cc106c20d0c3908a614b822883430f4c0d042298052009c66681e517b634245b4824d1a6a0c8c69d829b1a860004176822904fd0a6e315813684db0e441d68891004a34b2126c24d00020bb4114826d04ff175410685730b7e357c30e426d866e0a22126cccd16d207940008d3b046605fc5db822d8b060f4c884422985fe3e920ecc27d06b5015615e81d880272b1c00985791b72155c2e184b30382175444a905500a903c62ea855700d2140c2be81c116b21ca407883e9045103c62118dd1096606ec26480f0845336e439488950d6e1aec788422797a209245e641d783ae2c920f7c56303de14fa110d043080906f630d8011038606f2106c33d1bc233ec5ac41ef8d16148a0eccd2f16c60e7c69341d796aa09245a241bb86c60d9419c41b7866e0d5c1658e468363155c2eb81c30b3e392c29f8e190749067e1898288832713dc33f848082ff3ec43bc417596e62eac2268bb482bf07bc0f98d1a82832b4c36f8a64825b19dc29140f19baa15d203ecdd51e6d013e136902c80030004027827500fa000407882151a763504027825d0c9e3424317809281e3000402782751a820004027825d1a12350c31280931a82097468483710c9d0156725805480fb32b46a081b1009e0974000404f951244940278ce91a82000403e829a81030834040407d8c4234ec539824d176d013e000807d009d033e10d827f06ad013e5448001009e44946a08ce9053e09345db8a73007a3f6c23c819f0a4e020469d912d13ae08340ba407da24a083c544404f95120a8403e8028806304b46808cf5041a2d5a000c0011a8200c40278d09019e0a8a06ac2271165033e6a080d503ca33346848d3b0c5e03c45ed80cf1f6103c60148027126503566a08d0904a20cdc0db8cac809f00c414b8000806335040278d09054600c469d8d41009e34243178029004e333400081e501aa033c4998bda81ab00c469d8d41009e342431785430052009c666800103ca2da411b823300960b8c544814112662f6c13d864f1a8623741b08a350b96057c0ec88350d01013e6a08001009e2edc06a822102fd035666680311a7635040008b6903ca11840c88d34809f00c46a0800101c634ec2a18ccd03ca034c5ed804f01aa18840788d4281ab15b40eb859719d21ff4131877f20ba350a027cb6922120e841ea8d34806335041168d09006218c469a86251a8600040c985b30b4e16e454485dd083e06ec30e4031845a342400081930b7235041b082a30b7a00a401385b9144634246668d4103ca013c19a8bdb04522da4544827b01aa350c69a85cb081a00c20c9cd41045a3424151822d1a1233346a0800103ca064c30f86250c62350c69a857307aa34b42a683350452089c5b48d7b009600941c8837883273424666804f03262f6a027c029004e07940278d93052908b66668001045a17340008d4104460c82116c223195a08b45b480231a82153c0f28bdb049633a41318daf1a8504de6ce8e3081cb1cf43964001826e33341ba8d3b071e34240f98d41066a094c6c48bb71a5a03940008d34871f2da419a8d8903410dd609b837486f30db482b87b686eb34246a0837184a609445db87771959063e266874c826f35046668137176e319407980db1a6a2f6c25c818f1a8502060408d1e86c328bc013897a84db3dac1368f1a8643092c65643078aba366207fc53906ca1c9c07f42bd857a34a41d08b60857b0e641cd8b64844b089469b421d843a34c215bc731101507b60f682bc84e32f645b7825517990896653824b19c107b611281ed03f22d12112cca716ca07ac664421d99be092c65241bd84f209620bec213042205f20ddc61b0022070c13c841c836f089c1ab419f8eee074417a86870d7d0636792819e82fb0c841ab414185961bea096c12d16ca081c68d412d841608245ae41198af21aec0be40ff86c60632018c57110e2419a017c1c31ae100a608c802901fe190c2ea80310526158c5b485f5005e34ec09681f9027104b608c802901fe190c01885630baa17d40178d3b05262da40968bb70122007c1348ccd009605041e98d350742029c84080648283046401480ff00620a4c5b486430ac617542fa802f1a7609a40d08ccc805f15cc017412d85262da41ef8a730ef234b469d820f080a33343db856d075100c60148119195a00c40968cad03d604e2018ccad023200c4096cb69025a33a40718140806332b407f8031199a06dc69a812d19d20504025802307be34b42aa839b219506de65680ff07b2) (ReplayFast.packedGroup 6 0x252a069c0271275033e24a866b09ce114a05bc02712b502d601382e90cd63f9481e8496812b009c3658061224d020617480271302020449f4091804e23e2040c133210501f6013895680cb009c4ac4061865e24ea029c0b106b1013e2738fc4805319ac3364025804e250a000c025069a00940098b690052009c5ed80531a6a000469d83a1009e350c1f8862700f9013e1348ccd03f208a2000c0531a6a2f6c0008d4307e2004c014802721ae276a000c025004600042b987290baa01a420c804f0c39008e011834d0049008e012801316d200a40138bdb00c2333410c8d3b00ca350c0118d350c4e0e841f8807d944635745144023804a018466682191a76083c6568b690046079405a4065804a04e4030c1e500c234ec5b480d3045234d2030cb6917b601240f280250026088c656802300a634d40328d4307e241743c187330e86018405b814718ca06240da406597b600941d780531a6a2da40128223195a008c000804903ca09245db83df1a5a0e6c1614053832200960128d0900262da4014802700a6019466682811a8601f469d820b0c52272203ec053004a01940fd8ccc80cb004c0148027004a2da468481f1138e272402980dd1a6a104406389c480a70094684801316d200a4013800100ca014c69d820b139218a46a182750419014e03280251a122da45838b05000215e46dc805300fa34d403280251a12004c0148027000227244e3862b0822350c07889c480fb0094000855700ca15e421785c280a7081c029406596d22f6c0128d09002600a40138001199a07c44e480651a760ef431982bc80cb2da46848ccd03e2004c0148027004a223444780010aae01f42ea85730e52019413c8d5f08ed0096012809104e602540408d351a1234ec31980130052009c5b483a114460edc00083df107102560128091042a09cc4854091810234d401281e51a122da4014802705463332040c0dd004b34240098b690052009c00080251a76020469a86330742288c07b83df076d02060128d3b1a122f6c0f28001010204946a14081810209d40be4081804a34ec6848b6917b6079401480270002333419181a11a6900960f28d09004a350c03e821501020e1469a408183a6000203ecd091a8600045b48029004e2c1c5828ccd053634d409b85d71c6613dc1e5819e804b0094666821504ea242a012c573000217542ab8bdb004a06ec03281c30a7e01a4291812d1aa6357c0de861c80cb15cc00085d5121601a40df81ee804b34242b980010baa155c5b480250b7e05f40e1806909ee0f641e9807d038e0042009c013053e004c04882670122004c12e8ce900ca004c5b48095010234ea04ac0cf002602445b48b07160a00042ab8db71f1a32b4100805280cb2da40488013019e2f6c06a8d43012a34ec02480e51a6a0e8423482b700c90396067801316d202445ed80d51a86025469d800107b22edc00f80b4812b012400085570d820e4412e8ce9012a05fc69a83f100ca03940ce417f812a0e4400083d9176e389439785d308a1035600982690121033e14b8012816b2da45ed804900020f4c69691090441004e0488b690002342400980cf01aa07f41058cad1a761de42bc863f0c8e2edc6a18d35016a2f6c1398838816b18fc32384010ef2158c30f8049011e0fc405a87450f9a20e40d884170722171206ac0cf0026024406a8bdb050207ec32a827302f9035606780130c3e34245b48029004e03546a182950f221e3c398873d02fe34ec6f282fc82ff012400086471a6a0fc403280b50736023c17f40d58092187c01480270002190431f8d351a760e8403287330f260a52067c09103ea07940098d09012200045ed80cf1a7603546a18655024b0f4c17e40d5819e0352009cd0901222da401480131a76082c0bf8125015a0a040ec8d430c52274c0d381ad130e243c099849d1e5104960bf8d0916d2004c69d820b012200045ed81b71a860bf409283d301ed0836674890b048a1de45db41b784ea242c0008779036d05fe048817f03eb09cc13e83570422242a0bfcd0916d2004c69d820b0052009c5ed817f1a8615ac31482fd052a1e443c788010fbe07d469a83a107e2148483141f587a600020bfc01301aa02420becd09026f00041ec883881ab09d40be890a802734240488b69160e2c1400085790aae004c0f282070b82014e08c8d1e802702442bc8013049a04dc02980d5012104de6848d431a6a18ac00085570af22f6c1f880cf13a235742e140d5843609f41ab40cf842a086c50983568027000406780128123024414f80910c3e33345b48029004e34240f880d5026e350a06acccd16d2024468480d51a7607c430f8029004e0004499817f17b503560f88029004e000431f86471a860a6c69a4091999a03540488d3b16d207e402580d31a6a0e84250806481a700041ec8bb716d207e41168000812308345b48ccd04da0984674826f1a86174c0698bb701221144632877d06a6419c0fa8d1e84db000410680d5199a2da45ed827f1a86064469a832103d607d41368cad1a3e36e453982cb0a5e38cc6c4819286430fc4025800120ce1e0c399874300ca02d41cd809105ff34b41ef8bb684ff000406a87291abe15cc2ea861d055201a2136c1f505ea347a106cccd16d200a40138d0903e208346a1829b1a6a093600083d9036f00044628cd71f72)))) (q (q (ReplayFast.packedGroup 6 0x58e028806701720c944a584b705f6041c271816b112e226438489dd028b12445a387e51ba63c1c0c281090146037621a80a105423a140b1823101ed02e60cd80d303360c944c44067833602e40148347036a097c27180d3065e101c6fa880d025a05a40b890eb04a2094c0338309061e0c2c5498b8118163114167865b05622f9c3cd87bf01ba366c63340dd87ba36c205cc6cb0336138c028802901720c940da80dd15362a7c54e849d214e1f946f990eb0bc2019c0e1830d061e238c21a8c71028a2584023893c828b16746e9832509f2067c029814509e6087c26e83bf0e8e05ac0de899a81730c944a5819b00520c940da86cb09c60144488849d1c3a02e40e987e503860c3418788e30cc237cc87585e1054238743f28dd30b3a067c02e90e50ed6068416783cf08cd0686192843502ca087c2798145133616dc4ce419b8342002405b83250336068628e81a1004e1b2c02881a911ae11fc03e8e830cd60abc4a841a98342009c365805111ae024424e90a703a61fbc33087b3039606bc4a141a183420144066c0cd11ad068628e8deb129601446f5805d09c62d1c3f28df321d617842ce8dd31222067e08983f502dd066e00489e683231a8c247902682ff15f432a414f886a194c32a859f0c2904b641984631079033e5cf8255191d02e62718e1d00ce2cea030c19102590146028812d02fe0146030832500a22562032c6611d7d0186032814f0126138c06785e5052243ac41e8e2d0172018440640b9804e218c42f80b921be23e2067c6cb004e138c0678956829f002405b8065864a024c4a5800900ca066c365814f0e1207644ee414f801201940a784e3122205944c4419b829e138c47288e7146e269c4b18165125a0bec3848107145a07045a386610fca3afc6e980a11e0e3a14392416582d640143f28dd31dc205f4783414f82ca053c46d88df0172053c4af86cb124e12740e9866111ae3afc162846d0335053e4a5814f112e226405c414f829e24420b2c4e3146e05944b185e51c3a1f946e98df30dde130c7638ee102fb0424236805c80cb0c9403241658a3a24b2032c4e30012024c4f389e30d96033a00ac9b513ce04ec4f14009802a067c004404d804e254a00ac04d0012009c03280150d5e217c4134015809a0024013895901261a7487b861b0bee009c00a894e80cb36d400480650012013434e8093012243dc2fb861b004e127485387e9102a43d44a74009864a06840db8009060612dc17d869d10321abc413888d05a23dcc15081e8801305f40b28a350012273414788e1034206dc17d84b70d3a43dc0f785f70c361a1c09c86c308220fdc7cf4165836e068417d816509c606cc46d887f10ca05ac38488d503822d1c33087e5088a06a20d9c1a1001206ca0e0c5e50dd637b402e41b389c61a740db82fb096e059487b81ef0bee186c34383010d8601a42d8855b143e27b428887e51ba607040d9816b030a060c051810905ba0c2c0fa84d2836725144af81b306b107d627185110fca374c0b581850306028c08482dd0616090c07983e6838326844c281b3133d00260be81b705ee013400481c1037e238446d84e30bca020c2928235051616142de8ae7119d0026026869d036e12dc00481ef8d3a111c33c845c836f0c940db41d989c217946b28b4683670a3c0d941d389c6376202fc05f0826163c1d541b7805206dc4ef41bd881a26720dbc91113ca05940d0894b093a429c3f18d85104a0cb47f1898883673e8c6ff8a668363104c20889231cce24920b2c1650341066e70e87e51ba637cc02e81131d8e066a0d4c1c5037e0b720d0c1a113c5069e364805c83431a9c026419f804e04b2094c86b13b90136094804d00c904a6026808d864a2792026c08d009a255a046c19f011a013419287eb21621fbc3d9894b03422544094823d0f421d541a841a18d2642c43f387f112aa1084084823d0f41067e026812c811b21d4192808d009a00a40da82ab12750476220811c811b0134192894a809b009c19289e3009a353c1928027011a262209bc2cf047102360bf849b026e13ac0b590ff0fca374c2ce8df3030a028c27587eb08fa10d4046818900b90646013817c831312543358aa3089d04de0268d4f02fe126c192804d09d6009c8738341002204dc4d0887f133a179412c84110a1a1f946f986eb016613ea09bc3250682356c2fb90e70fd605fc24d804d004e43fc3f287e91ba620547838109047a024c4ed8137136902ce0948080809b013419280b2809b0c9443a8029008e01320bfc027064a05f601489de826f10440ca412b8cc219ac0958618825b00a44a940cf8bca02d66b290b0812b019c63b408189e60dea014c4ef103a00a428d81b3005a23e4014c32900520c6c257851b0366278c18d84af00f900a6014812d063500a6040831b095e146c0d481b3086620bc0148053016202544bc40298cd600a432c80b5019e258a014c029127a02544a04081863612bc28d81b3010225fc0138a388103146c0d981a9063612bc219882f026e04b4040413992e2009c5154137816225da040c081019e28f2096c47d0fd502563658027025a025447b412d865e449c048412588660f9a078c07d13c503960a3880513c501ae4e5806b13090376480806b1251013e6f9804e814b029448040d5804e2532030c02700c1033e4f280cf0226) (q (ReplayFast.packedGroup 6 0xcb401680391431016e30c804f168e1f9c72687e51ba61f8c6c2816b054e124402d891c809f0a9c0338619009e1c147e582f300d1013e87d86190922005427280bd00f6143c3f2859d009e240c74989b2809f186487d807b009e050a01ac52b01fd002e03381a3001500b619d8a1a80170404016861900ee2d1c3f387f100160b8c178808d1ff6024c05c82a9120a247c2c684be8017024c080802d019a01dc03f8619168e1f942ce87e701ae0aa40058e9301622304461808880171b84154800b0c322d1c3f28dd310a600d448f40d7968e1f9c49088c71196035a03fc101005a01fa01acf070382042401a40cd812601fc30c807701720aa430c8b470fca167406681331d2606f47e440cd8c322d1c3f387f10922241448f858d0cd61ab43498dde817302e4490407f80ee023430c407780ce068c30c8069802a26644ca88ff0552044c4aa8996805b0404033812f00d2068c30c809309ca023434a802d05c60bc47fd8128805b1864248808d0d2a2d1c3f387f10fca1674272807f005a0334043807706ca375c0084077866e1b6c045829d0016186403b8163211a01ba066c6950c32024c5a387e50b3a03340b7813706be226c04440cd8db60a7419b800b0126186424884e510a6244c03b912b006b1984037402d8c32024c0468695005a24144448885019900b630c8093066e019c14e8355011a1a545a384e51f0600b401a408b80ce23b2016c6191cae1a545a3809309ca3e0c3f48815005a24542fc8194806b124434a87e70fe2024c2c686ad0cc2019c2e38913082600c40778035154a022a01ac037006a061a046cb470fca374c862891c80d3019c0d181010c32023417182f100d200542728fc91f9a024c09d8982811b1864080812f02861244272850f0fca1674034808d0c32044c14e833700161b6c248801509ca024c4ca887d1666260c037807780161b6c033800f00ee052418e81cd1b5101de03382b50566041415f8ea3006a08bc11c81df08de3f642eb807720f101be19b829d00ce06240d48187056a0acc0e682d3201a01bc0ee816305120a0c2b98f92828700544cb412f8c321414049407f968e1f946e990c5123d00ae5a387e71c9a1f942ce8dd30fc636140b58491004e231c465892102263b6409986c91e5a06040b787d50666199c015808f0f4a1e6403f871e825b07140df814882030bd4072c067053a3e9206ecdf309ca19ac6e4405b822604cc7968181029a02b4051805b1f85036614f860881af02c404440cd826e02265a387e71c9a1f942ce8dd30fc636140b5849102261b240998f2d030205bc59980888163162c36481370d523642030c13300c10226332814d0faa023c712802b0e5a1d6c38c807f855a040203dc015132901a600a88fe80cb12ac385807f2049017e6758d0f048a2ee202ec06718e9013e365804e802b147400a404f9012013c3f2402d8126104448a402380ce319200ac015004601a401680cd1d361f1c058402d80d2008c70e87e50b3a37ac00a80cd0162009c4f18e9313c9008e00a88d708fe04bc2468069019a069c330805d1de23f2200ac067067e31d400a85091bd6019c013802318ca035c03d80ef010e34d40d78a1e802b009c6f58065005a244400a86db02f2019c19f8ff5063d00b66f586db02f2019c46b848d025e11fc135816d0d0600b408b809300ce05e419f812d1c3a1f9c72687c3004e22644ee86c91f92017c17189d901ba1b0a00ac4e5004e005404940699bd600b2032c33f1bd6009c4f280670a12019406c800080cb37ac0d8806505c60c1446b812f10423f240be40658362019c0138deb1c3a1f946f9808909ca039446b8c7508fe12340a18065039643dc21d81ef00221a1c180832b0d8601a4237406580ca3722072cd1f01ca1bda0e5ca37139e0a3c68441b1804e37ac03384e51256249c48385e5051e43c4491842f036233fa0dec2eb138106de334866304b506ce0ee8ea4816b138c05a4119843604620d7c1bb0bb5039617280e48017019c00541a980ce3dba0d0c06719f5067e01485648337019c16f418980ce0b6a0c3c06705c1061603382d882e3019c16b416580ce2c1a0b1c06705dd054e0338ea68293019c0a94009801235e20a2c0270f410236330868d011901de0338c750db616a403b82ee826f38743f38e4d0f861fc43f2859d0fc6127427c84130b1639ac0a48060825b1b947c84129923a061c48240dd8b4a152a05cc1131666270a046c6c90c31019e194800880c310fc089816f0fae0e540a6400980c2009c004895880c30024046405189460bac834400980120c94030404d809a277a004c00900a2019c05b40518012066c03380b90252138c028832511ca239c083896302d604b451d849b21621f946e9859d1be63c1c0c28109014610d40c48a2d095638e416380dc825b00240cd806701720c944b1812900a212dc17d8107025a1c24516412d82d6239c47284e3028902e619280b88253019c00480b70012066c0338325017200a40948047147504a6004832500ce066c05c8963125a138c0b240b99282009c4d3406780ce014405c8129004e0cbc4068f35051a255c38484e3065e04b487585e10cea0d2c171880d051637d4330802702c6251c04185b9039604dc1a74163804e1c444a185f7086a16e4328412982c6019c19286cb13c63a0c330866b0251) (ReplayFast.packedGroup 6 0x159c06b4077836618c403b41b39a5e18bc67f41b1807a0b2404041af8b921d3a057c27b015d06b60338bb6834b019c6a0400d80ce05e419f808b001a0c7a0c1c9c7004e25220c0c6b51ad206020b6c1bf0386322a0a9c21320ed04e609c840f0349045e08b809280b338f402c8577222104de23e8489076a3c4a09ac067069104ce18b8314814b12dc0a9403d807a0292001cadd000629a2069c067160902de5fa824917e1029617881d0805b250c01689d4812302f4002861902da25f4521866d126901ee1138b6e8083158c02081d0801b070c006402b868200aa029c1c50cba00e201ac08b026d00a62778f1d00f602944f2809100a602dc06984ef1e3a02942188029129613ac0b58def13ba225c01a89db026a19846e48833107a04cc3b284b513b104d60b584eb0052129422b810913b2060c099875c80a713bc78e80a50122051c474813500a6285c4c4413589de3c74052807b13ca034c2778f1d016e029404881351bde24f2069c8e9014a13bc78e89e2816f36d42778f1d13ce02966da80b711d201f404882e90d2a04d43b680d28123394c0c5809109de39b44748e53014906a66c4903907cd069e11f801a834b25a40138a2482ff15e40bf41a385ce0b9447e415385f6054a0cfc961002a28c20cccb8918ee094c620419593be252c4c490510ec21f4451f89dc831b277c00a894a82eb18946a5417380b643da0b7c027129d045e08b802702e5037606e8edc82cf163c31e40f982f20582062c0c5002a05ba062c149012603e42fb80c502ce253a0b7cdeb02dd03e60a48175012603e403385e51a8635040c4c5631b5503e609a81751bd603e44ac417d853207420bac0670db613dc37e82c102f20cfc7f6417382e625b4207896682e7104c208896482930a840a4416f826a01320a4c435018605240df8179067e02840b04149807a00dc07b40f9804e005451940c1837e006c0a4804507c902be07c8a5101ed00d62798e7f08520f04060838d0a06014401a80af1061058e0338e4705760d5a09ecb071b59046e19380a319ae004e09e8567163a0c9c0098327027a159c58e816f0d060b540b18d8916820a7c2158b690b8e34ec68f8bfb2212046a0b7c163064e3e920b6c00b12ad04f627b8e4681af04f468380d71a3a1aac69b416385960ae419383371d2e391a09ecd07027a33d2097ce3f02ea094c5fc8d2b089a34fa064cc611812094461c4005800a062c6f589910192058c097818b017a44a40b641338266128c34a8d851c0639f47968f4507e22be20b6c91902d61a540998e8f1376186417587591d3a27aa0b1c18b12a503260c58a0e801b003406440af801a02ba032c00d00c9053e006814e805f00340174161801a06320a9c00d05f104c60068130829b00340b0410b801a042a0a4c00d0655050e0068ade827700348054071801a01c209bc00d02c504ae006868a8137003404d411d801a11aa03ac00d00e9045600685ac821b003473240f5801a36a206ec00d1b8d033e00686d88177003470c40b5801a3a12056c00d1d49016e0068e7a80a300346b8404f801a354201cc00d0a7d006e006801a800b37ac0168004806b003421a84f308863fca002c0bd000a23e2010cad5172a092c0674005825e0144002800d09c61b2c1a3893b10f221ec43b800b088613cc79a805b016a3a0c2fb85e10bca1984095809308ae0a9c21a898b0ca21d5c4c185a30b5e35c407a80bb1319001602884e3025e1b2c24d869509fa04cc016804f10ba21843f187e50fce380c3f88f450bee435c4a780210c3210fc33589551a1a11d473e86ad022a04342a3836d07e60e1c3e0817300090086028802d025e013c3f18e031e8a17dc86b894f0fce1fc4430885d0266138c24d8695089600e4358875f006a3a740db8021129a1d4408e8e7c807300340978051005a12f402787e31c063d142fb90d7129e17e404980a1053a217c19682e305d6250c734894d01ba02b401c81b305110146097895900a244a40de4051932e002c40487e70fe2126c34a86b10cc2115c3598e4d0f8613cc3f184e509fa04cc01a8ed513e201441d08397074627043eb809305e20662097c12f03162842097c02d12b504a65b1862716c9047e814826308dd045e50f8a21144e103c5174113822e250a082cbbb020332c41248cec81ff092464f401983860692008c4cb20010036008841f0a7a003400c807f0375032611f80c881bb0e0c206849902660fe464d40d7848e338467386ab19b103364c28027127102e66a38d151a9a18cc6a540b184ca2b02057c44309e602ac855408d8bca43c2044cc1118ee09545c4407f818e02ba03dc217033d01de3168d0080df250c00589ba80d331743198c5e80c301a4030910b023d01a60308b4b03ce2d4a030cb5b2216326202dc81f1011013e85889588073019c63a8289050e077c0ee823f0482054c15a83170a7e1a3c037402d866e0394178806700160a74016835b01c2335c16482cb0572362474b845e8057019c63a86e10056022c1694035893a04cc3959004805b142403380128057004406380348017002c0808fab017a00b430c804f21f600e40158a1c807318640278b470fce39343f2859d0fc643ec24884f90d2a037448f8ffb02de01840de83671fbe27c2016c619009e2d1c3f18e031b0a05ac87d82a700ce016c17981ad06aa))) (q (q (ReplayFast.packedGroup 6 0x54c1cd806a807b00141294031800a044a009c0e7004500460028116801b0014026400b846e1ae42d280cf0441001619b8005001601dc125810d0462004c0088fb9001a0faa008c005001601dc1258231086a0f94006c1a11b11002e0188619000a002c006829d066e024407480e1037e00f401a8d8908f2063c00884cf010100f6018861903620012018c0050016003414e8337012203a4018803d057215a4118824b07c500c6002800b037e0a740c583370122038401a844b0061003614e8337012203840df8779134600d2005c005066e0392002c18b053a0cdc0918005001a000427b8163049a027c0b48e470cc22c5c30c81a1023601742f9804f1d961b6c0458091017a038406880ab03c20a245ac87f91286002c0c0890c801b001403f8245057642da002c07b03d208fc00681a1000900360f481270bae01740b280d302460f8409983d903360034056825b218211f47a982590125097e00d807a84b73b6c877425993fa38cc30e80b8825f14a45bf406f9b120b24165812e806300c403740e594e623c403f4013a252004a03bc2b901c9019e033807681af019c06b425380ce0dba065c067019505b6033816c816f019c05b425180ce09c20ebc06703ad08960338224843b019c10e415d80ce0572097c067025d09360338fec823f019c08f412980ce04a200cc0670031057e033815e8063019c018419380ce064a125c06709ad0916033891a8487019c5c8423d80ce2eba11cc067153108de0338fbc846b019c462423180ce3a5a116c067172d08a60338c82844f019c664422180ce1bf210fc0671755086e0338bd48433019c696421780ce337210ac06719f9084e0338cc48423019c37f420d80ce2c02105c0671a65081e0338d0483fb019c5b341fb80ce2eca0fcc067199507d60338bf083e3019c65541ed80ce328a0f3c0671915078e0338b7283bb019c68041c580ce346a0dcc067197106ae0338cfe8347019c663419d80ce2eb20cac067194906160338bce8307019c60d417f80ce32fa0b8c06717e505660338ba08283019c5eb413780ce2f32086c0670631040e0338cde81f7019c65a40f980ce3362071c067165503660338bc8819b019c67a40a580ce2f4a04cc06717b50246033835a80ff019c1ab407b80ce0cd2027c06709ee033c027867b0df9013e03380cf009e3ada016c06700f50006033890b00ce00b4000851b01ce40d2016c0670be200b203ac06703d901c603381408003019c00080e3206901860339034807707140cd40398072258417588fa8073009c0d1403380ce350a016c2a11915006e03385eb0bde335c4858b0701a60f441ec83e1038604cc019901d021a05ec01681c3013209d40ee86550036086c01d8170805b019c66b890b07a22c1c1f0802901a60c4c01981a10bde17ac0e183d9203a04340bc802d045e0bdc1b74033807200b60338cd712162c1c0e1809907c20f641e883df0bde17ac019800500ce335c48581c3160e02640168033a03a04340bd813a805b019c583890b0052034c189806719ae00cc0168c648073019c66b83d107c200141ec83df0bde17ac055806702ca242c01480d30626070c030817b00fe00e2030c0671216070c086860b02fe34d46568b691a5a350c0dc8ccc807303ec016c0671216070c66b80990146034407080f9036a02940838075005a01840668183128626fc0b58810805b09d40bf88b6800b019c0b285f119ae242c01485eb0bde0f7c1e883d907c20cdc08181c301b236d400280e1005a018413a817f0caa00e4086802f220e04dc15a80710cbe1984048415380ce2da20a7c0671a1105160338fc11a02079c653414380ce333209ec14b009504c61f8819c823b0e6c6e78e24822307c4025c04b0b0100de01b81530426149c0e8406980ce01a2015c0291f710096033834118ea0472007c0672055003603383191f72335c0338131001a0c647dc81850bae38cc4fe90ef09ae0f6409e80670632026401d83d9001a061463a86e11ce61d246ad81110056022c13a8159001e02d4012413d812602e430e827b080606ac23d813d0a2a056209ec06700d23102098c06706320d6c1ab82c905ea0bcc17881310bae38cc4fe800f03c6062c0338cd70076038401580050ff200b2098c06706ae0b240b282f105e60bd41ad83190bae135c63a80290bde050c0078cd700760f6407a80e1000a0434016817f00c1048e0338cd680ab019c02a400d80ce0b540068cd68207019c7f3400d801a1bd4379812305aa019c0f481c3015204c42248103027904c60338131103a02d4000413196163a8a006c06705aa003448541238246019c16a890a824717c4006c55f0bae049c1ec83d107c2070c014803b024604c4017867d0176019c01d80a305aa19840848165001a0b340868fa701ea29640a281948247070c298860b02fe053c348844302ca048c189807f051107be0338afa80d7019c69a40258aae0bb43fc802500d507a6033890a83bf019c86641d980ce34ea0e9c06718bd014e0338559005e014c18e41cf80ce2a22064c067054203220e5c0672249070603380c8837b16e403387771a8232b412882a11a1106ee0338a02836f019c00041b380ce0d0a07fcba901fe336a04ac0f30129014606281b4806b08dc0ef8239039e014401a4145804a05141468cf881af322c43784790eee) (ReplayFast.packedGroup 6 0x46d5401f82a600740038011034a007c01c8513034a0084019835d0f761f241cd911d009500e6003804d002100ce1308250803f087c12a81ec8017001c09a801d00160042003c01d002200e4003800b8c96192402a4007835a004400e8153000e00e4005801f0066010425980be8083010c0db4033844644340978da10d06064c06f80f301b1007e00e801100aa037c10d814112620612005c153000e0074008800b00aa03cc03a81830dba074a005c1270072054c003800b00d600441118041003a007c019400b8022059401c85630446074406981bf003a36ac6cb83070ae601140e3800b096603741bb85d8803f023c024801f0bee04c41f890d70e821cfc39087bb0e72029c01380c9015e1c7c044857103b5022610981710736043c1b54053881610bc0b3808a807300e40db801d00a6015404480958872022a044c05300eb00740ae405383760694003801104c6014c32681ad028600cc03584b901b60262029c01d024a06da021c2230b8e120c21c84ad1b65001e008825d000e0254008820f003a01542ae8f8c807f0e6c7fc8130800f0044107856303a2001c00e803f0022083c15080f30062024c217808b0b1e13fc0e9403f958e015200ec011054200740088093008600fc07580e7036e03a4029855b079e0a12029c1a50486098c10e862d0449012e131804a808700440218093003a0694008811f0096188c289804d81e60222025c1fb04aa07c2021c2991b1100760258043003a1584008837d02fa0002025c043003a00e41ef8561002236ac2fa83d306e60df402682990095013600881d703fa074411181290125012e0458d89025e08e41d08104808700742b0803906e60f4c877801104ba0a646c48052803b00e41ef8561002201343a78381003a010c1e983db079a012c877825d0532014e01880750b8e2c840db404b8116004411c800103ae0e844fe8e711b560414115812f019613fc07f81e500a60304025814b016e078a060c0fb049208b205fc31b036d014e0fa813d045101361e9803907b60132027c2990021013682281b680730a84008c01100720f7c0264039834a00440278053017e024c08980670ae602ac054804d0ab644841ee8d83034a019c08985730bca05b40a686892182030406a81ab048e00e4081404d809e02fc026808a817f014c05f40c1819e3ae201cc5dd00723b2205fc42b036d014e0278011005e013412f808b00aa3f7c3bb404f886a049a008c0110365011627881b6802308d400880530182015407b856104e602fc87786db01a6059400c8795009e011407a40c1824e014e008811b01ee09ec32a401182a6175c008808b00a638cc27b809da21e06da029c0110116175c21780f7017e00640858277005e168408a811700a60e92008c011025603da008c14f02220e4409580fd0186027413d80c7017e09cc060802f002103061c885d7003214040148e33012613dc36d8b21079a171c09981ef001e1e540bd80c0826718ac0fd820d049e1e540f881cd01e90446095804c8023027c00881470346082c0ce801f022104ae3238127886606da08dc3d30c8e10b40ae808a81b7036c011411788fa12248274113822618c43118206822705d40d5410d82be089a078c20903ee06e2066c1c5019a07cc0bf40e381c606140f5813680ff051403f822681d3361c0d740e5895a022a02dc27b04de08d201cc05b08b90016002803880a3001402840d5800a04e2023c005008d032600288d2815f0014468409f800a06d204dc00513cd025e00289da80ef00144964073800a2622032c0050609016600289de809f1fe41198030806b06fc36b84f102560882017c2a1009e0f7c09180451b12013c1ef82a1015e00bc0148235013e05e40bd80f5062200f403982f700ca00d42dd874e809f0a840d982a1005e00a403b804f000a05e406a404f805e032401882a100ee079c05780e904f6133426d803f0136079c04b827502f603d405a87f9009e0162064c02f054201dc0f380290192039407480e104ea0bdc11740e985420f5432940e5800a05e40da40c9819201de0028d89005e025c1ea803f054202bc03b84db099a00a432980e504f605ec07a89a500a2026c032838b0e9d02be0df81c3015e06fc0e181ca815f0f7c0304077854203a40578d8901e206440f383d5048201dc30790dc81e303a42b085eb00ed03a60b683df0031019609f8064815f001405785eb0c060ee401784db09b2177c04f870f0a52134426a84cd005205e4189817b015a1c5c24680e90e9e01940da819907aa194402388f10a162622074c005032200fc09d83810e1603560da81c0815f00bc03b85690ab60dfc52480f480ef183c0b9402f81d200bc06981650f2900be074802f0542006a017c0e90ac20f4c03b80d500520a940a480af1bca168c0178234815f001415280af046903a606a82a1036501de6c4807681ab03541ef83d500ee15a4072802f05422362072c2a1039d035606983cf07ba059426e4085810a022a02ac055076e022a068c23503663ee4091403b8a5a06fc29d8691007502b600280f080fb00141a286e700fa3bac35380ad011602f6049858b03b102b636a8237212101f603e8e81033d0246002818c80fb009c03e8e8112b1022e06a800513b1020600289e480ff05140dc81ff045101de150825e809f06f40c8404d8432)) (q (ReplayFast.packedGroup 5 0x8c00080e109de008486940038002000c04280148007000c056800b002e00542258001001a0a84049858b004607640ad81570012088c020400d801a005c00f80010016000c056866b002a112c5a389551d061f9408484c31be600ec40886eb00da020c03c80a30bc2041c02781a701ad000e013803700162d1c3f2859d002a12dc24984e902ca0bec0968023008600c4000815502ae038400e80030a4e2c741014043802a020c0004037802e007c0218014803b01146c78037003901160c3807b0176175c0f4400b8016009a021c28b05320a8401880930002014c042400b80160f1200ac027002a00f201cc03902ee064201cd03b046a175c022903b00fe015c83b8039005e010a013c02700b1017623f848b0071011600d80448043106c1e08029004220aa02ac0e5012a145a010c5d50041014e271808c809f01bc0c8404d802e0342005c0150015012e00b90ee8093005c0c44047802e36aa022c0171c65010e00b89fc80830e442e340398766022a012c0870115008600b8e708017008400b800b0982024c00f850909e600bc0508001004a0cb402e803d08b2048405a402582d613940138ed920de05444de80768043008405685090e1200f2005c50900150086284800b0042142401280b3008d008640487e51be6009c58b801f07da026a005c0270122002a00cc0670349005e00b802d008a006200bcecd0042005a01ac21f03da093c10a40198066048a00bc033024600e42b180170086000200bc0010082022c01c85630066006476680ef163a2c8405682350bae02f42b18655203a00d400b404180823b3404f807d0189010601c856300820002022c0211d99010e0438b1c8083020c58e403f8526000201cc4f70db60842019c00101da008a016cd8f000100860708000803f25640138080803b0334078810d03b900460b78096801724ec0138072800f00bc19840018002004c0084001803a054c00387130016007c0d68021005a07b409b80390066015411c85570002032c1cd808f00920fc409887410e7e1d143dd87310e721f341b6836b00c6029c20a85510d9100ce0038039035a00cc0084039801600b4008801f0072024c2f0828b0476095c3c588130532014c0184039803e175c0a98007005a00740f6800b00aa0654719839b008a0274045402d805a013c018402d805a00840d6800b02a600740038713002207ac0e4825d04c6038c10981f9011e049c01f81a2805b06b4124801f000e054c0088071016200b4102820103d6040407c80c1023236da016c1ad02a60084003802d0492007410b85550e26004408e8239006703cc2bd4021800e004413080608003) (ReplayFast.packedGroup 4 0x210d4219800d036d00060198001000a000c00b80071dde00bc1f380290012002c0128083002a0144011400ba07608f400780350732017404288d7007900160498009003202e402380490ac2001400b823d00b600d4319815900160292002c009000206ac00780e100d1000e00180050052024c05680090002006405c80490022162c00940118052024c277802500aa00c4070858d0479000e00280290126394c0568009053200c42c680030021004e00481d8800b02b4004801305420a6404980050061004e00980ad0002008c04f808300120004018809f01c2021403c81a90b2208f2009c0130532030c00d833f1e82383c530848d0fd6014412f401b80260a64061804d015602a419f817903aa0582009c0ad001200c400982a1000a024a009c031018602b400480130cae097c00d877901ed006e32b903b04bd004e8268092801300242ab801b0542012c01f801300c1006e004802d0aae006c02581e88013002400bc00101c2008a004c3e7005e002200ac00f006a0e6411e401180ca0712006c0ef004500162c681d88007000c002400b8006065a004c093002e077c00f4003800600a404984330012008c00b8001003e03b407085e5034a002c20780e5004a00e4018400b802e003c015805e801300440638003084e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24727 : (runProg 6 (evenMask 217) (s24727,get4 s24727 0) p24727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h72 h78 h87 h90 h91 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1003,(R (R Z5693 u27 27) u91 91),Z1003,Z1003⟩,⟨Z2043,(R Z7293 u16 16),Z2043,Z2043⟩,(R Z2810 u23 23)⟩,⟨⟨Z183,Z4242,Z183,Z183⟩,⟨(R u87 Z1193 87),Z6174,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2232 107),Z7401,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2984⟩,⟨⟨Z429,Z4927,Z429,Z429⟩,⟨Z1458,(R Z6590 u30 30),Z1458,Z1458⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7655 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3209⟩,⟨⟨(R Z693 u16 16),(R Z5192 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R Z6924 u16 16),Z1781,Z1781⟩,(R u113 Z2617 113),Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3855,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,Z5756,Z1027,Z1027⟩,⟨Z2080,(R Z7320 u16 16),Z2080,Z2080⟩,Z2841⟩,⟨⟨Z244,(R (R Z4489 u27 27) u91 91),Z244,Z244⟩,⟨(R u87 (R u72 Z1237 72) 87),Z6294,(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u43 Z2251 43),(R Z7453 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z489,(R (R Z5001 u27 27) u91 91),Z489,Z489⟩,⟨(R u93 Z1517 93),(R (R Z6712 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2491 49),Z7754,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3322⟩,⟨⟨(R u72 Z808 72),Z5273,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1856,(R Z6973 u30 30),Z1856,Z1856⟩,Z2660,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5861,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2869⟩,⟨⟨(R u72 Z333 72),(R (R Z4505 u27 27) u91 91),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u90 Z1342 90),(R (R Z6348 u64 64) u128 128),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2310 45),Z7526,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u107 Z551 107),(R Z5072 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z6779,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨Z2522,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2522,Z2522⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5361 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7053 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2676,Z3641⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4143 u27 27) u78 78) u91 91),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1177 87),Z6052,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2212 43),(R (R Z7366 u16 16) u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2946⟩,⟨⟨(R u72 Z390 72),Z4582,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u90 Z1359 90),Z6494,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2330 45),(R Z7600 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z614,(R Z5154 u78 78),Z614,Z614⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6849 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2554 113),Z3454⟩,⟨⟨(R u87 Z981 87),(R (R Z5668 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u102 Z1989 102),(R Z7176 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2734,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1007,(R (R Z5697 u27 27) u91 91),Z1007,Z1007⟩,⟨Z2048,(R (R Z7298 u16 16) u30 30),Z2048,Z2048⟩,Z2819⟩,⟨⟨Z187,(R (R Z4267 u27 27) u91 91),Z187,Z187⟩,⟨(R u87 Z1199 87),(R (R Z6232 u64 64) u128 128),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2238 107),Z7411,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z459,Z4943,Z459,Z459⟩,⟨(R u93 Z1494 93),(R (R Z6626 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2435,Z2435⟩,(R Z3234 u64 64)⟩,⟨⟨Z724,(R (R Z5248 u27 27) u91 91),Z724,Z724⟩,⟨(R u107 Z1815 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2638,Z3519⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z5770,Z1031,Z1031⟩,⟨(R u72 Z2085 72),(R Z7325 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2847⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R (R Z4493 u27 27) u91 91),(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1254,Z6306,Z1254,Z1254⟩,⟨(R u107 Z2271 107),(R Z7457 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3056⟩,⟨⟨(R u90 Z501 90),Z5018,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R Z6732 u16 16),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u113 Z2507 113),(R Z7777 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩,⟨⟨(R u72 Z812 72),Z5303,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1862,(R (R Z7000 u64 64) u128 128),Z1862,Z1862⟩,Z2664,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1101 22),Z5970,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7348 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2879⟩,⟨⟨(R u87 Z340 87),(R (R Z4510 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1347 90),(R Z6366 u30 30),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 Z2315 109),(R Z7534 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3105⟩,⟨⟨Z573,(R Z5083 u78 78),Z573,Z573⟩,⟨Z1630,Z6788,Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3412⟩,⟨⟨(R u22 Z896 22),Z5378,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u102 Z1970 102),(R (R Z7059 u16 16) u30 30),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2680,Z3691⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4156 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1181 87),(R (R Z6098 u64 64) u128 128),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2217 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2957⟩,⟨⟨(R u72 Z394 72),Z4676,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1432,(R Z6534 u30 30),Z1432,Z1432⟩,⟨(R u45 Z2336 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z618,(R Z5163 u78 78),Z618,Z618⟩,⟨Z1746,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1746,Z1746⟩,(R u113 Z2558 113),Z3460⟩,⟨⟨Z991,(R (R Z5674 u27 27) u91 91),Z991,Z991⟩,⟨(R u102 Z1993 102),(R Z7182 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2762,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1017,(R (R Z5701 u27 27) u91 91),Z1017,Z1017⟩,⟨Z2057,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2057,Z2057⟩,(R u87 Z2823 87)⟩,⟨⟨(R u1 Z200 1),Z4280,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1216 22),(R (R Z6260 u16 16) u30 30),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2243 43),Z7424,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2993⟩,⟨⟨Z470,(R (R Z4992 u27 27) u91 91),Z470,Z470⟩,⟨(R u93 Z1506 93),Z6674,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z5253 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,Z6939,Z1837,Z1837⟩,Z2648,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1037,Z5780,Z1037,Z1037⟩,⟨(R u102 Z2089 102),(R Z7330 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2856⟩,⟨⟨Z318,(R (R Z4497 u27 27) u91 91),Z318,Z318⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z6316 u30 30),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2275 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u43 Z516 43),Z5042,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),(R Z6765 u16 16),(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u113 Z2512 113),(R Z7783 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3353⟩,⟨⟨Z822,Z5310,Z822,Z822⟩,⟨Z1879,(R Z7005 u30 30),Z1879,Z1879⟩,Z2668,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4074 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1108 22),Z5992,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2177,(R Z7356 u16 16),Z2177,Z2177⟩,Z2889⟩,⟨⟨(R u72 Z381 72),Z4561,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u90 Z1351 90),Z6404,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2321 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5132 u27 27) u78 78) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6801,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2530 49),Z3420⟩,⟨⟨(R Z932 u86 86),Z5399,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u102 Z1979 102),(R Z7098 u30 30),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R u49 Z2692 49),Z3710⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4176 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u87 Z1185 87),Z6120,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2223 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u72 Z398 72),Z4708,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u90 Z1450 90),Z6562,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2358 109),(R Z7634 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u45 Z631 45),(R Z5176 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1756 u38 38),(R Z6901 u16 16),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u49 Z2588 49),Z3465⟩,⟨⟨Z995,(R (R Z5678 u27 27) u91 91),Z995,Z995⟩,⟨Z2006,(R Z7193 u30 30),Z2006,Z2006⟩,(R u102 Z2774 102),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,(R (R Z5705 u27 27) u91 91),Z1022,Z1022⟩,⟨(R u102 Z2076 102),(R Z7310 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u87 Z2832 87)⟩,⟨⟨(R u65 Z226 65),(R (R Z4476 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z6276 u16 16),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨(R u43 Z2247 43),(R (R Z7433 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3021 u27 27)⟩,⟨⟨(R Z480 u26 26),(R (R Z4997 u27 27) u91 91),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 Z1513 93),Z6690,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R Z2484 u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3317⟩,⟨⟨Z773,(R (R Z5257 u27 27) u91 91),Z773,Z773⟩,⟨Z1849,Z6959,Z1849,Z1849⟩,Z2652,Z3557⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1041,Z5786,Z1041,Z1041⟩,⟨(R u72 Z2093 72),(R (R Z7334 u16 16) u30 30),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u72 Z328 72),(R (R Z4501 u27 27) u91 91),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u90 Z1335 90),Z6334,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2299 45),(R Z7503 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3093⟩,⟨⟨(R u43 Z530 43),(R Z5057 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1601 93),(R (R Z6770 u16 16) u30 30),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2518 113),(R Z7788 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5357 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1887,(R (R Z7026 u64 64) u128 128),Z1887,Z1887⟩,Z2672,Z3633⟩⟩,⟨⟨⟨Z139,Z4108,Z139,Z139⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z6028 u64 64) u128 128),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2203,(R (R Z7362 u16 16) u30 30),Z2203,Z2203⟩,(R u49 Z2898 49)⟩,⟨⟨(R u72 Z385 72),Z4572,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u90 Z1355 90),(R Z6460 u30 30),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2326 109),(R Z7588 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z603,(R (R (R Z5136 u27 27) u78 78) u91 91),Z603,Z603⟩,⟨(R Z1674 u128 128),Z6824,(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u113 Z2550 113),Z3437⟩,⟨⟨(R Z960 u27 27),(R (R Z5663 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u102 Z1985 102),(R Z7141 u30 30),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u113 Z2718 113),Z3719⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4206 u27 27) u91 91),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u87 Z1189 87),(R Z6136 u30 30),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2227 107),(R Z7395 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u72 Z403 72),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u90 Z1454 90),(R Z6577 u30 30),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7651 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5182 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1771,(R Z6920 u16 16),Z1771,Z1771⟩,(R u113 Z2605 113),Z3495⟩,⟨⟨Z999,(R (R Z5689 u27 27) u91 91),Z999,Z999⟩,⟨Z2018,(R Z7261 u30 30),Z2018,Z2018⟩,Z2795,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1004,(R (R Z5694 u27 27) u91 91),Z1004,Z1004⟩,⟨Z2044,(R Z7294 u16 16),Z2044,Z2044⟩,Z2815⟩,⟨⟨(R u72 Z184 72),Z4244,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u87 Z1195 87),Z6194,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2233 107),(R Z7402 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u65 Z437 65),Z4936,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1459,(R Z6594 u30 30),Z1459,Z1459⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7656 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5196 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R Z6927 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2626,Z3505⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,Z5757,Z1028,Z1028⟩,⟨(R u72 Z2082 72),(R Z7321 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2843⟩,⟨⟨Z247,(R (R Z4490 u27 27) u91 91),Z247,Z247⟩,⟨(R u72 Z1244 72),Z6296,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u43 Z2252 43),(R Z7454 u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u90 Z495 90),Z5012,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 Z1518 93),(R Z6715 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2496 49),(R Z7772 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3325⟩,⟨⟨Z809,Z5274,Z809,Z809⟩,⟨Z1858,Z6978,Z1858,Z1858⟩,Z2661,Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1096 22),Z5866,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7343 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2870⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z4507 u27 27) u91 91),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u90 Z1344 90),Z6356,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 Z2311 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3102⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1614 93),Z6781,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5362 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7055 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2677,Z3654⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1178 87),Z6056,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2213 43),(R (R Z7367 u16 16) u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2947⟩,⟨⟨(R u72 Z391 72),Z4584,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1413,(R Z6498 u30 30),Z1413,Z1413⟩,⟨(R u45 Z2332 45),(R Z7601 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z615,(R Z5156 u78 78),Z615,Z615⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6850 u30 30),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2555 113),Z3455⟩,⟨⟨(R Z986 u91 91),(R (R Z5669 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1990 102),(R Z7177 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R u22 Z2743 22),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1008,(R (R Z5698 u27 27) u91 91),Z1008,Z1008⟩,⟨Z2049,(R Z7299 u16 16),Z2049,Z2049⟩,(R u87 Z2820 87)⟩,⟨⟨Z191,(R (R Z4268 u27 27) u91 91),Z191,Z191⟩,⟨Z1201,(R Z6236 u16 16),Z1201,Z1201⟩,⟨(R u107 Z2239 107),(R Z7414 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z460,Z4946,Z460,Z460⟩,⟨(R u93 Z1497 93),(R (R Z6628 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),Z7661,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨Z738,(R (R Z5249 u27 27) u91 91),Z738,Z738⟩,⟨(R u107 Z1819 107),Z6933,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2645,Z3528⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1033,Z5772,Z1033,Z1033⟩,⟨(R u102 Z2086 102),(R Z7326 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2850⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R (R Z4494 u27 27) u91 91),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z6310,(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2272 107),(R Z7458 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3067⟩,⟨⟨(R u90 Z505 90),Z5019,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1558 90),(R Z6739 u30 30),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2509 113),(R Z7778 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3339⟩,⟨⟨Z813,Z5304,Z813,Z813⟩,⟨Z1863,(R Z7002 u30 30),Z1863,Z1863⟩,Z2665,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1102 22),Z5972,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2155,(R Z7351 u16 16),Z2155,Z2155⟩,Z2882⟩,⟨⟨(R u87 Z343 87),(R (R Z4511 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1348 90),Z6386,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 Z2316 109),(R Z7536 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z579,(R (R (R Z5128 u27 27) u78 78) u91 91),Z579,Z579⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6792 u64 64) u128 128),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7841 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3413⟩,⟨⟨(R Z907 u26 26),Z5379,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u102 Z1972 102),(R Z7066 u16 16),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u49 Z2682 49),Z3694⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4166 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1182 87),(R (R Z6100 u64 64) u128 128),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u43 Z2219 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2958⟩,⟨⟨(R u72 Z395 72),Z4692,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1433,Z6545,Z1433,Z1433⟩,⟨(R u45 Z2339 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u45 Z622 45),(R Z5172 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1753 u38 38),(R (R Z6873 u64 64) u128 128),(R Z1753 u38 38),(R Z1753 u38 38)⟩,(R u49 Z2576 49),Z3462⟩,⟨⟨Z992,(R (R Z5675 u27 27) u91 91),Z992,Z992⟩,⟨(R u102 Z1994 102),(R Z7183 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u102 Z2763 102),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z5702 u27 27) u91 91),Z1018,Z1018⟩,⟨Z2066,(R Z7307 u16 16),Z2066,Z2066⟩,(R u87 Z2828 87)⟩,⟨⟨(R u1 Z205 1),Z4290,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1219,(R Z6262 u16 16),Z1219,Z1219⟩,⟨(R u43 Z2244 43),(R Z7425 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2999⟩,⟨⟨Z472,(R (R Z4993 u27 27) u91 91),Z472,Z472⟩,⟨(R u93 Z1507 93),(R (R Z6685 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7684 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z5254 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1840,Z6942,Z1840,Z1840⟩,Z2649,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z5781,Z1038,Z1038⟩,⟨(R u102 (R u72 Z2090 72) 102),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u102 (R u72 Z2090 72) 102),(R u102 (R u72 Z2090 72) 102)⟩,Z2859⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z4498 u27 27) u91 91),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u93 (R u90 Z1286 90) 93),Z6322,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2276 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u43 Z519 43),Z5044,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),(R Z6766 u16 16),(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u113 Z2513 113),(R Z7784 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3357⟩,⟨⟨(R u72 Z823 72),Z5312,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1884,(R Z7006 u30 30),Z1884,Z1884⟩,Z2669,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4076 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1111 22),(R Z5994 u30 30),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2178,(R Z7357 u16 16),Z2178,Z2178⟩,(R Z2890 u128 128)⟩,⟨⟨(R u72 Z382 72),Z4563,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u90 Z1352 90),(R (R Z6446 u64 64) u128 128),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2322 109),(R Z7569 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z592,(R (R (R Z5133 u27 27) u78 78) u91 91),Z592,Z592⟩,⟨Z1668,(R (R Z6805 u64 64) u128 128),Z1668,Z1668⟩,(R u49 Z2531 49),Z3432⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5408,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u102 Z1981 102),(R Z7109 u30 30),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u49 Z2694 49),Z3713⟩⟩,⟨⟨⟨Z175,(R Z4184 u78 78),Z175,Z175⟩,⟨(R u87 Z1186 87),Z6124,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2224 43),(R Z7390 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u72 Z399 72),Z4726,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u90 Z1451 90),(R (R Z6566 u64 64) u128 128),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7637,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3189⟩,⟨⟨(R u45 Z633 45),(R Z5179 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u102 Z1768 102),(R Z6908 u30 30),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u113 Z2602 113),Z3467⟩,⟨⟨Z996,(R (R Z5679 u27 27) u91 91),Z996,Z996⟩,⟨Z2008,(R Z7206 u30 30),Z2008,Z2008⟩,(R u102 Z2777 102),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,(R (R Z5706 u27 27) u91 91),Z1024,Z1024⟩,⟨(R u102 Z2077 102),(R (R Z7311 u16 16) u30 30),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z227 65),(R (R Z4477 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1234 87),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2248 43),(R Z7435 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z483 u26 26),(R (R Z4998 u27 27) u91 91),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1514 93),Z6694,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R Z2485 u128 128),(R Z7736 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3318⟩,⟨⟨Z774,Z5268,Z774,Z774⟩,⟨Z1850,(R Z6962 u30 30),Z1850,Z1850⟩,Z2653,Z3560⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z5787,Z1042,Z1042⟩,⟨(R u72 Z2094 72),(R Z7337 u16 16),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z4502 u27 27) u91 91),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u90 Z1337 90),Z6338,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2300 45),Z7507,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3098⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1602 93),(R Z6773 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5358 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1888,(R (R Z7030 u64 64) u128 128),Z1888,Z1888⟩,Z2673,Z3635⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,⟨(R (R u22 Z1121 22) u30 30),Z6032,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2204,(R (R Z7363 u16 16) u30 30),Z2204,Z2204⟩,(R u49 Z2902 49)⟩,⟨⟨(R u72 Z387 72),Z4574,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u90 Z1356 90),(R (R Z6489 u64 64) u128 128),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 Z2327 109),(R (R Z7596 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z608,(R (R (R Z5137 u27 27) u78 78) u91 91),Z608,Z608⟩,⟨(R Z1675 u128 128),(R (R Z6828 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2551 113),Z3439⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z5665 u27 27) u91 91),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u102 Z1986 102),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R u113 Z2719 113),Z3722⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4207 u27 27) u91 91),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u87 Z1190 87),Z6154,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2228 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u72 Z404 72),(R Z4911 u78 78),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R u90 Z1455 90),(R Z6578 u30 30),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7652 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5183 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u102 Z1774 102),(R Z6921 u16 16),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u113 Z2613 113),Z3498⟩,⟨⟨Z1000,(R (R Z5690 u27 27) u91 91),Z1000,Z1000⟩,⟨Z2020,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2020,Z2020⟩,Z2801,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,(R (R Z5695 u27 27) u91 91),Z1005,Z1005⟩,⟨Z2046,(R Z7295 u16 16),Z2046,Z2046⟩,(R u87 Z2817 87)⟩,⟨⟨(R u72 Z185 72),(R (R Z4265 u27 27) u91 91),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u87 Z1196 87),(R Z6198 u30 30),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2234 107),Z7406,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2986⟩,⟨⟨(R u65 Z440 65),(R (R Z4940 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1464 u91 91),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7657 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3211⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5198,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),(R Z6928 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2628,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z5759,Z1029,Z1029⟩,⟨Z2083,(R Z7322 u16 16),Z2083,Z2083⟩,Z2844⟩,⟨⟨(R u22 Z255 22),(R (R Z4491 u27 27) u91 91),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u72 Z1246 72),Z6300,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2269 107),(R Z7455 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u90 Z499 90),Z5014,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z6722 u30 30),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3326⟩,⟨⟨Z810,Z5275,Z810,Z810⟩,⟨Z1859,(R (R Z6981 u64 64) u128 128),Z1859,Z1859⟩,Z2662,Z3609⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1098 22),Z5868,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7345 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2872⟩,⟨⟨(R u72 Z335 72),(R (R Z4508 u27 27) u91 91),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u90 Z1345 90),Z6362,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2312 45),(R Z7532 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z559 u91 91),(R Z5078 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1618 87),(R Z6784 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2524 49),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3390⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5375,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7056 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2678,Z3680⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4150 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1179 87),(R Z6066 u30 30),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2214 43),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2949⟩,⟨⟨(R u72 Z392 72),Z4586,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1430,Z6518,Z1430,Z1430⟩,⟨(R u45 Z2333 45),(R Z7602 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z616,(R Z5158 u78 78),Z616,Z616⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6851 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2556 113),Z3456⟩,⟨⟨Z989,(R (R Z5670 u27 27) u91 91),Z989,Z989⟩,⟨(R u102 Z1991 102),(R Z7178 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u22 Z2749 22),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R (R Z5699 u27 27) u91 91),Z1009,Z1009⟩,⟨Z2054,(R Z7303 u16 16),Z2054,Z2054⟩,Z2821⟩,⟨⟨Z194,Z4274,Z194,Z194⟩,⟨(R u22 Z1212 22),(R Z6240 u16 16),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2240 107),Z7419,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z463,Z4947,Z463,Z463⟩,⟨(R u93 Z1500 93),Z6638,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R Z2457 u16 16),Z7673,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5251 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1827 107),Z6934,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2646,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1034,Z5778,Z1034,Z1034⟩,⟨(R u102 Z2087 102),(R Z7327 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2852⟩,⟨⟨Z300,(R (R Z4495 u27 27) u91 91),Z300,Z300⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),Z6312,(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2273 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z507 u78 78),Z5020,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1572,(R Z6748 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3351⟩,⟨⟨(R u72 Z820 72),Z5306,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1875,(R Z7003 u30 30),Z1875,Z1875⟩,Z2666,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u22 Z1105 22),Z5984,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2175,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2175,Z2175⟩,Z2885⟩,⟨⟨(R u87 Z346 87),(R (R Z4512 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1349 90),(R (R Z6398 u64 64) u128 128),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2317 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5129 u27 27) u78 78) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6794,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7847 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3417⟩,⟨⟨(R u90 Z923 90),Z5380,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u102 Z1975 102),(R Z7073 u30 30),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u49 Z2687 49),Z3696⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4168 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u87 Z1183 87),Z6110,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2221 43),(R Z7383 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2963⟩,⟨⟨(R u72 Z396 72),Z4696,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R (R Z1435 u26 26) u27 27),Z6550,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u109 Z2356 109),(R (R Z7626 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u45 Z625 45),(R Z5173 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1754 u38 38),(R (R Z6877 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u49 Z2579 49),Z3463⟩,⟨⟨Z993,(R (R Z5676 u27 27) u91 91),Z993,Z993⟩,⟨(R u102 Z1995 102),(R Z7186 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u102 Z2768 102),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1019,(R (R Z5703 u27 27) u91 91),Z1019,Z1019⟩,⟨(R (R Z2071 u8 8) u38 38),(R Z7308 u16 16),(R (R Z2071 u8 8) u38 38),(R (R Z2071 u8 8) u38 38)⟩,(R u87 Z2829 87)⟩,⟨⟨(R u1 Z206 1),Z4296,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z6270 u16 16),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u43 Z2245 43),Z7429,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z474,(R (R Z4995 u27 27) u91 91),Z474,Z474⟩,⟨(R u93 Z1509 93),(R (R Z6686 u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R Z2482 u128 128),(R (R Z7686 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3262 u128 128)⟩,⟨⟨Z756,(R (R Z5255 u27 27) u91 91),Z756,Z756⟩,⟨Z1841,(R (R Z6945 u64 64) u128 128),Z1841,Z1841⟩,Z2650,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,Z5784,Z1039,Z1039⟩,⟨(R u102 (R u72 Z2091 72) 102),(R Z7332 u16 16),(R u102 (R u72 Z2091 72) 102),(R u102 (R u72 Z2091 72) 102)⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z4499 u27 27) u91 91),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z6326,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2277 107),(R Z7492 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u43 Z521 43),Z5048,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),(R Z6767 u16 16),(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩,⟨⟨(R Z826 u78 78),(R (R Z5353 u27 27) u91 91),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1885,(R Z7007 u30 30),Z1885,Z1885⟩,Z2670,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1114 22),Z6010,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2201,(R Z7360 u16 16),Z2201,Z2201⟩,(R Z2891 u128 128)⟩,⟨⟨(R u72 Z383 72),Z4566,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u90 Z1353 90),(R (R Z6448 u64 64) u128 128),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2324 109),Z7574,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z596,(R (R (R Z5134 u27 27) u78 78) u91 91),Z596,Z596⟩,⟨Z1672,(R Z6809 u30 30),Z1672,Z1672⟩,(R u49 Z2532 49),Z3433⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5409,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u102 Z1982 102),(R Z7138 u30 30),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u113 Z2708 113),Z3715⟩⟩,⟨⟨⟨Z176,(R Z4188 u78 78),Z176,Z176⟩,⟨(R u87 Z1187 87),Z6130,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2225 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u72 Z400 72),Z4728,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u90 Z1452 90),(R (R Z6568 u64 64) u128 128),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2361 109),(R Z7643 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3201⟩,⟨⟨(R u109 Z657 109),(R Z5180 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u102 Z1769 102),(R Z6917 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u113 Z2603 113),Z3488⟩,⟨⟨Z997,(R (R Z5687 u27 27) u91 91),Z997,Z997⟩,⟨Z2012,(R Z7218 u30 30),Z2012,Z2012⟩,(R Z2782 u86 86),Z3769⟩⟩⟩,⟨⟨⟨⟨Z35,Z3849,Z35,Z35⟩,⟨Z1025,(R (R Z5707 u27 27) u91 91),Z1025,Z1025⟩,⟨(R u102 Z2078 102),(R Z7315 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2834⟩,⟨⟨(R u65 Z232 65),(R (R Z4480 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u43 Z2249 43),Z7448,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z484 u26 26),(R (R Z4999 u27 27) u91 91),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 Z1515 93),(R (R Z6700 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R Z2486 u128 128),(R Z7737 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3319⟩,⟨⟨Z775,Z5270,Z775,Z775⟩,⟨Z1852,Z6967,Z1852,Z1852⟩,Z2654,Z3561⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5788,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u72 Z2095 72),(R Z7339 u16 16),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u72 Z331 72),(R (R Z4503 u27 27) u91 91),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u90 Z1338 90),Z6342,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 Z2301 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u107 Z545 107),(R Z5063 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1607 87),(R Z6774 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2520 113),(R Z7791 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5359 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1889,(R (R Z7033 u64 64) u128 128),Z1889,Z1889⟩,Z2674,Z3637⟩⟩,⟨⟨⟨Z149,(R (R (R Z4141 u27 27) u78 78) u91 91),Z149,Z149⟩,⟨(R u87 Z1175 87),(R Z6040 u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2205,(R (R Z7364 u16 16) u30 30),Z2205,Z2205⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z388 72),Z4575,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u90 Z1357 90),(R (R Z6490 u64 64) u128 128),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2328 109),(R Z7598 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z612,(R Z5151 u78 78),Z612,Z612⟩,⟨(R Z1676 u128 128),(R Z6839 u30 30),(R Z1676 u128 128),(R Z1676 u128 128)⟩,(R u113 Z2552 113),Z3451⟩,⟨⟨(R u87 Z968 87),(R (R Z5666 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1987 102),(R Z7174 u16 16),(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u113 Z2720 113),Z3733⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4208 u27 27) u91 91),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u87 Z1191 87),(R (R Z6166 u64 64) u128 128),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2229 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u72 Z405 72),(R Z4918 u78 78),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1456,(R Z6582 u30 30),Z1456,Z1456⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7653 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5184 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1775 102),(R Z6922 u16 16),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R u113 Z2614 113),Z3500⟩,⟨⟨Z1001,(R (R Z5691 u27 27) u91 91),Z1001,Z1001⟩,⟨Z2021,(R (R Z7286 u64 64) u128 128),Z2021,Z2021⟩,Z2804,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R Z5696 u27 27) u91 91),Z1006,Z1006⟩,⟨Z2047,(R Z7296 u16 16),Z2047,Z2047⟩,Z2818⟩,⟨⟨(R u72 Z186 72),(R (R Z4266 u27 27) u91 91),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u87 Z1198 87),Z6218,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2237 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z455,Z4942,Z455,Z455⟩,⟨(R u93 Z1493 93),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7658 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5204,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1802 43),(R Z6930 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2636,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,Z5769,Z1030,Z1030⟩,⟨(R u72 Z2084 72),(R (R Z7323 u16 16) u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2846⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4492 u27 27) u91 91),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1247 72),Z6304,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2270 107),(R Z7456 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3052⟩,⟨⟨Z500,Z5017,Z500,Z500⟩,⟨(R u93 Z1549 93),Z6724,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2506 113),(R Z7776 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3327⟩,⟨⟨(R u72 Z811 72),Z5276,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1861,(R Z6983 u30 30),Z1861,Z1861⟩,Z2663,Z3613⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,⟨(R u22 Z1099 22),Z5962,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7347 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2878⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z4509 u27 27) u91 91),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u90 Z1346 90),Z6364,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 Z2314 109),(R Z7533 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z565,(R Z5082 u78 78),Z565,Z565⟩,⟨Z1625,Z6786,Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3403⟩,⟨⟨Z883,Z5377,Z883,Z883⟩,⟨(R u109 Z1931 109),(R Z7058 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2679,Z3684⟩⟩,⟨⟨⟨Z165,(R Z4152 u78 78),Z165,Z165⟩,⟨(R u87 Z1180 87),(R Z6068 u30 30),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2216 43),(R Z7370 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2952⟩,⟨⟨(R u72 Z393 72),Z4588,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1431,(R (R Z6532 u64 64) u128 128),Z1431,Z1431⟩,⟨(R u45 Z2335 45),(R Z7603 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨Z617,(R Z5160 u78 78),Z617,Z617⟩,⟨Z1731,(R Z6853 u30 30),Z1731,Z1731⟩,(R u113 Z2557 113),Z3458⟩,⟨⟨Z990,(R (R Z5671 u27 27) u91 91),Z990,Z990⟩,⟨(R u102 Z1992 102),(R Z7180 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R Z2755 u38 38),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R (R Z5700 u27 27) u91 91),Z1016,Z1016⟩,⟨Z2055,(R Z7304 u16 16),Z2055,Z2055⟩,(R u87 Z2822 87)⟩,⟨⟨(R u1 Z195 1),Z4276,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1214 22),(R Z6248 u16 16),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2241 107),(R (R Z7422 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z466,Z4948,Z466,Z466⟩,⟨(R u93 Z1501 93),(R (R Z6669 u64 64) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7677 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5252 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1828 107),(R Z6937 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2647,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1036,Z5779,Z1036,Z1036⟩,⟨(R u102 (R u72 Z2088 72) 102),(R Z7328 u16 16),(R u102 (R u72 Z2088 72) 102),(R u102 (R u72 Z2088 72) 102)⟩,Z2853⟩,⟨⟨Z315,(R (R Z4496 u27 27) u91 91),Z315,Z315⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z6314 u30 30),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2274 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z512,Z5026,Z512,Z512⟩,⟨Z1582,(R Z6764 u16 16),Z1582,Z1582⟩,⟨(R u113 Z2511 113),(R Z7782 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩,⟨⟨(R u72 Z821 72),Z5307,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1876,(R Z7004 u30 30),Z1876,Z1876⟩,Z2667,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1107 22),Z5990,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2176,(R (R Z7353 u16 16) u30 30),Z2176,Z2176⟩,(R Z2888 u128 128)⟩,⟨⟨(R u72 Z380 72),Z4554,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u90 Z1350 90),(R (R Z6400 u64 64) u128 128),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2320 109),Z7552,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5131 u27 27) u78 78) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6797 u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2529 49),Z3418⟩,⟨⟨(R u90 Z924 90),Z5381,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u102 Z1976 102),(R Z7086 u30 30),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u49 Z2688 49),Z3708⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4172 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u87 Z1184 87),Z6112,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2222 43),(R Z7386 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u72 Z397 72),Z4704,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R Z1437 u26 26) u27 27),Z6554,(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7629 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u45 Z627 45),(R Z5174 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1755,(R Z6892 u30 30),Z1755,Z1755⟩,(R u49 Z2586 49),Z3464⟩,⟨⟨Z994,(R (R Z5677 u27 27) u91 91),Z994,Z994⟩,⟨Z1996,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1996,Z1996⟩,(R u102 Z2772 102),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1021,(R (R Z5704 u27 27) u91 91),Z1021,Z1021⟩,⟨(R (R Z2072 u8 8) u38 38),(R Z7309 u16 16),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z225 65),(R (R Z4474 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1232 87),(R Z6272 u16 16),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2246 43),Z7430,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u43 Z3007 43)⟩,⟨⟨Z477,(R (R Z4996 u27 27) u91 91),Z477,Z477⟩,⟨(R u93 Z1510 93),(R (R Z6688 u64 64) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2483,(R (R Z7687 u64 64) u128 128),Z2483,Z2483⟩,Z3263⟩,⟨⟨Z772,(R (R Z5256 u27 27) u91 91),Z772,Z772⟩,⟨Z1847,(R Z6950 u30 30),Z1847,Z1847⟩,Z2651,Z3555⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1040,Z5785,Z1040,Z1040⟩,⟨Z2092,(R Z7333 u16 16),Z2092,Z2092⟩,(R Z2862 u64 64)⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R Z4500 u27 27) u91 91),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u90 Z1334 90),Z6330,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u107 Z2278 107),Z7502,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3087⟩,⟨⟨(R u43 Z525 43),Z5050,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 (R u87 Z1600 87) 93),(R Z6769 u16 16),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u113 Z2516 113),(R Z7787 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5356 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1886,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1886,Z1886⟩,Z2671,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u22 Z1117 22) u30 30),Z6014,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2202,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2202,Z2202⟩,(R Z2892 u128 128)⟩,⟨⟨(R u72 Z384 72),Z4568,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u90 Z1354 90),Z6456,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 Z2325 109),(R Z7579 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z602,(R (R (R Z5135 u27 27) u78 78) u91 91),Z602,Z602⟩,⟨(R Z1673 u128 128),(R Z6820 u30 30),(R Z1673 u128 128),(R Z1673 u128 128)⟩,(R u113 Z2549 113),Z3434⟩,⟨⟨(R Z959 u23 23),Z5412,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1983 102),(R Z7140 u30 30),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R u113 Z2714 113),Z3716⟩⟩,⟨⟨⟨Z177,(R (R Z4205 u27 27) u91 91),Z177,Z177⟩,⟨(R u87 Z1188 87),(R Z6134 u30 30),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2226 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2973⟩,⟨⟨(R u72 Z402 72),(R Z4904 u78 78),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u90 Z1453 90),(R Z6574 u30 30),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7647,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3202⟩,⟨⟨(R u109 Z659 109),(R Z5181 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u102 Z1770 102),(R Z6919 u16 16),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u113 Z2604 113),Z3489⟩,⟨⟨Z998,(R (R Z5688 u27 27) u91 91),Z998,Z998⟩,⟨Z2017,(R Z7229 u30 30),Z2017,Z2017⟩,Z2787,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,Z5754,Z1026,Z1026⟩,⟨(R u102 (R u72 Z2079 72) 102),(R Z7318 u16 16),(R u102 (R u72 Z2079 72) 102),(R u102 (R u72 Z2079 72) 102)⟩,Z2840⟩,⟨⟨(R u65 Z237 65),(R (R Z4488 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1236 87),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2250 43),(R (R Z7452 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u90 Z488 90),(R (R Z5000 u27 27) u91 91),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1516 93),(R (R Z6710 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3321⟩,⟨⟨Z776,Z5271,Z776,Z776⟩,⟨Z1853,(R (R Z6970 u64 64) u128 128),Z1853,Z1853⟩,Z2659,Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5854,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7341 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2867⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R Z4504 u27 27) u91 91),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u90 Z1341 90),(R (R Z6346 u64 64) u128 128),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2309 45),(R Z7522 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u107 Z547 107),(R Z5071 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 (R u87 Z1612 87) 93),(R Z6777 u16 16),(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u113 Z2521 113),(R Z7792 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5360 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,(R Z7037 u16 16),Z1890,Z1890⟩,Z2675,Z3639⟩⟩,⟨⟨⟨Z161,(R (R (R Z4142 u27 27) u78 78) u91 91),Z161,Z161⟩,⟨(R u87 Z1176 87),Z6044,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2206,(R (R Z7365 u16 16) u30 30),Z2206,Z2206⟩,Z2942⟩,⟨⟨(R u72 Z389 72),Z4576,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u90 Z1358 90),(R (R Z6492 u64 64) u128 128),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2329,(R Z7599 u30 30),Z2329,Z2329⟩,(R u109 Z3145 109)⟩,⟨⟨Z613,(R Z5153 u78 78),Z613,Z613⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6847 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2553 113),Z3452⟩,⟨⟨(R u87 Z969 87),(R (R Z5667 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1988 102),(R Z7175 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2731,Z3735⟩⟩,⟨⟨⟨Z181,Z4214,Z181,Z181⟩,⟨(R u87 Z1192 87),(R (R Z6168 u64 64) u128 128),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2230 107),Z7399,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2983⟩,⟨⟨(R u1 Z414 1),(R (R Z4925 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1457,(R Z6586 u30 30),Z1457,Z1457⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7654 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5190 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u102 Z1776 102),(R (R Z6923 u16 16) u30 30),(R u102 Z1776 102),(R u102 Z1776 102)⟩,(R u113 Z2616 113),Z3501⟩,⟨⟨Z1002,(R (R Z5692 u27 27) u91 91),Z1002,Z1002⟩,⟨Z2032,(R (R Z7291 u64 64) u128 128),Z2032,Z2032⟩,(R Z2809 u23 23),Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24727 ok24727)
