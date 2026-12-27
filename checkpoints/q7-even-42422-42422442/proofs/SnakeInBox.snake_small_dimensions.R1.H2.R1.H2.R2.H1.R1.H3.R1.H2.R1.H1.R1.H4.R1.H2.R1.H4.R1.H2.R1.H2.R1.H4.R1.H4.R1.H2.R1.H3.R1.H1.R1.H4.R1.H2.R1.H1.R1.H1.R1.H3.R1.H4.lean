import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s34679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 1153025970828460092) (lf 57349)) (node (lf 104464276209806) (lf 8265096187314162008080) (lf 104464276209806) (lf 104464276209806)) (node (lf 35738222026797) (lf 1507423) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843421) (lf 11006754852) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160329) (lf 7084306415907579953182) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 8707655911099364409352) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 107764890763326) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 864785697394393132) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709974640019669132) (lf 7379562412976084877352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 828759097855049740) (lf 59928820162629) (lf 59928820162629)) (node (lf 134706416615636) (lf 8560226089090658467876) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3691241495) (lf 123156242038880) (lf 3691241495) (lf 3691241495)) (node (lf 1387172460931465236) (lf 8265069186607118663734) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 729111) (lf 91269397528596) (lf 729111) (lf 729111)) (node (lf 3293455) (lf 846777896827060272) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3473749) (lf 1153051259596275772) (lf 1335443)) (node (lf 774711505958748292) (lf 7084306412609045069848) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244511) (lf 1062965522482430002) (lf 35738356244511) (lf 35738356244511)) (node (lf 876647) (lf 97867943788586) (lf 876647) (lf 876647))) (node (node (lf 6198790635083801870468) (lf 734173610880778264) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12550758539) (lf 819741998700740638) (lf 12550758539) (lf 12550758539)) (node (lf 1630279) (lf 9002893888271801679880) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 15570157672) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 900827140072210486) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 954855488033030184) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 1098979473544347660) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1693419988130267224) (lf 1153018272770555942) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261056275853262856) (lf 7379409277394614468624) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015642841255) (lf 954865381221695546) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 6567779561946705330196) (lf 1630359) (lf 1630359)) (node (lf 3522847) (lf 7674728336952530599984) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 12282290311) (lf 7822239225953552613400) (lf 12282290311) (lf 12282290311)) (node (lf 12819325111) (lf 81372987424776) (lf 12819325111) (lf 12819325111)) (node (lf 8929278100447367282850) (lf 127555160834096) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 107212585238552) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 864777997927317534) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485877828) (lf 8707529812508821061644) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 201218077835342) (lf 8560054952304818077732) (lf 201218077835342) (lf 201218077835342))) (node (node (lf 114908697043081) (lf 954870335869190202) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953460881) (lf 7822284272944942678060) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573321) (lf 81373390077966) (lf 123709085573321) (lf 123709085573321)) (node (lf 1711431637323710524) (lf 8707655929791062081578) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2080595979) (lf 7084324422609508073488) (lf 2080595979) (lf 2080595979)) (node (lf 105565532897448) (lf 1008911876090331200) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368537) (lf 1153018271562596372) (lf 14564368537) (lf 14564368537)) (node (lf 3391789) (lf 8707709977384637136946) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134610055) (lf 3244399) (lf 10134610055) (lf 10134610055)) (node (lf 101716168335525) (lf 900803493458673688) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691421873) (lf 134149546344456) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676933) (lf 12752191550) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988683) (lf 954852741804097566) (lf 11610988683) (lf 11610988683)) (node (lf 103915460059277) (lf 7084324435803647606824) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311039013001) (lf 6272631652368769122316) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577896691) (lf 936849888569327652) (lf 16577896691) (lf 16577896691))) (node (node (lf 46730922074131) (lf 107215269593152) (lf 46730922074131) (lf 46730922074131)) (node (lf 837769598262853778) (lf 8264979114614571089974) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 8707601871202370748430) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227907) (lf 9002857878166480322602) (lf 3227907) (lf 3227907))) (node (node (lf 14832607381) (lf 837748703581650960) (lf 14832607381) (lf 14832607381)) (node (lf 105016045559979) (lf 1008919572671742028) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810587) (lf 1153029266679037972) (lf 1810587) (lf 1810587)) (node (lf 3522875) (lf 1062957276547874884) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 882808888440160316) (lf 1106053)) (node (lf 319523) (lf 6346391613663047041048) (lf 319523) (lf 319523)) (node (lf 4094124077) (lf 14161674320) (lf 4094124077) (lf 4094124077)) (node (lf 778271) (lf 96768163708966) (lf 778271) (lf 778271))) (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118005452542083208) (lf 7822176178857304195102) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 1044936277747367944) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004648) (lf 17181425726) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10671480971) (lf 954857689941966892) (lf 10671480971) (lf 10671480971)) (node (lf 11879669903) (lf 8265006128515753967656) (lf 11879669903) (lf 11879669903)) (node (lf 59928551661581) (lf 8707655913298387664908) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147495) (lf 8707908128071660404772) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282175639) (lf 6862873421732043227152) (lf 12282175639) (lf 12282175639)) (node (lf 11437260579116744491030) (lf 7379562422871689527354) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 974919) (lf 12349243412) (lf 974919) (lf 974919)) (node (lf 3195157) (lf 1044936280431722544) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3408215) (lf 8560226106682844512324) (lf 872488965)) (node (lf 1026915284114751620) (lf 756688308335345688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1432179320012849182) (lf 140750105501756) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1990885) (lf 107763548586026) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399558) (lf 878304192119652376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 7084387480700872769566) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 1153049057083326472) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 134156257230956) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 1008906383028650038) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 7600878308063751618604) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 8560136003903971360780) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 1062950678270148646) (lf 1007675) (lf 1007675))) (node (node (lf 101715094446217) (lf 8264852992934283558928) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322663) (lf 8265069188806141919290) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 8707601874500905631764) (lf 6510288981) (lf 6510288981)) (node (lf 3326245) (lf 8560226095687728234544) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 7379535382582227583000) (lf 1384489) (lf 1384489)) (node (lf 12819292319) (lf 91268592222216) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 17181311024) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 819744752982736926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 8265042151815214858270) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485861384) (lf 93467883945996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709681) (lf 6567833613938326896676) (lf 15906709681) (lf 15906709681))) (node (node (lf 7674638247921714299016) (lf 107214866939962) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879686313) (lf 8265042159511796252716) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 96766553096206) (lf 14027448465) (lf 14027448465)) (node (lf 17181917430) (lf 6936777505910978658346) (lf 17181917430) (lf 17181917430))) (node (node (lf 1269899) (lf 6863008529720864587792) (lf 1269899) (lf 1269899)) (node (lf 105565532782744) (lf 927847084408291392) (lf 105565532782744) (lf 105565532782744)) (node (lf 1008925627771322520) (lf 1153019371074240532) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3391797) (lf 9002866889763781591090) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 927825091357147160) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744817) (lf 8560027915313891016712) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 15839199340) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988677) (lf 89620801847326) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 6863008542915004121128) (lf 97318390243469) (lf 97318390243469)) (node (lf 7969930299079227113608) (lf 7674584201973245181964) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846315699) (lf 1098979475154960420) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981044251920580612) (lf 109964249989192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8929061901273685835922) (lf 7600923349557583544374) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704738771141) (lf 8707628892800135020558) (lf 134704738771141) (lf 134704738771141)) (node (lf 3350935) (lf 8707800044979138199594) (lf 3350935) (lf 3350935))) (node (node (lf 120958896783508) (lf 7822284257551779889168) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399583387) (lf 123153356161100) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056395) (lf 1153051256911921172) (lf 2056395) (lf 2056395)) (node (lf 3375425) (lf 1062963873617641552) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 8707800054874742849596) (lf 1597573)) (node (lf 1368227) (lf 7379409281792660979736) (lf 1368227) (lf 1368227)) (node (lf 499757) (lf 950356289404665892) (lf 499757) (lf 499757)) (node (lf 1585320401457348696) (lf 107763280150566) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84122371432581) (lf 837759150552727568) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380184383522) (lf 6862963501421172195358) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 125908377215173) (lf 7010609499510527197192) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257833) (lf 134153572876356) (lf 15638257833) (lf 15638257833))) (node (node (lf 113810124955783) (lf 94568939716652) (lf 113810124955783) (lf 113810124955783)) (node (lf 11476983951) (lf 7822320299542938452008) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939109294114947084) (lf 6936777489418304241676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023667) (lf 9003074047650059616292) (lf 2023667) (lf 2023667))) (node (node (lf 12282224791) (lf 7822104113566684741648) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 8265006138411358617658) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777875) (lf 114359142055956) (lf 1777875) (lf 1777875)) (node (lf 3473689) (lf 7010609521500759752752) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1153051262549065832) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 7600833261072361553944) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575611) (lf 6493884492663606050824) (lf 12953575611) (lf 12953575611)) (node (lf 1990887) (lf 134151828045866) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 107212584878104) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416811) (lf 7822257243650597011486) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 828740406157099020) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 828753601907441700) (lf 7315693645) (lf 7315693645))) (node (node (lf 10035389090457605750796) (lf 864793387331960867) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11215908654132547092496) (lf 7084387488397454164012) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412361) (lf 8707745985290935238668) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315707) (lf 8560136018197622521894) (lf 16846315707) (lf 16846315707))) (node (node (lf 828746454143238280) (lf 7084306408210998558736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 1008908579166224442) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 828755799856988180) (lf 6510288969) (lf 6510288969)) (node (lf 3260711) (lf 1153051258790969392) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 8264979098121896673304) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 12349145096) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 107764085456946) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652990688889487364) (lf 837756396606275614) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 1008893184392658974) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912455614601) (lf 103363488743436) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248886993) (lf 9002803831672416895012) (lf 17248886993) (lf 17248886993))) (node (node (lf 1204243) (lf 107215269232704) (lf 1204243) (lf 1204243)) (node (lf 106114751733905) (lf 8265096202707324796972) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101206673) (lf 114358739402766) (lf 15101206673) (lf 15101206673)) (node (lf 16779231422) (lf 1044936280029069354) (lf 16779231422) (lf 16779231422))) (node (node (lf 12550660251) (lf 8264961079325340647440) (lf 12550660251) (lf 12550660251)) (node (lf 33539064487979) (lf 954873077803089992) (lf 33539064487979) (lf 33539064487979)) (node (lf 679963) (lf 1062950677062189076) (lf 679963) (lf 679963)) (node (lf 3359031) (lf 882808893406216252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852209159) (lf 3424633) (lf 40133852209159) (lf 40133852209159)) (node (lf 101716705222821) (lf 8265069170114444247064) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695665) (lf 1153012773199069192) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274535) (lf 104466221613116) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 837761900606865448) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 8264961092519480180776) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443753096) (lf 828753600296828940) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8121131093) (lf 8560136017098110894116) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268876933) (lf 13087211596) (lf 10268876933) (lf 10268876933)) (node (lf 3422855189) (lf 900819986133090358) (lf 3422855189) (lf 3422855189)) (node (lf 9003002018649834406084) (lf 1062950676659535886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 9003074050948594499626) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 7822320286348798918672) (lf 1302559) (lf 1302559)) (node (lf 7010609527555859234970) (lf 14161182740) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 97867541135396) (lf 1810525) (lf 1810525)) (node (lf 3506497) (lf 1099005864776204392) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 9003056046445689634876) (lf 1597575)) (node (lf 3020234789) (lf 8264852997332330070040) (lf 3020234789) (lf 3020234789)) (node (lf 12953559213) (lf 1098994318561935396) (lf 12953559213) (lf 12953559213)) (node (lf 123709823844560) (lf 11140972582) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 92919001391241) (lf 1008895936393117712) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550774955) (lf 774706005379743774) (lf 12550774955) (lf 12550774955)) (node (lf 954873085387358340) (lf 8707709954294892953608) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1049465172316979368) (lf 13959544912) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1187857) (lf 878307492667850806) (lf 1187857) (lf 1187857)) (node (lf 96768433111182) (lf 1008898681950797864) (lf 96768433111182) (lf 96768433111182)) (node (lf 100948774286038799349235726) (lf 936849886958714892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 828755801064947750) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261021641035644936) (lf 6346391609265000529936) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015777091751) (lf 7822320309438543102010) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 134150351650836) (lf 1728711) (lf 1728711)) (node (lf 3408159) (lf 8707709976285125509168) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 11342766215) (lf 6863008534118911098904) (lf 11342766215) (lf 11342766215)) (node (lf 1581247) (lf 9002641686692668473352) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 103365904662576) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 1008913529116033048) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 864777994974527518) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535120437257) (lf 6051198665889813790732) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 6567806592340562624548) (lf 15906676909) (lf 15906676909))) (node (node (lf 97316511015053) (lf 900822190994817082) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450157) (lf 837764096744439852) (lf 1450157) (lf 1450157)) (node (lf 44535388905489) (lf 1153049057351761932) (lf 44535388905489) (lf 44535388905489)) (node (lf 1711434936395595836) (lf 1153051258119880742) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 972878684850667656) (lf 8264898028930557345808) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 8265042170506912530496) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 828759098391920660) (lf 5973286937) (lf 5973286937)) (node (lf 3195179) (lf 936849889508851762) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128485) (lf 7600923333064909127704) (lf 57727649128485) (lf 57727649128485)) (node (lf 1441187619047702576) (lf 114358336749576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 11946278962) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 900809546275553310) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 954849990474891294) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 129751768203276) (lf 114912455598217) (lf 114912455598217)) (node (lf 140753327947952) (lf 8707664933691781955620) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 12013723795) (lf 954870336271843392) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7379535399074901999670) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 17181032462) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 7674692304856976687146) (lf 17248821441) (lf 17248821441))) (node (node (lf 12684845205) (lf 837748700628860944) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 8265096218100487585864) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608356753915930) (lf 8707709960891962720276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359035) (lf 140750106329148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160357) (lf 1008889887468552216) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151792) (lf 828759097586614280) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257831) (lf 129754989428796) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 927848736896958504) (lf 9731956875) (lf 9731956875)) (node (lf 6936768500368374268044) (lf 837761894768394280) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 828755799320117260) (lf 13893197963) (lf 13893197963)) (node (lf 134706416615636) (lf 1153024869706203172) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 954846693886673028) (lf 1008922875703066708) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852236837) (lf 954863182198439990) (lf 7852236837) (lf 7852236837)) (node (lf 9003002017000365523092) (lf 1153024868229808142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 6936777509209513541680) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777367054) (lf 1008885487811264528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224218816401005428890) (lf 14161362986) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820749) (lf 107763145932836) (lf 6241820749) (lf 6241820749)) (node (lf 3195205) (lf 140753327554668) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3408201) (lf 7674728343549600366652) (lf 90117)) (node (lf 104464276177038) (lf 954842293893496848) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575931) (lf 12617146428) (lf 4362575931) (lf 4362575931)) (node (lf 1810645) (lf 134151425392676) (lf 1810645) (lf 1810645))) (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6789194545579406164104) (lf 7379454321087469649950) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 9002803816279254106120) (lf 1630403) (lf 1630403)) (node (lf 66527500738633) (lf 114361960628286) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10671497359) (lf 864785690951942188) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488437388) (lf 864783492532666408) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 6936768482219049484300) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443539668) (lf 8707800041680603316260) (lf 16443539668) (lf 16443539668))) (node (node (lf 10268893331) (lf 123158389522528) (lf 10268893331) (lf 10268893331)) (node (lf 1387172460931350548) (lf 8265096208204882935862) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 680007) (lf 93468420816916) (lf 680007) (lf 680007)) (node (lf 3326223) (lf 855785096081817648) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3490133) (lf 140750105722940) (lf 1597587)) (node (lf 1026915284316102818) (lf 7600815246673852039192) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356211743) (lf 134154580066420) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 12349423658) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 878288798956634136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772115115) (lf 7822239229252087496734) (lf 15772115115) (lf 15772115115)) (node (lf 5302198343) (lf 1153029265873731592) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 134155988795496) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 927848737836482614) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605737) (lf 1008898683561574440) (lf 35737416605737) (lf 35737416605737)) (node (lf 114363102478478) (lf 140749837533196) (lf 114363102478478) (lf 114363102478478)) (node (lf 2056315) (lf 9002812839971183280166) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853246472) (lf 711647911062257680) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015642841239) (lf 1008908577555447866) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 828752501322055700) (lf 2023575) (lf 2023575)) (node (lf 3178789) (lf 8560172052492199690288) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 8264961083723387158552) (lf 15503646887) (lf 15503646887)) (node (lf 12819325087) (lf 6936642379230459625480) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 129754184122416) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 774706000279396382) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 900806791993557022) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 1153002877862707212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 201218077802574) (lf 8707628904894762926116) (lf 201218077802574) (lf 201218077802574))) (node (node (lf 114910844559501) (lf 1008908582051905594) (lf 114910844559501) (lf 114910844559501)) (node (lf 1581233) (lf 8265006130714777223212) (lf 1581233) (lf 1581233)) (node (lf 14027448521) (lf 90169483231246) (lf 14027448521) (lf 14027448521)) (node (lf 17249034487) (lf 9002803834970951778346) (lf 17249034487) (lf 17249034487))) (node (node (lf 3959676955) (lf 7379472327789397770256) (lf 3959676955) (lf 3959676955)) (node (lf 105565532897432) (lf 105561169952832) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272265) (lf 828760197903564820) (lf 15101272265) (lf 15101272265)) (node (lf 3178801) (lf 9002857882564526833714) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 7600959361861928157208) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744829) (lf 17180983304) (lf 141300197744829) (lf 141300197744829)) (node (lf 15906676901) (lf 13154844740) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940485) (lf 954870333990141982) (lf 9731940485) (lf 9731940485)) (node (lf 130304812884139) (lf 7822194198753371848744) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107132035209) (lf 6493992581253686394892) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846332147) (lf 1044936279626416164) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704425491) (lf 109964249628744) (lf 5704425491) (lf 5704425491)) (node (lf 1089973376620322978) (lf 837769594302578742) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632900) (lf 6936723447322287325198) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3252619) (lf 1153024870108856362) (lf 3252619) (lf 3252619))) (node (node (lf 14832607373) (lf 7379562399781945344016) (lf 14832607373) (lf 14832607373)) (node (lf 103916399648939) (lf 113257751363660) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728715) (lf 1153035863748902932) (lf 1728715) (lf 1728715)) (node (lf 3244351) (lf 107764488454212) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 9002893916859104002108) (lf 1138821)) (node (lf 352291) (lf 6715326495137909162008) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 15570985064) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 97867675353126) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 8264898036627138740254) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926681079912863791333380) (lf 1062950676256882696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282128667113555558440) (lf 114362363281476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124955787) (lf 954870334929666092) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879637135) (lf 864783495485456424) (lf 11879637135) (lf 11879637135)) (node (lf 100344827939109294114947140) (lf 9002803818478277361676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121147447) (lf 9003056033251550101540) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 7084234350616960499728) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578646) (lf 864793388137316410) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 581655) (lf 103364025614356) (lf 581655) (lf 581655)) (node (lf 3375385) (lf 1062950678941237296) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3473751) (lf 9002947964452679057476) (lf 1409359877)) (node (lf 1368103) (lf 6715389545532692463640) (lf 1368103) (lf 1368103)) (node (lf 106115691405495) (lf 140751649865788) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876163) (lf 114360618450986) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399556) (lf 864780748853870616) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055131685) (lf 7379535385880762466334) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 1153051256106614792) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 17181802604) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 1008913531129298998) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369129474381414440) (lf 7822239236948668891180) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 44535523156041) (lf 8707709956493916209164) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056435) (lf 1098979475289178150) (lf 2056435) (lf 2056435))) (node (node (lf 119307280490633) (lf 711647914015047696) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 927843785873408058) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 9002749779680795328532) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 9002947953457562779696) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 837753098675372056) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564855) (lf 93467615510536) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 12349489202) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 878301993499017246) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 900806794946347038) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614661) (lf 96766418878476) (lf 114912455614661) (lf 114912455614661)) (node (lf 17248919761) (lf 828759099465662500) (lf 17248919761) (lf 17248919761))) (node (node (lf 936845489248256140) (lf 900825489529700416) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751766673) (lf 1008900880974053420) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 97866064740366) (lf 15101206729) (lf 15101206729)) (node (lf 140754267586750) (lf 8707664936990316838954) (lf 140754267586750) (lf 140754267586750))) (node (node (lf 1532059) (lf 7084369458605781860368) (lf 1532059) (lf 1532059)) (node (lf 1531963) (lf 8265096213702441074752) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 846777894948012052) (lf 761931) (lf 761931)) (node (lf 3424565) (lf 1153051258925187122) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 954846689524023320) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115557171377) (lf 1153011673687425032) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074085041038983332) (lf 1507438) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774698310208405636) (lf 107212987891742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 7084369471799921393704) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 8707601870102859120652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224480056519836713138) (lf 140749837729828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268876947) (lf 113262784528460) (lf 10268876947) (lf 10268876947)) (node (lf 4094058533) (lf 7822284278442500816950) (lf 4094058533) (lf 4094058533)) (node (lf 119311307415701) (lf 6936768483318561112078) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 8707908131370195288106) (lf 3547567) (lf 3547567))) (node (node (lf 120958896783500) (lf 8265006115321614434320) (lf 120958896783500) (lf 120958896783500)) (node (lf 138001394393259) (lf 8265096221399022469198) (lf 138001394393259) (lf 138001394393259)) (node (lf 1663131) (lf 91270471270436) (lf 1663131) (lf 1663131)) (node (lf 3408193) (lf 1098992670636671056) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1153035866433257532) (lf 1138823)) (node (lf 1400995) (lf 711652309108768792) (lf 1400995) (lf 1400995)) (node (lf 106115557187757) (lf 950357388916310052) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401457348688) (lf 114360350015526) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92918464454789) (lf 878304191582781456) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736873683535806474) (lf 7084324430306089467934) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 117111478853765) (lf 7231970428395444469768) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241481) (lf 17181474884) (lf 15638241481) (lf 15638241481))) (node (node (lf 13892706439) (lf 107213927415852) (lf 13892706439) (lf 13892706439)) (node (lf 12819193999) (lf 8265042157312772997160) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114897932) (lf 1153019370537369612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880247) (lf 1153051257985663012) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 8264825971336519286800) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 864793391090106426) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777863) (lf 127553281785876) (lf 1777863) (lf 1777863)) (node (lf 3490073) (lf 7231970450385677025328) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 1153055660864077932) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 7822194189957278826520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575607) (lf 828739306377019400) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 17181261866) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 927848735823216664) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898341) (lf 8264979101420431556638) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120453701) (lf 6936615359831718608908) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315497005) (lf 6936723459416915230756) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090457605750792) (lf 864793393975787578) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879686313) (lf 7379535393577343860780) (lf 11879686313) (lf 11879686313)) (node (lf 44535523123217) (lf 1153029266142167052) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846250171) (lf 1153024869840420902) (lf 16846250171) (lf 16846250171))) (node (node (lf 972861642219094152) (lf 7379454313390888255504) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651826838) (lf 900825483691229248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 8707628896098669903892) (lf 8120967257) (lf 8120967257)) (node (lf 3309863) (lf 1153055656837546032) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 837753101628162072) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356260913) (lf 103363220307976) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564549) (lf 114361155321906) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797105876965343236) (lf 878304192522305566) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90671650296583557193433100) (lf 86869472280606) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 107761535320076) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248886961) (lf 1153018272636338212) (lf 17248886961) (lf 17248886961))) (node (node (lf 3422724115) (lf 927847081589604387) (lf 3422724115) (lf 3422724115)) (node (lf 12953460905) (lf 954857687056285740) (lf 12953460905) (lf 12953460905)) (node (lf 1008921229322158224) (lf 127552879132686) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105569) (lf 1062950678538584106) (lf 2105569) (lf 2105569))) (node (node (lf 12550627475) (lf 819734305072136208) (lf 12550627475) (lf 12550627475)) (node (lf 34638576115755) (lf 1008916274136842312) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 1098979474081218580) (lf 1007691) (lf 1007691)) (node (lf 3408183) (lf 1044938479991849020) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13745036271621) (lf 3449251) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318121808009) (lf 927825094175735832) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194305118384) (lf 828755799051681800) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927719) (lf 107764756545596) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789794827) (lf 864783498371137576) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884133) (lf 819747499211669544) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 6936723446222775697420) (lf 1663051) (lf 1663051)) (node (lf 991349) (lf 8707709969688055742500) (lf 991349) (lf 991349))) (node (node (lf 14295441557) (lf 954876383787122766) (lf 14295441557) (lf 14295441557)) (node (lf 7852154917) (lf 7822320307239519846454) (lf 7852154917) (lf 7852154917)) (node (lf 8117540287063797563540) (lf 140749837549582) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3293449) (lf 1153051258388316202) (lf 3293449) (lf 3293449))) (node (node (lf 10551960965571011592206) (lf 8265042144118633463824) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150620029098) (lf 950349691261059092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 12349374500) (lf 6510321749) (lf 6510321749)) (node (lf 3522881) (lf 140753059119208) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1153049060572987452) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 711652312061558808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105565801365676) (lf 950362886608748582) (lf 105565801365676) (lf 105565801365676)) (node (lf 140752589652184) (lf 134151559610406) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 110511187435657) (lf 1008913528579162128) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 6863008537417445982238) (lf 11611234443) (lf 11611234443)) (node (lf 1026930679425286276) (lf 846751504118808584) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 134154378182736) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 900819985864507427) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465417191566) (lf 7822347321140702724136) (lf 104465417191566) (lf 104465417191566)) (node (lf 100949364644900102929465358) (lf 1044936278015803404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1693419988264583272) (lf 1153014974235623462) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10330573011789929414664) (lf 6715326490739862650896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505339063) (lf 8265042167208377647162) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023635) (lf 17181081620) (lf 2023635) (lf 2023635)) (node (lf 3440927) (lf 846773494351364144) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 15503532199) (lf 7084369463003828371480) (lf 15503532199) (lf 15503532199)) (node (lf 12953575583) (lf 1152998479547695112) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 104465416306736) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 83570937061400) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 7600923336363444011038) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933166948361) (lf 6493920523659648335884) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833233580) (lf 828755800930730020) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059469) (lf 900827140340645946) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460905) (lf 7379562415175108132908) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395921) (lf 9003074034455920082956) (lf 53331750395921) (lf 53331750395921)) (node (lf 1711434936395464764) (lf 6567833617236861780010) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 972878684850651272) (lf 756683910288834576) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 900825486644019264) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901657) (lf 6936768486617095995412) (lf 8120901657) (lf 8120901657)) (node (lf 3244331) (lf 1062950679075455026) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 7822284261949826400280) (lf 57727112224777) (lf 57727112224777)) (node (lf 175926223028272) (lf 127552476479496) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 134152364916786) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270329483268) (lf 900827138461597726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915460059301) (lf 1008893186003435550) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668906181) (lf 9396142092) (lf 128107668906181) (lf 128107668906181)) (node (lf 129757943038128) (lf 9002812838871671652388) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12013756563) (lf 1008911880586788928) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 837769591349788726) (lf 3959873587) (lf 3959873587)) (node (lf 1990867) (lf 6272631653468280750094) (lf 1990867) (lf 1990867)) (node (lf 3162371) (lf 8560136020396645777450) (lf 3162371) (lf 3162371))) (node (node (lf 12684845197) (lf 7600896307069098344464) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 954873080219074632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810643) (lf 9002857866071852417044) (lf 1810643) (lf 1810643)) (node (lf 3391803) (lf 1098982775032021054) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447385737) (lf 6346436652957855711262) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231119024) (lf 6936768480020026228744) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577781927) (lf 12617367612) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 1008898686447255592) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709976289488486564) (lf 7822257249148155150376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053955576127045770) (lf 6936741460621285212172) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443654372) (lf 1153025969217847332) (lf 16443654372) (lf 16443654372))) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 7852236821) (lf 1008906378532192310) (lf 7852236821) (lf 7852236821)) (node (lf 729171) (lf 7674728318260832927758) (lf 729171) (lf 729171)) (node (lf 3244301) (lf 8707664940288851722288) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572064459407374) (lf 79172890886160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 14161412144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761941) (lf 114360215797796) (lf 761941) (lf 761941)) (node (lf 3227973) (lf 140753864425588) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 8560172059089269456956) (lf 90119)) (node (lf 855771350710796430) (lf 1008885489422041104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094124077) (lf 14161510460) (lf 4094124077) (lf 4094124077)) (node (lf 794719) (lf 17181212708) (lf 794719) (lf 794719))) (node (node (lf 84122371432583) (lf 3441021) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034123428) (lf 756691603917439006) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 1153018270757289992) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 127556100358206) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 878307491996762156) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879669927) (lf 7600923341861002149928) (lf 11879669927) (lf 11879669927)) (node (lf 59928820162573) (lf 7231916387398939181068) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023543) (lf 936838889829171236) (lf 2023543) (lf 2023543))) (node (node (lf 10671562903) (lf 6198790635077291409424) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 954863184614424630) (lf 1499191) (lf 1499191)) (node (lf 974931) (lf 96766955749396) (lf 974931) (lf 974931)) (node (lf 3457297) (lf 882806693846089776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 1153055657642852412) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 7822176175558769311768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 1044951124644003900) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 103365502009386) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 819744752580083736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15771984011) (lf 8264961087021922041886) (lf 15771984011) (lf 15771984011)) (node (lf 13893181639) (lf 8560226073697495678984) (lf 13893181639) (lf 13893181639)) (node (lf 16846266603) (lf 17181769832) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398543) (lf 954863187500105782) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941055115281) (lf 6863008545114027376684) (lf 26941055115281) (lf 26941055115281)) (node (lf 114363102445710) (lf 7231970430594467725324) (lf 114363102445710) (lf 114363102445710)) (node (lf 1007731) (lf 846777896155971622) (lf 1007731) (lf 1007731))) (node (node (lf 84122774184073) (lf 7600770206279531741200) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418983) (lf 102262635069498) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004269683425430) (lf 6936714443421567451156) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195173) (lf 8707746005082144538672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 819738703118647320) (lf 15503515783) (lf 15503515783)) (node (lf 1564859) (lf 1153002877594271752) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 11812061232) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 774708756708950046) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 7600959365160463040542) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135754527523827993837576) (lf 90169349013516) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17248919785) (lf 9002776810074652622884) (lf 17248919785) (lf 17248919785))) (node (node (lf 792713258540826760) (lf 1008913531397734458) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450129) (lf 864785694508711980) (lf 1450129) (lf 1450129)) (node (lf 114912858284177) (lf 91268994875406) (lf 114912858284177) (lf 114912858284177)) (node (lf 17249034431) (lf 1153018273038991402) (lf 17249034431) (lf 17249034431))) (node (node (lf 1302683) (lf 8264916043329066860560) (lf 1302683) (lf 1302683)) (node (lf 101717040758936) (lf 7822347334334842257472) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272217) (lf 6936777493816350752788) (lf 15101272217) (lf 15101272217)) (node (lf 3211569) (lf 1153024870645727282) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 7822320290746845429784) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691389105) (lf 6936714436824497684488) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443547845) (lf 13960151120) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 1008895937332641822) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 8264916056523206393896) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906121) (lf 828752500785184780) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443662515) (lf 1062950678135930916) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704458261) (lf 927851487487967304) (lf 5704458261) (lf 5704458261)) (node (lf 1089971177395601554) (lf 7379562420672666271798) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 828755799454334990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3293443) (lf 8707718980185845383210) (lf 3293443) (lf 3293443))) (node (node (lf 103364428988556) (lf 864770298393133072) (lf 103364428988556) (lf 103364428988556)) (node (lf 103916399648923) (lf 1008922871206674508) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056403) (lf 9003056024455457079316) (lf 2056403) (lf 2056403)) (node (lf 3277119) (lf 1098986073566904388) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1153029269363392572) (lf 1204357)) (node (lf 417827) (lf 6862900447727854010392) (lf 417827) (lf 417827)) (node (lf 532541) (lf 15839420524) (lf 532541) (lf 532541)) (node (lf 12986944728738600517712) (lf 12349390886) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 878285499884830736) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 756691606870229022) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115941660810297348) (lf 1098979473275912200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751456828358694338600) (lf 127556503011396) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13892706443) (lf 1008900885470511148) (lf 13892706443) (lf 13892706443)) (node (lf 12819243151) (lf 900812289551695912) (lf 12819243151) (lf 12819243151)) (node (lf 100344237589254090412032012) (lf 1153018271025725452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986896951) (lf 1153049058962374692) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159251) (lf 684626313297985552) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 7600923351756606799930) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974871) (lf 104463537258516) (lf 974871) (lf 974871)) (node (lf 3408153) (lf 1098979475960266800) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 1153051260133146692) (lf 2483101701)) (node (lf 10846928731713944436742) (lf 6862963498122637312024) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575611) (lf 1099008065611399276) (lf 12953575611) (lf 12953575611)) (node (lf 1876131) (lf 127554758180906) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 878307490654584856) (lf 1138699) (lf 1138699)) (node (lf 33538393350187) (lf 837756397210255390) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 1153055654153191432) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 2097262) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 100066497855542) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369121227708629008) (lf 8264961094718503436332) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53331750412365) (lf 9002857861673805905932) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056427) (lf 140749837746214) (lf 2056427) (lf 2056427))) (node (node (lf 119309428007061) (lf 6715371526736136437776) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 8265096210403906191418) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1153011674492731412) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 8707908134668730171440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 7600896311467144855576) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 96766150443016) (lf 12819292319) (lf 12819292319)) (node (lf 7852630117) (lf 103366038880306) (lf 7852630117) (lf 7852630117))) (node (node (lf 42332338626571) (lf 837756396002107422) (lf 42332338626571) (lf 42332338626571)) (node (lf 59927477723173) (lf 927828389892030494) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147973) (lf 97865930522636) (lf 128106595147973) (lf 128106595147973)) (node (lf 17248919729) (lf 6936768495413189017636) (lf 17248919729) (lf 17248919729))) (node (node (lf 936845489248256136) (lf 900827140743299136) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953460909) (lf 7822347323339725979692) (lf 12953460909) (lf 12953460909)) (node (lf 123709085524113) (lf 12349194254) (lf 123709085524113) (lf 123709085524113)) (node (lf 17181917374) (lf 846777896424407082) (lf 17181917374) (lf 17181917374))) (node (node (lf 10671579283) (lf 7379517363785671557136) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399027) (lf 954868682172563520) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 882806691967041556) (lf 1007709) (lf 1007709)) (node (lf 3506485) (lf 1153055656971763762) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 1008889885857775640) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197728441) (lf 828753600028393480) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 16376070260) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 774711505823563816) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 819747496258879528) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262138234951729288) (lf 9002749775282748817420) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2007157) (lf 7010609514903689986084) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 116561319460940) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094058517) (lf 8265006136212335362102) (lf 4094058517) (lf 4094058517)) (node (lf 134704738771093) (lf 1153018271159943182) (lf 134704738771093) (lf 134704738771093)) (node (lf 3178761) (lf 1153049059365027882) (lf 3178761) (lf 3178761))) (node (node (lf 990895282450497676) (lf 864770301345923088) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911276715) (lf 954876378753957966) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 93469494558756) (lf 2056347) (lf 2056347)) (node (lf 3440961) (lf 140751448506448) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 8707908141265799938108) (lf 1204359)) (node (lf 1466531) (lf 7600770210677578252312) (lf 1466531) (lf 1466531)) (node (lf 12953559227) (lf 116010826104868) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457315920) (lf 127554489745446) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110510650499205) (lf 878307490117713936) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884532266470469812234) (lf 7822194193255813709854) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377182341) (lf 7674692286165279014920) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241449) (lf 127557308317776) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892837519) (lf 837769597188259894) (lf 13892837519) (lf 13892837519)) (node (lf 12819161231) (lf 900812292504485928) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 846777894411141132) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 1153055656032239652) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 684626316250775568) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 900822185156345914) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 129752305074196) (lf 2023641) (lf 2023641)) (node (lf 3522841) (lf 7674692308155511570480) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 8264916047727113371672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691372703) (lf 6936606350433440595976) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892515) (lf 97868346441776) (lf 1892515) (lf 1892515))) (node (node (lf 5033287691) (lf 954870333587488792) (lf 5033287691) (lf 5033287691)) (node (lf 24741897609229) (lf 837756400163045406) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 1152999579327774732) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 1153012775078117412) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389090457605734408) (lf 864793387533336634) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460909) (lf 7822257251347178405932) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412305) (lf 9002947933666353479692) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852630077) (lf 1153029267886997542) (lf 7852630077) (lf 7852630077))) (node (node (lf 972878684850667668) (lf 7600815242275805528080) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653868811560468630) (lf 7600959383852160712768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 1153014973027663892) (lf 6510288921) (lf 6510288921)) (node (lf 3326247) (lf 846777896961278002) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 7379562404179991855128) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047702576) (lf 104462731952136) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 127555295051826) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 864780749256523806) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 8265069173412979130398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311039013061) (lf 114358605185036) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638077617) (lf 828760198977306660) (lf 15638077617) (lf 15638077617))) (node (node (lf 10134659219) (lf 927848738507571264) (lf 10134659219) (lf 10134659219)) (node (lf 11879653521) (lf 1008900882584829996) (lf 11879653521) (lf 11879653521)) (node (lf 696403) (lf 129751902421006) (lf 696403) (lf 696403)) (node (lf 2105537) (lf 1098979475557613610) (lf 2105537) (lf 2105537))) (node (node (lf 12550627467) (lf 7084387473004291375120) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 109959216463944) (lf 67623924949035) (lf 67623924949035)) (node (lf 614427) (lf 140749837598740) (lf 614427) (lf 614427)) (node (lf 3424567) (lf 1062952878501363772) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666164741) (lf 3473785) (lf 22541666164741) (lf 22541666164741)) (node (lf 128104984289445) (lf 8265096191712208519192) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595545776) (lf 6936741458422261956616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 114361826410556) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961593089371192508422) (lf 878307491728326696) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 7084387486198430908456) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1153012773467504652) (lf 5302231115) (lf 5302231115)) (node (lf 8121131093) (lf 846766897281597476) (lf 8121131093) (lf 8121131093))) (node (node (lf 117108257235077) (lf 1008919579315667022) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852154901) (lf 8265042165009354391606) (lf 7852154901) (lf 7852154901)) (node (lf 9003002018649834406036) (lf 7674692289463813898254) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 1153055656434892842) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399830) (lf 900799098364952592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029082) (lf 1062965520469164052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 103365099356196) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 129754721009772) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1062952873535307836) (lf 1335435)) (node (lf 95119098552453) (lf 6346436649659320827928) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 950362887279837232) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 17181229094) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110512261177481) (lf 89619862323216) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 7084369466302363254814) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 1153024867827154952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 17181573200) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 900819991971561526) (lf 26939175854093) (lf 26939175854093)) (node (lf 104465417158798) (lf 8265069178910537269288) (lf 104465417158798) (lf 104465417158798)) (node (lf 114912858300559) (lf 1062950676525318156) (lf 114912858300559) (lf 114912858300559)) (node (lf 1693419988264583256) (lf 828759099599880230) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056275853262868) (lf 6862900443329807499280) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717107859607) (lf 900822188109135930) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 6272631656766815633428) (lf 1728663) (lf 1728663)) (node (lf 3473695) (lf 9002857881465015205936) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 7379517368183718068248) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819325111) (lf 78074452492296) (lf 12819325111) (lf 12819325111)) (node (lf 1990851) (lf 107763951239216) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 89620399194136) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 7822284265248361283614) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 828743704692031500) (lf 57729259970569) (lf 57729259970569)) (node (lf 201218077835366) (lf 6936741473815424745508) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 114908697059465) (lf 927848738104918074) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879653521) (lf 864785691555921964) (lf 11879653521) (lf 11879653521)) (node (lf 53331750363153) (lf 1153051256375050252) (lf 53331750363153) (lf 53331750363153)) (node (lf 1711434935858593852) (lf 828759099868315690) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 1269787) (lf 6715389541134645952528) (lf 1269787) (lf 1269787)) (node (lf 106115288604825) (lf 927847081589702720) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272277) (lf 8707655917696434176020) (lf 15101272277) (lf 15101272277)) (node (lf 3309867) (lf 1098979476094484530) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 8265006119719660945432) (lf 57727649128457) (lf 57727649128457)) (node (lf 175926223011888) (lf 129751499767816) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638241445) (lf 17181327410) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731940491) (lf 107212987531294) (lf 9731940491) (lf 9731940491)) (node (lf 95119232770189) (lf 6715389554328785485864) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 134149814779916) (lf 119310502109321) (lf 119310502109321)) (node (lf 140753059315888) (lf 1153019372147982372) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 7748434236364146507923) (lf 1008913531800387648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619585683) (lf 7600896327959819272246) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728659) (lf 828752500919402510) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 8707709972986590625834) (lf 3187075) (lf 3187075))) (node (node (lf 12684796045) (lf 7822257235954015617040) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550600218) (lf 1008916275747618888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 1153024868632461332) (lf 1810635) (lf 1810635)) (node (lf 3440955) (lf 140750240546878) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222793) (lf 6715371534432717832222) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620096901296) (lf 7231916385199915925512) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15503777959) (lf 134153036005436) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 1008913530189774888) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 8264979106917989695528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 8707628891700623392780) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443654356) (lf 7674728330355460833316) (lf 16443654356) (lf 16443654356))) (node (node (lf 2080579607) (lf 116559172272212) (lf 2080579607) (lf 2080579607)) (node (lf 7852040213) (lf 100063611813942) (lf 7852040213) (lf 7852040213)) (node (lf 729159) (lf 1153055654555844622) (lf 729159) (lf 729159)) (node (lf 3293453) (lf 9002812845468741419056) (lf 3293453) (lf 3293453))) (node (node (lf 87421510402190) (lf 7822347307946563190800) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548349) (lf 14161428530) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 127554355527716) (lf 761933) (lf 761933)) (node (lf 3293509) (lf 8707718990081450033212) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 8707746011679214305340) (lf 77978150488493595035746308)) (node (lf 303139) (lf 6198817661073102192664) (lf 303139) (lf 303139)) (node (lf 499771) (lf 13154017348) (lf 499771) (lf 499771)) (node (lf 778319) (lf 93469628776486) (lf 778319) (lf 778319))) (node (node (lf 92918464454791) (lf 3506557) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 7600815249972386922526) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1613893) (lf 846777894142705672) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 134153170223166) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13892722831) (lf 927848737165393964) (lf 13892722831) (lf 13892722831)) (node (lf 12819243179) (lf 7822284270745919422504) (lf 12819243179) (lf 12819243179)) (node (lf 59929625468997) (lf 8560081960708442816524) (lf 59929625468997) (lf 59929625468997)) (node (lf 8121147507) (lf 1153035864822644772) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 6346364587667236257808) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 1008906380142968886) (lf 34638307680295) (lf 34638307680295)) (node (lf 679959) (lf 97866467393556) (lf 679959) (lf 679959)) (node (lf 3522833) (lf 936849889374634032) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1153055657777070142) (lf 1089541)) (node (lf 1026913085091496068) (lf 8264898033328603856920) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11732417495893935570974) (lf 116011094097980) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1925349) (lf 104465013653546) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 837759151089598488) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 819742001653530654) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503794375) (lf 9002947931467330224136) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 15838593132) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 954870335600754742) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 7084369473998944649260) (lf 35737416605713) (lf 35737416605713)) (node (lf 113813011087502) (lf 7674692288364302270476) (lf 113813011087502) (lf 113813011087502)) (node (lf 1007723) (lf 1044936279760633894) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462601) (lf 7822131135164449013776) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 7822347331036307374138) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 8560027921910960783380) (lf 1777753) (lf 1777753)) (node (lf 3227941) (lf 1153029268558086192) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 7084387477402337886232) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819325087) (lf 90169080578056) (lf 12819325087) (lf 12819325087)) (node (lf 7852597349) (lf 134152230699056) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 774706001822973982) (lf 13624500363) (lf 13624500363)) (node (lf 59927477755949) (lf 7822320294045380313118) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877768) (lf 91268860657676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709713) (lf 1153014974101405732) (lf 15906709713) (lf 15906709713))) (node (node (lf 936828446616682632) (lf 102265521111098) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318390276241) (lf 7822320301741961707564) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101206735) (lf 93468018163726) (lf 15101206735) (lf 15101206735)) (node (lf 17249001663) (lf 828760199379959850) (lf 17249001663) (lf 17249001663))) (node (node (lf 1269907) (lf 774698308798349328) (lf 1269907) (lf 1269907)) (node (lf 864792845495894168) (lf 8265069192104676802624) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564270233) (lf 9002812830075578630164) (lf 14564270233) (lf 14564270233)) (node (lf 3244337) (lf 8707718984583891894322) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 101716705222823) (lf 900803496411463704) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197744825) (lf 7231862342004387381256) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 15570763880) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611021453) (lf 1008913529518686238) (lf 11611021453) (lf 11611021453)) (node (lf 103915728511141) (lf 774711502937882664) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 6936714439023520940044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577880243) (lf 101166076510244) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704425477) (lf 1008916280780783688) (lf 5704425477) (lf 5704425477)) (node (lf 1089973376418857106) (lf 864791189114060854) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632852) (lf 6936741461720796839950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326211) (lf 1153029268155433002) (lf 3326211) (lf 3326211))) (node (node (lf 120956615032972) (lf 7600923328666862616592) (lf 120956615032972) (lf 120956615032972)) (node (lf 138001394393267) (lf 116556286296140) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728667) (lf 1153049057888632852) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 140750643200068) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 8560226102284798001212) (lf 1335429)) (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 2097363) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 103365233573926) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111943) (lf 878288798419763216) (lf 110512261111943) (lf 110512261111943)) (node (lf 1400875) (lf 6715389548831227346974) (lf 1400875) (lf 1400875)) (node (lf 97926681115943859833552900) (lf 140749837500424) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257865) (lf 129755526299716) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480967) (lf 1008913530458210348) (lf 10671480967) (lf 10671480967)) (node (lf 12819194023) (lf 7600959370658021179432) (lf 12819194023) (lf 12819194023)) (node (lf 100344827885064449117683724) (lf 828760197366693900) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986798647) (lf 1062939679395774500) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671546503) (lf 7600743184681767469072) (lf 10671546503) (lf 10671546503)) (node (lf 11437512784544503480342) (lf 7822284280641524072506) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038938879508502) (lf 107762072190996) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3424537) (lf 140749837828144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 1153055658985029712) (lf 4630585349)) (node (lf 10847144912192706764834) (lf 7084324427007554584600) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691405471) (lf 76974940848136) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925351) (lf 129753781469226) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 900809545872900120) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 7600896314765679738910) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 78074720927756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742797) (lf 17181868148) (lf 7315742797) (lf 7315742797))) (node (node (lf 10035389073414974177288) (lf 107214598504502) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369129474381414416) (lf 819749698234925100) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535523155985) (lf 1153024868095590412) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056379) (lf 7231970444888118886438) (lf 2056379) (lf 2056379))) (node (node (lf 119309428007049) (lf 6862945479326081286160) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 954865383637680186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 6494019607249497178132) (lf 5973385241) (lf 5973385241)) (node (lf 3227943) (lf 9003074054247129382960) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 7822257240352062128152) (lf 57727112241189) (lf 57727112241189)) (node (lf 1564831) (lf 97865662087176) (lf 1564831) (lf 1564831)) (node (lf 7315693637) (lf 104465550524466) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217707533) (lf 837759151492251678) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 954849988058906654) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 12349177868) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906513073) (lf 8707655926492527198244) (lf 15906513073) (lf 15906513073))) (node (node (lf 936845489248239752) (lf 105564055633984) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879686289) (lf 8265069181109560524844) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 103363622961166) (lf 14027399313) (lf 14027399313)) (node (lf 17181884606) (lf 882806693443436586) (lf 17181884606) (lf 17181884606))) (node (node (lf 10671579275) (lf 7822239221555506102288) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399019) (lf 1008911877701107776) (lf 34638710399019) (lf 34638710399019)) (node (lf 761883) (lf 936849887495585812) (lf 761883) (lf 761883)) (node (lf 3522869) (lf 855787295641944124) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13745036271623) (lf 3408249) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402121) (lf 83570937397272) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728433) (lf 6936723444023752441864) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449944167) (lf 2097336) (lf 7449944167) (lf 7449944167))) (node (node (lf 43431850270731) (lf 878296496611885096) (lf 43431850270731) (lf 43431850270731)) (node (lf 130304812916909) (lf 7822239234749645635624) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769480) (lf 1153011673955860492) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121131123) (lf 7674692301558441803812) (lf 8121131123) (lf 8121131123))) (node (node (lf 14295408787) (lf 123158389325900) (lf 14295408787) (lf 14295408787)) (node (lf 7852236851) (lf 864791192066850870) (lf 7852236851) (lf 7852236851)) (node (lf 134704470204565) (lf 846777894545358862) (lf 134704470204565) (lf 134704470204565)) (node (lf 3211529) (lf 1062942977930657834) (lf 3211529) (lf 3211529))) (node (node (lf 120958896734348) (lf 7600959357463881646096) (lf 120958896734348) (lf 120958896734348)) (node (lf 138001260109995) (lf 1008922872817385556) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126020867216195738) (lf 96768029491236) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3473729) (lf 1062977067757174888) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3539279) (lf 1044938475025793084) (lf 1335431)) (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 950362886474530852) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214430691536) (lf 129753513033766) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 92919001325701) (lf 107212048007184) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736881380117200906) (lf 8264916051025648255006) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1026937276696404162) (lf 8560136001704948105224) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638012073) (lf 129756331606096) (lf 15638012073) (lf 15638012073))) (node (node (lf 7600770206283894702214) (lf 878304194132918326) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 104465417191590) (lf 927833887450169384) (lf 104465417191590) (lf 104465417191590)) (node (lf 61028331806735) (lf 882806691430170636) (lf 61028331806735) (lf 61028331806735)) (node (lf 2023607) (lf 6567806593440074252326) (lf 2023607) (lf 2023607))) (node (node (lf 13745439023113) (lf 6198817656675055681552) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669491) (lf 7600959380553625829434) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777815) (lf 9933013012) (lf 1777815) (lf 1777815)) (node (lf 3359007) (lf 8560136023695180660784) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 12282306727) (lf 774702706844860440) (lf 12282306727) (lf 12282306727)) (node (lf 12953575607) (lf 8707493781512778776584) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 12349472816) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 7379562407478526738462) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 81373255860236) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726061) (lf 6494019616045590200356) (lf 15906726061) (lf 15906726061))) (node (node (lf 79724190736521) (lf 878307492936286266) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 8264979109117012951084) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 8707908114877520871436) (lf 53331750395977) (lf 53331750395977)) (node (lf 1711434936395595868) (lf 1153049059096592422) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7969822186296669536392) (lf 7822176171160722800656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 7822320312737077985344) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901705) (lf 6567833605142233874452) (lf 8120901705) (lf 8120901705)) (node (lf 3162411) (lf 882806693980307506) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 864774696439644184) (lf 26940786647049) (lf 26940786647049)) (node (lf 175926223028284) (lf 107761266884616) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906709733) (lf 129754318340146) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270329483274) (lf 878307491057238046) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 103915728511147) (lf 8265096195010743402526) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107132035269) (lf 127552744914956) (lf 128107132035269) (lf 128107132035269)) (node (lf 17248690353) (lf 6936777502612443775012) (lf 17248690353) (lf 17248690353))) (node (node (lf 12013707411) (lf 954868685058244672) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 7084387493895012302902) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 134149948997646) (lf 1745107) (lf 1745107)) (node (lf 17248821441) (lf 140749837778986) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403094669) (lf 7379535378184181071888) (lf 10403094669) (lf 10403094669)) (node (lf 94902964506261946789871642) (lf 8265069196502723313736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007643) (lf 8560136008302017871892) (lf 1007643) (lf 1007643)) (node (lf 3506487) (lf 1098981675520393276) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168319113) (lf 954846691940007960) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151800) (lf 1153014972222357512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 127555966140476) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365067) (lf 92369916100648) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884109) (lf 7379535391378320605224) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772278987) (lf 6494019602851450667020) (lf 15772278987) (lf 15772278987)) (node (lf 958549) (lf 9002857874867945439268) (lf 958549) (lf 958549))) (node (node (lf 14295408773) (lf 113262784872526) (lf 14295408773) (lf 14295408773)) (node (lf 4093943829) (lf 900819989085880374) (lf 4093943829) (lf 4093943829)) (node (lf 9002984002601856041108) (lf 8707709957593427836942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178765) (lf 828760199782613040) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777399822) (lf 954842291477512208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150619963546) (lf 14161313828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794717) (lf 104464611000356) (lf 794717) (lf 794717)) (node (lf 3178821) (lf 1099008063799459948) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 9003074060844199149628) (lf 1597579)) (node (lf 125905692598437) (lf 6862945483724127797272) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 116010826219570) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589619408) (lf 96768432144426) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 110512261243017) (lf 107212048367632) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431499) (lf 7379517371482252951582) (lf 102815948431499) (lf 102815948431499)) (node (lf 1026937276495052932) (lf 8560172030501967134728) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 129757942218856) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361898509) (lf 900819985864613942) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465014505614) (lf 8265096200508301541416) (lf 104465014505614) (lf 104465014505614)) (node (lf 114363102478534) (lf 101164465897484) (lf 114363102478534) (lf 114363102478534)) (node (lf 1693419988264484952) (lf 6936768496512700645414) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10330573011789929414664) (lf 7084261372214724771856) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802102669479) (lf 927843783054819386) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 6493992585651732906004) (lf 2023623) (lf 2023623)) (node (lf 3490079) (lf 1153024870511509552) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 819738700165857304) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309471) (lf 1152999579059339272) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990819) (lf 114361021104176) (lf 1990819) (lf 1990819))) (node (node (lf 10403045515) (lf 83570937323544) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 8265006123018195828766) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729796874249) (lf 6936642381429482881036) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648378493627318350) (lf 7674611236765148987428) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 97316510998665) (lf 954865386523361338) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450153) (lf 7600923344060025405484) (lf 1450153) (lf 1450153)) (node (lf 12396576851988690042896) (lf 1153055654421626892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14020074998952721350716) (lf 6936768498711723900970) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2080595987) (lf 6862963493724590800912) (lf 2080595987) (lf 2080595987)) (node (lf 864792845495894168) (lf 954868679756578880) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564368585) (lf 9002803822876323872788) (lf 14564368585) (lf 14564368585)) (node (lf 3326251) (lf 140749837844530) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 864774699392434200) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421881) (lf 9127706632) (lf 106115691421881) (lf 106115691421881)) (node (lf 16443613413) (lf 12617973820) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 927848736225869854) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 6862963506918730334248) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 17181016076) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153051262549885104) (lf 846777896021753892) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1220629) (lf 105564055994432) (lf 1220629) (lf 1220629)) (node (lf 133603213631667) (lf 7822257256844736544822) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 6936714440123032567822) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 846770195816480810) (lf 3195139) (lf 3195139))) (node (node (lf 14832279693) (lf 8264979093723850162192) (lf 14832279693) (lf 14832279693)) (node (lf 105016045559987) (lf 954876376337989708) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056413) (lf 1153025968144105492) (lf 2056413) (lf 2056413)) (node (lf 3506491) (lf 936856486981271620) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521225897) (lf 6862945487022662680606) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 8560081958509419560968) (lf 565315) (lf 565315)) (node (lf 1108013067185733798) (lf 17181409340) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 9731956871) (lf 864785690750451747) (lf 9731956871) (lf 9731956871)) (node (lf 8707709976289488486540) (lf 837761897721184296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 1153014972490792972) (lf 59928551710789) (lf 59928551710789)) (node (lf 134706416615636) (lf 8560172045895129923620) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3691192343) (lf 116561319755860) (lf 3691192343) (lf 3691192343)) (node (lf 1387172460931465252) (lf 7822347328837284118582) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 974937) (lf 90169885884436) (lf 974937) (lf 974937)) (node (lf 3326221) (lf 1153019372953288752) (lf 3326221) (lf 3326221))) (node (node (lf 104464276209814) (lf 8265069165716397735952) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362575931) (lf 1728696) (lf 4362575931) (lf 4362575931)) (node (lf 15101305045) (lf 129753378816036) (lf 15101305045) (lf 15101305045)) (node (lf 3342661) (lf 9002866895261339729980) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40fa8e3c07903414716379871ca09f1c2c82751c38aa218728e0c1271c9146fe8cd918d8b4646328add07d22b546f6215841508e510d60e28434a2b710f41fa83f706be456a8ddc53d00f231628dcc0b9004946de0c88449208146d60848024a367152429251b180f2066a8d7c1cd0049414e2179052a2ef1fa43f8888b10821e5c41f917703e946b68ab817d108607d43d0c7f50f4146ae1bc8edc8fab21cc3ea51a99076469e439878ea34b18048c45129a25207d28b0d16108ad468e44188810e7946868ce919f8fd21fc444588410f2e20fc0fa85cf0c2146762068456a337110c82951238886448a8ccc5ed0e950fce0bf842507e5465e21d9040a2d745ac3cb43f38b6a18140e183f303e94656396872b0c81464e2ad872b0dd5464630285370c1d1e7e3cf916108b1463e22583aea31b1cbc2238750a3171bdc89d51898aae15d28bec40322f9461e0c09144a30b064482051838aae15c28c0c841107d45fe0ab836087e70fcc0ce517d888a2b7a8bdc17d228902ae227874e815302a400480aaa2f31cbc20d51778b0218428bac4450ea145ce0af817315c615542d48566a2e305942b3516f8e52100c39d5141881a45028b6c1b9016e01648a8516b911620da21ac435032207fa8b4c4070e75420e0c79082839f073c07b81fca27316bc2aa9138a2cf410c8b2c45722c720fc8b0c8410fe1457e0e8905307ea062c0c88364a2bb05cc0f4515b854619028acc43f0322414a8abc5b50c21455644587e908ad454e0e187290c1206041ad842507b61f6c441879903e945460b8816b0049453e25284eea29b41b439d514b910622028a4c5af0aaa17ec0b29138a27716bc2aa85f32275451e8388566a28b182421081c303e944ee0b2913a87030d6c1c0514390462104443873a900720744418802a2831cec8369042a27f0d6c1ed481f90e6207a89ec5550b5244ee2b39071208544e62b3819d226f2074441878ca26b06140da51338e761844836d06d110144c621184570c121fa43f5888b11061e5c44090470bae1cea897c8410f3d44b638e912b907e210443b512988ae449e3cb888b0fd144962118e60a2470614829421b8076086a890c5bf0c0615ca88fc5bb03411eae04087ab10f61db233ec67d0cf6169288ec72f0e2e1d2a034c2110cfa01a288dc6370c76056c1b3511990ee445e4208792a0ff196c83f8698a22b084c05d82e1054d444e10383d3056e0a42888c6a901760b9415350dda1ba1e92887c65f0d7543ce06285ee874b085437383a521e6091a3dbc2150f6d443633286faa2171a8c885406180c21692885c0b3052544260bc860303d5123e23f8509091d441e85e87a2a20b08543728364a207085437483648ffb20d43fe5101a1b61e8a87fc2150c520d9287ec65f0df543ee16c82a6a1f312a401250f788fe158424650f5842a00541b250f3802a0da2878c659219d43be2df85a480d301a4123507b809a41ea0eac6e506c5074e0ea81d3004943b625890c2a1d7197411450e9911621b23adc75b000d1d7e3af8006a1cf19bc34450e588fe194c2b0848ea073083c81c479583421dae3b58794844f083c32e8226a1c7198c870c20f044d127e240849ea1bf01a42d24221841e011c17882208ebb1a84105875c8ef31de486ec87d0f89216e3338223841e088a3aec0b10a121d723dbc15721651d7635a88550eba1edc14947698ed2216a86dc87b0f551ebe107804f0cd2089a3b1c7630f5d0a463508290a1b31a9435385eea1af07842f750d586561eac43d87c2a1a7064c1d950d18f860cb2867c6e50df543363d687b990fa1ee2865c1cb07e9432633390c7841e431a114c20f0451431e0238228a18b42f43bb50c38902013c334849aa18312040278669093908be104822ea17f083c32e8222a17b21ec3db50bba0ea07b242cc8590efb20d43be50b98b7e42de3018574a16b1dec3fdc86b0ff542ce3728366a16302c415e80d8a15f09c4856c20f044142ae107804f0cd208923d3c86b0f4d42a635580c7054d429e0ab86e507c60d9a852c77701b121263b188490c45428e2ff85bd0c31428610580570461427e4458796a13b1b9437f509b842a071c0e583669baf1bdc5014da79bae369c1bd8ef098870de41be8c429baf0de41be8dd6a13301543388230a12f085483a802502ae079a84ac1c92127031c2f750918dca423e32c86f8a11b116c845c87110e61fb2844c34f01ce052a843c869100d42162e1854d0c31420e07e9081838a07f283fc4db099a169283ec7330e621902278c1cf004913ae278859309d541ee240856f0cca127a83cc20f0cd208a283bc5c7036d41d60e381c9004941ce2e381b8a0e320e4837c883103941b64418838a0d713d428650699bf209c471e5067998a09c46654289841e084414450658b4a1d0c2f75063894a1492830c72f0e99417e38b905d8e5e1d4282dc72f0dd20d9a82cc1a107e71e5c445878a83771aac2f741b18376165c0d843e987d2031415343f187e617b41f850578cde1a8c35f505587fe115a829c1d103fd414620f904f86b60e2a826c59f0b2a412e04f84eca09316ec38e5047884640fa822c1b3036a02641e050438c0a16a42f98610a08307140ff503f830207d281ec5f50c0a14ec306c5b50c1902e605c80bd0bdd40ee31d86272073012c114503782ae0d9281ac2070435) (ReplayFast.packedGroup 6 0x1dc12d857313822cf4855854f1dc213bc2969212903b15542fb85b5208620e441f883b11062104439881d10ee1e3c90b5171903a45c290bc6f10ac61c7439084870b1a1a040d0806d00ee48dc275457182ca485a262c1d5145e2d145a18b3b0d0a15c45a08603098948fe30180e302ee079a91ec60303d207ac0bb816f247148ee34284c48ae32cec5a28a2f03aa15c4821523981ba0092916c4a50b49455e1be8ede8fb71f6c3cc416d836a06e40b688ec900f121c2744793901e221a3c8c60522ae15c641f883b108221cc43b878f242913162ab807d0b7648b42c6858903421e443c988691082201c43b84c50e42121c376857081fb03dc07e8024a46f153c4e052158b7601f43429214a46b181430852338a9e026c0d985a109dd48ae2d9922aa4631c2c38e522f8d0a1c82916c5570b761a14916871f0b1621d443b88691082201c3c984c50332121c0af8572a45b16ec03e86850342446438f522b91021cea914c60902fa07d2845d08b08a9489e8d381a0a44b057c8c4480590e62012911d1a90331270e03e89c2a42b48540d05221830a026c0d9521f8206053290ec44b0ea1486e385871ea433045483145658aaa159290bc6f5227145ce3049172a42b163438f5213894a2cfa3b2c007106a1d928d6c609235948460be819ca41f092c71b520d8136153c0a6520b81960522904c0770341481e29d8b3ca40b1c1438585a503122c9a901c1b1240306cc0c483c0a3ff129428f51fd89d247ee2d081b29047421c3c8480f9082208a3c3c7f50f0d068e445880e8333068c2c08198a3f31a142db807b094614cc26351f7908647d63f9845ca3df3a242298e7ea3db150c83151298c1244a2440c71d075b0eb44405127884205f422b91272289477e82a8ae323bb452c3f551d9881a3e028e8c6f322eb16ec8f6512d83222b9e0e8820495cb1c5c50ec44120b915d620187290de644ca215c5b320861bd489641d583aa2b9c2ba842b0c021bcc50e87570e2e1d2c30d8eaf0e5616f437e43ad910621ba1d5c3ab0b460eb256fc17d227110ae5738ae50c0a16cc2158adf0bee18448b6c83911062204571c7290de645a253dc17322d928762ba843303a910ae2ba81d5086a29ec2158a1d02fa2b9457385b30c0a17dc308883b10e61e3c20a81cb033a057c0b281e90c062b8a215c57515ce10540ea842b077245d48aa860306be2b8c37e86f11cd945d62ba8415039607a48ec8ae4a2db06242e081b4a2ab177c2f083f4a23b15543788566a07f45548a2479781fe05322bad16d14f61e5c50e817d15ce15d481f85bd15c6417e3789148a07f15d481f91d295c3110488e47978aea40fc2e291d28aeb40fc57081d515ce2b9430285b30bee184441b883f1076222c42088730f2e1fc43c78575143a45b453d817d228a067456f815f039607a41fe8457083a417a8b6c1d5032245b22bacae715c216cc30285f70c2220e4441888103aa06248b68a7b22ea2b7c2ba916f0b8247428bac60515ce2b842d985f70c2220fc42088770fe2072c8ba83fd0de6115c899871d083a1c8c8edc7050ea145b68b690408aeb070c570842115ce16cc302903f20aa1fb48cf917710e616342f9887115c61c742ab81730dda15d28bad03f23b545ce0fa912708b545b622681d4a07f2b842ef85f10c02180c5728ae315ce1bc48218839110622048b78adf0b6620fc42088770e3a1c148ba4c01813641ca56ec759238523be837886e91db0244042802483ab2b9c47688ef15ba1c2c600903f07fa105456f86f306b61ca48998ae503aa29ec0c08425038647a20ead16d078a39b40ea8e4aa26718142d985f7226542e62ab90b8a07f2b748f78a7b0302300481f8ae50c0245cc50e91df03d21d5c8ee51df95ba2b9c2dd870b02be477c8f6c19d223241228b9d03f15ca180460085c50eae186a81fd1ef14f618245738add0e1616cc2fb8611106e20fc44588410f2e21dc8f691730c122b740de81cb207d47b656e91ef14f62b9c2d986090bee184441f884110ee47b28f9c43908e547be60091ef15ca47c630091970eae165c30d51ef838a2b9c56e870b0c0a16cc2fb8611107e210443b91ef22e707a48ef9173209228728f7cae70b6618142fb8611107e210443b8add23db1c2c3018ae323d71bc438e51e987161f4e1ed87d30fb7220c3ed51e78aaa12242b151e5807a03aa874d0e907151f4644587d0a2e72b9c2d98add0e16477c8b991e3903a220c8f0c86f0e3945ce2fb917323bf1bcc573516d8c0207140c285c52082420430d846308ce07ac8b681e8a2bb180c8ae51dd98022b740e58adf084a10e474451db83d247660af8ae70b66457457191478aaa17cc82186f5228d43a687487d0904f222c413858ea3af1c4438a8640a343168c3a55187884645548c350b78aae42da8bec54b224b170c30b4c01a3420f1c737875315ba2b9c57091a1078e300453d9125143a16ec21181810c122b948cf917d08ad45563cb840322a946868d08ae523ab171430091d38ea6186a8d0cadd15c2300453d84230302182457385b3234147463788ae2a39f0dac6f951618be61bd489e4c01a39a0f1c737875315ba2b9c57091cd078e300450e85bb15ca17dc8df861115be20fc20f91608fe71fd43f951cd830a113c82051cb907e45862019160902b21a440a51c98de2412281fcadf084a)) (q (ReplayFast.packedGroup 6 0x67494ec58d0e3944de89b8198a53702e407552998dea05948ba48838b7a220a94bc641252b13dc28f52938c621be2401c8030ac54a463cd881310f54a3e942911924ad201e4038562a51b162c0d0528ba3ae1d22912c6ed24494a260b2927ca50f122493d528582fe0682941c4a30a3120be417884e80e301c4940c753238549fe300908490fb064c43e5141820e148a262c107029901c60388b43167a14dc59d8529098a027434b852d167e28bc2da84eb090e484c2df8b41167a17d491a883920de450293dc5f30de2410c838d0710ac549ae41b909f03e520364068820a4d31f448274831906242028cfc56520de20e4307407180e215448cf521f8c621bea90bc0e303dd46be2f68750a33f2d1403884c5145e240448291af00da021c049813d233e2d0c2da8795242d47860c58024a35f46bc6288071098a39bc2a783550da22cec733828d097a430c73151af96862cf42fa8a2f168a485c41d88451072452c2da83c30de649a28cfc17b02fa2a4c0e791af03f943762da8614920705ec0be9081152523be301857323121c0e332849a8dfb23bc2b143318e0618a437e4071866201c451790a316822d1447fc5af0de217ec2b3913920de16348f046838c021862198c0712146467a038cb4300e223fc5498b45120224147328d9124f6240c5a0407180e22d1426281190492399462c828104ee09f404e8e951bf638fc59d8683006e40d486e8330a27b13d428c4071968601c447f8a93227a2d0448089051cca240c6c8520b8baa1462481d08302ee05bc01283c30322073a47fca2f0b6a05f4935819c80e301b4262807115260d5490f4071a27a01c45a0476181da07ca0cbc64b206901c60158a2f032e01b45a185b502321314124890311fe17dc3078837213e0d549058e3f029a2cec19880ed00e21f1c0f981bf03821d8289ecb43168a44f493dc5f3145e16d493d527d8be649ee37892798c1e41c42b3527783160572418c0ed0a311d963b28830896b12d441352758cb6126a939d137033549c611b83b2a1a708f4869520b86aa20e44048837034616fc34b921309de13ac59f8b3d0942121c27a85190a1a03b4905526f8de2495a932d265034149b69348b26a0f3013c83c526b945e2d142dd9265a34e4992934cae30e3a2cc4933c7051439499641d8614a467427c41b8614a45711043a852178b7618528cfd13d168145de026849aa2af1d843bd514182ca159289ec165145d43ee2908b3ea13300fc02185729117017c2d248838bfe185a43ec18d004921ee303921682db17040b648738bee48aa438c5f7228121ae302919e90d318148bb48678b8e48ca431c5f32279217615e875c90af011c83c485386f6455a425c54323fd086e32a821a9083084c87d448f8c9e123a3fac25521310a46105829083ef18240fb422d841208b230ac6050c2908c61048230846b082411a429384160a4a14ac20b05290a5e1058296891711fc245448d88fe123228cc6070a31159e2aa85668ac715542b146138c0a184a0fdc60903f507ce30481f283f318240fc451b8c0e146a3f0c7f50fc11f3e3fa87ce8bb321042ec4829908220a23b0c86b0ec11dc64358770905f21f4417475f90fa1d7a3fcc87d0ff11e2643e87888f4b21f43d2484790fa215a406c86910191e164348784908b21cc43847cb90e61f2a415c8831055202644188088f93220c3e447c191061f02416c88b10591f6644587d88fcf1f9c43348358fce214a3ffc7e70ffd1e0641a87808ee720d43b947e590c61f92311c87b0c451d6e43d875a906721ec42e4623908a188a418c84b0c4520be42386228bb320cc2ec482d905e1762415c8310bb1163e415858e905320b42c747679052163a003c767000d1d863b08006a4c719c4119c2090465498632c86fa83eb060430481f4a4bf16d4307c6050c1d497600d8366a4b71b940ac839506c949660e2818503fd495e3859048a08f182482352218b8e488292ac543243145fe10a917ea243155c89043a58cf60e92872c03921c9442e105910aa1670854859505b842a416a24bc481092d1276240849c8dd7156c37543e984260fa20aec55d02b908961078224848f084412345798aae15e22b9c5570ae515de2ab857689f7121427d44998902126224dc481093512be24184ae854f084c1534367842a0d9a1b4c21506d10d9610a836486c308541b04363842a0d8a81bc215206d44b621f912ca3271c448c9511184264442854c2132151494e07180dd22e300948a88183036513168b884c4a38718048e15171945e07545a29171138201dc92880a90ea6318a928c601249f170c2a58618a2e316ec30090850aa22cec85186851682155437885fb0e4221bc4419170a49b1bcc390524b82be079a922c0ed248a2a4c924c1c5248f11340c88204a48b03b40788b3f0896129429385e90ea1490e2f99138a48305f40b2819ca46f420c06e8137004a062c840521783e6175428c5213894a1514277483f802a05e240ec17f0c1b16d430281a1235218323cac79510851e46081878f83a2110c10044c587921312308c03d014113160ea8a2f168a2d0c2628611167617dc3c846118b7e2d045a28b43145e20740ea44c583aa28bc5a28b43098a17dc40e8b410c061bcc2ab81d50b6a1814308883f1076210443988770f1e1c74390858d0d0206740d0815f00da) (q (ReplayFast.packedGroup 6 0x4d7e2f99206a64b20ec0bf9324a6bb05fc0ce533d9cfa4cf472d535b82ae05e29acca45260a2e129abce7108ce39fa9aac5ad26a71bd42fc92068acb12242b2512b8e3a44ac3075351882a0edc9a7c4310e5e4c3481b934d8dce1d4238fc5bb108a469c38f858d03394d2e2dd9168a6931b9c81b53478dca40da9a2c33b08f14d0e20886f30b5a17ec2b38825103e1f3c442838305861cfa982c5fb0dee4c1489c934182fa2a9a99fc5fb26094cf61b58e02a6770de46f85337a66e393299cc5470c394cde1b98df4a66b0dac7e653338c02186a998c42d265f0a641fb531da63a221a996c1ff03d6062c995c04502f14ca62d693278de217ec9035325a34e0672991c88515c54c8640787cca63f12247484381880e0e0298ed11703394c6e30d845f0b2e07fa98ad14b26294c660f4846d08be3f3481383d31eea44540f3488191022b8a98bcfc908be3f0a3dcc7b90f894c5639d83fd03d14c4e6578c3d024e3522988c423030221ac22b530f813e0eec0c49072a61b072c5a051698bee1bcc8b492348927124c0bb9120a6171da435a530980ee06624e1c1d500ee270a983d1a71076410a982c17f0dee44e2981d14b0f314c068a5873a800f1ffc00352ff80ee04ca97ec0c100494bee08a8526a5f31c5c3a752f788621d3297ac38b0fa21e2a979c05d0c214bc6021849ea5df12142f752ed908a4712975c7550e9d4ba63aa92e788624182972d26f2256410a971c41508eb0d0c2168474a5c317cc307516ba2d6410a96fc6f716854b768ca8748a5b7410c95bc425038620dc84f81f4a49b198c86351d3846e0a128b4d12b24ad42163798b52968b01dc3064b438e5245a25a0c72f07e92cfe15183f6967b03c40974b3b81e207ca549c2571f1d270603b881c901b1ffc3d440bd8cc2126a038c071101a05cc05e49018f42161c0f940bd80e202f440685ff0b8a15cc8c486650aae474c95b9085092603ac59380b8903712bc2d2480d80e220348e68a92901b2cf45a0880d02be01c405e85c50c02186448086f70bf2206c2b385ad1689241643f8736903713d403880bd0b8a180430c85291036068c2a8854b13822cec43dc0f1250520365a08071017a17143008619101a16ac43d8b3a901b01c405e85c50c02186440689018a8e2cfa406c071017a171430086190a524adc0658b410dee2cf440684890a962cea406c5f920d620342b1487b8a9602f2414c72910591f86926882910ed07f61ed87e1111102f6038887b03fa02f4038887b120224145a152d9a30248d25a1c6970b8205cc30191212312022c4338665092641d49368b278dc61bea05ec0bd10f601c40fec5c102e607f2477c1730b8223ba0fec603231215cc33291d2817b21ec03886030b8205cc8c486ed0ae62d0c2fb8901120a124c59e80bd036206d4966806d011a13642678185138241d49368a930a7645740f3872307fa1cec5938787111102f643d80710b8205cc59e86030ae6124c5a18901120a4b6404d808d09b2133c0d389c120ea14ec0f380eb017a02dc0fe852115262cfc0788d50a5b321ec03885c102e6480a96bc8450e394b5651781eca5a7167c27752d186f237ca045c08b030e06ca967c5d30a214b3604d81b0a59716542d181b2a593012424c52c38b4606d28cfc5f30b5214dc244919ea58304240878024a40b1a1490d487b90f62cec5a18b410be616a459e85370912183c41c906f24094a9625192a4a55721143905245813206c20e7c185039e420c8a852058dee158a375c35f0dd51d862eb8760a1f719a424f442b8e1610aa598c18521012c9e4e080cb01d604bc05e80b721f521ee0388b43240a026c4e08b410be616a459e853b168a1bc43078837107220ec84f81a3229621149188b2706622b8c38e8b310e0a16342c48e9b22b2150c549924510f62cfa909c5a3037120f640a883ca1f703c487d5205968217cc2d48b3d240a4aac837886f168a1bdc03885c70b524b0429d852d0e42270459f86812425481603885c7240a14a496152058be616a45a286f100e2171c0d9859d0b424814274871d090e1bf2963c425258b070c0fa5171830e45c2961d2c11689413e212904ea5831bc42f985a900e2183c93e883b02be21140d9859d0b42481438e52ab82be4aaa95fc05d05094af6426927390661af2936c5570ae6079c925c0492535481e8f18566a3a74adc2b98a2f8092126a3b2c0cb249501c63b28071138228bc5a19251167614e459e4a2f80e2481c4e04765945e1d942dd8b448ecb1d945a0860324da49cc5a185bd23a54aee84c828ca4e728bc2fb927316894ae638b8750a4e71bcc939526d80e227045178079167649445a185f70c1e20e441d914b108a2d14379925724d94a468d39290a56f079c0f781cb083549ce307883b108a1c742c6860c920702dc075476580e2270451785fb0eca059437b92af24e62084837817f02fa240c3c28839164e2a4c076812f24be45640e280cb1686106c30081eaa56b168c0ff47658bf601c44e08a2f00f22cec9288764a563064422481fea4e749cc2b34765a5622d0a34fc69f0ec94ace28885d30e6d4ac6307883920de4abe2fd81652555489e9139290a51b4a3426152ad847e1c6433f52ab8dee159a954c717089a1d42953c05901454a96078887aa5471cbc3a5479d902a1e72950c16522714a262da9288a53f) (ReplayFast.packedGroup 6 0xb0c59740b58dee291452980b5080e4c1422f846720494c160e28a53080e29141ad81ff0b46062c1b08fc308da02aa952c35b156925e61c483f3077a0edc4bc8b8714f24a945f7816526094a965f785af02ca26044c181c506621bdc95788250f9e4e0420a9053085e417c0f28ddb031e080420880b716aa03a401252778d663f22406c80d091544e62a7814e839b073493b4f7985563de282fc18b20a53f2638e83ad0e8125e61c483f3077a0edc4bc8a7514861bd47e48a190faa29441de838907e60cc420a81cb262e39f42ef8411266228d27e4c8b9116e3f249528a5106624d027e4c1c5082a10bc82981e5066208040c7818b1b3239f405b802506ee011c701497987120fcc1db905f1f9244e44bc897b15ae072c20a842f20a607941988201031e062c37980b7004a39f4074841116a13f2689c8ad71f922eb419886f32683101c72d8e7d06c2117c99fc18b208144e637a9138a65b07140f4513982ca0cc46cc505f87120edc0be913920be4c6e5c187d5175944e61c491390396105419886f30e5e39f4208933116a14c6616082cf1b794a96521835b14a1478e345808115bb1dcc428451b8a5a13d428d47d595ba1f5496351e185320fc28ccc17f2681451e0c791e0a09f040c10047d386b610943e98adc95bf1bc4827454d8b86153430f47df8de23aba209c41326611c3608a820087130ef41f98adf07121c3445f87dea09f478c2b14add8302413a45fc70b0b5a17ec44047df8c024c5c2d6870b0dea1c74437906f0eae45f43ef48bb82ca4cfa3efc5fb255e158c524848914951c363008add0e191c3e0e384fb0bdd1c361c48adf07e64c6c3009317076e1c34558835b0eae186c2ca83310de6101c387845f0e961cac1b1938a8e1f07a47e181c706c11c363ab8adf03020e2438583f30c024c5c8be870f0e1a2e623ead12f0fad1c3e300861b0b4e18742948adf03020fcc98b83bd0e1e293c4ee8079250a1e2c84f81a3254a4ce45d3470f95be06041c4870b0e1b0d6c0e1842507161f5c89781f487132b7c1f9931b0c024c5c1de8389175e29dc56c875722fa186c5ed85a70d3e280c96380790f36469c942469f8c022b721c4c3bd07e62b7c19886f70c024c5c98d91470169059e0e381e8816b15549b588bf1176294c50d835b0386109430485fb0dee1ca420383db0fba1f7c3ec87cb0faa44bc2ec887f07020dfc1c4838b03f61cfc0b381630e1a1c3c05a80570ca21a7a56fc3b715be2e141de8a4502ca0fcc98d935895bf1d5c1db83f326362b7c8cc843926894666300861b0b2a117c19891990c024c5c5af86f30c3616543a5872b0e5a0d8c98c53238bfa220298dc601038a07a4236931a95bf0fcc3008adf262f072c20a81e89ec3362c1b58d7e95bf0fcc1de83b706622b7c37a83bd076e3d8451c914782ca36627b0c6f5077a0edc39484072272451c7b0847108d640927b0c407077a0edc7b08a2b083239f27b0c4070c020aa498b81e903de3e740e481c706c23f0c1b88ef7008e4d84114901f0c4e0ac41538f60a62f11b475751478dea376c23584191b7e4d0c515513982ca44e256fc6f51536282c394840702ca376c2358419272636fa1f9d391265a0fcc9a883bd076e4da498b939b15be2a6c50585fb26464aba56fc3b7077a4d441f9931727364da40af914714864dbc2fd8adea73b039c181539b97062d7c9ccc6f30e52101c8995317877a0fcc9b4932d06620edc9a8917f02be1c2c9cc8181270a4c5c2fb86f3110245d45275317975a3f243798407262d4e663859369270a4e5e56b8ab1272b17dc440538b8de64e2c5585393a6862a3a98bc425262d44e60be86f30bf644e2991c81f26454e463ab83f3271f1bcc1988eaea71b04846ab538b86b63f329c4c43908f14e1e2fd86f12287450c2b353858e164ca29bfc2a70e5a1d42996c3bd26a2465c0c5817900960cc41db917f265a078499d532d877a10ec9c2932c9f932eb41ad8b8287e70ef49a883b707e62d8c5228b851a2316bc2fd86f7255e207c4428b4287e74d441de815f07e62ebc99f8a5287e70d6c1f947cd8d661cf21f9c72906620edc9a8917f077a057c688936b080e1f3453b8ad9038610941f983db17de1f743ab91a70c0229dc30d85a703391f3620385fb0dee0e047e187cd08be203c7e48567084a16bc50d4d11877a10ec0e291970b46062c0bc80451a2210640f585df0ea134460af83bd1a2228dc9bf8b529a23101c1de9197031605e40258045076e4d448bf8d10a6ff16bc37b937ea6434c841c04d1186764e146888f7905823b5a9c2c43b232e168c236874ea7071a5c2a784eaa7030e045d848818de622029bfc38126424aba9bcd37927024dfc79f82cb19ed4e0615582c1057e33ea9bfc2b3056a340a9bcd3791d9a338c15c8eb6a6f34de467082c51d794df615582c3057e3d729bdc2b3056e3e629bcc2af055a339a41fc009107d4dde02593758cce08a2996c1c526594dce005801b02f14dc62f98adea60f4c1c0ce536f8dea2e0a9b4c5b326d14db6026849ea6d706040bf8a1aa6d316b42dd8a74a6cf17e42b346758cee19d42d253658be6159a99eca770b6a2fba99ac2b3057e3d128d5d335267a46ac7e2533d86de0dcc77c53359e2a4cd4812533ba67a4cde99b836f26754d863319360a6c71a04143536185ea08a2921c17f2485)))) (q (q (ReplayFast.packedGroup 6 0x85c9f282cd27dd521ea428f5305863cf2a42c2ab056e3e2aa41d46f08f13de67bc8ed6a097171c24084830d2e412aa3cc559090625ae38b947892cb25ac296853712c925ae4b5853112c54fe62e093f8a9031204241809b0b8e13a2a04c5c7281151fe6808d1d056233e2a3ec54f014151ee3018572a8f306242d2547783220ecaa3acd8706e635faa39c95109122562420c0bb108151c607d84f90a410f662b7849c87af0f642eb83d68e731ce42e68740a84b1804a12527d8b6649f2919d23303f151be2169110a8db002400980eaa8d70124a34c661093d519e29c8bb8a8cb2c2c3788b06a8c7085410983f88feb08243fa52f3827e4bcaa30c213054e18e401253ed808e4fb2a2fc65d28bb011c11251f7a3ee410a998c4b12661516e3b887ba845b44041165459838648a2a2bc65d04f6513e020822484df09bca275417855e505aa22c29d05365154a22824689c7138c05254558c66091401254538cf2091aa28c05d00b20c6242ec64f10b9513e33c944d80ba091aa25c6a10525512634e86b48f73145c82b432f8f720cbaa23c0530101511600c8640a8871df406847798d421de2a20c055286150fe3509414a87b1e943e2832ca87702cc149543980aa08caa1bc6a3052550d6337868aa867015ca18c673046150be05b8116a85b184c30a85cb0afa1462970c5a925c150ae11894298d1620d43da542780b2045a883d107052550962e2861aa8473ba47f882591f19508612c825b18f1034e01a848b216a034aa0fc2ab005a40d2a0ec66305be1aea998c66f2661505e0589416a663192c998941b806640d2a0cc4d92185505e3518779865a1ee414940d5865a1de406a541581620a4a6e1d4151b860ddc76a541586da0dac6d1541381ce0792a08c4a30a621462a07c34108e5069602d81a527e15036255851e967b14bc59e540b8b42134c0d954098136219c0d986930b42127c27454078b6214c430754058b621852a01c5c1012205d40d9540182e6180c2e085732312199491f81e701ba126c04d917103654ffe8b29234a7fb340c76682cf1f314fee021865b09be126a9fcc1730ae54fde1ab8478a7eb4fd47cf8ed3059634329fad3f51df20b0469753f5857e0b1467753f398b638541268dfca7e300fc05353e9a7d23b1c67f82cb1ec54fa69f482b9056633ba9f4d3e91df14f969f893e519f60adc67353e5857a4f929f8cd2b1de60ad47ae53efa7de0ae41658ec2a7df33f41598cea9e1b406c7b682b31e194fb63318224a4f316a493c53eb8f0e210a9f4cd2f056a3d8a9f3ccc9056633129f2c2cf1d794f8e02390aca7c302d41e253df85560ac41578ed51f7607bc68747cf904a1f3c1c153dd9d8a3c441588ed0a54b33b478882c91da13dee15b8d949e7709cc8564ed9a54a2a9a75cceb91e763dec1558ed89e770ac415b8ec89d733d2c79d82c31d714f6e7de8dc306fa3b529ecc66304454f5e2ff85bd0c354f560268024a7a716cc91a53d18b2a02aa9e7c74d0e9e1c548ca53cd8b2e465a9e5c5f50c1d042e088810b00494f260908d58a78f16d429e80790c2a4f168d49284800f001c246482f905e1a2a9e1c211041e0a1a9e0c6810fbd4efe025804f0ae54ef63019182a777152436e5225908a469c91253b98c064c5a9dbc6910db94ed62dd819ca767072c0f552258b76489492b44c9890e1322912d22503394ec637290fca75f0d8c37486e70e9546d699f9361208207141008177031e46d29d6c6fb0cca15ca2f0c5df0bc20fda9d5c6fb0af14ea611d867ea74f1d3c3a685950e2a177c2b991890cca46529d2c4f900494e8e29285230b4217ac10253a18b7e13ba9cfc15d00494e6e62684bd1c794e5e02280490ae5485e3018177242d4e4e043939181fe05129c5c1c503d503f699f80fca707195c143523da0ea48f207ec0fd09e34cfc1018201031e13c29c0c0f901fe00929b0c60320824cfc0e28597031e08040f38573016e012401253598392071c0498087004907be023936083cb07942f081eea6af1ca439d53518a861b729a2d079050d4d0e39b80cf259d4d062da9234a46f052c0a680e3246d4cc6345916b906a1ea28b4ce351c720f4470f47df8b2e16842764389a2d607d205ac755016a0e2419887dea2a74cfc1b049798c6e1bfa1f9c09d27050e261de8389016a25e41db83f326d210c421d939b0e164e5c3ea9169149d3d868a98f6106e20db46fa51539b0e39341bb8df087e70ef41c480b526d225e41f983b706621bcc2fb8d99246a3abc41c883b08da452c4228e7d16861c7420883770e162cac7018b5f0e5e072c1fb82dd03c9417e3858880816b02d41db83f3170a454c82f8baf080e0d6c998841d08be4d5a998d33f06c239342368e5ca0bf07144be897f082a4c5c829842f20be07942ef818f07ea08041fb836517ce03043148637004a03a45a986bb08221acc73c5153816a0edc1f98331170a2b6439f8baf082a454c20e833b260b1d5423c515388623634738837b1d0d1cfe2039152816b0ef41f98979016a1cfc92186f70662072c20a931703ca177c73e83770822380c51b843105ba0fda921c6f710c51cfe1f983310e7d48e607192388e7f059437b8d98816b25e42f985a907e60ef41db86f7066202d40b292af104a207c3e788850e7e490c5b1473f880e1ca41c08ddb07061cfc23584191b7e) (ReplayFast.packedGroup 6 0x555634285f909121bf2614c7552a9e30a42ec55538b0a1c72aa7c4f309ea212c5c0554b81820c72aa4c1130049183630695458b6617d43799235107621149a8c70b2a914a2e301857889ef212c9a885e909ee1a4c94555438bea48d24e6c5dd0bd607a2306c60d2a9654e42d985f5153e14dc307883922962b8c9748a9a8c1b552c306953913994e765178578a57f4afc1464a418832504a4e6c5b30bea28f429b860f1072452c9438a410c064c5caa24741886e1d543a584790e46553a306d5392a0620ec8d388451072452c404817d2a9616ccaa186030c1a4c5c0d085f50de62d0c38d8b590a6e12f43a087550d5a1acc7498b25218610649ce460daa0620e48a5817d0bea273430686f316864ba45ac80791391282ea9c8a0aaaa341b45a1554f87fa44caa92c7130c7e5492aa6c87d2459552eaa590b92242124437d8b270dc21d543a4554b86621bcc3aa8eaeaa9316cc38e55478eaa2b82aa2cae31471550e379833127c255063aa8ffaaa771ca4a9d553f8d6e190295fd2bf01454bde2ef875525ed11d63aa8474939b14dc29d89ccaa7b10cc239553b88121f32a9cc4370eaa4be2a59c6b329654e263aa9388a54710c495155378d66033c2885221830a465a0e7c1cf244154d63799532a95707148208201016e52aaa99c5b3246a20ec42291a7253d54c69879200aa5f20ec4229230aa0b17d429b9504a6a71c5c21b8189077207940d881b50b8e4d4aa96c66126d954a60b9952903c954ae25294c8aa534fe430185c1296a52548ae80490cca23bc37d94bd0c7e41d29a9c03d08e60ecc09f826900ba029239bd14b20de17f42d686f10ac61cdc9a950718a6e1224838860eaa4f52f483a5525894a48b4a38887caa47199c37d552187e20e4c18b551f82be4842849c72f21260fdaa8ec6b30e71546e2fe85b3246a155493d86f11072452c41b86090bfa070c394882d0e6f13fc39b55198e1647129a1d14b101217f43599342aa2f2c9c37d835f07e954568618578aa2752f492955118a525322a87c6ed2a1b1704a5a550b8866503aa84c4a92991541e294868109d5541625e8512aa0717d49a055018b6a53fe2fa94fda42246a49a054fb82e623bca7cd099036553de0e580e7082e07aaa7ac3ad0e3553ce206845722521fac2eb914b29e31034379873aa9df1154a76d1dd0e7115c6a56858d0ae1453e39187508a83170c2a0914ea9d713d407881f30f3a1462a74d1dd08b9539e1ff9126a9cb102c193845ca9c7070c2109172a59f173496754e19aee1c5c2258751062e0c74a70829b022653748c485730cca2c9aa70c71708961d4418b831d0e560a6c08b80150326537e1b383b48ae317e42b854dd82de05dc01254db9cc2397c1e78e22a6571a4434a91949ffb112c18e4fc783d24cac0f54fc19d9e4dec7a04d77888a1cbc6b4c1cb082e4cba6b0cd771ac20acc6b44f65839203840f54f4b9e963d947e383d11ff93d2e7e08f5d079a3d2a7e0c3d3079e3f02a6cc2a70c4e08a2387c01b0aba1c3a9eec21506ce416c2ad863d20ea009405c81ea81bf037c07280248dfb16b437e51718b2e45c29b3cfe71ff2142469150458b2a168c38b90449ee345bc5cd4f43a7ba3d0c16182ab1ee13d0e7d782b71e851f3e3e793669977342c2b08cbaa9af189c3178698a9ab060c0ae54d38b2216740da52c38b2a4b0aa2ad455048d53460c3806aa403171c04d92012599533e2ef85ed03cd53361a285490989532e0e484f9019132e66608cb9058632eaa4cc345063536ee7c98f9d0ac236ea8fdc59323f5522e04d94992915532627784e9298f196c24f54bb8c061704a5d54c580b200f405254c3888a4172a60c5c7036606d404f83c0a80718f483a51eb8b5a47aa9a9c5550bf220aa401c8030981201e2d686f526a61c740af886f036641bc2d088068e371c6c2bf872096e72dcc3ea8b988dfb1bf43904829838620a29e0d3f9296a500c38152718b5a1bc42b18721090e4f02465c44b0e2e06241dd9270919323244658024a97f108421189c8a97b061c04681b2a9774fe40b994b50cca079c9cb849aa9730a8414c80eaa96f16dca5754b582e642da4bcc62712f152ce2fe85b30c1e20e48a588090de249f40af8740a9631c5c3888364a95f17f42448adea95b16ec0b293528f2717f4378848922de1e4c2b14401864e100422a45658bf21592a55c18f02aa00929c9c33d2725452637b91488fa7070c3e9537f81824dfa947c5bb251d4a1e2d8928690e31bdc438545584225152a0ac2af282949e62f99278a83b1aa4a0e541f84ae507aa05c59328154dee155937aa67b4da499e527b8b5249eaa54c5bb24354bce2dd928487b319941ec52af84d24bca79dc0411e75086e2d792ae840f081c10d448f806a123a853c215214d1e7e3cf81f6a74b149429184ad274943be2ab90eea94f427c3048729228a070c2c3882ca927120431e862b0c06524aa52c4f52821528e73084531c6d52867ea8d150a123f42827c1c5209d527e1a0814ea93b3fdc7ea83791dc94e761a5939ca93710542168472a93318cc315948d0d31525e3ab9424a2871bdc8a153878b524e1a3a0c5fd0e6e1d042e983fd0a22032c0f253f98c064fe22ffc5bd0bfe460aa4ac4810c7a18ac2e094938df6460aa48d16d2809523e2f681e8a91b153ca40548b8902120c2e384eca913)) (q (ReplayFast.packedGroup 6 0x56ce5e584211759553620684071721537e2dd86f30e76221c44291170f9621140cf83830e3601b49b1c21726c55166316863f0df5508e5c8942114a14c0e3338b268ae729742108a508513176414483c90bfa553498193c30ae54e7e2ec939d8bfa425a2b9c60303d207942b990b70af216542cb8481009228bc314862d213641d411e83b48ae7180c0f481c703ca434c85995b3038e42cc30187030ae616542cb918f076a084483a53038bb20a242fe939f278642dc2cb86030af21c5c20d83c92b6e1c5c1a4939d2b6a12049818a2f002a08f431494dea73f176414485fd273e4f0e20e9096a73f434c1e4841b06921c5c9ce918f2b6e56d4981c1db01d2038417880a3050e4f0c1c9839d273d463e00a823d032642cc1da50978de656ec52e8b9128b24c0c5a142898bb2180c2ab86f32a9a0a2484b90b72ac615e46e985950b2e3ba41bb83711fae449c9ed841b231e28bc24d81e70086426c646863104b641fc7f8518f8c52196c84d942305da079a84bd54d0512180c84b81e503d2071c8598dc3008e55aa84bc7172a9a0a2430195b90ae6165c84b800d2166463a90fc625243d425e2ec83fd224e106c2fe844b212d56eea1091df14a150860be94f2a12f0ff438b90d30de60ebc1ac90b3002a006c053909705da1d44391873b110a1f2c422837f28421c6aadcc665089656e2893cb09144e449c57e55b9964e4ae2aa6c5bf224242e424894932b0a1bec593863f0dc2124caa681c920ea21f4ace554d892616fc301855703ce17bc05c954d09f54f767eb83771dd1370e6e18edf1f6a0dc46e541fd83fa2d0a144c5d908960a22869c62b0c7a1bea144c7170c06434c14481e503d2071cadc90b327ba01242bc55b98c060ebc1d585970422500ea49939720e90a2638b939d08360d24adb8288a73b180c34a8751164e4e74a6742898c060a24ab18579051a010c95f4289a1a6180c144800d043a42cc14683af0b2e4262144c0a3257e0a2433382f10df6500c0f355b781ce56d6a678750ab67011c7b047df8fbe06ca9c7c67d048d13e624284f922a11cde30481c30e521cda874c36d21d117663aa85d9271d56c637a8ffaab5f0ecc1d5871306cd44e604d91388bb31764a9495b50bb256c49fc85c1296a199437d8b270dc256cc9fc85c1296a1994301949502e606c40da8043030e56baadac5d92a5217649fc81732b621704a5a86650c06525437d8b270c7e1b84a0081c7039223b40d895b388be1d2aad8d3f90b8252d433281730c0652545128493297a56c496695292b5f180c20c86fb164e18fcad755b188da54a2ad7d07524d928960b993f911de54a4021846d03612646512807b132143ee02790faab5b126424b90c30086196c14655ab80f2318aad4c04b21c1569e02594feab4b01240f655a382ae0d9a96ac6030af242e4ab392d4ab43180c2bc90b903ca559c517559f83ae17baa4dc3412935567625490eeab3742a42f75599857e3c4aacbc6a9054d3bee107821305f1144e1b58ee88a1f143c2e585129bbf377c1bb8efaab2b08e418c555baace556a93ac4d724e9564e12083b4ab230cc4736511d8b5a4472ac7c1cb0e5e0fda209c41301d5563657e9525166d562e0258178a793318c9e48e48ab131ca48a1558782fa45d2ac2c6270c6e1beaac1c0f10a31560602c80a085b30b64ab9557f8cca55f6024849e967705f459d52eb83e24baa482c72910522412abdd0a9017655e62f795778e5a0a9aab3c65f0cc215e22ecc1f10bb21d649eb938e90531824414554f8b5a16dc5ec55418de65502aa2c7d515f94c7637985fd0c122d845c181c30e522b8c2aa85ad10fe221c416880f2a9e158c2448b749417086477445d98bb24bac505931ca74f12a4277534f80b203e4a6e4a0b94164e9c1c2934ea74f16cc2fa93a720be2832505ca0b274f057c2fa9534a63b2864ab38aa52a8e28640af8ab30bfa16ec4408ae30b1a4c72975d3a72a8a4baaabac52d279513de3aa84f6a5d74e9c97585d8a69f10549a754ff8cc608a2975d4ff25d24baaa7fc15f03021c2c8e853a78bb24e9ca9c94ff25d255d29fbc4150eaa10c49fb5575a73228e2ab9c0bb01d5549620895252ad955c6083814aaadf0d5c3aa847aaa4b086444287cb070553fe2d9815f29fd4e9ea9293a70bb155b635984110e7155ae33390e0aad31b2c0a553a782fa057c3aa84390e9e1c148e8460d88d639ba2ecc60d0bb24e9c50c9567a5d22acc991c5bb0e164c8a9d3c5d90c1a4ba49d355658a92148aab1c6032a2b42e4a8a55618cbe1be2aafcf631e8a0afc763555d895a149aaadd0b9093615e29d3d2eb0e161f54a568bad0eaa10e44a18945274d4bae3ea8a508bb318342ec92eb1549556630185eea5d72864975954715654bae2dd85fd11021c1421b92ea8bb318342ec9525aa72290a2ecc60d2a7217628a0c549228144362ab85bf2172448424995252219555e5cd868515f94eee25290eea75b0a6418b4c298c062e069d690b68bb317f42dd86090de617641ab8a41165a10443598fc90e721c142c2887f110a1d5442292a30e362d8434081c30e5220b427a93bb170117662fe817d0b7627442ec8b7500f206843c6914b15c64ba45b045d98bfa16ec3048c29082a2d840e18ae311021ca4aa788870b0a1762614c5fd0c124ba45b081c3080e2b8c3948c29110d) (q (ReplayFast.packedGroup 6 0x5cca5a88ef0dda4e5c390886f2296549c4ef81cb03da0ff420b87390d6627122c1c38313e616dc1a487cf1402232c2c189d08f9f0e0c4f985b70bb227ac1a486030b8205cca5a88ef0dda4e5c84c87cf13a21c2c211871d10de21e48a587f32a4e277c0e5882103d91f3e0c483bb036d1e4e2e38173092652f49fc84812b710e0e1c192008dfb1c2c7e4438386921bf40af817302e21e4c2e3809b0a8a1f3c98e83490dfa057c0b987930b8e05c404d85450f9e1bcc955840d0692026c9878b830e16108c0c0882d0e7253bc43f888506421f443e58845071e0e0c38d822b26c520b63598b5106aa039c89c47cf81360cc4379882d0b5a17e42b39355103e1c2c4428f71261e17e42d6856720de21bc38d881f110a1034a9387cf15fa563412d8259069e320a7b8d52716c120b63048bad17d617f439481c32a4e13d443f8885105a21142bd95528f271bf40af87931ee24c769aa931b8e0a530a7b8c79306921bf40b986f302be3dc4955cb1f2a4a35dc5a84f7186921bf40b988cb17061e6e2118181273d1e4e1a486fd02e205cc24c954f06621bcc0af85d90f2617e42b3881f110a4c7c7b84793aa9e1bcc5d695b30bfa549c44081c310fe16342c2909f105207ec27984f501da55945f546fd8692176443385d9069241143cd94c32a9e1bcc95585f90f262e6ca5b84890e161bf498e95bd2aad1e4e2fc85550c12070c21087931ee21ca4440873710fe20b42c6879909e613d40fd8bd701da5592955d54f0de62f6498d8bad2b7a549c58f88850d0a4aaa3cdd04527f2180c2e094b5278223bca5d90c30dda05ec0c493972132485c0de85ed039606c4893841b07820d1c0a280ed03f61e6c422871b0d020a1c18a8750a40317642fe83490de648040af81731796447440f88852ada2b8c0388d771721504e1a79138a403219c37985fd177216dc9008b91039652ec5e584890ac6207c442956d00e248be20b9412a40316dc3798ae320be22145b688452b7a48bc5844545894a1514a6450778312027c1dd907686470c8c4dc4867a4021a5c43355bd87764912adcd07528011f362fe840f0f99549e2fe916ea92b4fe430185c102e652d4a4a86650df618fc24995272801547630185c129f54bd60e1842107fe4bd42c09128a9bf13d4078924ea5eb10840e183ff20aa44a496b87ec869317641a492f4a12708dc143508d838610841ff879e95c307e43ce924e94c71c5c22587a0949b1c2c2118a49a11a1c72518c72f21260fdc480c6ab09f51e3622283fa869349441a445838e1652ba1a4d5b912020d24a70878d14c6160c97c8a488b0703c427a85fd0c12070c210872903ee160c3cc858710551e3637994df0d6654743a98349081a1e345188a4d082e2b8443dc3c31cbd1e362db85fd01e221ec40992d70f19537e37985b70bfa1034a6f8fc9083a1c143d052d78b1a4b5aa8ec5fd2a3956e62fe890106924a04a8e92f91311547621091dea9c31804913524f8a5e1462480c3492502240497c8a4690f714e427a887a92031804927872903860d244c585fd0c02182452a8539244e296427a80f1094614644088817120220aaa10c60129ed4ce61ca85a486930d2497cc7532567111483051a58b7a469287cc48321f148ee8a58738a43b103ca8e51d1aada4774a7250e99012452c95949d782be47424d7c27f079115c638b921c8a83038443e43498a820d24a7385fd284243a42b8841d16be1c5c3d0c7530e9d0d26300924f06911e36408881722961e84a7885d703e50d263008541250216f4a7385fd0ea64ce41a4878d284243a420e92f916b11e360be8079223e1e348a5942129e21074391874c8693524ca7381f113ae224491d9421135e52fc1a4823729c14ce620695b8a44f1d4c99c4883846e0cfc7fe45838c1213d4078852f29d607cc2c1882b0f31150694088830de617f40be85bb0ae22e3c4f48ae3110221fc44388850b0a445c422882903421c8427a806d00f21a045e28541176d220e30085bb0ea6220c8be85290a8e56f40be89d517122e3403c80f10946489aadec5fd02fa16ec571888110fe221c2c28829222e13d40d089e700f22ed2addc165228556e620d87531fb20f0cadbc71708961d3aadac2ab1df1561e2fe953aaa9b1fd402a87aaa24f108489354ed86461172a6fd4ed08ad4e76378873aa34717f420786b308ae44a43f585d723451f4e3e98024a5eb4e7497a8a4303021764aa68a5ca5eb4e74a6f8288a1d3108c0be909708ae1c2c0be90e906f60dbc97a93b4a1d31c2c0be925721d2561aa6fc17d0b76537ca618d770e0a553459685fd0de649de2069276aa9b108c9cf54df8b7617645b6870b0de61c74a11c86f229655b46bb8070a787102c22a539f8bfa53ca9cecae50511425e38585bb0fd21fb43e88845234e0e2c92b8375033920861fe84568fa721f411e8087020212b40354573902a2082144c5d90bfa5534144857328461ca43e98b6d2842290a2b9c5730b76425c5c8912788462d8284bc42120be2db2144c5d9273a176438b954d0de617f420e8289229e1cea144c5d90ae605f42dd954d212e449c3798887110a445c40787cb108a086c38d95b30512057c0cf825b0705425e2ec85fd2786425c0af85d90e2e55342fe939f0ae608dc0be833f229e537aa47c5df291d425e2ec85fd212e0a242ec85730ae2) (ReplayFast.packedGroup 6 0x508c0d0850b02be01b419886f326de39b407383c903ca0d541fe81450ec244ca285c6032a0620ec8d38837213e20e40be94230342057c036850b00e2039c0f381bd03e603b41a781448a17452c40485fd08221acca9d850a80c3019403045d38bee46b2285c6030bfa1ce439e86ed0ba615e485c8487171214dc285536f8bfa4e7c038936f2a764a1c5c754af8a5a2e32a11c5f729f94e7e0389587171e1bc493d94b30e36121ca8347dba99e15c21eec7db07b94dbe5c4958700e14d8e0a5814f01f2016401243ad8b5a17ec3789231075a45ba902c5b724094c7e37892309ffb08dc7fe531d8bf61bc48b7530f8c56009296bc7230ae11c7e0af871ea47748ec41c52ab8ba2411a94ec15f265149de2d991d0a23b17ec88e522d8d0a1c6a903c32908b9480621e83c2a3b71d8ca184a3fa3b628fa3f0cadf09661f828edc7d5149544f62fd916ea25f458c8e84d6d84ee08823ebc70b03020e2c3eb9181225e35b243bd23110da21dc84f91811adb411c2e79234949b44f452686f3081a421c97a841d084635b28e8c5f72469453e2fb912a9adb35b45d18b5b22661c5c8a74d6d95ca2dec2d985f71ad944ae2d9912aa2e747d443c48ff82ca23fa89ec6f31fba0cc43a98eaea24f1c5cac9508d82fa4522843c40d0de6115c3f68845209a53cc2e79128a09b160494e4fdd8ea64f5a526c5fd0de61034526841d069216cc91a913310761c8c42291db0e393e0e35980cf259e1f327b8ce4918c6095c7024d6da46a20ec422931b0e39320e14c82fc949b1034379939f08ae1fb4524c58125ad26e682294c2913314b489e48758b664c42390c70b23d517669fc88ef02e6010c0d844c98946226224ac489102d115627a924e8707105c0f44349870647541a443838de617641c1858306921254385842308aa132439085b70e3a21b443c8f83213e1fcc0fa8457037a0ff46414721a5ea2e6a264cd77039613242db8a490e3a0c9c43c8b510fe6208464144c9a3a22d2222ac42308a912562ec8583069213243908b831ada4fe447784950c0617040b99189125224ac43a4721899217645ba85b70b06122440b906f103e21bc442871d0e0a530c7b844c995ca0d242c184c911964bd457e44c98bb20e0c2c1834904920ca44dc8b9b2aae14e42db955500f61c842648bac902f16b42fc85628bb3205c2c183490bb23f7452686ed2a1a1bd48c38bac9fbb160c40b85d9224e35b40c0939f0b053e0e97a8bac88ab060438585ad0bf2481c22a871c9adb4bd45b045d986921764376950d102e160c6bb8a4d0846060437a8f82949b1bb4a86936e8bb3176440b83830b060d246bb8d6d149a0c9c5a893f902e642e4a618491163f1c4437d4a4d8302108c385844508b645cc3f487eb0b9e175c3e8914b07160d6498683fd0e7517662fc85ad0bb2205c2c18383069235dc5268327165a07543858697298641342438ade949b16b440b83830b0629346bb8d6c8bb3205c1c1858306920ca42ec912708b61fa484f8b1f0dda54343788bad258e2e0a58fc329224e116c3f4909f13722d840c081f901da03c48f68ba88bb3160c40b83490bb21bb4a868b1f1706108c0c08d771f07468c5a84b1f8dea176612485d9102e0f041a485c70706160c2228d77163e108c6b6d1d116592c7e1948fdd1fb63e0c82e86e10b3e1b5c36983310df6124427348178692205c376950d1ada1bd458f4d6d8692205c376950d15ca0e0c2c183291ada2eb484680ed01e247b45f54d6d8dea205e5728583069235b440b92f515fa2eb40b99076902f0e0c2c18329102e26e64dc858129c5205e1c18583065235b457287170692171ca3c818912862eb42ab93f921de48b424884a1094e2ea48ca80f10a5e13d428c88170fe6116c20e87509adb2b941c185831ada0d224dcc421137135b697a8d6d11962bf26b6c5f9065215c4391840d29d21cea58fc8cb163d28c651885ee99074fe4477860302e65692570cd0d190a046c6b649b9a9c61634524489981e213d4570479b85ba55ca2c1c5d90f362db4385858312ba256c1a486f30faa2e4444c8bcb284647aa44cc5c727f252d43328875ab0a475ca61479b869206242c185c70bb20e0c3cd8ae517211e6e37985fd168621fc38b81a30f362f2c2aa882909e613d44258bc68f37155c877922d0942537c5e34583870617645dc85390b6e0d24379879b1612160c5b6870b0faa1c74a578b9110de2f2c0e593430c0617040b988ef00e24e5c416c41703d91e6e29c85b700f61a14aaa87211796132643a93f9210e13222c1c8cb0691115643688790fa21fcc1c5836d08ad0e0e2ec838313d617f43cd8a010b5a1bc441689b90b0627443858423030211544ef8d7724ee27122c1c5d907061e6c2c18717140227ac44c94c313bd226637885550bfa45bc43f882909e613d442589fe905b0e0c3cd8a010de216b42aa85fd0692160c2e38609013e232c4e8870b03021c7456f886d090e209c250869709d91156385840322de21fc44288890fa221143f9838f0e36094c22a479b8bb20e0c4f583490b0620b43cd89d0905b171ca5a93f90cca1bec372889b113256148eb8b270dda124c30185570312567491690750e1e4bd42f7802513be031c22083fa8f9f198424b4583870627cc2ec89eb0692160c4dc86850f9e280437895548f9f27cc2db86030b82))))) (q (q (q (ReplayFast.packedGroup 6 0x201a576cb8f084a2daa56fc5f302ca1bd4a994a618396518a52dc2b71c49296685687af02ee15e2520ce05049638721ecc04d07b108f611e806a947f0b3c721445990d21162512c6d11cfd28763f387b494170d2458c494ba5b21fc242fc04b2159211e423885e9273318c702824d1c3921de965875090db060421181f890cf085410883b4900f05140a780ed0a5214623f0c34914c11f5e12894408fa7064c8934741a9ba42e2381c5b308464c4443b836f0fad182610a821307e11766025956a8b0b0e643a54583820e46ca2a2c099029d13f6251852b098513de18d847580c6091a21bc6610cbe460a080d28102010d3e2a784ee8697096c7024289884a174a080c34b149a04042c1828920be105423a428986962934080858305120ee45bd87d527ee2e8a1a5ca4d14b2040608093f7069d04061a782890696171c04d9495020210dc27b92cd1802057c0b885a12a2249f227bc5c70de617dc2d983b909ee1c2c5ad8729080e2b8c8a18887110a057c407884524e206ca27bc5c70bee16cc9948adf2256057c243852923f910de080809b0b8e17dca8d84f70a5210dc9668c0102e21684a6444f7a4fa057c27e4437877a522c1dc809b0b8e14a429688070e160d5c48a84f716b9040621b83b90202219a21bc09b0b8e1bcc2fb85b3259a30040b885a103125324294874082031bcc2fb85b3077204043ea8ae3110221fc2c2882909e613d44258b7e82030ef4a4583b90136171c49f8b5f0e1644ac294852d06ae48340a78ba70202494a1a5c34f051210dc2af83310696550437985f707720ef42a2860916b6176451f46098de61f54571919115d917662aa85f70b6618245ad8af90e16060434287e08a8b2e543ea8b7086971bcc2fb85b320e2546c49d89390a8a17641a58a4101ce057c0b5927d0a5214b40a78b970e06052a2ecc6f3166655b4443880f223a057c0d8924501222bdc8568a0a8a8b0ee45ac86f30e161f54918935510de057c8a58a412ada2cca21bc34f05121f4c2a285d917421f5421b8b788a8b0ee42a2886796f21f545d047d38de60d3c2fb85b305121f4c2ec88670c1e20e441d914b108a2b8cab69231166a2d7c1a584192a79219e29b8b73086f10dcab747d38de617dc2d983b90a8a2dcc29b87418c1e44ac41c870b22962b8c5af45458c0617048869529144a53ec2f6845f234113f61ab854f2272038ca0444b381321d021a7c6f30b660a2452684b302be05cc0b8816b09fa151493e911d0a5241bc40f886f110a48c41a785c701365204a64859f09521c6c34084eb26da18b49298a1d0de655b4a098070869f16cc37992310a520d3c4a7895117662d9c298922d177a2c0c04c83550fa603740a7434f8a521bcc2fb85b320e214b4ab6894b129a2ed4038834f01ce42240a7870381f623b22a2c6f30bee16cc5df8703176e171c04d8545178a14b43078839229655b443347038de617dc2d985370c1e20ec422923115ca2daa27ec6f30bee1c0c88e881f110a2b8c5c5956d09fa219e03880e728251c0e2fb85b3171e2efc57188872302183c29485370a5a2edc5e285c7013654aa259c28910ce293414485b30de61c0c52d85550bee18249338bb324562d9c3858181246244ac56f886d0966209a915c72f208a48aa933d22f00e2104437985f70b6655b483886b3110a21149188b6524ce3f2252dc1cb221a48bc03885f7177e55b44338a5b110d4436a4a94ba8e070a245268703221a4d2c43384fd17161f545b3534b8de617dcade953109fa2e2c5d98b0315c6464634294f489fb155437985f70b6641c45c48ae30e6e21fc44388391052203c30784fd102d44362fb85b3171e2efc3ea8ae316d6221ca988a5ba30246445db47038de617dc2d993f92a1a1704a4a86650e064f042ec8a2f0122485c0c4841b07820d1c0a785290c1e44ac41c870b22962b8c5ab4a3f8e1644aa144c28927ee293451f8a598b062f0251fc28927ee28fc1448a4d221a295c0af86f30bee16cc9a58a5b20e2447493e8a55103e14b44428a592ada01c4a7b85dd10954d2e0af86f3115a22ac2fb85b30396180c91f816f29ee01c4ab68887110a4604422860f246214a429b852d1476295452c84a528e21f4ca928a20a21b1bcc45685f70b6648bc0388a57082255b444388852302203c422860f0a5214dc2968a5514b248c451d910d0662296c40b84870a060fcc1e48a21043234847eb82211dd128fe2d98289147e1054379942302be29049dc81e50662038c7368e7d016a0ddc8568e02947f17dc9a0883b108a20e48a585b305122934379934b28461c740af8705245e01c4ab68a1d943a2d9a3a0c355029d142e2fd914285131d042858289147d4e7e2f581eaa6df4e040a24a3faa7228fa3a0c7410a160a2482f51ad8d5a51fc15e82c91e79417e5d187d52a722dea82cc17d20b207ca3a0c50b051217dc9a0883b108a20e48a585bb0de62b8c9a5871d0e0a1d023b0c46b08de39ba3a0cb5b06ae1d02285c289149a142c52b45878bf656ea285ca4d05122f045268b8b0bee45b49a04289a5d60a242d985fd149a161c2858a4720be28ea2c3c2890b6617f4526850b148e070c571887f110e1c5c84f91810c1e14dc2968a5514b2129442584f30bd21d448d98829083a03b42c381fa8a170a242d98a4d02fa540c41b88391076427c8a58845234e) (ReplayFast.packedGroup 6 0x12e4245427f84fe3bdc3d98fc30ed241fc6ed91131be20e4c1a183c0a227444c33c837d06860f241e081890726396c32c940b0d310a4685e82908c3f171430f540b8b8e502c2d2511397fa0e4ca77507f9f8635fc6c38d810726578483f476984fe3bdc3d98fc32bd235fc6c0876920ff1b246ca4769abc20e646c6865117e219e41ce83051b06365c15b91130f7e1da45f886d520fe36446c78501289157861858d4104de514c620830500a2360c6cb86d5056e364409185172bc157a613f87b31f861b4c1b88e048a7f145c29f439d8b2e0e7403355e786e20dd470155e39c4e39c41e683d31c49576e6ee8e04aa7b54f487054678672088a713c3cd07a2389a14ac0b10d420a527e1c65d21c2088c02382e703c91ece13f8e091f86519c1c987b31c69519e33c865d048e002487047b38cba1ecc870406780d2091c03385a49f8736146f78e0904fe3f0c1c983711c693f0e6c28679048e0f14a2286990cb20df47234ef784fe16542d18ef7073e578c0d983c49def38246edc6d31c3909fe13f826d1c11137e26f95da9b8f519c4f54dc5977214cc5e34dab8026002c0524da59c72092c7074da19b423f0c6e2837906d6371a6d0cda11b4a3bdc1ba8ed69b4b0db41bd8eda9b4336846d2836f1b5537167e18dc506e6376a7e1c37d06ee0dc47e155e5823e332a9f7c013001602829f2d3e527de0b4415d8ce087370e6c14084650781578e1cf826eabc302cc88580f50f021ef2aefc7b50f7e08c40028292abbb39fc74484611c914e8e22781152745576e32d8698a38f16e48e355898bf65622aeccd8922fe392a89bc191022a080a2b2d1370ac9575e0b2913704354c062e79300a78317043c993c0abab112492c55d382e64ee2ae8c45f07853b7612682571e4137766cd83711cb937266ee8dc91b5a0db476e4dc986ee0dac6e44ddd9df237741b88fc4ab9f327425e900cab9b007400780eaab97199451753eb8a76033caaa8131a7d604c2ac6d58d1be5572687182ff215953e6443918125c14c3e107930f21c105d62e0817529f1571e372836283f7070c0c0842503f5571632487f509161fe43d655498caa1fe4aa455c39bea0aac71253fd8a6a541a673d3fd19cd570622381d114631cbc518554baa960a9a289cfbd0a263f5aadfc1c525dd56ee1dc8a7aab731aa435283f6ab67010411355a580620342ac9c25928353b8e7658ee304a63ac26d1cda306ea3ba2100c1c504014ff6ac993fd057e0b0469553fdab26342416593fcab270b3416782c31a05339eac98ce719c60b449fe4ce7858e339aac9cecf19d60b14779558d9c6e0964733556f9c0635fc2b08df8903719f440d556588da0f22aabc42d240155562fa853b0c25554e2ab855b0e0155461dc8c00aa9f196490f8698aa7b003400483650c62091a3d9c04f1c7a11fc0238ccb008231340258d85004e08341ba815306da38dc7238e390cce1ecc70f80b12a7a088c15482f31c861a8485290bd0eb60a54029805507a6352470483151c7554f60238ccb0096361471b836d1c720dd472386670f66387c058804f1c7a01046268027049209e4130953d1c8238243b687f7097a192402a80832a93059424647b3809636140a9820d009e38f40238ccb0082313401382db0446092413c82611c82382425e86490ce2015411880cd88fe1eb43d987f90ebe1dcc24580cd01015506006800b07c60b6c153863706cd54f60278e3d08fe0104626804b1b0a009c10681531c6e1d6c13080551c11429628490a4aa77072c884553180521914284952b897a122a6e5cdcb1ba60de46d15529883e41529cac5b3272949e637b9278aa0f17dc30941f98a6a07de0fc883703ed4f869f083c2a45310e491453658b524d922b1c5a90ac51bae38986eaa98b16ccaa745658b561592a5ec137298951162e394bca6bf0844a22526d8c0649b294fc5bb253d429601a90a4a47b485c91e515f8b5a4d7a89fc60922bd1e76212913e8b9717dcaa891d08afb1bdc5d741f781e214d4a8386150b9e172c2be81f70f3a560aa92c5d710e1546e29a81f8aa2314f4a0255078a6a184c0fc8836aa0744a422b93018bae4c043f54ce78592339aa7ec5f70b52450aa7dc023002205e2588c9b700f22c42a79c65d2071066e8d4819aa9df15742ad8364a9d346048e8520b8b6a4c423c5c78b234e427c41d920aa4531d543a6520ba682173c914458b8b6a508a0fcc1a3213e03c40fc81f70b16482aa6fc5b523a153268b18614a34310f48d0915aa977535c36d54798b8e51e2a4ac69329291e6e023879aa42316cc90854b58b2e0ed2a59d4c30e0a4712a4ac68f0c8151c63598510a8c7170461452ef8ab24bbaa04c2b91e891cf62fb873ca80f278c9bfc53517694dc67638f13057a33ba9b6c53d0a62279a9a5c6cb0e911bfe315863d0dfd20b60e5882ca5b31ca4966c5f723a249c6836873c8ac717cc2b15267864e0ca40ea526584860c5a915c69709cd484e29e807924c947f60869548a3733f647fc91b3859a3baa8d0c24306394646345848b0ff2213a895c5b323a220ec4229518a24f20e48a5910ca23b4dfc18b510d8bee2b8a844c16524f1417e0b29370978b12942c14bb786ba05725cbc83d280d1e5e19e879696ff0cf49b74b738bd6079a5b8c59d030e46e2599c17303612be62ca921295ef0f4471648078196)) (q (ReplayFast.packedGroup 6 0x774b294151856e0b3c66486ad14b658dc15b82cf1992012401682c31c3e1ab4b238a5b05520dc41be964f1c4238c423583e703c6054405c80531a8e04e4075415188d60f9c92d82150092120403681e30172572cabf80eb0962157c09c80830ede1e240b48151220a48e487c839300d50f9e1f3841aaca7096c1268e2d04fe388ab22d6451bf159466f9964f856e388ab26c2a910b6199c863964d2c4609c473482bd1c455936b108271199d559eab38cd119920aec66c564b9bda37fc15d8df4ac930dc4710564797f20adc60656459d1e0adc7144f7b9ef6360ab21c5611d25590671682b71d3d58fe024849b2172127a52dd63f059a296ab1fce2f056639e2b1ec84f10a255243b98082ac7709f40d483c8ac733324718837906fa3894b1bc1dd1b0558d6b1a8ded05963892b1ac2b9056a37d23b6c76d2c67436c3fa56319d3e12f474755f39c5a0ae473b55c384e2388aab3d5671c5e0ae473c556785a20af4712529b85524a6cab380bf2c56198caf99039009e0104ae182af1b0638a462581272c6238c42b09563134d58c6331962eab87559c05f962b2536198c15495c319ba58beac286baab87559c05f962b2be60104617804f19a60aa494d8663207232dc2b0962f134e04b4ae18cd4ac5f1bb4b16c6632072558ab15d62b19920aac662562b85820abc6f65627855e3892b12ccd1055a3322af9c2a929fe4a6aae1c6cb19bd02feab3929b0552387c66582b51bde02fcae1804f29fd570e15482b51bde198c81c8d850d7656147238e3d0ac2180c4d380cf0de62f9a872c6370d7502fe66582b51bde0aa4331903903ce1aec31b8e450df6332c15a8def055253fc7238ccb056a37bc15486632072558c6c28009009e010471e8c4d0ac2269c06794ef025243946a48e3f0fee02fc36388330a2a415c7205567a5360aa4b1296272c56570c0f181db2ace436435d55c3abe60ab4ae1556783c6559ab15cbfb05562fdaab3c1dd2ace36141558d7eaacf197cab38e4706fa37bab14c4b10145559e0ee95670cc2197c155956f134e58a4623803d2c5558a60969628ac570aa40ee95670cc2197c155956f134e03ac05b8d43024a58a66fd86cb1c09589eb1282a925362fe470f8ded057e38940ee81e303b6360c86c86bb0cbe0df4718562583de4a6aa51c6cb1c654a6e15496232c42528cb128c0d1c5e0ab41558e791bfe07740f180471b2a4a6c075937500363aa4b1383751cad589615482c705860ac46f68e2517f2011c0ee81e301d64a6c00d93752c4e5894710562787ce1ba41b356259b060dd471854a38552588cb108e1f1c862fec15b82bb1bde38e402381e301d64a6c00d81dd1b0a011cb1290c726ea18a47238367294558960ee8d85008e0f9c9ba8e3506ea391ab11d62305920af470f56239c5e0abc7215621999633641588cc8a12f05fc84b511f897a447ab0fd083247158768558576ac3716bc2c3522582fe4892477c8ef0931586630181e6ac2f01e4299812eac2b05cc2e081b6900f128c27a880720d5143e06786b30a1d0d461a880990289493e27a95368ae713d42b9924eac27061408a9080ac23028c62c4133865204cab07c4b1091214e466a92c91d15583602081b0ac17040c8405609830a42041869258ac0f1224b02c6b31d1d580e5a1887f110e427c8c091450b024742b00c1c30ba557fe9b089e9271557f68b881b8abf71e4c47755f98b4a134c0dc55f7842a08441d5552b8c9254aaafac1d10e5e111c1fb55f39c3e38e41598deeabe3113c08a87510bd217b429385a1040944769608313267d3ff611b911d1ff9488e9119234a1e742a435490f3054d4a7e379929ea20f108c2108b6293e31a844f880b1220d0a4e35080b101b2431414954e3842a084c1fd52698302538a8f4c55b06cd450e0af914283fb10940fe4a4981ce0bf23eec41f0e521bcc206835b0e161f742e794f1110221fc2c092688fbb1c2c1ed91e914921f72af7d1cd022d0e0e0e58382abdb072c0f355eb8de63bcaaf4ce471c6a0dcc6f755e18de61bdc56c54ef9996046c62654e9a16a0362a64c4bd01a552ae0c3888aa9470dd471a40bf817e071408b53dda7ba37baa1dc2bd1d6d4f7670f82b51995375e6eb86f5134d4dee37986f717993bce37b897e9d7b0844109831896e3060c5b84dcb9b964df49bd8f3e9b973b3477982b11d79214e6e5885327b9506e1bc8ed4a5db0dbc28952279dbe0dcc7da513784ea42fa501c02d2872440481a4a0185ce3cea4fbc3e306cd27c632882cf283527a602294aa934f27c44f492e9134d27761dc91bc939f53a444349a7939e269c4ee8a032732280c1a489f6939f273c4f8843513d1273e4ee8a01134e273c3ea8a02940327744e789f113d247c450049f1a26e269c4f881c5256250ec8df89dc93fb108c84349f193e244dc4d349f1a5da49444f886010ea6489c999861d13ee27f42cb85291063128c27a8830a5db280c92889f10b6e46dc4e7870b25da204a4a5c5f70b6a252ca94543b939e28065008a03272b1c2c9ca540b8ab616920fec72906b6101c0fe45c58b8a1a0a89bca4d1405444e2249136a0ff061c04690729f87408477c82b71ec53bde2da94c908ad376ea518e5e962310b41534a659cbe36241bd8e6c93232644588807d00ee27c24c8c99114c9127632d849c8f671a84a1d47698a02) (q (ReplayFast.packedGroup 6 0x17942d25447812a053a361cce519f20adc68e41318262183a360c6c10c421b0aa15c2e710b54fbe35c953ea7c71f9c3df47838d3a1e0a323c647097a43da9eac2db07c653629e9c2772ad54ed63509414a643177429352b58bee53e496f52af823a30ba680cc4b189e0f4462948159a0233941558cf8900f05fc9da91a927a51d9e37b93648b1f14ac25185550bf212243b388270b1e20244008815100d12d60bf870b295212d4979504f889e413a8afc6f50e16457a951c7572546165499952918b024512931c10521011bf62d686f10df9473e88087f4a3632934504480789fa01b440350eb8b7246c286fc0f10a66128c0be9291238d42be9df9374a143084410782849037437c40d48038b56122429584a3100506ee0dd83faa0ff392c8e78e5ea0d312b4a6850678136300483f81b103064f5282cc71106c5415e017952a9b571bdc0b29321043532de79382591e3929666f582591c29215e12b8dea8ffb00fc0bc46ef86d638d2134c5b502fe4822055c43b245202ac2f692b482c3196437c81518c621a620a1c0770386416209cc85b14b102fe1ef8362805702fc0159650817f00ac05f8f3b1cc500ae05f802b057a0ac415d81510d5a0aa409c964b1ce638e413890aa827304e40a18cd320ce42aa0a1d0c7044219a4834413984d237bc6628df90272498c6fd4139827201245fb8143188e09f41cd81611bd6017495780a5035e133c1cfc5a5073e4e3a0b0c75b1a86015c3388161046a1ed43f387b91c01058613e846b070a0f020a1c645097e050c6a18161061637ac70082758cde42ba0b0c25502c1050e0598053024609d209cc119027e04e40a18c471a8637ec059805304eb380428b90570dde03d2134c27504d11e0e339851701ea1afc377c7e70f0509d63fe8e3d10ae332a05fc02b057a0ac40a882a904ea02fc37782690ffa332c8758e408ffb09c489b822119ad09a66f782691bf91bbeb2880bf1cce00ac15e86ad0552188c89b96208c470aa487542698da6381205fc27500560af41588151055202fc25884bd096e188c13486ef044242b40208c2e8ddf09c413b8c4c84d337bc6628c4704d209f401e8dab01d51a1e2e091828c47594405f84bd04ea00ac1588e3714023142134c13f0286316205fc0bf04ea09a4110802b017e09a4327847f057a1a8410586ad055259348568cdd009632dc87b87f70ffa214466d866f0d0e1bbc311426984ea00ac15e8151198a193c3508e010cde42840ee8269090e12342af83312add498e36b8e04a14349cc3fb4f7b84aa498a3adc03d027e240a134c0392c6d02fe13a802b057a054405f802f007258e413482b104e63dea134c2b127c6313205fc02b0562054405f86712ace02fc338953102a202fc3378e00817f00ac158815127de559c9f7953102a202fc9f78d4302c30c2c6f540bf849250ac13a864f08fe00ac15e820b02a202cc85095c3109a213c42887f90ee6123405f826900a6020c3ad8161288e097cb1cccc52c6f07746bf5447998e07746c040bf849200ac15881511bde382405f82630232511c62655c38492193c34555679bde38241308e36aa6309c412f8e0c84d309a4624825f188d09a613482731bd550ae3279428a7df0924931802b056205447bd93e304e609f4b2853e39bde09dc71b4f7b988e31341388c5084eb00ac15882bb02a21ab4b258e391ef60924139827504be314c73b8e0f24c719c425e864f215f50a43fa4f7b8d5a05449f1964a9b07011c326c2a9215900ae0a886ad055237b4711802b2ace389402382c7215e387a015ce2324c638a432681511bda1ab4154964d1b0609dc1388c4b2c4600acb1b96209b0738c432784b1215a088c006804b008218a432e8d83189638b487b87f721b63dea9f1c2a927c6559a87bc03921ed498e0a88ded1e770aa483c464d82a237b432695c30c9a05446f682a91e7644dc7164f3b82a237b4154885f1e76312c0a88ded055242ac7148d8327c63324a9887f721b642b4006885b044638c43148e231ef70dd47108365070a0e4c703823380aa19c412a82328c9b05446f686ad0552588cb108047215a1ab4b1196211c3e0b1c71281dd02a237b479d8c4b1b0600ac8618e2880570aa40a88ded0d5a588cb10804726ea38c4326802b0ffa21447bd8e22a1d719748634f7b8492098413c8e071c5a19c425e868a805700ac15481511bda1ab4b119621008e4dd4718864d21ee12f48758e2c9e7705446f6878904ee388a3c4c2a907cf0104856427f85523cea0a8c6ad14b6591c1618651056e0b3c70f8cc902a2312c01e813f2c9e11ac13e839b04fe0294054805f035206bc2d28f7b06e20f041cb8e2084ff00f470f813f055209fc075439b80b6069c050427f8962387c13e813f2c8e004c05b93ef1a8e069c0d481af1ef609fcb2082671c0e4e3c1c9964884ff134c13f85a504560e6c18f4267849e19c402b942a82a3593c16182b71c3e05443698e3282a30adc16796390d5a59040a882b7059e33241618e1f0ca2085cb2284bd04b600b452d81dd1ef60f9c1338e070ce20154b1e868a87cf11ac1e48169a7f20cc20a8c2b7059e33241618e1f0ca21ab452d816902a20654711846b07ce38c433289af2c820f0c1e4838504ce381c338805524c61ed441a868b0edf12c451743e7856e1ab452d82cf199207741be8f7a82d3) (ReplayFast.packedGroup 6 0x52344b440ab8eaa02aa0fbc14303ee186e3ac86010c36165421c87a083ef4e6440081f68c67050c7de83cb002218f4011862b06ce1bfca7d95eb1cb63664af38e6d016a4382260c0f11aad07de0a18335098207dca4b88e70c6620c629688dc8c6712049fc88e3292e4ad447341f789820cd445185bb0c66223c46e81f711ce449c81e41f7911e228c24080110c7a18ac00c81f71f7a236c05188e30df2122403c86f1194118ce94088e70c662372260c14309820d0c21a919708761d542cb847b29264f822bac2792b5113069108143828620c42ba88b91062130447e896712de46dc1a488e691fb22e4a3c84c0917320c4260814312c622e4928904b291a24ac47e889b0652473493488e69173259c49588b90b761c2c24095290fda211491891eb0dda24644bd4967a4fe07da4b1c8310aea050a48cc5bf277923d62ef857083ef120400884830032170c791854b03ed22d62e3896a906320c44c18335116a14b44b848b59062260c26090d7111b4ad44bf4831a4a21302409c8e710030d244b744c79e2634f415a8f728983050c19a801f0032130426392811006045c8ea87530c7a18ac7de86f91002223446088b511461bc40788d7c900318f43158fbd0df22004008801923aa028c3a994e7111e238c03c86f11959200e3a98eda9003128c4b8889f11d614ac72744c78982050c4b4860b098e236c1a48962898f46dc490841f0ea6113c74444c1828613044b3857512d1130626084c7066a16c4aba883703465294076909f0bea13d40a18801100624bc20f8813258a23aa409cb3112962302401d4a7249223aa400c5b10c67449caba44c7866a131c260458f88961c5c19f8ffc8a9b0abc66f45199ec63e7c1589020898f14c42fb94051072452c5718970898313044b744c3889e040c18d44c193060cd4240852b0982226c2a9854d098e130c03c84bd11721464090833f1f411466240801f003257bc6bd44c3866a260c2a9852b1136004400c96110a5613d425184c32b06146447344c38b6e12044098805098612249fc897a8a3306142958830898f226c29584f50b6e128c2c78633098e20040d185192b0603b44739249067e113c62c826f063918ce44d848100f222e49fc897b0bf21bd4401458f91361204814848912f6163c03c93f91171163e2409029091225ec0088019194a4fe4051454d9136260c00886330c56006434c88fd014a1a1403d8ca4898318cc315858f0d3223f44c186850a5616dc2518559090615344098845100a469c90d84c1242a24ac24488b911ea25ea2a6c9830d0a14ac27a84a30a3203b41a488e721023a9474a86d70a9923d62e0896a8b1f0d544c1834911ce582c2a6c9830b6e181c2cb817b032224ac385858f292625ea0fbc0a109d1050e4b081f712ba16cc19a854d112a14d46e988f5090617dc307883b108a20148fc894d028622b45a289c102f6163448c871721de47ac4ac4143a39a050a0fbc54d1dd222520a1c54d112a374c47a8961066a235c0788143115a07dc8ea895c83ef03c40a188ad0ab2120c29a81f71c4e109441d8919100a25ac8fc85c71299050e2dd81428a9b374c815895d0ea623d44b08481002218cc31580190c3e15349eb88ad129a1a6405394730d0a01f464f502b9ba60cd481588d702022582815d02b129a522c456894d12c241c44ac90d78b7e524a838d1b712a224642969070a05723d44b08531280a20ec4229205236e2462713c48125c24fe44ac461f8aa2187a6e9cdd3112a0cd424083f3129a389c4ae89510aa22584240863d0c5614ac851895928e61be4378902a9c4f254424083f3129a17d42988e26a0e34b8441d884524dd3ef62de94929e4712042418f229ba7374c774895c9e47170c2a5922a9dd3254419a87530c0245f44a68533094650944568e4f11ae3b6e9e893329c9f070c0be94ea9ba70cd429a85f71ba6412c4a68e27a92225826e9c5f7115a0cd429a896122da497a6d1c5a920e12cee7388e271c9d25de0e18b3a92ab374c9ed83731b4524f6a4493e49247049ca0b49078a26506c913490586d2368246fc1d921ad22ce376890490e74314a25486990d2115a19ac977066a255443988df116624f48db87dd124522ce4ba890690e721cc459833512aa241ca73893d12eb1cbc4b9c60103964bba2c3c5af081a161a483c90710e622cc4bb89750b6a17dc8e88839229625cc571893c92e721cc459872f0e96180c56f8972920f25dc19a8955149a237a47cd1eb0de221bc8a5913c90e721cc8ea897490e725dc24093f912e60cd44aa86f1149a237c92c833512aa293446f8447236e24f449184030e521c2c4394389aa4a0e223a5c1d125dd0cd64bb833511f225cc483815f26521c14218872f0eaa1d2a483c335082a072c97b81e891f323e44ba89770b660cd424093f929264ee4459859702be508c82988de91f34a8c19ac93d066a25cc31e862b0df625dc24085ff273225d219ac0230c7a0d9c49e8977002218cc31580190abe1bd437f8ee912460d6c7de80b511f2091c8708f231db6092c10c8f7d066a241a774c9770b5a008c31e8367127a17ec39484072a7e450c2af86ff12ee1bd4008862b1ba608a420c8fd69ba74f6c6e983711dd154fe49e84070e5225dc2d683b90b0e22caa98c27b2b654c1e0b2817f260d296e52d964aaa5714a4a408964a9f3)))) (q (q (ReplayFast.packedGroup 6 0x10dc36c865b0cb2460a695c00d014933ae0c4955099c316fc5c046898c8a1a7495e868899771a7435e4c8999123cc265bc5c11701329637986f7170932860258226993f198c9c14c8984b63aca63cc55d23d1309660b8259184931b62ab85990b2251a43e7804309dd18863109414845f19cc11747bf8d4650dc33787bf0fce1af23ffd4430f791dfe3ff877f01b5301e13c8226968b010ca344b418c96093c338868a95bf12c405447fd83521ff249bc4bd126d27062ad8557211d26de37b9084935b014c09080808a7f048c29f4769823e1da229fc5010a7d2616339943312f7287435f4975855a34aa4b9c97312ea33dc15d8d0292eb0b4415e8f3e92e734247a082b91f3125be8d6947f055e3d4a4b6d1ad1f15259e4b382c105920abc761496792ce33ac1558cfc92cf0ac41618ce092cb197caa949078aae55622d5c5ab23cd20662cf851e8a272064913851290334bb44834783896202f23b4c0570f0514fe3b484b90ff6206429f4783815e1e0a4b1ccbb1a09205640a89631d960abc75d496385820ad479e495dac564f724a4c1d1168112563788494928b12f4246439d8b460e7249bc02f2b8924be01b9548925716e4909480d80762032260c5fd09811da6327876892330b04ac949178bea368a3d9c2b10f652406aa093d4817f0e4405f46538ca643da47ec6e124c11f4e22587d291cf01049e948e385ea4fb2063c0c71201234e75e91a0917310f4a9048a98b7647123cbc5fb25bd1cc6043879688b3070c2fb840308b1090e12183b28dd71cc4375489b84f255aa44bc603093d224e42d961c901b19544068206845b0014001822d20692236024946b274202f21f2c6512069056e1f2815b216520c64db8985117626b2413c2c305923312400cee5059233923a5c74b18da3c7412e8f268e971d2c128825319111d2e63c82551f111c363a5870d1dc51d2e65b8eb08e1b092c1278f888dff1aa48874607844642b4313800b054d1566a6b86d8898314bc927442f9d5a356428b8e9c88272af43788ac0866b113c38640ab815615620a1c15f242102ae19a86ff015610bc0a1841309824ee4a49815f0b7e25942d985f70c1e20ec8d3921125d622c2260c143085e104c19a86ff0de61304975896c89834bac82f88b088271bfc217880102850cd605593f70156574c37f8415039610bc0f88143066a004400f8019022e130444d89a70c0e49f40af931703ca177c20944c18c7a18acae986f90de6130237fc9750155156621781430ab21bfc1a489508ab31bfc0a1842f0ab21c7c19a85f70202225493b85351072202492789508e3f293403845599aee02ae2ac8755015624dc37fc42f149a050a2acc42f028604042ac45778b864cca2acc42f03e202ac19a801f0032045c44980f11ab110be0a186ff015610bc45485bb0aee25142ac81c50c0256fc39192b11f7a245c4a0870b264e17ec37891eb02be4c54437442f8aee15640a189750e3e10d4829892b0b2e1c2ca49897b253a156438f8415085e18f498b85df227d1c7e4ba85770ab2050c4ae871f12561c2c3a5897b0de247ac437914b12de48746bb890e8e97180c397874a8e3f45642ac46078a6a14b444b45778ab2050c2d980ab066a120424191bf0dfe22a4303883100da17dc91a883b104e1bb444689410b7e13b42bb86810e3d22368df80ab11522b7c0a14827828616cc05585f7246a20ec42284832462412448b8705032243bc41348318bee16cc240922302be4484413cadf1281181e454893b0a62501441d91a7108a20dc2d986070902209c8db8916904f4bcca5484b5097a301a37fd1cd0ab30cd40a186ff0ab2008c0088019003e209c46488e70b6612049fc883111c64b8441d8845263d156637f8335028602ac2ac88d2904f02ac57288d28ab3239c4518831104e072c24285590c061cbc2f74827a512238a37fc0ab12ea234a30fc02b1c85128e4218787025d07de3668e9c8287050c055894903ee448c47586ff0c3e260c2d88335094607dc0a1952b01562524303872f15ca48a4497896129860604a838705106e427c95588268c3f02ac97c89488be31d6430f41f792e20cd40558949028607dc4c188c10b6a17c44b49575107241bc4608481111a448410d897e911b1204008863d004618ac37d891902f117c60fb898312e2004431585f112fe180ca7b82291226072c29685f5118216d427a9575107220ec40491a7111a10540f580cb28e1223631e88c10b6a008c572892f06ca0f0c9ae86339c960dc46f945f183ee260c4b8919f12e2122424086390c56057c91789130d7658120fbc971090218e4315942124fe3ef448986bb12d2581c4bf4143815625242f881f71f7a10540a181cb0c02008c7e345f183ee02ac4a48143118225844b987231f7a161c4bf413380ee04ca0fbc143066a02ac4a48983113e23040e585350e5e4bbc2f8925f12e220e427a88092a6e35dc4894143913e02ac4a483350902008c0a188eb01e207dc4c1853527f225fc9708837213e546c20e8ae5125e21b44b094c3082a52c498641f7866a227c0a188eb01e2006400f81170c7a18ac7de86f91de6355a0a1c0ab22462522055c1f7028618cc05588ea8c6707dc319898302860cd40e1888d1182174c21288fc911b12049fc88b9111918ce0a194970c6523f6a9c892e917314d4298889f0dff) (ReplayFast.packedGroup 6 0xf9c856804b036141e631490e48e33170483c90af0d0d090e38c8242a3131704927918896032c044d8807d13c52c0603c80771601493623384691f0108fe38c823e943b21f49dd4849a6561d421a7c09b069d1f8e35180550e7319cc1188a1d0d791c9e15482ab055e37d49268cd08e4b45cc4e840bd817a0c0a214c7270e4a10a4384871b0e721f8c3228848a5031b4414651738fba277a845d08b24611c7638591730e3949d698e899c88b3108422c526f8ce61afa501c24d140547c675b93a493e30adc4f8453f805e14fa4a2c6491289224e42f8892873b16741ce4ee3890647c25f2c72f17c900b60168ee29de7142477946ff85c61bfa48cc64b123149ae0249274896b16ec25a40cd80520332934c55f2c1d497e2e395f88dfb17ec37e427584aa09d2833c48120cd099e3258266a4bb197cb17511d84264472928d31329de0484957487b88a221ea389c7190e2543e687c84eea49f1b9465b47138b3e1c4c94b523f8a2e2612917c6990e1930fe08e8c3e867b08dc19e8286a4571c443a45165889e4f3a5cbcb9714d713d48b248678e2e0644226886714d5489e8ca87508eaf120c2428756a447133c05241bba0fa06ec320521b87be45fa27bc29909ed45962959282907b23b49b74613a2ca555228dc52d0a3620f430945218a4202aa909c0ab270147c624292fb0155110e1678cd08373061c04281b883a30744221932e89ef13dc9d651ef922e2e728c6d1ef1c91453638b844d28ed42962278e2f9f6a4cfc0558e2e9f6b113caf881150b46080a329ce731b16194c73e4be7889e0c6a5f2c44703a20fea5efce091c8209546264bd185f647e417f4bbfa29a47425d0cfb51e4a0e1c7e74b7984764652567c40307512a4e0938e3694d74cac95c481b95261c323acd0bd21491d5e29380aa8d3f44ac5a945778d3e2b3c40d8bbf0eae2e845f3857717ca44acaa38b788eaf2f9c2bb939917c91a7e34f857717ca2f9c3ab8ba1086a4e545bc47578d3e46348cb45778aee1a7e9098bbe8aef15dc8f88ace8aef15dc5358757284915de40d8bbf0aee1a7c4d3475790361d5c5df45778aee53845ef457790362efc3ac90df0aee2f4290ad04f134d484e40d8acf236e46fc5bc8ba10fba2f9a40dca4d17cd0ea62da916523a10e9e1d383a9103548469df92baa40b0d946d051f9808e089a8f1c215041e36827dfcc9d1df2096c80d4f8d829a00f40a54f7d857a322a795cc8d04aa3caa6dccdb91f1a0dd47bb4f278b6a488a361cf271ea61b0c15a8ee49833478c7df4c1386fa3df25f9cbf318260dd460c41518c5205428f4c3bd24891e4e071809b0b8e494c3c99508a3cf3abc1be8d9aa3c73bac1b98ffaa38b015433891e292eb25d47cf94091a193f0625e8eda92eb25d47b182c519fd2a4e7758a9304de3e3c1258f2c95272a4c6474ecf9d9e3f0415982bf1c3d3f066f782ad1bd93b3e6fa8e25055638e2761d55f1d8656d47cf4ec3a66a0ab47694eb78906121428f80aa9b97372c7e08eb7055a0b1c7614eb79d9e0aec75b4fc19b964df41668fc09ebb120c24280ab0a92147a67ec0bb054d33ee060814a8b5717e42d54975855e0ab4697497392e633ec67e82af12e933f667d8f5d058a33f267dc2c705920ac467d4da99b52367a520ca411c9146b611090ad008205126d7d1ad1b5d3d5651f80bb104d3b567bb8ed505863eea765c02b1cd138be96084f09b5f36bc76543b3ab5e0ecc0ab92c2947f00ac6718a3f1c85338e0158e2e947f0aac6ff4827947e209c6ff82c119b128fe6f78a3f1995259e4b38ce29e8f0abc6dc4db19b623d541ba8f46a28753fc4b6496fa2425504114496d92de25b2684c2ab058233fa67bd1431da5338e6848ce3059e50ea671cce3056e33da8d6d4871d760ac47724da99b3a0ac46d451a18586347233ac6750d3145b67658db906e23dda8a1cf45056a343289eccef1da60abc763480190023b2a893c2c91dc937567fd8dd506fa3baa890c6270c52497415343dd83860f749634f3d86c60d8431b801b054d36ce15b8dbc9b5f521479e4d9d9b6636bc1618d9ca20f0abc1588cc303de37a2881ce9f1d1e12dc74b50f78c4a4a4a86bc29b05f932ee3378cba87ef072c1fb508f8e2a530a842ce0d1cce093c6f9507f988e093c62450718e561b843a84dd3a0be374c82487b72095374e6e9905f9cbe392c83f836d06de36242ec8e6ca0a70fc488183f6a097397c6f983771b11412672f92d11cd9374e6e98a6521660034ab54dd38096568c31490e096772cecaf18dd3079e388230ec6010c3940e604881b0a05717a42935029987a3ba2813c1c5247d3ff60c281b28947128c9704fdba07a05f49354f418e5e0fea684c9671d9e3d0415a8d089f8f441c553841f15693f16aec8df306e639b27ccc3e92b353e26b1196209e7f37ac6fb83871be13c9e36182bd059e3aea791cf8d1d960dcc7bb4f1d8386108443448058b7220148d3928c9293111c4a44ef38c9e00d42454c3d9de604940968c3c9de731340918d489dd338fc62c812719a93b8e325825b20693b6e12a80292a993af60158cd91c5e0ad46ff4e898cc60bcc81c4e4f8b4e2e04713d33d26d216a42d78a789ba7578c7264d7da00235f47e24da38422084c18b4d7d87a63d8a644cc8918dd08fe11f83b29af7409c7ed846d1ffd0a260e18288886f)) (q (ReplayFast.packedGroup 6 0x1e549a0419b8b6a05f40cd9340a57703e414d94989a57005469552aba9f21d4223ec35708f947168e28fd8a4e34db4a03524d80824c3a91bcc631c92049c66f52298b2a1c445c040bda18602f2098c53b0261489e11d92268fdf17dc3f74401884210023ebc2510fad0e6e135839a86ab0d5495d40d38972034a4d6c2ab1359036615780d88d1319bc34445218a4248da21bc343086d0e7e12e839e847b1914a1a4193832608f28e2c46324990d3e2e3834e89870d14261458f95ca163a469c13725551d5e3ab88d2a38709548e24793a9021e4a28dc5f50a352cfe08a80ab25811cce3998b3ea34b16fc9125149900a20ea4f1c53713c54506a6691410b06041c04c90a900d20c627c6c54f068a45249b140a78a92160c08394cd1f1a12b4053513d8de2273a684c535177933de67b8d092279466618686daa2fb33fc1678ec6a293153ca2350df8b520ff44e74dbd9b7a3e942b08faea0db1bb44e743dd884a0f725dfc5f7177d273e2fb89cf26ad3fee20f8456826317d406781309f07555483695550a7620e44048f82976714f429d8bb294ef49dc8b194e4949738cc2378e1e8fdf49c493b443980563aaa21bc4391b461d5491484390e9e4f3c2ef84368c371bdc3798a768993186c3a98fdd238618043a9942529c245f44018a4b14c613244f68bc917762b0486f8a5e89933fec3f78995143629145338a7326d6108c26447efa3321fbc8a489a717b6437c5f647efa7aa1fba7fdc9fb17aa15dca0a8a6e9497200c3a9942514c60f0c19887530c16292c3a995b10aed292e19883492bc23fea1c7cd0d14963ec2115c22b0e0a0e3a61fcc3f1875328e6518c3b0a1232aa525c5091f4d208e6cd96431d5d17fe5258a0c89fb17fc8d2848702be208c27e47858f0a5392a0ac0792bad50263949292a73f2c9c4834823904606622fdc5fb273d4fb622083b4a23305fc2dd819f223248c23f7d5d715b11f3614d94ca8f0b1f343f541358fda1fbc8d38785026a06628a1d14310294f962d6871ca6b700fc9ad539d81e22a727d5cb0b02022a0269ac15f26c1329e69a8ca7024e3eaa949d29327394f8eaf38e5b06fa37c29f0cc4d1c82096c6f74a9398a22a4c66753dd82be3f129edd37b2b214f56565807913554f4e5488a4d16714f460bb90a4a36346c451b53ad888a3d023b2c2a9083504d63b28134a74b313471e84bd1c814e8674d8e47025a31823e6d14b0f994e7e2fe8576a6531c149944f7d98663df4639539d8bf64e729c1c4b10d314c4ea418ec2a40b14ec4d951e5801a011490245858e2e161264acf5b1929403e312900e886f165421b4bb5976a2f02807c62f0d752ed69c185370a5a2ed24a2c02f1289400e297853b178d3e561728d2c9aeb07bc0a74d2782b20d8264ad00f192a12f48014cb3996635d46934d0380824382290c483090a1482659cd031965349e6b5811f1f29340e68181251a4d35d6095811d1ae934b605d91e4997f32fc69285611a594b769898c7b1a0604a47ca48198a3e206425592dca7072ee42958bc6a64f475c9935381ac6a3342999c03f266536966d28df4a6fb14ec581536fa7c61afa9b4c2cf1a5d4cbe3709522a6174c2c7668c7b04b63e5a3dcd3e30f714bae34e8738a02b12e497543b1876238e2445c05b1115401602a932e9ebf45549d94edf9e9a3f5415b8ede9deb3bd415b8f5e9eb73d6c80284bf19254046058877e9eb712dc25c8c969de33bc480a4eefa01e3bbc12d8c949933319464c82b718e93d667ac901099134da46444ef19de20adc7ad5369a6d2093c12a8c649acf357c15b8d66a6d33bc464b824d1e613d667ac82b71ddd02be057811b25854c7e009800b014d4c4e989931ea68b2db445d8bcaa103451c840533d9bea353c73b82671c1d4cd68a38204a62704b40938d2687634c4c6a7436987de1ba41b440db90fa0ec206bc0d70006036a999c83f01414cbe0148080a64f19fc96e531f986a4c560958c5882f3071c0bc50d5825a39d23ebd0d50fad4c4e0908c528737017401e814107354c2e9858c6504ba3bc2985c25904ae325a97dc66f0ce63cc297bc4b109350e7e25e839ea5db45aca1a497b8ce625eca2040f580a6048c07a4275897e09d2862c6710d16213442790db0ff208c4000848a81b302c486280d889c7514427150358d424c2caef4b4183524fc256ec4d7218526b612c864b0ce22d04426884f21b61e94118800120690e7e0178649135a2b74a1a439b8736029426884e1073d138e01e814109c54bae280880c9de719c434588352bbd1dfe01a94e90915140e01a82c90a121dfc77940d38252140c06952df855253fa968c5dd273d4b160d481e4a587191428494c8945f198451747e18fc22842191d26706462712920c4b10aa5280e3388a028b5f16bc92052bb813a0fcc34b9344a1a3436c86852af855203aa955c03d2b0140ae815874894ab573c80d47e18fc2299a4c5c98b14aa01ec5104a4b94a60d2452552a38e7e2db2505ca0b16452dee5bd8349170d4a762a7879322714a5ea7389e0a237446c2f752938de253d2946c349179d431686294369b6729b450c834914f136a67188e47055e33726cecda91b3a0aac6d95289805639e2941c2c11be9493e68a8edf056a3d32221ce79088637d2893cd151dbe0b3c7ea50e58592333a75ac2511d6942be160912687cf) (q (ReplayFast.packedGroup 6 0x5ec21a842108c226fc144883b234e075607b85b502fa48242c781d488c310d4210845b82022ce221ac41d02f6461421a838b82f646dc5484289a9be03da0bdc28900e21a7c0bd838b08b6108c20f8a9088b70a24230869f02f60e2c03880f70b5e05fc07b85b50f1621ac0d0845b0c12048409692328c1340fc4df438b83961cbc230828902f61a7c0388445261a0d64a6185950e0a05fc07b85b523a220dc41d87d1234e0e2c9ae842302be2a6493692e5040505ee3e495f5089e18240e2873307960cd4055828900e21a7c0bf846101ee16d40ca91d11076210c8d387f30f0e068403694c323ae1e3c18887cd02f6270c3cf89c68f9b1a5419f83c305151f2614480710f921a7a3cfc0f70b6a474441d92e50f3d1f2607b894b0e4344ac59c469f8d3e2c9407b85b523a220ec4228b2f263622a234fc0f70b6a474441c914b221a2cba230c28908c21a7c5928721209e2a3a390d4e700e11a7e23091bf151e0404597446181ee16d498384608457530c222822b063911860bf80f70b6a080c301869f038a11840f4469f8d3e03dc8958a988d3f0a2403880f7081a482a2d7c94b152116ae89580f685130a2407b85ab225603dc9cc8b2485132cbc14485af0c062a644888913087657fa2d7c0f70b6a4c1c10142898b562cbc07b8289167116ae2d580f70b5e46fc8958a8e8b5f03dc2da8b2f23a220e441d906f234e16bc10d82028b5f05fc07b85b52772057c0ce45ab81ee16d48e88839107641bc8d3821b0406547c9dc446182be46a40ce443581ee0e069cc8a98864705bc90940fda04e03f2121c1572675073e21e824322b5062e0c58a8e82f7075407b926704d201dc22d8b25034210740bd8ae701da04545a385351651067e2d485f3246a20ec8d385ae83171c8454c41058f9a20ea07bc4c916aa0e040e78105146a10d407b806d02be16ec0bd8191033e2cb43b588792a3103de0e78323138a041451a890d121e0644596870b01ee1a7c10194ad169503de0c88b2d086a057c07b9385040503de1fe8191165a24344878323138a062cb0f8105146a10d484185bb204e537407e80f7083a0514190846100e21bcc8454435864627140e28105146a24344878b4b039e062c0c8961f165a586438594ad0405073e8db919723362cb403887dd166d041619189c5121a243c54a81c5039e2cc4a008b4b169203b40828203169e29ac408906f0b561bcc5aa438194662a5a191c323070201c45958b37083e10d45964323870201c45958b3707fe0c8c51a8435165a115c84b8b5486474734191479f8406180c8d24435a36e0c8e1c0807116562cdc54b83ff086a2cb45958b37070201c421081c31216046422588cb06461e7c07680f1169e56dc95c85e922f2148c36b8f90886b2cac59b8381230e01c21c0cb2b166e24344878b35146a10d45968b550b7636ac37987d52a32080c54b886f08764d843e48380886b10d454a4b35966a488454b4b3596562cdc5aa87d52a722cb20fec1c303f92a5654a8a9696572a548df8a96952b2d54519c3491695242e51a890b15ca539c59b490b88a207c45968a9700e227f45aa49098bee17362018f1c87b7173c2e683da8e3f01e4a88853d22911a7e841923c8407080c2648b508407080c38f8a9522b21a7a101c71f152a2cd490a820300e21c7c54a84350d3f1a7c5954203921228cc2da871f152a242c20e841f165606448898203169a03b429a861510861e1c2c78b4783aa499c97f490b921228cc82a87f1230240f42bb49098e3e2a54598925901da10745a980711212269c4858b4d0a6a2d1c22b8b5307fe01c25a3c7e90fe2068c8c0942c92171c7cb098a9492131c7c54a8b3101da242c48481cf020a2d1c2bb9433172e2d325a9c71f24422a5238fcb530e3e4ba49cc8b34a4e3146415682c71ee5133e26784dd0b493f0e7e192711e260aec763527185660b347b94fbf82e64cb25dad27117693bbe7df930b0dae3bba6adc2bb1ab5338e67182cd05963362671ccc505a237fa2a6c54d1c65187e30f82ad19c54f9e1b98df2a77f3814aee82ab1c654eee9dd82bf059a390a9ddcdef058e37fa94fd3d9253d4e5e6658cd1057e33129c0ce3704ba31426bac6cb1ae94a7e1108f889e2b58d49f3938087673c5481982cf1a7d0eae0c483b30755036e006802302ae036a909c10724253fc6189814a8d0f17043d793bf2ad61a1a50ed3bf272e0c0a3e6c8450e41124e9dd818d092628748fe87cd0a8303a42a04a1d892628724e6c9cd0a4d32d68d38845253d30fe9cc899c883310648ae4ae195c230fc090812719693cae7958ff0a3df15f45d791ef1749510637986f717dd50ee289917f10a54e9e04793a6a86717d42f98576a84705947935421951a2a2c53e939514fd4e26aa28b22883305cc2499420869b0d3420c9388a3c7478c5595421a88a41d2a0dc16b1079059e8bf816706c1505655994079762478e1a48ba295d351648f143b795d20edc1de8a42a7c30ee45794ae9944e0ee45784a1f95d20ee450f438182be0e028d4d1a923a14d8e9f09363188e09746fe53d5809a02f276ecd8104a6364a75ad40727aa3b7475a5407a7aa31ac1258c70a7ab321476e8ed29417282c545536d80ee04ba9b5c25318914d8e9f0825904ae316a9a0d4b102de48a2987c3650a254b066298c610e6a31723cac5b502fa) (ReplayFast.packedGroup 6 0x18e6a8689a68c57579c72d461f8396084c10a93ac8c1b06241da4609841e08542a3ce051cba0dcc7574527830a05cca60951c88e311a448a440589920854109840508e223945f2894308d224a43ee898088e3084c10a84711286072c9d644718842421c4c044698e2e084410a844d03220ed2232c72f14c1101619d84c912b50fc636780f686670ccc03843878426083c77d937900e10bee17d8dcb00e10cee19d838708c611bc6d14387870e0d3431f863b0c5a1bec35d833b069a01c4109820f042a3ae44b38f4306ea07746ce43878c1a0cee1a68071042608541c38411041e0fc419d8547080a35f476b82b70d9a3d2a1c3c34d00e218fc109820f042a11946e5838708ce43f42894387869a0e1c0384465869a01c4234838788220e1a1f8c34d00e218ec109820f0c5a1aec6e54387869a01c4109820f1df23d8c76182ab08ca471219dc471042608541f8834d00e2083c0078211002e0d0419d889111e208647768eb3070e2454afb83b9114e028403b8c6488e3084c10a83f1069a01c41078f491dae149c10c833b11e110162a3834d00e210141e98fcf08e240022a3c34d00e2101410982151e9a11c46be4527841e08547bc44859eca01c2241cd6900e1039e07380708903333c7318e6910ba388a21dc01104264bf2075d3d9215a011c17f401f802202140489075003e079a055c41700e1008e1a6900e803f535491c4019802247a404c816b02e207745bf40119dc63d7400f848127f2524c2df8fbd0156149c2fb8011112a235c4a688ad00f21e52008c01f09024fe47ae8fbd0046149c93b88430f0e004400c94930b7e028c52688a311b6223c24195aa815703ac00f8fbd0156149a075c02324ee20e48a5801f09024fe4075834d00e21bccab688b081d7007c3018023090203ac41d90d30af20ece0af8cb481d749dc01140ab803e4f34a494023803e180c24090d30af2057c7de89830bee524c2df89690b2e4fe446080ab0b163c9c475807924c6227a00fc5470156121400f802301d625844ac89510de2245c425894c81d757ac77180eb12e2293446e40eb804602ac242884b01d625fc48b896881d7008c2fb85b31d6e14a4307883b108a20e48a59527246203ac48b894115ca249a075c93b15ca2482011cee30a4d007e1a680710c7a18ac37c80110c72008c00f80191eba1d5407586bb25ce518421d8353044a57ac1d945478156151c75b45279026260a19bc33700e1120e05584850906149c07680110032028c24088db00f214f48dd812f18ae2374365850918b916be421840d23e914661668ed288770d3403880110c5608a44b3441b8c3e4a221c0cd7700e10bfe4b982ff00e10c067648ed106ea367a101d2710a323d1415d8fb0833b2cfc598418b9cbe0dbc7364167805639e471287271c7103de180893d00e306740c5807101ee0ee4add8331136e39b207bc18b00e206740b3922101ed059e0b3818b00e210542d740f781ee4e643048a98831711440ce816701ee0e0421d8203208620ec422841b0e32448c0c5471982ce1144572841a83172cbc526818a88770674a8681730c0611440b3841b196e1b84a61438181ee0e042c085a90b66080c0ce950d0dda11440b383fd01ee106c2fb843522462a6221ac4232a050e0607b816707fa4c440ce912b23a2210c3f98457083a496454c419d82ce0e040ce841a87b716cc1adc41f1ff60d6c3f487f10fb246041ed9234833b0e0407b843501ee16d48e88839107641bc8d3821b040654e438c93991222244c597860902fe2a640ce843b1a691c662d783818e5e03dc0b38415070201c41e583fd23621c6454c920b0ae22cba38cc07102ce0ff407b8a4d118e230c1444381870203dc2da91d1107241bc10d82030853072c397860325de111ca7191b4870303dc51b912b15ca28aa144c5b523a2210c3f984571076211441c914b0bee22a437994f1225610a20bdd2130289059e1c0817b0406180c1448fbf08c2059c4cc88c5086111860e5915c82cf059c038817b04060a24a8686ed070203dc230845b137d11860bd820305125434a2c843082cf05ec101828902e6180cadd816708c1116e2fb960282f7116c0bd8381130e03dc37b85a90b9628b48df8a09020228da22dc0f7208620e4837871908b603dc2d4855f07021bdc2e589bf224626644e383312256293453289bd077201c238cc0f70d3f057c3b345ab8b8e026ca89445b8abe1bdc07b886302be079407183311cfa10341bb80711c0647a48564431a42e57ea1c0c381239a0a221c4c5b32a5e49da144c17b146e05ec07b8289225628aa144c17b01ee2b94144438187022b9434f8b2f08b604641c0843100e2108c0bd8a37039603dc8ae8389040510c60bd8a3701ee10c4ae9958f04060cc44db85ab24851a7e22d8381023203dc5268071225610c4ac781cb02f603dc515915d04060cc437991610b5739f40af837703ca1e6c701445b953216ac547438181ee116c1c08a9088b703dc22d85af2732182639f8b2e8b5f03dc3908b2488c31c647b0445b88b603dc2308b3927a601c49a995bb02be45841014461aa7201c448480f688b705ec07b8435946e0a269cc8a2c83ab572c0f2417b83aa2b940bd41d582f60754a9c807083ab07541448acf01ed0e2e8e591d083ab0e2c0ea845b137d07561c5828901ee1e2c0ea817a8513)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3c0ee801729360d3403891510682006485480c306a246b440a401980220d3c00b834122a207640ee817102d6526c1a680190afe484c0a580c90d960a9437f86bb2242306200cc011069e005c1a0915102e205ac1a68071242600648d68f54869f40e400b95fb069a47a41f3833111450cee19d8f0905663daa19dc2cd05763b02075cff31dd6096c64740919f5a3e5c1688d06803f09241ab801f19d60ee48de80eb086611ec19d94d70da202440ee9115036252f418d42cf859e4a9219dc34d003e0ee4124835707ce5632048c01f07720d5c1a68433237a0eac038814f02960244188914282db2b5c1a48bee80470534a26826f201e1b6a00fc02306ae007c216930481d70d5c124834d07ce05b2011c415003f005c1a6802301d60cec00f8f3d002211b41a6845f06ae09241a78eb503520214048907529aa10ec18e434f862248341a7847d0cf222aa23ec699289a1b648888144869f1894313834e88c700449e786250c4e552c1a7c2a70026091a00fc33b004603ac236834d08be0d5c124807119ee078c0ee801f25961d3a00fc011002e16ac0a0801f06c618a431886370d321aec36f433b81d60d341ab824900e2181c94f40eb86ae09241a6833b0c0e03aa19dc24906760d5c23c834d00e23b0c1a7831324190d3e1a680711d864fd405d946f0ab20a9a19dc011002e0d5c124834d00e20cec17d8ce701760a9c94e94d70db614a40a084111ddd0cee1ab834d0d960cec8888cfb2b2d0cee011846706ae09241a683170636403c23a402386ae09241a683e702da092419d806908fa0d3c1ab801708c6008c0d8814502e205ac909402384920d3419d83e706ae01c4a268631243e008c1b1860888c70d5c23181dd0362534ca5e878b063511f6008834d04920f9c00b835728a609bc0048013002a06c423e81dd10790cee1a6824907ce0d5c2578591067611f4231878b062d11f61ab824902db503c0b6847c86770d3412483e706ae1c3425785c729ae01c419d89670cae1aea19dc24907ce1c342e394d7054e030419d814a895f0d3412483e7095e0d5c38680170c6a0cec00894d706ae0d3403886770296527c07c8091107a0a9c2ae818312ce195c33a4677869a19dca5e8cfd06ae0c6233bc0110372494a31ac54f2272483404d84e9016e419a257c3570e1a0d342c985a10b3e166433b81b924be450425744638022005c1a6842d2282078c0ee80dd036223b400f83630c6e1ba4387416d88c6542c45688a5013605b43168635042248ba452c4631162229445e86d1061e1c3245ec313029922c636286cb0e1a0c540a648ad88c60d34038937919ce1aa43658cfb162105b6008809b010a118c1a68141115a006c2ae818302da22c445294bb162122c6362870d048e4e3c31890f7085a06ac1b18954915b004404288ed01760bec362900f048e1c32455d00f0db10a6614c8070914f0b341688ce4914b0d3452d807091473624736837d1be518ce3198d889143197c84e489f8256505a447cc1518460dcc60f44719b5236c4238888e912b1324a20454d8a9a3922237c011228e410215ac46f06420d340388cdf1c0a0ad4525447186ea11c2447cf47197921e663c911a90d711b41df481b883a0d3440d80709027204c77c8cef05a23c4a409c81326d24082409c2cd1025206e9df8e05056638ca409c2cb1a79110e67184429023439471b47cd86ea39b23e4cdd11f760dd47fb479f862205123c5c34d082a119231fd31919710b3e31f82cf1f5e0b0431f47219d8a3c4415e8cec8e33077441346f98582468231fcd3b0586342a304c9551e460774304462b9e46182676a90af1a420dcc672457f9d125834a7f4471a7be3dda232d0a90176076c0f19578882f073459f440580563a5a19dc6d11035007619c9178802f005c19d895f0676005c00e88ab080a083c10a94590bee1bcc3159532803b0cec00b84050de6516410782152a1a255c3158862802f101423283fd0e32007420b847102be29340b988e12652005a238c15f07fa084c10a81730afe2f94238457f8e521f749c38469124911c6238915f127d105e202846507fa007452687210de60e249cc879f08e10076202857f003a119438c81dd07fa18fc31687210df2105c03886fb0c111c862fb88a10e421e2a00ec71902be1014921801c8aff084c10a8be50afd1e7e10a821317c915fe0f8871902be11941fe840503b2251c39494fd003a4ac4390857e803b05cc4be40178042003c00e8211042a005c8af94fd11921ca40c493ed119d1e2e2da93fe8e331c64202846507fa18fc390878b0e524e6443888e908d215fca31897c8aff115c1c587e90b0215fc2da87d120a222923c5c7190f16187c467478b880a1c64390846507fa18fc109821517ca459c22b893f0fe2518c8c094df114d1c8620e878b0e42233c238912b128d1c869cc841f11d211a4496471988ca0ff420289090e321c8420e8a4d128e1e2e10982150e4f072c7a04721a10e459c4be4719880a242452689470c7e18b430187192bda1becb1f47198c7e18b49d546098426083c75e895d0d9a1822380ce331c0a0ad466f446595d218fc107862d042a11940b9870126751196202846515d2057c38c9399117a103410782150b6a4cdc4e74719914e16d48e8883b196a251a37cc15f1212490c49f858b02e6229a31ec2ab1b59) (ReplayFast.packedGroup 6 0x12bc11584c907fa29345c38b85138e1acc5be44358456132421a8a4d170d16062e08a60886b067c11580ab149a274c7c18b7c83e705cc65b419f833e01f41158017149a07cc2c08435175e4b5c4384581a78206245b141f383e6293403e822b11962d8a0f9c1f3149a2bfa0f9ca4d13c2067c526807d067a1fc48c0904327fa2ebc2fb87f1230248d42c095110fd6452c3f4909f07fa5434376873b0bae07cc0768a96867b0ff4903419f89920cf203ec22b00fa162c0cf8ae5149a2e120cfca99033e21b254ccae504561324521908d170527ee0b685768b1701f4572858b04561324521822b0992180c0be94c3170e1c144eb92288b1721b42c5815f0c0648a4a61486d949a08ac5728a448f2b0ff4a76473fa1b2198435d45cf949a2eba03ec4c900fa0cf65268bb080fb10d400b83fd149a294c2da817d033e17dc2c58baf0f2a057c03685710e461cac5df8c290dda16fc5ce892b00fa278457f85592ac60cf221ac22b149a2d8a115c3fd045602ac39f8875230e10d49058a52886b461c1fe873f10ea08ac055842322ce2ebc21181812252173c21a473f8e7e08ac05584c913fa2ec2115c9fb0302108c22883fd068a1d9422b87e9213e1f4443680ed045527ee211845113f64f0c3f4909f0fa221b43b280ed03020e141158445067e0f047304a97973a47b45d54435aa1a1bb421a49fb864e0ff454b88750302108c8d189fa952f27f40c084230992468c5f44a958d521aea548c339002e0b8c9328698951f039c19b814e94c305cc46d4a4b82ba0092524d50f134d28de376950d2bc11a2e322867104aa1a2a51ad34514b9148608185209467197436d4a2d8c9212dc33791909457192425e91c2943f31747348cd904f2098474f96311db6385a50ecd1319860dd469f4a099b823dfc1ba8fb293d3156436c49c7a0861bdc91d49c588160e020cec16b02e2005c0ce42a9855233f2232c2a908c925be154896e80470aa401144638552118a249c2a920f101c6249807082730aa409c45418a8201c24e1ca1d00e126fe95d8070937b4f5403849b7a3c201c21f3c2a907cd0d361a68070817b02f403849998552403a481c2a91205261e154946c93070aa469649818552513a4bfc2a928b90d56154835489ef13dc038497d990601c20e8c1d100e125ce5e8807092e30aa48904969a1ae01c24b1c2a929e5258615490c892bf0aa479e495985523e624abc2a921e51a6634c807090bf0aa442f4951855242fa4a6c2a92c59251e154925c92830aa4887475b85521d6a49ec2a92495163e154858e92770aa489b485b8552216a496c2a9218d0e0e1c1807092530aa45884927949201c2492c2a922f12486154957692270aa4ae6491185524dd2416c82d00e1243ea098070921b0aa4ad3490b855255ca478c2a92af5037e06f807091db0aa4a6c48eb8552515a474c2a928bd23969af807091c30aa49ec48dd85524dda46dc2a924d9235e15490aa919f0aa485448c9855240ea179c2f300e10bd617a807085d70bac038421d843a01c2114c2a904510bbe177807085cf0b9c03842f785ee01c2178c2f100e10b7616e807085c30b8403842e985d201c2176c2ed00e10b96172807081d303a403843e985520fa2171c2e300e10b7e16f807085b70b6c038429d853a01c216bc2d700e10a6e14d807081c3038403842238552088a112c2a904491ade35b807086730ce403846bb85521aea153c2a9054d0c0e181807085fb0bf4038421f843e01c235cc6b900e10be617c8070868f0d1c03840e581ca01c214fc29f00e118d631a81b4918f0d3403884111cfd0f6e1ff83da88330dd475c41d5aa1a4fe40b9841903a923165fc88c5055a0aac60b48c5983a0acc60848c3928a58cc3fb48c1858e34da455cccb058e33622b0c8ab11820b141638d311a76158466048c19b7a0b444b148bd869a1c6403848b1a436571c45148ad914642cc31948ab9b7632fc1648dd9200e158480f48a583be567a053cbc5014d03f69dd8e791bea0b0c71c4011802203f20e7c011039d124e00884928833004420c454180221502449c01123f9042e008810a90fb00447c648678022489a21bc011086d212600893269033004440c483d80222de23eac01121011d3e00893348e830044424471380221c4a387c01122c91c360088866837700440dd46df80224f3a34cc01127dd19de00895fc8ceb004488e464180221d0231ac01116e1181e00894948be300449ac45ab80224d3a2c8c01113d115fe00891708ab3004499544f18022537206fc01101bd131e008887c895f0044a0041d38022074a23ec01126c110b6008923c87a7004427843bd802246d21dcc01122a10ede00891d6875700448ca4357802242ea1a8c01120e90d3e008907c856f004432040258022009200fc4c726e20adc8be4019803e0ef400c42a5a0be41249a3904a803f00641dc82a5003e4fdc910834f15122bbc59087d515f50d3e008922127ee006400b8357253a0a9419883b90be2007c0ca834d00e250841a7841106a24f8439f91ee86a31d543788fb3069a01c4812845f1af6118c9d78f751f9a0f4c15886fd143d0d3e9c483b686830f846d742a5802217041ab834d00e2005c44993f92bf610c4a86940100924974ac283e912cd006600c834123e500661a080110032004c1a781dd002e05c4a0d40198022)) (q (ReplayFast.packedGroup 6 0x694055822a86c33b846e7837d1fd508aea28801702ae00fc115802485a707ec0d282e305e60bbc00b8dd502ae00fca2880250156568c115c6e90ab645fc46f80c306360e8418c41fb80e207ec36386c51fd907ee03882f305de0a3473786cb18b21b2c0d286b90d6e07ec03882e305e60bdc1778017069a1afc29590cf1f0e095c279822b0ae2112c3748a908457180c1b0917f001a556a0d2c1a505a61b2c17995da834b069416986cb0d8e1ae435b81fb00e20bcc1778017069a02ac11581730a62152429982868a931b2c7b884f28a6306a41988f228457069416986cb0d8e1ae435b82e305e60bdc1778017045600fca2883a7049214c40518e41199637bc9988e448a6304f42998318874f00fca3e93f08457069416982ef1c6e1b2c36386b90d6e0bcc1778017069a0edc3a4822b107a0a1a0d2c2ef05ee0bcc17186b70d720b4c0d286cb0d8e14c2115c6cb2b6e0f020d2c6cb0d8e51442aa857b0b0e153c2a4813d27e2069418d8319045606ac1d3938e8b0f15ec01f86cb014205cc1988c188af700fc5a081a928f9155601f80170aaa06a41358319027a4a9c26888488aab005c1428533876e20f43a44531a6c6318c7568e331246337a169c53100e20b4c6c883711ca514c617980711bf50b4e16986b900e21bec1988b2720e205cc2b895d11cc90b4e17980711bf601c4169452b99d23afc7808f050a4302c43df44f385aa13cc00e8b07256a2bd2279ca89256a29fa261c717076908d68f38e0483f707ec22791b7237e454a0fdc07105e60d3411a81fa884f37ec169ce5306e63a6a11ac017089e46dc36591cd077a0f0c1988fb91dc20dcc7f541fb802e1ae43874113889e0802083cf07205e0df46f140959c7e335408e8d5080e30b8c17784c9069a01c40838113012a03cc0558ba30e5207ec5f085330d6e2f4c5f3810f021213ec11a85770b0e473453642358d72071400b939f0c8107ee0798529274502560838113012a13244fc4113820e01c400e8095022608d40fd89a2846b14d40558b9f27322f8a0fdc107012a1ab41fe80ab13b21ca439e88872302537c8e6898c822714a49d1810700e200740558aad27322b4a083c071003a025429486ad07fa041c089853b03f647fc90c85e901562674394873d11121fcca948571133507ee089852d0a7601c400e80950a520bbc356801707fa269405584270e521cf4443918129be47344c7411382261ae435b84c9012a01c4055834d0fe2005c1db844f140a1d448b9872b15222742089c34d05de14a426481070d6e1ae42978071003a0b8c00b80ab076e044c8ff92550bd22acc56d85710fba2a92089c017046a2f9c22791cd021e04243a882d3164e1902083c071003a025429484c9020e044c29c852f15924e8c5eb4113812a01c42648107069a1fc44f9852b038a0cd44ff4107803a14a429d852d0a6e27bc9d189a080e30254264834d020e01c4086cdc70a76278a038c107069a132404a86b90d5a01c44f5852f178e49549468abe80e30d34294853b0a5a17d44f3906323fe03b4279834d24aa267c00b83fd01562754394873d10fe427c41481fb0aaa272c4d3871300e1041e1a684c9012a14a4356801707fa2f044f285f7176614d45de906323fe4954089810d09e62ae405589c7171615dc96c86410af622ca04ac4c9069a041c04a8bc1020e025429482ef002e132400e852115a10256261801d020e14a417182f705de005c26480ab0a422acc298814f002e148400e84c928a2025404d83511432344456b814b0b565862298c01705de14a41a681070986007429082f709922b2429595710469130e08382e3069a13245e784c306922afa083c5310a6e14b400b82ef0a52148405582f70d5a0d34083875f020255c45e4475f95762f1455b4107802e14841fe801d020e16d496c85210232109c5e28aaa820f052c0a78107158a026c50a4531802e0bbc294852101560bdc35683fd0ebe2ab4394873d110e4604a6f8a13121e052c56181070a622b323afc34d003a04045e146bf876e530a2f7c26b2899109e557852113b50b562648a8b003a2c22169c4c917522fac6888a70846b132456a801d178d03ce2648ad1003a2f0201cc345007103be7008df91a86311c29f8dfa80730bb4015833f060a0c24183822107fa032c19081e305aa21a41e583eb07c6205449e85ef1bd637dc6bf8e0105a637c46fc8f3f1a8608240a9869d0ce61f0423f803900ae1fac11a87ad0f621ed43af87e50fce1afc07980ef084e1e544cb45ef867e0884176802b10d20f8c0f181db07d620542f783050612086443683711b02365c6a0869d130a1454063486d843200ac18283091a963964705869d247e394c36b8ddc90d308842328c79102b2fdc5f8837117f91fc626489a9003a27aa39dc331196e4fe4371893c88a30f8c4af42d586120c1c100407d9ea23fbc15e8d1a803b007403e81c308420ff42fb88688457005c2ae85e30bce03241dc924d102a25544b282fc803b01f4210908700fa132439d84c9002e08ac5c38189003a4f0403e842105aa0cc42258e86803b13241158b87140a007419488cb16450076264807d084211441158b87089638ec00e85708e77539c53c458b87fa562216ac6ed2a1a2252169c2d505a60a3c015443592ba067e0ee88a280fb067c5728435033e01f400b80ab0396) (q (ReplayFast.packedGroup 6 0x26ce7e38b928487011c1214995a73a2da24c9c9b3150603c45874989932a264c2d9927713ba20ec4c48845296527769cc8994932713244c9499190c6269a4b8c059004920ae44583508c731bb437b86389053070c30285f710521ca441b882b23a21e64948494d8aae1574ac5481b8aae43ea37fcf3b05cd144e35089fe88f3038401244778c9e1424808447197ea30b41ba8c2088cf049c7e0420d96020ae459640198686119c00c8415041a117c236846384260d3421b95b7016a118a106c467003210541a686a90d7625c433186ff047500661a680190f82119c3548b2506990826104820b041a3c5a233c34d06860064233899700320794233c34300320d3420a849308ce198c744816911c208a44a6800d016a0d9c238446780320d0c4ae834c86e7214c0ab851284d7337466283731999090e114834c804713aca35888d095210b200cc34303de0d3400c81dd2626006423b824303be075c0ee81ef069a119c40d86a9156e04dc0a086bb063a197c135802307264cea121c01903ba0d3412184791cfe51bc57342439322006402281dd03de2ba43548017069a1aec365865f029a090c909499180320774022834d1216059a00cca7f2222105435481ef069a124c35d865f16aa2de423b8a7f2222072c20a86a9069a1aec32f92d50cc2195c249946f03de11e4365834d042602d420a9155003213ac5bf89dd078a2df462186f713212dfe1a6801b06c92df6623956f13210f167018e47057e39f200cc0e300320534909835d07892de623b8a7f2222072c20a86a9069a1aec32f92d5016a2664a378983026e4c5c8aa831d16e30e4ca264b5583d2426c6d04a7f869a29fc0f78ecf03b6078c4b290d914c129fe23b8a7f03de11b411a4a7f88ee0d34ad080b511c63b3a23bca7f068611dca37847288ef11dc40dc1ef15d111de23b92e3222111de0f78a7f103611da53fca7f03de067a574c34316aa0d340b3cae902cd2d565a9846d06860d3453f843496a70d0c51f834c965f2cbc73b4b518bda45741984b4f981a2fdc1668c0496032c0468a4b4d9faa0af468a4b4b9c5639d41598dfa969337f466b82cb1ced2d1e42f8d8303c9263e025804703c916766fd8e97059a39d22ccc59d0b3215744c7406b8b26165c0354b419be639a41668e5e966f35846b382cd166d2ce67ac8b3905760b3475f4b399ed20acc7814b379ab6358259ac65f20912cbeaf98e2d19ae0acc4718dfc914f229c8934b2d9d7633e41658f4c96573dbc80e82b31e1d0cee19d8ef087e30fc417c4b298d522c9633186ba8a7f347468f8cb11a2e30cc29f8d18914f229c68e82cb1dc92c4615d8d1c960333e41598ce495eb3c544ab844295df1aa4494401b80360034957490d83de24340f24ae988362b9e57382c5057e0ab46f681ef19912b9e70f82b90566332c0f78dee95ab1934111800d21fd080e1018ec281df03bc6ff497598960acc6234203840607bc4ba4acf8b6a4c94a6f4acd9cfe3aac1668e04847f08fc8e9821f056d2b16af089168207005c06e80e302061f5255dc711206e48a255bc1e903d601144854611930e1842232c46505c1036e00d80da9533011c8f24a97ab920be2548c019208928ae0178a2a8b5708442d5496f92de0b6a545c6031f7d259e4b382fc94ff251c0384a61928201c2494c92906990be69bc82f894670e5c9a445b9842a1b9415b44fd8b7213f250ac2b1206927fe1298ef2814f0d1405347cf8f9e43ec964830293f32e741a48b9493e7102c19c430399ce0c0a4f7c339046e0c5a4f1c1ef1d95276e316820f0c761aec6e549a58cea1f523f5c7eb18f9265e17f890d26f1263e0358024931b0cc4054937b12be32324c5c6cd0c392616205895f9602262a491cedf12463aec1668f5292470acc15d8ee492233374480ce9b0256391a459c0590875025604a88b3195e04ac6a448b3824a5792438cc3d1c7e35440908c5890db03a410e830290d3424c1e1828c907b103c7ad4815857e3bfa3f5c2bf18cd1f9615f8efc8f831f049cb82c525051f069cb8e39059637ba3dac6a90cae1aea3d8c699056e1a5436d47a78d224ab23cacc49189a092c623475f8cc628ca33bc22925be28ca14bc6a301660a5a2d5c0b700c600921fcc02f14590fa60e983f882d316ac2aa95230dca1b8c3b2867702d20fa490083fa8b5715543b2885b0cee09840b4891100163cec46e890107c216ac1e185952969155633b896108da155437dccdf1d560b24724467792c21554320c8111cd116aea3d833082d33cec0b44587a9861d921f4c3e90aab124ca9143e992c256141f48f888a9309dc3c4435b87fe0d6a299c40f29d914c61f5892087cb1e9c1f2452b9cea33541658dfa86e30eac3a843618352053a180c12701a10bde2fe91de85a70b4c4cb42f395d644ac58542ef86020bbc6db83731b7d0bbe1b88c1283ff496c372815b017e07fa171d3e328ea3662169c01d136108ee73693e71c9507ee0b883b9295619da0d2c6e121f901c60fd81a505c60bbc1158071015645fa115c39307220c5a038c1a504561b9c37286e900e20b8c17982f70e924d2c362852b1d360df46c8422b83f6069417182ef002e0d3434c80bf062e2a4411d83c083f7069435c90cf034a01c417982d30d960d840ab81fb06ce40dc1ef8a9083f707ec17182ef05a60bcc03886cb06c2) (ReplayFast.packedGroup 6 0x11400140ef9626481458640038672002c366800303d2177452d8309060a0cfc19c834500161b5c36686d3027201b4291811309d6167407782190c1a353a10cc223059a440a001c0c50bda1b3400583390396296c15486270ae2000a09cc33900161b3408f82190da61b5c2ce8a5b0a620c1409c908484331b4c366800b068a0ce419f8a5b06120c1410c80a9096227cc99e4223859a355470b82671d3d08666238c53059a317208fc0c5067208640058343067e298c3a983c714fe248c367898a818b047c30080c5060e1e843a985950446185a10cc5c50dae509208fc00b06723c5408f800b06720d0c184830504320a8c36486cf054e39fc2958b4905660aec2588297195e331c1338cc4852f0b2c14b42b3868a0d0c21789e68433002c19c86cd0885047e19c800b05461b3415986cf068a0cfc153840b1a5e3be481190131af2047c10c851713690ace18493e8854f4b4429142a38016110c19c42238d9e0fea106c3c10245058e4c1816282470dcc987411b881e27b207ac51726dd03160058f15067101fe0058345067201fc109830701ee03d415383b7018a1d442ef8ab681eb01fc07b80f500160d0c19f9585078250ea07bc21305461afa07ac33f28cd01fe001820d00160ce419f822301ed000e1068003060e0ce419f897f0016296a001c2b306720d1408d86d7122601fc1db91af000501fe19c8345130e244cb04833f0c5e1cb412387510b3e4a54a17831f0176260c1dc92ca8007002c1598339068a046c36b89130c8e261cb0486d3067e25fc106819505520edc59c833b0ea217a41d5940d285e2cdc18f8069082210a428b86c110c221943b887810d1a326425f8053024603d4001807e8d1b00f405285c709ce457424f4647888a072c39986be8c1b32247ad89928a7f012448542b3841a0ce419f897f00163f0c08d8343068a0acc9fc83c106623f648d9949c8567012416c420d86860cfc1e0800b06721b342088fd88237002c1a1833f078e046c3668fd906720cfc1a183c7041a25fc08d853f0d9a3d5c1598eea8a7f2a5419c420d82361b3c366853f00160d1419c8343067e3f6454a820d11ae2604275898518660ae4639411b8a7e002c19c833f0c1a0c241828647114e235c4c0811b0d1a3c947e994a1190e24dc7e8411b9a3a3ca46b88fef19163f8408d8a2a8d1b0b446198cf11a363dec68b4647867e0ce4005897f168114fe0058339067e1b4c36486d50c1a0c2429f897f237114fe45388d7130214fc7fc82d11fb11836491897f0c1a191c7a982d119f1191e15c8b108c1b2d347a645f380163f0c19c425584aa37aa298c34506860cfc12f89b088533bd459543fb8016204c19c420d841a493a185cbb506150c361f18764861702a44af8c5885e717cca1142bb9b8a14f49bf425fa6fa2c22105c87912b101f67e583751bd100e601c859524060f2201cc3c10c1a0f22005c00b068a0ce41a1833f019a00e412f85950b46167c03e893b11ae1e2442f822109da06dc4af8c3280fb0d0c19c807d04320cfc0668df280fb0ce41a189250ae2002c264833f041500e619c8343124a15c419f800b099200e410c820a807300e406583390686249419f80cd00160d143b28445298641842ca85a30b3e1b34369807d29861c442ca84450ae20aec1848d5c8577072c1fd903718520cc49bd872080730ce41a189250ae20cfc066800b09920d143b28445298641842ca85a30b3e1b5c36686d30416086401c807d91ae1e2442f807d09da06dc4c6420b85e62c2201cc0cb0d863b9c7708ee5060a0aea005c33906860cfc1058219001600e43b280cd088a41846728ee70dae1b3477086c31dca0c241828d5d05771da47584297823e350a12fc3390686161a01cc00b0672082c10c81dd007237fc3668e0482730d0c19f83c880170cfc1a18339019a002a03ec6030271002e105833f0672216c49d878911c2088403e83051e5619340058531060e088c42f801d04be1d44af0859513b9097e19c8343237e1d92105c4c907fa0ce41a1833f0642082c16a9609144e24942b88b2315e21bcc2dd871c8417082c186825f24b2097c105830b068a0ce41a1833f052e03348a68765085220c214bc33f0416097c08a80ed06720c849f594e522c6541c29a8b1684bf082c076801d068a0ce41a1833f06420b4c9f58a8484170cfc00e825f1662082c2da85b31451097e19c8343067e24942b88a7d22562a32105c32107fa44bc22e41638eb60c7a066c9250ae20f0203ec6c300fa25b406681631efa28041058cf905763452105c2bd05a23d320b1c0cd02c625b4361820b04be0af478c830b015e359212fccf119f2097c42d885f044619346908cbd0c5200341ba86470616343c3fb8cb106ce42f468f83cb052d082e0668f7b02c725b43618163057a0b447a786ff1e99058e4b686c31a2e33e437f82bb169903364b686c31ea6347410582b91faa280437f8f7d1fc212f4324868d1fee50ac46e824904be374479480550fea1eb406687f902c62512346c2b91faa1bfc7f086490dda1a3442f82230c9a37443e48629001a191c1b38ad50fee0f2c1c290db217a08cc794830b1ae20a5c7fa468d897a092412f8f290ce226cc34686f5118526ce25e884f10a21fe43b99057019e4012212c9b31f8e2b042128b6e94ff02ec183874d20c224824eec6291851)))) (q (q (ReplayFast.packedGroup 6 0x464c3628ae5237e11c40cfc3c107861a44a8681bb06960f847a140f780ea03dc16c893b02d2258c1838db905921b143e440f78d8a03dc369896681ef044c0cf81590eca03dc115c6950199067e0ac80750c1223f42c3415980ea0d34236841506861b140ac819f12ce18ac18f88cf0cb2270459388de833f0564362834308da0d3403a816912c60ce20acc34d0c461b141a1841508da0d3403a86092b0a44545a94075a1e201d41a6846d082a0d0c3628c7902b225bc467846518f20b3c0cf95a30dd2237a0cfc3c71001056603a86c5068611b41a68daf0cba24b47c44075a1e201d40ac819f07c60f7c36986d10d8a2b9482e85950e2252c481b800d185219dc6d78f4307862a446eb415980ea056436982d921e21b143b283e307be2b948df8f4312ce41741e1834b03c62aea0d8c2cf08ca3d0a0cfc76500e9056603a815921e201d4369830d0869056632e9531127624b45494075a1e202ac03a950d045605641a59259089a45fc4589531036105660ac822b0da21b4c878891105e2067a0acc22b00ea02ac0ac84670916039c600815106c6568c3ed448b88ce08ac03a80ab02b231e4245848d0dce497c0a8448d98f20d8c1b3871724be34aa245d07303620544ad1446780ea1b44369846701ce1512233c0170ab201d405583fba39a15c40e7801d133a266c3ee89aa845743c403a86d10da608ac1e08697050247341fd44439d223aa474d8c61202a380a1fdd50d06964e8454787f1039e269c00e89a113464a1c4d5422b8da602ac1c883450e56568c115434b946e00749bd422b815631e4a678465045501d6055801700ea0f241e183910ab20d1203ad0f101561b4c368834b00ea039c0a79531114501d603880ab114654c44b782f11cca2a4c71b8c511cd639a47118ccf085e262403a83fa86970d2c8bf442f952638dc7358e23282e333a1a5c15720b615c20acc1591a4e0d2c214d05b25710fee28280d8878f0df431f43b594664b2a0bdc44d02f502e605c909505f90e8e1db875086e701c41e48e23199e39a473180b10eb2512a1a5c3a31a4d0d163a892b920b10cee7f28dcd06ea3eda180c02906010ce63e48307059236e218fc31f22d90c1e1838cbc82f7064426140838c8a19c402a802f097a1a2c426884f10a2436c3fc87732872122c246808302fe141c950407d86420b2416282af20423dcc0b4903302f6012caa0807c82f70b2479d902d0452193432e90311ff215241308cab08ce3ce2053c0e7002e155c19b8381069a0cec0048015272603fc0bd83c9014e514402e80c7063a1d1419c82db11be22b219dc0e7002e0cdc08c834d06760f0c1a2817702de13c443e817b05364c7c71b8ccf1cd6388c1249416868b039c1a6833b0786005c2168603209e0cdc1c081e72452533c0e383510ea20d141a5804111590d2e20e83fd01ce0cdc1a68a8f028a14a436883150e960b547d5801d1dee281a1a2c5f1043a4a04547433b81ce005c2258571137e13c4a674339802e10b421893930792374a18fc6f910010c2e3b283e3147d0c1e69083751a1d0b6613c8950859b030405b89668597197c1db94c312ad0aee26384c2856739cc73d8c531cee38e41cf8d4e854f26443f842a3852e0a8c1e182a72a461b8c2b842a785460a5c1e1833102ee07741e482370226005c15380710cbe4ec43b2895d163e555c15084c707690a9e1518297078607740898331002e259c41390a705361f4c27842a3822656141a6855503ba0d345308826852f0cc483d93f884eb083c10982fa844752e445c90528433098ca2641cf899227ac4e5912b13d906de301800902ee047a0b1c8932aba009209cd5351311047e0f2940303d1044e001800b06720cfc5a34107878e397a077c89323e103ae222958e818b011c481407f927a13aa001c339001604e4089810700fe06dc001818902c61b3c364811f018a002c1a28339067e006c0e7961528d613ac0758fed01de20f429841cf8d76124cac291ab06ce426c1c895b8820f01fc0db800302c61b3c3648139023e0314005834506720cfc31686430cbe19844c38f0d2356073c10c8393016e0ee42088107193a408c13a8f32839f13ac0758fed08222954077407f836e002c1a1833f00fd058e0db800b06860cfc0b1807f80fe18a432f820c82c706dc0b1800b166a088c0018017018a075c19f818902c6002c0e78dd2844706dc001818902c6031401e800b068a0ce400b88530cbe370c4c3801b06a2073c8594163818a0ce43ad81390006002c0d481631ec208661c88393063d058e0db80c500160d1419c807f0c52197c9598162836f04e42f941638036241209cc0c5017604e40b180c501760c14184821300060d0c19f807f0c4e2104a6185950b46167ca6883b9078206da0b1c0c5060a0c1c1a28163067104e619c857115ca2482001c00b0672000c566800b00060d0c08f83451cfe031419c833f0d921b3c09c83092222086448581cb00922adc27585dd0a46102c1854219868a3e5209cc33f06720d1400580c5023e000c36486cf027239fc48989870c2225d410c84eb18da01241a888970e7d08661a2833906860cfc4c2413996962cbc73f86610c2225d427584bf069603ba001c34300060cfc19c800b0d9a0f244914003818a000c024834505b1000e062834500060b6419c800b02271b3452d4003818a) (ReplayFast.packedGroup 6 0xb342fb801d13562ad48b7888723025554569419f8bee05d400e819f03fa085c2128ab510420a3e8ee916e842f16cc2e58389153507f600e80ab03fa2a9c53b899a83fb02ac00e912b13563e0c569419f803a05d400b807507fa085c05581cb095e0a3c177819f15a62b14ab681fd15950bbe2fb85b30e163f24359857722be057c4dc428f82ea01d45538aa315424a1cab68a9f03fb221c2e3809b101e07f210bc01d0bee05d43b2807101ce243c19b82170b660bbc54f8a9b15c6221c4429181108a18549168529096629f210bc071003a0ff42128ab51db245bc43f88850fb21f2c1eb837f051e085c49342ef8e16453c29486da820b05cc3018104859f1d9403841fda6ca158c0af84870fbd05d6376950d0695041665b872b0ae103ce0828ae5002e041402f937b05de07f40ba82cf099203ca167c3fd21be2e4c166d2d7226505d62648bcd171e4e645e5405f8312155c0b9860327f229ec2e093c112d605d41dd81b300be488a0fecaa9158213249cc8abe820b0bbc03a81fd0abe1bdc19882cd0eca0b3c08242cd87fa02ac1668ac1153a1bf43598ab8859b132416680f3979e0d2407942cd859a02ac1fe89c70d662f0a166c0ab07fa271c89586b316cd07f600b84c903fa02ac0e5872f059a0c3455e830717990c360b985c1095e236a183c101225616045b542cd957e2f3c5e581010b0107f626481fd17224a8c55f41fd8bee0b34a8686ed03fa0c1c8958a9d16ce040429d81ce83fb2e4c56081fd16dd0c1e2fb83fd0b66183c41c883b229621149ab935116ad0bbe2648075236e448c3b2852706624dec1678105059a2f2a082c4c9020a2e445e788bf16d90b3e03885290db60ccc1e08e6c820b4ad49708b93020a2d5a166cbcd171e4e545b5422fa20208ba0acce6907920f0c124827704c20e1462e8e1702b243b450f42a784e2217a119cea306ea3952115ce4b0f9a3622105cc7908c9079e7bd8e9083770f8c4b741b9860a1e7a0d8c055097a00bc3b68080833f2b6400e8bcc82b301543d582328257390c66c812718b903de1f188cf0415036635080d6817339bc03ac07501ee1b4c05c80e701b204ac368814f2a6205644aa80a70661056636980f700e202e407386d1029e54c40a582cd00b204ac06c819f00ea005c278833102b21a3c34893f082b3464c4aa8017075606ec15b412b81b2056400b83c9078615642b840d981ee02e407386d302b2036436884b306c21f6c1e040d9817201d400b80d9025606e40d881e1248a089c1988954837302e4095801701b203dc07386d300ea0cc436884b3029e089c0d58954836302e4095801701ee039c369807103720d440f383b9036254c44b441b181ee02e407386d30da2053a095c1712071036630195fb0b82426459940b9836203dc09586d10662180cac2819f164e2704369807100ea005c06c80b90c6605dc0b788df01de13ea06cc07501ee06c411586d10da601c4a9882db1cd238dc6678c511cca39ac711850500520362115c2f103ba18ca0d8c12b02b2067c59381b103b315c41e141b1825603dc19885c127f205cc0ac926120e21b440cf8b270da601c405593fb240609e434b83fb2b9621c418982fc825703dc055815907fa1a040d8812b054e5434167822b134e076400e82ef20850a9e095807502b206c415383c8859f01d40ac86d1059e0d2c13586d301ee54c41788ca7187204b468542cf82b201d48db83c1054f09e4135c2e303ba09aa095c15903621b44369807502560b3c18382a712020d2c17191b704f20f02153c12b00ea056415381b0860f0b3c0ac80f701560ff4340822b1bae269c89d81d92086262400e82efa2ce20e420e914b24b249d44d542cf825601d40ac81b12a1a0a9e1e4827905c508ae07b84c902b206c405583fd0d02277c3f889eb140a1ca43ee929313a2269c386950d079107664ea940913d904ae0ac819f036203dc03a919303b201c406586d30aea0bf415386d12bd208ac0958426845706c40cf857503b2057c0ac80f70da201c4115826525621fc2153c0172a1a0f243488559056e1aac48342659bae2642115c3c10786092414086972a1a05c424e8dd7088506c60cf8075002e464c11581b1056e1a44650823a8363077407b81b10da21b4c0cf807100ea1a6c39694d703760924132953105b62a4c8bb82a719e230cc68f87e319f10a9e15380d71f163fa47fa889f1ea50a9e7c28fdf1e9e227c7f140d78c9e142435a885901ad08ae03a9193033e005c11582a7056d08ae03a80f712aa0bc418382db1b6201c43e486910f5e08aa153c0f700ea255416d8db10da601c43e482f1060e06c4a6b95632b5a08ae42e833a836301d48c980f700e2005c25886070d2e1cb411589550f920b6c17887af036108ae36980f700ea32840ddc1dd00e2223c17e86ab11bd06c66d8830708ee0cea0cfc6d30cb2197403a823b033e07640ee815f0cb20564368869507820f24958950d06c20d2c48882a6833f196432e807505c503de0d8819f01ee188c03a81dd12aa056411541b181ee188c0f181dd03b6056400b926113820cc43698765128e2b948388341078612bc39d419f8da603dc311807503ba25540f181db02b2005c17781bb0d5a0b0c5f981b123262b948df819e8363077423281b1083236720ddc0f70c4601d40ee895503c6076c0ac80170eca)) (q (ReplayFast.packedGroup 6 0x301a0ecc59525a506ee24284f1023d05e60f2817903d505de00e8eaa82eb0074aed415b803a39ba0acc1db1bed04ae10989da81ef22945fb8bfb057e301206cc2c5186d02d616382d1186102a6313897e80d702a41a1801d069a0364035801901fa011c05d80b508e624a43138228816b011c1a682430cce558c05a864c80d70d0c1a6801d00d62374095406b815203dc06c8343003a006405d815908e6075c0228213069a03f479d885f11da02d413093bd02de13c40359213044505661a68aef1252232407e40f786860d3400e80f70257006407e40f781b202a41a1834d003a15241a680bb08e624a4313803d045103661a68343003a059a061c0c301b20b1415c8e1e81b3589c71c40c3ac4a332a054c01d069a0d0c00c807580ea39e472182c519b101d603a82d1115501d671c82c919a1007600e846d06860d3405480751d12077432040a9815200741a188bd00e902a600c801c80eb00742368343069a01d4054816903de238496f822b049201040dd842e8153228c9d8863280eb00742368343069a01d445188270c6628fc37289f70aba1e2a03ac169045606ec765401d822602a4061801d00ea05a411581bb13c63e2407b804125bd029e0ad909c80eb02a416d82f1003a01d46678e671c461484735401d8152029c16d82f1003a087410f807104ee0984061811301b201d409581590962126c0ba939b03b205dc70841d982ee38a46698c57276a43343fa4177897a30bc42e8c4a82eb39047168cd71d1a02c43ac93b482b302a405382db05e2007413b82610492044c03a81591c8238b466b8e1518b6049c9da945b2009056605480a705b6007413b8261022619140ac8c4d1896144c62441598c8a02a405382db05e200741308249022605647048e07198e02c4093877882b3007412487f50ce250a2095ccd90256365474f803102b104f609e8d931b0231047bd8d8e827b08cc09e83751c36079c630413d989e382c7bd8e5081ef3e24079cd752535030e0548e89003a044c06182611cd203cc16d81dd102103ce05480c31d12044c07982f1003a02a413182610492044c21740f383ba3e22061c11301523a2406181dd0eca036402d8640818702a406c894d1d120074089817500ea0b6c18b83190db6112c3a283c311be0a2c061851d027a509a066c29b09e102a6066815f015201c400e807501e603dc734817701563f120bbcdf31cce092483d8e63040e1e8c7358833197503de03a8113003a474c079c0d90786112c0548071022603340ee82fd01b20f0c00e807501e605bc0bb8017053615c411b905b057503ce00b937310d208dc01f935b05750336054801d0226036403a80ab019a03cc17080f7299e07620edcd8d06fa3a1a079c0a900e2044c17e81e3124e007407980cd01b201d40ed88a3257e1b94670833083b701c408982fd03b6078c493801d01e602ac06c807507860e541c98391050e07f400a842883fb31e408980d900ea028c1a286db0bd21344270906483c31b94198918f170216fc05140cd815201c400e811301b2005c31983c3019a03cc17e80e103b615040ae87d3004903de1708017050a0bbc45188ad061e25e437295c7031a08fa066c2e10fb502a608980a9014e07f2054c765022607744ae83eb0e321aa41f181e1002e029c11d89650595029e3b280d900b72b941e1401d8226036400b80cd00b61cbc00e85570152029c03881cb03c207744ae90d901ee0b2c1e4823a8153217c10b40a78e3202aa00ec05b01b205d4066811300ea02ac0ee885f104e1ab400e958d15ca21aa00ec3fd05aa271c544801d160d016e06c8175019a044c03a876500e2016c41f86db079214a41d38e371cce314412e84f280b71d9406c80a7019a005c3b280710226077406c821705fa0a6c27882cd00b60164054805d2b3a1d1c18e42cd819a077406c8175022601d49b182d307922a4a10bc1dd00e21ebc16d83c9090103360668217019a088408980d9088a423c57283c9298613dc99788e115aa0ce210bc7af044203643b282db06e50336089817501b213241fe80cd060e0b540f182cd042e18cc45180ab0dca571c37685710e46393c5df430781b2044c03a95652b190336089817500ea0334038897d059a1b6cac6852909e60bbe31988a302b7056cb0c42cd81b20f22066c0cd0eca044c31983e312b9085e0ee8d8303fb228c31993b1061505d60ba80d9236e0f0a0cfd003178105d60ba801727a2005c227847c82eb46fc19880d9038a4ac473684c91c4e4dec44a8ca506b61bcc2be416d86c61cac9a640f381d208744b340d9a39a1324079801d02ea036456d819f0fe205b43b28327042e2a94a6185950e2207f40af8173270a2b5a0fec4c9003a2b6c1fe8c2927ca2b5a0b6c4c9003a02ac55984c9003a2b6c3ee8aa502ea2b440fe810502d907f6264801d15b62b44a9388890fe6221c40787dd154a16b42c5849502be2b2483b833d1415067e264801d15b6005c1fe819f0156039c4878ab315921ca43ee85b7154a017c56b858b2526057c34295bd1415067e00e876515ca132400b8765039612bc56b8adb07fa2a9437e86b315a103660798175033e07f40c4801727820cc408c80751d46085c03880e7121e0cdc7548cdd059a430416d8e9101b238c2166ce4719ba380c48c82592879085e572876483fb067c572817507fa) (q (ReplayFast.packedGroup 6 0x32b4635907b00660782005c037003a318c00e813f05ce470409f82e700e2009c0af81fd001600e400e83fd1d5e38cc72487b720f602c40f18e5d1d26140c05784bb07aa142a038c1770063002c1674027806e00e400e813f00e2029c1738233046a009c6558f731f623ce410b825100aa1dec3bb8763217a18841184027846a08cc0fe815b027e029c11582e705e201c401c801d03fe1ebcab595230062009c3728153024e020c78d8f35017202c49618f36810704fc03880a705e20b9c119823503fa056c0ff87af006208acab580272a461b940a982510172020a0a9c039041200747a28dc1071e3e9c7908f7f016242c423f805502a6455a0ffc2e705e201c401c801d049209e41108031005208b47a2838f03fe42c2116c039003a049c0418f1b1e6e3cd405892c2810701c401c801d045a3d9c0418f6c845b00a4116403180e200dc01c801d18ee311465180310525088613c821d0456199c1738037007200741108c77190a31c465486a10c8a4bdc4ff422185ce00741108e4883ff007401c8f4500e21ddc85e81fe844309e401c801d047608847b6423b824e00e400e86450476088478d423b805243b48e14235846604fc05382e705e201c40ad81fd006e00e400e8c3b19fe34f46868cf50d42094411a82791a72191404189ff21da34ca11ac13f014e0bc4173801d1a1a00dc61d823319ea09440388d3d03fa056c11587af017234cc0418d388467056c0538261078207f409f822b003a4c0c2c241e180e200dc01c801d18ee0784655422d8162512c14987bd071e1df410b422b85ce0bc411541e199460a4a053c13f03c20bb4038815b03fa002c01b801d1d5e3aac6318e052bb61944ae380a7070a0e4c32c8e1d14063a920f0c01d1c0a08b401c801d03c238ca116c01d1c9107860ad813f03c201c40058037003a318caed8f712b8e0e141c98e1d1d561944a0f87a3217a08b4a2541e180e20782115c071006e00e400e8f75195a3ecc69f82212065088e01c801d1ead07f60ad80370072007409f807103fa0bc41738c631c663aac66f8e49044302c4439821781620c020ffcd0d287e3ec20fec13f00e21bb40f0c00b006e00e400e82351c0a38cc2a38eab03ba45fc66f8393127227c209fc00b0ec9034e01c801d027d02ae2589176801700e400e80ab01a6002c0ee8700801700740058d9a81a7078400580ab006e00e400e8f3b127607f46da8c451bc2379c32480d319860cfc11040d3857a02c46f480d30d9e378a0fec0ab00720074744843883c302ac0f081fd03ba3a2403e41fd83c2002c0558039003a36d48838dc083c3002c0558039003a05a40ee8db50c7a3702005c1fd066207840558039003a002c2a641e182be00740f081ef046907f60af80ab003a180c0fe85791e7608d20fec0ab007200744a3843883c3078405541e3816200a43ff829483c3007401c8438817f0d3401c801d087207bc05f8e6e827f07bc21c4037803a00dc737413d8072007421c834c806f04f46b68037069a02fe23580be806f04f401b813f1ada039c05fc039003a38cc1118e04806f00dc10b81ff04560f241cb813d03c600746b68e05007238cc37280bf007a07f413e8e49055602ac0f0422b827a00746b68037042e07fc70280391c660efcae3827d0156088e1558e4883ff04f400e8d6d03fa576a0cbc03d016e25c201bc13d042e35b40fe801d006e07fcaed4037806e0f040d381af027a35b401e81fd003a3814aed8c0f07260e5c4458e1d0b4a029425884d3094a3a94a1782671ab100de09e82171ada07f401c801d049209f414083bb1c6639247528d9b1c0a576c01b82ab032e571c03887a307960a447554217803a07f409e8d6d046904f609e820b803a337a0b4c039003a05a20fec039003a06a40ee81fd07920d34235854919ed07f601c801d04fa09dc0b4ccf702d104f601c80cb027a07f41a6807105fa056cb1d8039019607f4038813d05fa056c13e820b069a005c1e48331035e155c614860321325864370882a841700e406581fd00e204f417e834d003a056cb1d823483fb0074065813d00721c020bac7b9221505a603882fc827b05d400e8a01019601040b48071027a1ebc87086431d561d7474941e7865e1eca0bac039003a38ca09eca01019609dc09e4169a5be01f209ec039003a3e3c7ab82af00e20bf47fc95311fe604f43d7885d1fcd04f67fc86450d4209241318f2d0ce227fc50a84b121864d9a068c2771a0502be01a848f216a034201cc039003a56da01cc0af00720a7403882d7069a005c00e83c10db215643a48695076d02e619888fd0792553c1e093f90312133487740af817200e403882d7003a1b6201cc01d00720f84830403980721d843b24039807202bc00e82a31cdd02be09e8039815e00e43b2413d82d202bc09e8764815f0064057413d87c605d2057c0af082a4454ac28627125a032c105826a815f007409e80af08be10cc22886090672258c36c413d886e0cc2057c415003a118c23d403987c600e4115803903ce0b6c594896303ba190416d8f3b003a28041848ff31fce3fe46b98d23015e323a01cc1e705b62ca401c81dd054e01f600e86fa8073079c16d82d90a922ca479d83e3003a00e450e822104c204f4755403983ce0b6c2a483e307c2007403e8a09060a09c401c41e7803a0f8c2a341db8096) (ReplayFast.packedGroup 6 0x39c2149c00b18050a460058c0483d7002c0f541ed801607b213ec00b07e909ae0058c9084cf002c64b424380163e5a120c00b203108fe0058f9c847b002c7eb423b801639f211ac00b1e3d08ce0058ecc8463002c61a422d80163342115c00b1c1d08a60058c6e844b002c71c42238016314a110c00b1cbd08660058c7a842f002c712420d801631d2105c00b1add08260058d4e8407002c7c041ff801634520fec00b190d07a60058d2e83cb002c80941e3801632720f0c00b1af107760058f9e83ab002c80041b1858a0b24058418b858602c20bbc00b040501ae035800b118d05b605a8c80815302a41544169858e14620b3c00b07ed05860058e7482bb002c5a5415bab46054e005933a82a3002c0b3413b801639fa040d33f042216ac1e9407d80160f04152401b8016079200cc0ef0dba002c00c93f51d86054c09d84110101006600593f51d8644440e5807d003600647ca890b1d6a012402281510cbe4b546d083ed02b6208c583415b801646320a8c00b152a3b0a077c00b0f6a3b0a03ec00b00364fd476191110d52084c05d801900fa195c33c82b701de0d7c37283c102a2214a03ec00b1d860c449fa86dd0106054c208807c82a728bc2a7853e8037002c76193f502a61b1c00d8287010705044c1401b80164fd476186a9010608dc35d862906ca00e400d415380164fd476180bb0d52020c0a893b702a61b7413680b910a5054e00593f51d862a5464f80391305054602292af00721aea041c00b010503be00588e1010746ac0418dc880af1cac9154051801607a2001c00b291d00060058001022609d418182fb004e000ca478299069a02ec028830f0016011439595a300ae041c1e48717098e0eba02bc3b90482015a028c00b008a1cac1a695a300a2041c02bc00b16a20832028c44b057500de34e86730d6a211c35e4003801615c408982fb004e0a641a68303017609d400080e900061b6c028810703aa015c06388a5006e0094a22816102a2241201bc00b0ae2041c0ea81c729aa424401b4057801603bc0e3816b03d2177429191ff00ad0146005855b13820832001c00b004e044c18180e905f602ec13a80b10006166c2ae8c2b183a309c3a880250da20c3c0288c2525d6306a001c00b004e044c181857105f60d3413a8001020e03f419880030a86031c45280378782214a001c00b0ae21324013834d0002041c089830301d20bec14c829d017609d42a988ef02a619ac1db875106260c3c001803727b9000e00580031399054e0058a2481fb002c0ea4057a97a0c4c43b4003895a02948fd40018016000c089800101fa002c08982fb06260c4413a829d0532028c1438057019b00f485240a38d2a15641d140578016044c17d8313062202ec13a86db050e00f40cb8059284e150c05188cb06a205b40a940018016044c17d80b1019a0c3c73d800b04921a7402b8d6b1abe358c16186730e721af400083e510c1015e00582491c1e015c97540cd8016044c13a80cd13d21d32066c00b02260c7411c888305f609d43aa815d0bba17a42f587510e22031c0f48ab709f203340ad415d80161d54089831d0472220c00182fb017609d40b487510b3622940ae801f09050576005811304ea0bec00180bb11060c7411c875502d2007c00587510b46000c08982fb017609d4436802506a20d140ae41698016177c2f6872b0e5e24840f480cd0772056e19883c30245054e00a80a3027f0ee4a6a402da39e00b209ec2dd062d035632490c481a712c41ec40bf91d20b7205cc6590b71001606a832d000a476c3e340b1801639e2057c0410432098c31282248107002c46e80af01060be2057c00b11ba020c46289410d4a029e35388a481071aa44a0408180161b2c363814100fb40347cf8d792036408c1cf8c9c80e32e44a578b8a8073044c01c862701ce4acc1544053803e039a01cc00b0406039a01bc3b9035241a2019c00b1ced00be00580470c9a092479d862312c207bc1078167017600bc73b8e731cf200cc73a87310a02009401b854914ca062c0ab8e4c806f002c73a8119029a314c18881b107f23862019c00b02760504159402f8016011c1148167017623b40f78961006618a432682491e76188c1078119006e38f47208e43007204ec0a08d49189a4e94029802f01021dd441a823d1c8900e6398802506de0dec71a80391b0900de00580470452059c05d88ed03de258401986290c9a3cec311820f058e3a3c74f80370e6200941b7837b1cae365401cc35d206d00de163813b0282355462e839f1d4d00ce0058e7d1d520b1c72340318016106a014c00b1d9d009e005811301f9000e0058002803f002c07e401d8016296a001c0030605002e01c800b004e032c00f80270196002c1a6801d08d600a200ec01d006204f4005403180160d341a988e0803b009c005834d003a088c1578f8e804f002c1a6802701a6082a014c01900f9009e005801d004e05a42358d22804f02fc005401f856a05a2005c02703ba007466f802703fa0074005907b1d5d002e00e81fd1d5e0074749801d004e077401c80310016007c038864f0a1200a43bf80b11c6500a600e802703ba00e4018800b003e0a5c019802902d201c40af84bd097600dc7b689af1ead00de28490b10ef61ddc3fd90bd091e162c14a4033803a009c0ee80390062002c00f81fd006e))))) (q (q (q (ReplayFast.packedGroup 6 0x24f426780c70226131203ecf3b01ee054c01c855b0dd201f40a8c1cb03ae114203ecf3b02a61ba431b855b06c200e40f5807d0dd6027e154807f8226054203ec06b007207ac00b807d07861a5c04f879300fd0a5e01c8f3b20f6014418581c7039642ca0ddc6030375077e20686f70475056630181df03de0c2c45080f781ee08ec153837d052d03de07b8e0306f635fa07bc37906ee366201cc11300d6180c2ef85dd02a200bc24984270072558421c83c5062603dc88882fd02b24decaf0842325723292017c151003e01d4017879a8073054430185df0d52124c21386bb1332558421c815306c244441f6838900721b2c18e814d072617ba1c4c4390176124c957857107ad074e1ef86cb18b1037e14d82fe819300940e980df053e032219ac09b00210a4e275801083e33a9474e84b71d250406ab4830280bf106c365800a8023004414981c502021214247833500be2e72008c48f07121ca4201829310060eb40f885b51296586c5df92d907164e645ed86ed0d5a10745bb801124920004084810f09e2558a0f8c293038a07c4080848f066a017c53343898526200c1d681f1091e11a4457894b12390a4e0808acb0202123c1c494e1075a121424041f18202121424791d5075a47345558acb0b66100c0f88ac720da54320f8d1d5075a04048e68acb0b661214555848f080644f2080c1010526123c526848a8203123c526848f052604040f883ad13ea11641948b1517aa232caaa92b716ed0a4e2478485149a2e72080c485052604045ce429385260404245c48f084207c41d6960114cd0a4e00b848b03e20eb42478101090a0fec2568bdb09320a4c2d48bd5059620a427f92d883e3182c24289f90c1607c424791d529ce1f82242d2f9075a123c1c0840f090a1cbc25789f50f222b2c5ea86b30966474496688370bae427c2b8904716ed12ce97c848f090a0eb42da85a914ce0ff45ed44afa5f20e042478485075a3e0c5ea446f88de03a400d44ad891e100c5ce449d8b5e537a24dc5710196533a247c06b09920eb42478ae5177644ac5b2448f80d62e2426483ad27322eea246c15f00a1122e0b880e3003512162458a4d0909122e52683ad00be0e04a61859f0b062b0c7c189a0875b01ac5dc83ad159229345ee448583960cd402f43ad80d62ee40f883ad17b911e6074847887132b2c02fc4c9075a017c56386f1159249dc1c48839153e452c98e8ae515550f1e201816080bf13241d68ac900be10743018557078e12069cc8aaa878f072c1e3405f8c062b242d9805f1422537c1c5883b15560ecc0e5805080bf2364a8686ed0712017c54f43ad899212041fa92592baa448ca62841d075a12142018b5908562e62242c38b22ce2e621d6cb9b16ea0eb45ec4481899212048db8484827b044c38b82370b1e1d0409e9092890b2dd451e891f1236537c41c914b221a1034144448180d60e141e1847d881a08820f2c6c50d8e079223dc2cf0a1208c223bc03d00820c0a169c0e105a511ce1538225060608b436280330566192c12c891922d6439a238c39321ea091a0f4c1dd024e07a2169c29b05f1079616981e309720792113c42d044d11b67548e311c8e386c2898ea288d707143a7417786a2292a00cc177165200620cfc06b033e14ec684446780d628d2232c06b15d6119453e8a4d15e511960358aeb15e60f0420684650de60fd4198823c88cb01ac575840d020d0ea620683a8877f01ac1df42ab8bbe17b40f5418b914a0b8a0b4c01908ca05a40c582aa82d305a4acc446583ba05a47d84463807628b2018c8e3006111862d3947b1c4d002e0058c9481ef002c07b43f180160fc2095c00b0255030e00580c280eb002c03a41bb801606ea0bcc00b02f106de00581b68047002c0114275801609d2091c00b02450f1600583c4823f002c08f445f8016432a075c00b01d5041e005810688a3002c57a4443801614aa21cc00b0f8110de00592c4886b002c5a7443380161f3a218c00b132d10be005938a885b002c4c7442980163d7a1f4c00b07d1109e005890c8837002c52a4419801615820e8c00b03a102460058090882b002c8b443fd801611821fdc00b08610e1e005838687f3002c96843f78016270a1fac00b15150fae005958e87cb002c4de43e3801626da1f0c00b1b490f7e00592c0817b002c05e43d980161cca1ebc00b15310f5600592dc87a7002c65943b180160ec21e3c00b14610eee00590d4875f002c97d439f80164a221c7c00b10f50dfe0058ba086eb002c4b943738016194a1b1c00b27650d86005904886bb002c82f43578016374a1a9c00b152d0d3600591d885ff002c17f434b801625221a2c00b16750d0e0058d008683002cafa433f8016299219ec00b2a750cee00595c08607002c181433980161d5a197c00b1bb50cb60059516863f002c96a43198016536a186c00b0bc10c2e0058f60860f002c21642f980160be2180c00b26190bf6005913e85f7002c8ae42f180164422177c00b1b4d0bb6005835685cf002c67942e1801634a216dc00b1e610b660058ffe85af002c80542d580163492169c00b20190b3e0058c92859b002c7c942cb801639ca161c00b1e5d0af600590088577002c7cd42b98016326a15ac00b202d0ace0058e7a8557002c77c42a7801637d2152c00b18c90a8e00582fa852f002c6c542958016) (ReplayFast.packedGroup 6 0xc4404dd2510001014e0d4837c8077008c0898001044a00ec11186cb077500ee3628053004600ec00886cb04c9014e011803b0596238c15380330c96044c11282950962014c10387a9106a50d4159405382263e54018403b806600f447182a7022608940008a2f168a3e5425884d9042e05844d681250456082410880fd2b01008e08980e7004600c41098053003e079408980e7004600c415a821300a6007c1538225052a05040b08103026e01b41658265002249fc04d8089060e00ea029c0e701c61932018c0310051008e08980e7004600a4471839e8047044c15a80e701c6008c32680528047084c365800b004628ba15ac0e711d21b1400f4295854e0964019403b8076195410484b10d8a47b41598033286a145c516884f14462a1c58e8b1b0bf224bc0cd426582c20b2c25b803283cb28bc5a28089060d017e0f2805e8393072401cc03900a107260e4842d039623b20e7c2b9057a12f415a41a184520b0c25e82da801713ac0058010821b153c0084107897a0042047c40325b1016e04780108003041c00084cf00b613ec26883490c1614b408684c3039e1294572884b09e6178c2f492b9116a1074b00898880b7134400084cf00b60d2402d85fd0b664f2c0e788390e2e452c57194c309e500061328385039e132413280010342277c3ee805a83430994891898902fe016c38589d72246187c132898911760a52000c0010c3e09948e68989159e057c0d08295842a269a0d0d1cd23162622000d1cd04ca26240bf85b529be20ec8d381a1108a20e44048acf02be252c0e2805b25ca495ca5489a70036032c37690b900222764ab1831f00021cd4a824265a36e041c27c4215838a1cbc1a089070d56530c2ca89dd076d07ce3018050820f041c02d4109894a0042083c107099204243928a4d236e26a2045c6030115041e08384c903e6293420689a922b20e3a0f9c1cb05f627140f94109802e103408480fd03e7375c09cc33104750426206838f236e293461f4107821215c420685df0bda041c02888cb0bee057c09c4109821208540f981cb060200e402881572962530a10ac109083a103c0839167134e180c00b838f011705cc2e0808b023d07ce0f98109081e0a54a5f899d083e266a0f9c109239a103c1c7410987b6113c100810903e6003c1de846f02be09920f9c3db089e08041c081f31c5e19d410a834487b70e041ed94bf0e0627241ff92f522ce29241c743db870226741ed899a83e722444e490a50e062672083c1070dda07cc4d3950d05b30df411041f38dea041e0f983c1047a041c19886030d0e05cc8c48632820f041c0f9c1f313120df42dd82d907960d5a16cc4c915ca15c44ef8723177d07ce22b95d503e62b94526899c83e7115caea84c9089615c42ef872b03e60cc416c8421273226a222bc4c909a616cc0e78ae5139e13ca1eed1292602115a1ecc5c30021046e892801080b7132408d898900b626ac50284fb0bee103431c845b13c22b9489889d2823713ec08d819501de11f208dc05b135613ec572929680b713ec206805b13a60f6408d855a87b357544c4411b940a16d496c89cf0d5a1bb402d89d3113a492495480010bbe043c0848dd709e2545202dc05b0236278202dc05b0701046e50284fb129647344c4405b940a13ec2aa89d300b627844a58989239a016c4f087290aaa274c08d8a0509f626ac96383dd08b21e64158914b0e79016e27d8a05023615544e9805b13120ff44d385a922464c444d5405b89f6281408d855513a6072c44e81950b6a05fc90594df135620ec42184470682469c3f981a10a6611743c7806d13760c8418883d90146016c14545558aaa156e57289e08aab155427d8a0529be20dc84f917b236e26aa2aaca0509f62624aea89ab15ca24244f0407182261b6a035c06b00e1016e035805a823701ac08d442580d6109212fc06b04bd15360358994839f01ac0e7410780d6041a086c06b0219151e03593da882701ac209454580d6519229fc06b26f514c60358aec8a5701ac4a943c180d60f02293c06b1611148e03588d48a4301ac479451d80d6256a28cc06b1605142e0358ab88a1301ac5e1450780d62d9a282c06b1781140e035894e89f701ac4f644f980d6272a279c06b13a9134e03589ea89a301ac4f244cf80d6267a263c06b160913160358b8c898701ac4f344bb80d62da2259c06b178d12be0358b8e895b01ac5b5449380d62f2a247c06b1799122e0358a80890b01ac583448180d62c2a228c06b14ad10d60358a5e883701ac52e43ef80d628ea1f6c06b14410f5e0358b92879301ac49a43c580d624c21e1c06b16ad0eb60358b8a872b01ac523438b80d62e421c4c06b12650df603583c8861701ac56042fd80d62afa154c06b15390a5e0358abc84b701ac554425580d6283a0ebc06b16dd059e0358bce82a301ac5b640ef80d60f0a04fd3f304b6095203ecf3b05f1009e36280ee803b0a5c01c8f3b01ee05440f581d71e7600e40a980f702a207ac04f801d00723cec07b815103d6009c49e854f00f9027ead18637013d05462f385ed02a1009e79d80f702a600e40b3855b0dd2054401341679e76054c01c909b004f07ac517802680fb3cec07b836102a628cc01c807d2136568c81b81eb07220e540b381d78aae51ac21a416782ce00761f7873f0039059e0b381eb114a)) (q (ReplayFast.packedGroup 6 0x78c57e88cb077a29445d881e315fa250c11b844b280e2acc0e29249021e05ec2b888ff0bbe1cac82d8bad2b4600345c081ed057e046409e41e3877a0e2c1948249282a078c089834c87cb473455943db864604241a943d581ce0cdc06443bd871e5052003c5110a1a193c23f800687770afc91243b5821200421c6c2a500da0aba08ac115248d04c6193813086b313d42fb81c5019603a407085110e9e1abc07684171132146c1ac85890e720e321a0c011298e0d021d7c4110045046608c9628814b046405243a782324902050c11901410e7e08c92ae822f046408b414f82322b7a000c14f0001051e0a380008297052c000414d829a0002086c10d0001027604e8000811302240004335866a000219bc3370001039e0738000872f1544000414182820002049c09300010d1e1a38000810f021c0004137826e000207fc0ff0001038e071800081cb039400040dd81ba0002042c085000103ee07d800081f303e4000438fa09e0002182c5fd21d1086610c8032836306c40b0409f80da027a09fc1c7027d09b613683c0823f180c08f40db860a040a018c0310185008601080da815302a416e41b7876a2be2007c00f036d029625880a486cf12c42e443658962125a1aac4b109310046277801086a7139c008434189d20042191c54300210c7e26b8010860f1364008430189b60042173c4cd00210b8e265801085c31a5c008409d813a004216dc68f00210b56248801085a31a4c00842cf89ca0042164c4d500210b0e270801085831374008408981120042046c08d00210afe2df8010857b12a400842b9894e0042158c1c505e1068610881a0855f537c2da93c4854b103c011427987f60002130c2490276088413b826104f2001214fcad70dee0bf4206848906620b5a0f3ceab1c9238cc0f38d58831b06345db42678a96004204cc099000108c61188e44846b0c440a4d02902920002118cc5f024e336a116c397267104a66268ee90252332a106c31115c10306275801100460304106822d097231fc15f8c68845b20547d140c189d60044011822d046212fc3f280c084631fac011422d896e12f462c40b5816a008a114c2bf1bf108666fe82bf1c81083678082bf1f5106c66fd82bf1c7d05b61b382e281b3083410c81b10599024604881b111820b8205ac16d016a036210cc20d03620b447d2420d9a0a34c416382d4820f13ac08341ff853a07620feca4d14e507ee0b48b290df507a66f78c470242350a0f2cc61271a391a02bc6df00ae0adc1db84ab0e9240ac2f4831510321b1c42441e3878257541be41e18b8e00420ecc0290c7618bc31b86990545073e0e5878c834b071400d803f05e10686187886681bf0bb406f84f0818b03bc14540c19f4212f47d4407d840607fc09381fc806b0894111825d006500b6026801a8047044c017802d006a51ac2ab8a2f009204ac03e8023111a1b1434b88e902d1008e016802f006a28bc2a7802280fb198444b84a906a21cfa02fc4ed002100d603e802f005a017c008854f006a009c005407d80fa00bc01680238d96008a03ec00102c2088c0968224806b002c1f988e8805b01d406187b5005a00d436e854f002205a4861805e806b1ed436581a5001500b603a8001005a0f5436581e8805b086411881d905820abc05882a516520832011c00103ba078c0b48121018a0782002c07d000a00b436b854f00460304143402d80fa1b5c3658035003e0a9c1158223005a00ca01ac07d006a152c060c011218602f61118033097a0b2a01ac07d0dae001436580b10f3600d425880bd0456015415940bd843208a4133820d006f19141588512806b004486185530342073c28a869d075e25ec10c820d24de1f9c15895de800b01f436580b10dae0c0c0f280050002030401a80370576015602a92ea806f049c116403584ce0ae432286710d3a00d402780bd09624af4a1a40358572191423d8036800b04642a790c3002206840e781fb043208c4167847b006a00120fdc05503f6090c51582cc83f74344a1841e580fa1b2c36b807483b308641648230818308a411a812705cd01f6005811303ca07ec060807d034b1b6c3308a948183002c08981e503f6030414390c321f616fc9d3804f0cd205241c3889706460bb2060c00b022607940fd8149070e1b6c3d782f9018206941f2952d009a05bc2b590f8834b044c0f281fb0016052436d87af299e0a7c2ca81d9034a42dc219429f856a1d420fdc00b00460a1c861835501cd0796089800107aa07940f786da83cb044c00083d5050e00ec36d41b987da149c242825f2111040608082228357352c1b78d568203313c1b78c6081930af41ab80c903ca006c0dc803f06c60cf4301801502ae0b0c99940c9857a03241978445057a0d5a064c2db003606e401f817303ca0cc40d582bd070e14fc064800112221b2c181885f21c218a41ab801b02d60d8c572829f0bb60d940fd87470851032616d801b037200fc0f2816b11660af41c383f9010a040442f80c906ad0b6e15e8e6e85870e9c7f88428812b052c04a8000857b06e421b837c83730af41be81b8857b06e404d82ab003605ac0b881ad03ca0c4c21d80650ea2166c4b583c0856b0c4c17c41b98372026c18981e586a610b417c41b983722a4c0008387060e0cbc2a341b9952605169c880008137051404d41038372) (q (ReplayFast.packedGroup 6 0xd604d803526c6011cab5810104ba39541b78ea28287078c0598003087a09b41ae40b383c60f2c059839906b9048618a81e28167078c18a8173000602cc10483d11a8d02ce0b98031000610540ba83430136048412e825701ca05340598e2d1bda050c71140b387a202cc110803305660a9ca1b867924d61974ad4889b0f764e0c3fd837282eb000c137817515ee00ca0bac00304b205d471183d1044105d61378031000605ec0de83d105220acc1cd817502c106f66f68bf911c60e6c36d417b80620bfc0bd8cc9023a528c0a5417b80060f4405987bf056505ce0f18031000610547108e59062a352c0b980b302f606f48858245189e33343de811d0efa052cad28e4b0af6361a0f1c3450e4e000a0decbfd02f6313c1378e551cb205d4729839b1c9505ee090825d04ae392c72a8df1028719e432e95a9073a050a0b9cd4b1c6a0c3c018835d07325134627809b0242039a0a1c3bf270605ca054c3110422050c02e80c9007a02a488880bb004a007c09f80a101cd050e6a58e35189e026c09080a92222007c07341319d0a37dc12c8e3a82370f34001410f807604ea03ec5dd16e5000e0a18003149a04c201cc0ef065d000e01c81430262000c03e870b1006538408d8753155a2abc13394b700f22ac494786ed09f9000e09880390b76000c54d8803021e474441d83b30072050c098838f0b76200c08791d110861fcca7287871076211441c8809106e068c2fb81c5000624545ad853b02f60ca42328fb5089e2d7427a81bd019603a4070906b08d6121c076941108aa04bc17084a10b1201b402f91eb057e2d7a0dec1310006533c0f687510c061c148f58b5e82f7200c0878039093a050a098c00302862d8c264807c8007000c0af813102f62ad45d2803914c65404087417b94c6043c105800282670424191851e8007000c2b841318072050c0988ba50992043c2da91d10bee20e48a5817a826315c423484c9021e050c1c780390b6a492407681312a8614ec4218787026620ec4228839229620dc0d185f503221c5c2f2872b0e5a444c0de889914d612842c485a5057e078c19985590f4e0eac3d8821f0586424a0f1c03915fe472457d41bd8e46050ca788baa82870f5c01c81e3021e49dc41d83b3055e0eb424d83d7055e078c087814304b60e3c29d924901da49dc4218787107621141e283c900720c14097936d0d5e1ac403c86f311521c6c3848707105d050e1eb82af03c6043c93b883b234e050c01c81bd11ea01420dec1bd0bda174c20e92b8860b0f5c0f1810f24ee20e43798304855f0abc264810e855f00e41eb83c30c0a49dc2fb92e5106e20ec40382af095e21148d3815f278e180c25a838f244a174412d85950ba6014420e91ae855f00e497282af0c0612ba08dc6010ea6046a157c0390b764744972883b077612ba133c3970c39046e133811a8513039c00d41e38c16200c0f1825a841700e42dd91d1076620ea0f1c3490759050e0a18038839b16d48e8883b234e21148f586f124f6163488f871a8343010c1aa4147876e068201cc1470072475408740398072051a0d9c16b077211e405d807e8073005c07e83310072077c01c801701fa2ebc046c331010b1bcc206823a80730e2407e84af075a00e41d7808d02be006c07480e10afe06cc04283d6811b0e2407e9243095d00e61c480fd095e1bdc921815f075a006c01e80cb2086210c3c3806d039a096c1c480390a76245c59e84a3011a1314076835102124c8402841cd80722cc41fa80ed095e410c41c884320de1e1c1d6853b039a01b409780cb0d3e006a0e6c3ad07ea12bc821883920de1d9c37b815f122e07847fe414794a6051c08785f724ee20e48a58395028e01f451c817ba5ae53c20a3c60b100617fa0a2c0e7060503ee36295310605021694381e080d704242924039a3aa043c1c7801704f200e4558806b075e039c55a801b02be49f42948113000101ae01c838f23aa005c13c8ab1021e0cd45569287156900e601c806b0036057c00b827923aa043c2e7808510c5037619b8144810b45842be406b803605c40af801704f2475408784af010a0eb4035919f0772078415e83410a5249e2035c01b02be043c93c852900d603ec0a3408584f212bc8ea810f066a467c1d64039802e039c06e80e30822008c04283b906a200e203ec40d00f905ce0f08335036501f603e817307ea05ec529912b021d05ee03e810f02e60e3c0bf892b057e2b3c1d4815f083a42dc8388c2882e7043c0b9817b141a2ad446688d1051105ee0b9810f241621d45294173870a01f400b81730b82180c04582fb001e006c1e085ed0c6901f6087807d127e459c8fb841d0642368a03ec10f070a05ec0e6838f03c6293c0bf94df159e0abc1c688371072210c0af806d00de01dc3e881a310121fcc57d845d0aee0ccc227812d1f6a2e9c1ac80ef00f9078e08788bb0856294a0e6c385021e07342d49167262228349728424839b043c527920b156105ee087817b039a16a4988842b15690736087817b0b9e2ac20bdc38f24b210748b386130aed043e5d8838b021e2d840f18afd077a250c385817b14a203bc2dd817f25322eb430191e3069a107420686f3047a4a3c8ba871d2b0a571c03680790242057c19080a306fe01f415f820b039a48442d5434da12e46720bdc10f16c20e2c4fe83e4821f) (ReplayFast.packedGroup 6 0x14ec58b8a8500e201ac21082db0626315426f8e80815b0f1c00140a5806200d4293800b0066032401b85192aaa210c3c3825f00820a8c13a80e901c2032c0528d51025e3a6418887d71c25029607687d5091603c403584c6808300c4064810f006e0b9407480e1001600cc35c804128d6225c05284070005029615f855703960e0c17d801709e215bc0a982bd06c208b41df4041806a010412f840300a703ac00140419bf63a7474586c5040e195474a92ed1d3100de0058033006200d40d8832704bd00ce06480e7003e05a4208803a8017002c01982271ccd00d630083d90c3100ce06488e30d021b6a005c0c911c610b4ab5800b01ae089c3d7864d21c20b7432180350082014c019822b04ca00dc10b40538e6a00d2020cea31d223a6c25b846c806b02c4754910306f60a4c0298d94801710b4ab580c911c6002c0588ea906de395a005c42d2ad6032400580351d360dbc7294035858e0384073820f025a049408080350355002e1138031019210b41078291006605843d7864d04ca002c16580e701c204c42808125006a03546a24035832e234c02c813e8063010412480a500620dd401a80b3049202b201ac249006a010405f80b901a247e409040b981720104052824900621b141ba411d95ca000a05cc0350172290205fc249014a010436386d105fe138c63140a5806a010412480a501a202fc08e81210da2318a090cc2f189a4c54000411d814a0924020803501a202fc08e8e09198e049c00086d11c39047612880a50492010401a80d1017e03d43688e4881eb04a400040d18f2a02ce059824d04a237ba059c03510ae3822052c0350082092405980a501a20b3c07a8e0d035e053c520811d008103d602080d1059e02cc0528249024206bc0a780f5023b1b140a240d1816600d41f0824901a2048408e8def06ee0df40d48d84823b010408e80b301a21b44052824b1bf61b141818dff1c021a7434193fb1bf2193c280944910aa20cc93785150a2e350c09b8329033d04869078df2823b02cc07ac0351481034605980351c1a37ac1f0824906fa06a41bb8d808167010412480bf019100d602080692a620924020806901ea00d400180410cf208441248311062a11d401881e306be1a641ba403580d2092401a8311062a048406b8318806b02cc03480410492026c05f80d10442035c01a40d18082026c0548069049202fc32e897f11c61b4420193c903cd02ce02080690492034405980f5a3f2026a059c04100d219e41248311062a11d405981e30006035c1af8ca12a460cfa068c069017354c402040b3844a387c20a83cf074238ea034c0691c6e01a411280410cf2092405980a5061e38ec0688393048e13dc00a83a506d21d42059c0410cf2092415180b316e20e4c23a86c7015102ce02081e3073209b2034c04100d202cc07a80a904de02e41c9839903c502e6020867900d209240ec80b9028503d60208069049219e418a847503c607641c980b981720d82059c04100d21b1c15140a990e20532052c041004e007a034c041062201a405480b3014a09ba054c29900d301a4124835680d309240648041062219e403480a90726091c00a910501660b9407381e904ae0f7a059c041003e0c94363814c815301041878679042202a422f834f0cae007c14c40a980d20c3c12480c90622444400f80e703d20ec412b80a918a9029614c81cb0672195c00f40698492032405d80410cf2084402e8b71007a009409f837c80830924052804100d24d8c08e8a590422017405982a3003e0c0c23b80bb004a157409840b3808201a408e8a5926c6029412480b300620be407a825917ee04c601e805d0422039c23c8351014206a4a6a81af034e0e4c9c740f580d20be4124803126c6010408e8a5900ba084414a80a5181638b41cd8e9501ea078c09883cf08f2000c0ab830d070503d61cc944d1d420c5433686a31aa603d4885411d84a6092c6fe40b381660b9408e40d1853202a600183cd015102ce034804108220a52034c0d100d202cc02080a50492047416e8034823b0924064411b81b60bfa068c24910be07240184069814a010405980d111ce046c034811d06de395208ec25306de382a059c041014a092406b80d111ce02cc08dce1b04a63a8a06bc39301ae54f2059c249019209240528041008e438431280b301ae0346068825d26d5035e314862508e1034670a825118b502ce02080a50492014c5b88edd06f601a61158253006501060528249044a39040348bdf1c12093c6f788e70082391c87187351c8501a6052824900d20e4c1e0406980d23614112836d1c6901a6052824900d24d8c0d483bf049202940348def044a0e4c3774069844a217c0348393073238d471d83e3023501a6ad486250f5e01a4a2683bf274a06b402f40a59c6e0924ac680a5015b238c06440a5ab1a08847348e67058e4e0405286db1cd6050434e8ccf2832035c73140a5ab1a092473393810082094c706805d17fe39a411082c7014202940f080b30c4a18c433e8e6b0312060ca2a88e5015a1efc71140b39cce094c70682211cd20b1cac680b305ba0c44667811d1a9902ce1248e672b1a4e041298e0d00ba010405080a503c2091c0c481b504ea06cc17f40358286078c0598003087a01a418a8211006a0174a2686250cf6034417c803d07d20efc0d381af29f1)))) (q (q (ReplayFast.packedGroup 6 0x18c27886cb1bbe0752020c04f0082044c15186cb02750106020841d0226013c15182f906360c5c6d182d328d6018c27886cb1d8e0ddc6da4069841a0fc2026c04d009e044c034405786f20792026c00d063e013c18393f3013e41fa016c00d060e013c073802d07aa0d1c08182f8805b013c0068307063e039c19b800f850e0322006c00d066e0034073804f0606198497b804d051100360278113001e180c006802d0ede1ae4059402d809e0c0c41686610155003e027805b06ca1ae4181400d801a0e9c027800f005a03843b786290c5a012402b860302b6014202bc5eb038e058a016c113009e0c0c330802d25ed003e3018113001a0e9c33285690ede4bdc1fb83870d6e1b2c02b400d801a198497b83650b7a003a006c00d0cca034c3b7801a80b701241aa400d80b61804027835506ca0034024804d0c5220b40b640618142006a02dc05b0dae4f5a02dc04f060601247ee8354809f1ebc334804f25ee020417482dd21f60afc107805b2b2a06ea02dc7af0cd2013c97b82e101020ba487d82bf0116206c107805b283206ec031828b00c21c5c077405b85c20afc10781bb057a016c00840c5806a039a040c08105d6083c027866921f64bdc3d782bf0376016c02a80dc81031ebc075834705fe083c0278669112e43ec00a80810f5e03ac1a382ff01be083c0278669112e43ec00a92f70116052456e82e3053600940c98239018903ae3d7833301d5005600a816f05d903ae02a80dfa1f619a402792f7112e1ebc107827300b6037a072c0870001022e3d7820f011643ea06dc4470005035e1a58002810303fc21d404b8882000a022c11301ae012c0228081062d012e06b82f9009641040aa92590561035e820818f0322055492c82130b22080421d81a50096036c18480c901de0a0a06ac3a70da2017a068c2a1000502fe397827c81770bbc1208de506ee3c2a05cc8cb0a0d02ce14c82a28163111400140ad8702000a054c1a106aa039400040a58532000a051c53103ea12b2014c02904490286026817880d7061c0c18478802700f408c8013073d015603580310142028c11880a51c86015470440a58062049c66c8055198d01ae03586cb246d028e91b806b0d96046a050c0a118ba0bfc6268223185e0b14018810304623124339869d01460cac93987c28147103411140a180d61b2c631406b806e048407a812d000100d601a806b002e00d405180e901c2028423c8277014a0b840548351015a055c0288603066203da056c17709e20cc40a940a98b2e16841a940a584ee11e405280f702ae054a050c0e9006a01ac07080a905c20a4c0508593021206ec08b946b233238ba050c293111a1b6a035c2bd00b602a403182e100220a4c14382bf21f500d6051803501d200c401b80b1015a2c6429a8b17014200540358893015101ae01a8b190a6a01ac58b40a1821203a405040ad806e00c401a80b1014603a429d852f163a042405680a186a202cc0dd8341014206a402885dd026502ce0f0837c815b00d401880370a7614bc58e80b101d202b2035c05900d502b600a8a0b022247c2051c0a305c202b2058c8fb0a7623da051c0a3015b002c71b40a381460bd436d40a3814637ca052c2c1037655fa051c0e921420a3402d835108f2028c17286da81470a8c110815900a20dac0ab8e4a807f00dc0898e49001600fc36e8e49025a028c63140718a7214f4282403f82263924005807101ce006c15583f9070e00040a5803f00b202741a88907034207c4051c2811cdd025604e800080674bdc072803280e300a47244041883a0f3c1f58002806f00dc6fd80711d1601040ae8e2b022600c410387a31066025474a8e990d4619bc35e4095806e010408982a30d8a3a72038c0371bf605841bc83771d3641ec6c84037808200dc03881f7080901c601b807104e60bac74b82e902c2006c2ec80a280e3399401b82e9012a01c40ed801a812b00dc13887ae80e33a5462c81071d1500de71f80290016087401b82f50db6301c73240379c7e002c01b82771cc901060208095022638fc01b800b005201c204ac1130129028e39a8e9a812b01042218dfb19aa05840188e3f012a00dc15a800b1d06028c22987a50f8a0caa051c9191d2a0a04732407185be09ec36d4041822638fc01482e505ba002c020821303fe0c4c05186da8083044c05d82131812058471f80a9005200f416e8dfb06f20dac1bb8e9b1ca636447328157146600943fe856d111500de77480008067000404e809325ed00a6017800b006600a4a0e81ef018500a60148439003e02ec35486bb05c21984060803d073e0272019c00b006e00cc014801f0d521aec34a8040806700bc01b941d0cc6030c02392f700e20ab401940719c5212dc25c8e2d11d6312a01bc16103620b1c1568e97283a38aa019c26511d6008a005c00b006e00a400f86a90d76002c01b81b1003e00cc32b80418cc2086413284b7045100de0188041006e2c643a9861c806f00c406480e7019600cc02080710a7200da038c5270a32428c9348484808300c406480e70066032c02085210a3249a424280fd029e46ec1f640418192039c019853d006f0e040564033801600c40648035006600dc07080e9008209d415180a50532000c056812d134a01c450585350a762c5c4068a8500d610841898df680e300d44d28a0b0a6a) (q (ReplayFast.packedGroup 6 0xe2648003017d004e1ed832302120b4416d92950e26004a001c003004e0004285853b0bea0c2c2d9860f1072452c9a1958700fa104a013c003002a4fe414b80010a1614ec970883922961e5c0564025a2560c2a001c003015a044c012850301fa00c42bb851925b602e2012c0012aaa20dc84f92c71072070c001801527f202d446580a30e6e075a001c0010226000c01295551072452cac3402588121ca428480290fde008c03a80830055000e0008113009a009402e80b100a6000c068803100ea06dc28c8097073d0096000853b019e555441c88090d664b3c8a584110e79008602580a513dd006600c8113023a02c401c84c9003236cc08e843522560fba00cc0010226006429480210a7614f429a845114d204cc019803507f100862648db2803300dc2648db3003200849cc8a1a8043000421081f903fa0c8c2d89405106e210c3f98401000a17dc2018a4d011e529c16584ff14dd00662648db3273210d2009d40b056d002e00982a480031324089801901ce032406280250016000404a80e5007e024c1a880fb03d6103413286030151002e00c8005021a01fc08980e70192002c0628025081a04ec23986d1085a02f401787170041002e012811300160a940738001021a0014206813b0da202f2005c113004a009c04c800a804f01b408980c5071e00940138a4d00162b445098093013a021c2fb81cd06a23c9c2bb815f03e5009e0128a4d00da044c062838f004a002c049809d010e00b41a88a19004e050400d81eb02be180c2b289fa804f0e3c01281130066039c01382ab07f2241c14f4033881e00a2005c0c90166002c05580e6805b17f4036838f0126027404383510a6e4a1c01b8141003607ac0af86031e4e285a013c02d0065009600c80e70226009c01282f8804f00640738113004e0bfc012c0a5004a010c203802f81de0882013c01901ce10b42648025071e010c356941d004e02fc3948407071e1cf443f88870fb24604a6f825507de070c3ce40278556006c050815700d10066089802700ca00640174065822605a401380c5005e266436586c50002053406080e328d631b4330888d0f060afc35d83ab00ca029c08f40278226009c0a08074804f044c0694025822601fc012809b004e0504069c4110051009e08980c504f20094a35842702d2009c36580c0813701fc017c113005d009608980c504f2032400d809902e210c400081fb021a1b2c1aa802480ff044c06280e70192026404d80e70036037407c83b88087034c08e85710bbe010c03f40d381ce0aac2b840c38a7e172a03ac0750186507421c402180360264043827704c60d4401082f0812b025406440bf817e0bf2062c12b01ce0e1a00cd41d01e6006205fc5050692059a05ac11300624e6424040b38282032201dc2cd007608cc15d824908c502ae205822480870f2c02140a38796028a001c0bf000502860e78002813f08540014091a37e000a045c18d000502260e880028103187c001407d87fa000a035c363000501a619e800280cf0cec0014063a566000a030c32d00050176a61800280af120c0014055a25a000a027c72f000501360e58002809310fc00140438bca17b447882aa804b02d406c86fb097a1b440484015822600260248025062e001400486db05ca00b46d1831d01920b940278285050e10dc02188b3112e00540304009800a00b4026804f0092009418b8da3063a0a6c00480ff0606006c278952c8013015c0248025062e0a6c18e8da3000a00b402e806300aa0b9c02783032a5a0014016807d0a3e045c004849e80c700140168365000a00b40248025063a01746d180558376016402a405d86020d942b5801a80af012401283170536368c022846e804b0094002802d00ae55f402e4057800a00b49784025800a00b402b80250ede4fec15f86db05ca5144031402580ae010c301804f05a60014016838705f2005414c8313004a000c97b8089080e0f4a02bc05700bb0014027830305f20b9418981488093013c002805d0092010c11a82f880bb0844002802d009e225c02b82f90622019c176805d0291019e0278005005a225c1698211019208e427883b900c1015e002802d009b1dbc0624041876e0dc2016c6610cb61b6a007d15900050036301842e800b003418f8307009e0104089802d06220014172800e800b044c0068307063e010401683110532000c02680050db100b6020800d060e013c089831f00ce0a741438069005a19940f48057076101a6109814680cf013c00682c9060e0b8c0208113005a01a404094690606127c31286290cca022c063831f0db20a64109806b063a027c3a892ab0bca1504033409f8b360e943a1818a80d70a6c109830f08961d1c2cc81230b4a01ac1df408b801a0c8a040c30700920c0c3658ae080d3003416a8041009a00b418f82e3060e0b240278113053a084c04083030d9601a4424408181020b9414c829d02261b640018213000a0c3c1d1408182260b9436c829900060204045830f000b101c0024081853a084c1888081056e1c5433f408b82260a74109831d01160adc12281ba8117084c040c63107550106089804080c7005c0dd40418082013c151802d001a0c1c36593c88083013c15186cb009e003415182f928d60c7c0208063062a38cc70e8ea51c0a26b4724406385f202dc15183171b46) (ReplayFast.packedGroup 6 0xc00484c9001600140ca846700121324005800509261bdc28280030436207c442956d0022149c688802080230024264800b00060014249821b104a1dac0b293090001001600484c90016147400180010c06004c036807900ee0afc293918305c20ebc0028011057a06ea009c0090992002c001801302be059c05f86f3008a446422681508027180c00484c90016141400180010af242dc24382bf00e22014405850f0029002e00980030002002c03c80090b6a17dc91a883b234e4a141798f270e3e12b40af84872515004e0018001001601e4264800900e216d42fb923510861e1c0ca95b70ae2004c441814f03a5004e00080ed025e032c155400b80020024264800b033e14ec09985e9002615c4283401380120004005853b22561422005c0030b6a000400485f7246a20e4404801300363ed400581d70a0e12ec26093990159002e089801b089e368c02280030b6a000400485f7246a210c3c3819509924924005857101da533c065936d025e01b409e85450371006e00980030b6a000400485f7246a20dc84f80370646006cadb8063055225dc25d401b800200dc19180130012006c076854d023a220c05a401b800200dc36586d7003a006c03a801f008e02dc1cf401b815a0024005801a803b35546ab87350411004e00180010b6a17dc91a883b234e09a41c28845106e427c009801d089e011401180ad002a00ac0128029005a19ac013402d800616d40049563018500a635c86cb0e1d009600a8113004a1b6c014802680570024001868105c252a424040298d6e0bd4a6783a2804f044c001819503fe228c1db8041077e1d0415c93a8804b1ae4168875f0cd5008e01b801d089e01140898385012200940118317015e0eba012c1690d96007a011c0250812008a012d56321f6507400185b5001217dc91a883b234e01b404192f30832123a00ec113000616d42fb9235106e427c01b8323003a4b1c027806300a6017405686cb018e166c03a801f114a072200ec0090049004e08980090102368c963844f0a45002e15f93bd006e00740024009800600240ca840d05b1002600981130016180c2ab80030002132401384030e52002415294e5064e1e1403687ed093a077410191a715a215241408199038a007c121815f026a1cfc01d81ec8013009c2018261054e0884089824900060654077800905660e1411b82cb045608bc10340278226009c00040138226000c000817d00264514013c40d044a0c9c05640138002427c3f4801329ce000a005c08d00061324005802711762fba013c00b00060e344a580ac801702340058027011a132419881df17dd009e00180170bf6023400094df0b6a0ea424e8839083a0c84193832920de086c2bb8331164208dc01085cd011e2b640e28045249204542b880ed17da0c5ca6785590a360b7434480ba8017002c2648b868017000ca6f883920de086c5c24003804e000c005800108a214ec2fa84350b661bcc307883922964d0c5a180ac80370cc429f84070475000e00191cd0035009e8e680028037002c000801b2aaa20e48a58f83001617dc00184c9089e02b4022801522de118401386f306b62912013c6ed002a000c22780450ae2177c2bc861a8037002c2fb8a6f24ee20e48a58ae30002002c93b88430fe6004ea7280ac8017004c00d800b0006006622692a9008a1cac61440138006006c0c8800b0992006453c8a6d083622dc0008a750de2009c98e887f110e1c5c22692490346203c0768817092a121c0098a7108aa12849554027823a006e001801b01b6132400c8a7914861f7420d401b8992006453685fd14f2290c385800b0836000c022801b11f229d485b86ed051e54a200dc003008a132400c8a7914861c2c536841b116e027c0278a750de247ac437914b243a0222005c4c9003229e420d859500160afc53a801b14861c2c47c805c8037132400c8a7900160afc53a80290006071400d80270e461bc402281ed14da164c20d88b700020cc4206823d0f0a0df4395872d066604f43d382c30f61009e9548002803700a4264801900160afc53a85a714f2177c2b8801909921bc42ef8a6d0836290c385923111f221bc8a5921d00ad002e00181c5099200641b38603004e07b42c98a790036002c2ca805c8017132400c841b116e000c0e280010fba002c521833325520454395872d074e1e9c3d840298992006453c8a6d0836107417b80db0005009e001844f0089006e26480190002289c0a7837d00f6314200cc003004e06740f0801b00320fd419884c900b602145f48bef09121bdc20682d6804f000c92c819d226a2cc400d80b707ea005c7fe803d030a01640bb839106620f0413b80f6803313240b383f50992124c282802700320784a5b870b236e0542013c3f50992124c2d685050bf2147459880ed0002057c0b8816b02161bd49aa84b30ace16242b94019899214747fe80cd0035000e00c8003004e103400b80fd005228dc09c4029800600a4a1985cd000600a40008331015a0c9c2058023005606a4112836104e60f9a015c02301ee152413f82028053005c07e40278032009c376950d09921bdc4fd402780321324001802700522b6c552840d0fba000408980ad064e01f4198823e805300a42118181081a0f72014c4c916f5009e0828113000613240008331081a08fc19488cb1415))) (q (ReplayFast.packedGroup 4 0x43ac0368323057a044c06a93c8801f000c007800b000a180c0268051001a17dc0af86ed2a660024185400f80120034000800f0a76142400584c900e20afc0e28003000a1bb42fb9533273244ac0af850713ba0124030400f8016000c0068001000a1bb400490dd107621140078509209a4d4449580130a0d003e001800d0016180c0e280050dda17d4007848d2a65003e00685f50006437441c914b0016180c2ab80050dda2d0c033800b001e0004001800d21ba20ec8d3800903ae05fc134881d1256120403682e1057e0c8c1da400d801213240b38011001a01b400484c9000a1bb400180bf251e444c0a84011802a001400d83310aae180c15f80190022019a00dc009099202fa00ac009099200040cf83a7006d004600184c900120544282932302cd003600484c90a0a0014376800302ce02fc00884930bfa00340a8925710de452c3018ae301ae013c06d93410ea100361d78009099202fc224800d002a002426480bf0022124c001800100320afc03c840704d5003600484c90022124c05f81c50a3a012402a8045001a022c0748b3e802b002426480bf0322004424981c50a3a1074022800d040a03a400a808b167d005600484c9017e14142fe800302ce16ec0008ae31102221c2c69117238e004e15f80188023157c005c331000b) (q (ReplayFast.packedGroup 3 0x16d42e5800b0c06003400185b50002474442187871076469c2fb80050dda0024026806b00a2005c065815f0ada41eca9993090022001c29a9617025e01b41d781bb057a017c1708480800f004400586030006000403580cb0abe00342da91d110861e1c41c88090bee0024009853b006e04bc007807900e601bc7ed83230baa06fc0e0852b000d004e00685f70016180c001804d00a2057c00286ed2a6600242844011801a17dc005860300060134028815f000a1bb4a9980090a1203b400680030b6a00048e8883b234e002c30184c9009a01440af800520f615b400b88390bee1bb429d9343006e06ec007817d0336) (ReplayFast.packedGroup 0 0xc00286ed001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34679 : (runProg 6 (evenMask 217) (s34679,get4 s34679 0) p34679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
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
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h78 h80 h87 h90 h102 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u87 Z2822 87) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s34679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R Z7775 u64 64),(R u1 Z3 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4889,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1521,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1521,Z1521⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7304 u16 16) u80 80) u119 119),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z1035,Z5198,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6825,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,(R (R Z7370 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z333,Z4330,Z333,Z333⟩,⟨Z1146,Z5373,Z1146,Z1146⟩,⟨Z1955,(R Z6972 u28 28),Z1955,Z1955⟩,⟨(R (R Z2997 u90 90) u126 126),Z7474,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4698 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5688,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2214 43),(R (R Z7174 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3388,(R Z7643 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7793 u64 64),(R u65 Z31 65)⟩,⟨(R Z930 u90 90),Z4942,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1575,Z6518,Z1575,Z1575⟩,⟨(R u49 Z2495 49),(R (R Z7321 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z188,Z4054,Z188,Z188⟩,⟨(R u87 Z1082 87),(R Z5250 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1784,Z6867,Z1784,Z1784⟩,⟨(R u49 Z2688 49),(R (R (R Z7389 u16 16) u80 80) u119 119),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,Z4480,Z359,Z359⟩,⟨Z1201,(R Z5405 u124 124),Z1201,Z1201⟩,⟨(R Z2044 u111 111),(R Z6999 u28 28),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7511 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4775,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1397,(R Z5726 u102 102),Z1397,Z1397⟩,⟨(R u107 Z2239 107),Z7191,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3467,Z7667,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z979 87),Z4996,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u127 Z1611 127),(R (R Z6748 u16 16) u80 80),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2521 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4112 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R Z5274 u124 124),Z1107,Z1107⟩,⟨Z1858,Z6913,Z1858,Z1858⟩,⟨(R (R (R Z2811 u23 23) u56 56) u63 63),Z7418,(R (R (R Z2811 u23 23) u56 56) u63 63),(R (R (R Z2811 u23 23) u56 56) u63 63)⟩⟩,⟨⟨Z392,Z4532,Z392,Z392⟩,⟨(R u87 Z1235 87),Z5467,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2080,(R (R Z7037 u16 16) u80 80),Z2080,Z2080⟩,⟨(R (R u62 Z3184 62) u64 64),Z7574,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u45 Z633 45),Z4803,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5763 u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),(R Z7237 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3528,Z7701,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3821,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1017,(R Z5021 u102 102),Z1017,Z1017⟩,⟨Z1653,(R (R Z6777 u16 16) u80 80),Z1653,Z1653⟩,⟨(R u113 Z2554 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4230,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1129,Z5317,Z1129,Z1129⟩,⟨Z1881,Z6933,Z1881,Z1881⟩,⟨(R u113 Z2921 113),(R Z7447 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z463,(R Z4580 u124 124),Z463,Z463⟩,⟨(R Z1301 u90 90),Z5658,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2175,Z7078,Z2175,Z2175⟩,⟨Z3321,Z7603,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z716 78),(R Z4856 u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1494,(R Z5818 u102 102),Z1494,Z1494⟩,⟨(R u109 Z2317 109),(R Z7277 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3596,(R Z7750 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R Z7779 u119 119),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4922,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 Z1528 62),(R (R Z6270 u16 16) u80 80),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7308 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z174,Z3879,Z174,Z174⟩,⟨Z1039,Z5202,Z1039,Z1039⟩,⟨Z1742,(R Z6843 u28 28),Z1742,Z1742⟩,⟨(R Z2650 u56 56),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u87 Z340 87),Z4346,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1177 87),Z5377,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1962,Z6978,Z1962,Z1962⟩,⟨(R u43 Z3007 43),Z7479,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4740,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1381 u28 28),Z5708,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2222 43),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3413,(R Z7647 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7818,(R u1 Z36 1)⟩,⟨(R Z934 u90 90),(R Z4949 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1598 u23 23) u63 63),(R Z6597 u64 64),(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u113 Z2508 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z192,Z4080,Z192,Z192⟩,⟨Z1095,Z5258,Z1095,Z1095⟩,⟨(R u107 Z1819 107),(R Z6877 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2714 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z366,Z4494,Z366,Z366⟩,⟨Z1218,Z5447,Z1218,Z1218⟩,⟨Z2049,Z7004,Z2049,Z2049⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7527 u28 28),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z605,Z4779,Z605,Z605⟩,⟨Z1404,Z5733,Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z7198,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3496,Z7673,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,Z5003,Z989,Z989⟩,⟨(R u87 Z1615 87),(R (R Z6765 u16 16) u80 80),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2525 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z4206,Z244,Z244⟩,⟨Z1111,Z5280,Z1111,Z1111⟩,⟨Z1863,(R (R Z6919 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u120 Z2879 120),Z7423,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z402,(R Z4544 u124 124),Z402,Z402⟩,⟨(R u120 Z1240 120),Z5476,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u120 Z2085 120),(R (R Z7056 u16 16) u80 80),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u127 (R (R Z3258 u111 111) u119 119) 127),Z7579,(R u127 (R (R Z3258 u111 111) u119 119) 127),(R u127 (R (R Z3258 u111 111) u119 119) 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4838,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5771 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),(R Z7247 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3564,Z7710,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R Z5029 u102 102),Z1021,Z1021⟩,⟨Z1660,Z6788,Z1660,Z1660⟩,⟨(R u113 Z2558 113),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4242 u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1133,Z5352,Z1133,Z1133⟩,⟨Z1885,Z6940,Z1885,Z1885⟩,⟨(R u113 Z2937 113),(R Z7451 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4612 u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1306,Z5665,Z1306,Z1306⟩,⟨Z2195,Z7103,Z2195,Z2195⟩,⟨Z3328,Z7619,Z3328,Z3328⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4862,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1500,(R (R Z5829 u102 102) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R Z7289 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3614,(R Z7755 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7783,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4928,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z6302,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7313 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z4006,Z178,Z178⟩,⟨(R Z1064 u23 23),Z5211,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1771,Z6848,Z1771,Z1771⟩,⟨(R u120 Z2661 120),(R (R Z7381 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z344,(R Z4358 u124 124),Z344,Z344⟩,⟨(R u87 Z1186 87),Z5384,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1967,Z6983,Z1967,Z1967⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7484,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4745,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1387,Z5712,Z1387,Z1387⟩,⟨(R u107 Z2226 107),(R (R Z7182 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3436,Z7652,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7845 u64 64),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),Z4959,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u127 Z1602 127),Z6719,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u113 Z2512 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4092 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1099,Z5262,Z1099,Z1099⟩,⟨Z1837,(R Z6891 u28 28),Z1837,Z1837⟩,⟨(R u62 Z2751 62),(R Z7401 u28 28),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4513,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1227 u56 56),Z5454,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2054,Z7018,Z2054,Z2054⟩,⟨(R u109 Z3150 109),Z7534,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z612 u80 80),Z4789,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1410,(R Z5744 u124 124),Z1410,Z1410⟩,⟨(R u43 Z2247 43),(R Z7217 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3503,(R Z7684 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z995,Z5007,Z995,Z995⟩,⟨Z1625,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R (R Z7346 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u14 14),Z4211,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1115,(R Z5287 u102 102),Z1115,Z1115⟩,⟨Z1870,(R (R Z6923 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u120 Z2883 120),Z7432,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z406,(R Z4560 u102 102),Z406,Z406⟩,⟨Z1244,Z5494,Z1244,Z1244⟩,⟨(R u120 Z2095 120),(R (R Z7062 u16 16) u80 80),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u127 (R (R Z3263 u111 111) u119 119) 127),(R Z7592 u28 28),(R u127 (R (R Z3263 u111 111) u119 119) 127),(R u127 (R (R Z3263 u111 111) u119 119) 127)⟩⟩,⟨⟨(R u109 Z660 109),Z4844,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1471,(R Z5790 u102 102),Z1471,Z1471⟩,⟨(R u45 Z2308 45),(R Z7253 u28 28),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3572,(R Z7734 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z150,Z3860,Z150,Z150⟩,⟨Z1026,Z5037,Z1026,Z1026⟩,⟨Z1669,(R Z6805 u64 64),Z1669,Z1669⟩,⟨(R u49 Z2579 49),(R (R Z7362 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,Z4270,Z309,Z309⟩,⟨Z1138,Z5358,Z1138,Z1138⟩,⟨Z1889,(R Z6949 u28 28),Z1889,Z1889⟩,⟨(R u62 Z2958 62),Z7456,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4640 u102 102) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1315 26),(R Z5672 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2202,(R Z7133 u28 28),Z2202,Z2202⟩,⟨Z3353,Z7628,Z3353,Z3353⟩⟩,⟨⟨Z724,Z4870,Z724,Z724⟩,⟨Z1513,(R (R Z6170 u16 16) u80 80),Z1513,Z1513⟩,⟨Z2329,(R (R Z7296 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3618,(R Z7761 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,Z7789,(R u65 Z27 65)⟩,⟨(R u26 Z894 26),Z4932,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u78 Z1559 78),Z6342,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R (R Z7317 u16 16) u80 80) u119 119),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z184,Z4030,Z184,Z184⟩,⟨(R u87 Z1070 87),(R Z5219 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1779 u102 102),Z6852,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2678 u124 124),(R (R (R Z7385 u16 16) u80 80) u119 119),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z353,Z4476,Z353,Z353⟩,⟨(R (R u87 Z1197 87) u119 119),(R Z5392 u102 102),(R (R u87 Z1197 87) u119 119),(R (R u87 Z1197 87) u119 119)⟩,⟨Z2018,(R Z6995 u28 28),Z2018,Z2018⟩,⟨(R u107 Z3045 107),(R Z7491 u28 28),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4769,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1391,Z5719,Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R (R Z7186 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3462,Z7656,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z968 87),Z4991,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u127 (R u87 Z1607 87) 127),Z6729,(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u113 Z2516 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4104,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1103,(R Z5269 u102 102),Z1103,Z1103⟩,⟨Z1850,Z6902,Z1850,Z1850⟩,⟨(R u120 Z2773 120),Z7412,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z382,Z4518,Z382,Z382⟩,⟨(R u120 (R u87 Z1231 87) 120),(R Z5461 u124 124),(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨Z2062,(R Z7030 u64 64),Z2062,Z2062⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7563 u64 64),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4794,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,Z5756,Z1445,Z1445⟩,⟨(R u43 Z2251 43),(R Z7228 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3519,(R Z7691 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1002,Z5014,Z1002,Z1002⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6773 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R (R (R Z7350 u16 16) u80 80) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4218,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1124,(R Z5300 u124 124),Z1124,Z1124⟩,⟨Z1876,(R (R Z6928 u16 16) u80 80),Z1876,Z1876⟩,⟨(R u120 (R Z2888 u119 119) 120),Z7440,(R u120 (R Z2888 u119 119) 120),(R u120 (R Z2888 u119 119) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z5654,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 Z3310 120),Z7599,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4851 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1488,Z5802,Z1488,Z1488⟩,⟨(R u45 Z2312 45),Z7261,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3589,(R (R Z7740 u28 28) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨Z1030,(R Z5048 u124 124),Z1030,Z1030⟩,⟨(R Z1675 u80 80),(R Z6819 u28 28),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2605 113),(R (R Z7366 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4288,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1142,(R Z5365 u102 102),Z1142,Z1142⟩,⟨(R u109 Z1931 109),(R Z6961 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7460 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z509 u90 90),Z4674,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1325 26),(R Z5681 u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2206,(R Z7144 u64 64),Z2206,Z2206⟩,⟨Z3373,Z7634,Z3373,Z3373⟩⟩,⟨⟨(R Z749 u16 16),(R Z4878 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1517,(R (R Z6242 u16 16) u80 80),Z1517,Z1517⟩,⟨(R u45 Z2334 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3633,(R (R Z7765 u28 28) u64 64),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3653,Z7776,(R u1 Z4 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z4891 u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u62 Z1523 62),(R (R Z6257 u16 16) u80 80),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z1036,Z5199,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6827,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2642,(R (R Z7371 u16 16) u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u87 Z334 87),Z4331,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1147,(R Z5374 u102 102),Z1147,Z1147⟩,⟨Z1956,Z6973,Z1956,Z1956⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7475,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4700 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u26 Z1333 26) u28 28),Z5693,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2216 43),(R (R Z7175 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3390,(R Z7644 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R (R Z7795 u64 64) u119 119),(R u65 Z32 65)⟩,⟨(R Z931 u90 90),Z4945,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1578,(R Z6562 u28 28),Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z4056,Z189,Z189⟩,⟨(R u87 Z1083 87),Z5252,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z1789 43),(R Z6868 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2694 49),(R (R Z7390 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z4488,Z360,Z360⟩,⟨Z1212,(R Z5409 u124 124),Z1212,Z1212⟩,⟨(R (R Z2046 u111 111) u119 119),(R (R Z7000 u28 28) u64 64),(R (R Z2046 u111 111) u119 119),(R (R Z2046 u111 111) u119 119)⟩,⟨Z3105,Z7520,Z3105,Z3105⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4776 u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1398,(R Z5727 u102 102),Z1398,Z1398⟩,⟨(R u107 Z2240 107),(R Z7192 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3488,Z7668,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z980 87),Z4997,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1612 87),Z6755,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2522,(R (R Z7339 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z4193,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R Z5277 u102 102),Z1108,Z1108⟩,⟨Z1859,(R Z6916 u64 64),Z1859,Z1859⟩,⟨(R (R (R Z2812 u23 23) u56 56) u63 63),Z7419,(R (R (R Z2812 u23 23) u56 56) u63 63),(R (R (R Z2812 u23 23) u56 56) u63 63)⟩⟩,⟨⟨Z395,Z4534,Z395,Z395⟩,⟨(R u120 (R u87 Z1236 87) 120),Z5468,(R u120 (R u87 Z1236 87) 120),(R u120 (R u87 Z1236 87) 120)⟩,⟨(R u120 Z2081 120),(R (R Z7053 u16 16) u80 80),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u127 Z3238 127),Z7576,(R u127 Z3238 127),(R u127 Z3238 127)⟩⟩,⟨⟨(R u45 Z634 45),Z4804,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5765 u102 102) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),(R Z7238 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3545,Z7703,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,Z5022,Z1018,Z1018⟩,⟨Z1655,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1655,Z1655⟩,⟨(R u113 Z2555 113),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4232,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1130,Z5321,Z1130,Z1130⟩,⟨Z1882,Z6934,Z1882,Z1882⟩,⟨(R u113 Z2924 113),(R Z7448 u28 28),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u26 Z469 26),(R Z4592 u102 102),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R Z1302 u90 90),(R Z5660 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2176,Z7086,Z2176,Z2176⟩,⟨Z3322,(R Z7604 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z717 78),Z4859,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1497,(R (R Z5820 u102 102) u124 124),Z1497,Z1497⟩,⟨(R u109 Z2322 109),(R Z7282 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3609,(R (R Z7751 u28 28) u119 119),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,Z7780,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4925,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1530 26),(R (R Z6274 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2435,(R (R Z7309 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z175,Z3881,Z175,Z175⟩,⟨Z1040,Z5203,Z1040,Z1040⟩,⟨Z1754,(R Z6844 u28 28),Z1754,Z1754⟩,⟨(R Z2651 u56 56),(R (R Z7377 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z341,Z4348,Z341,Z341⟩,⟨(R u87 Z1180 87),(R Z5379 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1964,Z6980,Z1964,Z1964⟩,⟨(R u43 Z3009 43),Z7481,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4741,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1383 u28 28),(R Z5709 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2223 43),(R (R Z7179 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3432,(R Z7648 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,Z7821,(R u1 Z37 1)⟩,⟨Z936,Z4954,Z936,Z936⟩,⟨Z1599,(R Z6598 u64 64),Z1599,Z1599⟩,⟨(R u113 Z2509 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z193,Z4082,Z193,Z193⟩,⟨Z1096,Z5259,Z1096,Z1096⟩,⟨(R u107 Z1827 107),(R Z6880 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z369,Z4496,Z369,Z369⟩,⟨(R (R Z1223 u23 23) u56 56),Z5448,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2050,Z7005,Z2050,Z2050⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7529 u28 28),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z606,(R Z4781 u124 124),Z606,Z606⟩,⟨Z1407,(R Z5735 u124 124),Z1407,Z1407⟩,⟨(R u43 Z2244 43),Z7200,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3498,Z7676,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R Z5004 u102 102),Z990,Z990⟩,⟨(R u127 (R u87 Z1616 87) 127),(R (R Z6766 u16 16) u80 80),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u49 Z2526 49),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z4208,Z247,Z247⟩,⟨Z1112,(R Z5282 u124 124),Z1112,Z1112⟩,⟨Z1864,(R (R Z6920 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u120 Z2880 120),(R Z7424 u28 28),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4554,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1241,(R Z5483 u102 102),Z1241,Z1241⟩,⟨(R u120 Z2092 120),(R (R Z7057 u16 16) u80 80),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z7584,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4839,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1466,Z5774,Z1466,Z1466⟩,⟨(R u45 Z2299 45),(R Z7248 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3566,(R Z7729 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z1023,(R Z5030 u102 102),Z1023,Z1023⟩,⟨Z1662,(R Z6792 u64 64),Z1662,Z1662⟩,⟨Z2574,(R (R (R (R Z7359 u16 16) u28 28) u80 80) u119 119),Z2574,Z2574⟩⟩,⟨⟨(R Z296 u102 102),(R Z4244 u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1134,Z5353,Z1134,Z1134⟩,⟨Z1886,Z6942,Z1886,Z1886⟩,⟨Z2942,(R (R Z7452 u28 28) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z486 78),(R Z4624 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1312 26),Z5666,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2196,Z7109,Z2196,Z2196⟩,⟨Z3339,Z7623,Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4863,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1501,Z5838,Z1501,Z1501⟩,⟨(R u109 Z2326 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3615,(R Z7757 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7786 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4929 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1547,Z6306,Z1547,Z1547⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7314 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z4008,Z179,Z179⟩,⟨(R Z1065 u23 23),Z5212,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1772,Z6849,Z1772,Z1772⟩,⟨(R u120 Z2666 120),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4360 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1188 87),Z5385,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1969,(R Z6991 u64 64),Z1969,Z1969⟩,⟨(R u107 Z3041 107),(R Z7485 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4746,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1388,(R Z5714 u124 124),Z1388,Z1388⟩,⟨(R u107 Z2228 107),(R (R Z7183 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3437,Z7653,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R Z7851 u64 64),(R u1 Z41 1)⟩,⟨Z960,Z4960,Z960,Z960⟩,⟨(R u87 Z1603 87),(R Z6721 u28 28),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2513 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4096,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1100,Z5263,Z1100,Z1100⟩,⟨Z1838,Z6892,Z1838,Z1838⟩,⟨(R u62 Z2754 62),Z7402,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4514,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1228 87),Z5455,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2056,(R Z7021 u64 64),Z2056,Z2056⟩,⟨(R u109 Z3151 109),(R Z7538 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z613 u80 80),Z4790,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1411,(R Z5753 u102 102),Z1411,Z1411⟩,⟨(R u43 Z2248 43),Z7223,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3505,(R Z7687 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z996,(R Z5009 u124 124),Z996,Z996⟩,⟨Z1627,(R (R Z6770 u16 16) u80 80),Z1627,Z1627⟩,⟨(R u49 Z2530 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z269 u14 14),Z4212,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1116,(R (R Z5289 u102 102) u124 124),Z1116,Z1116⟩,⟨Z1873,(R (R Z6925 u16 16) u80 80),Z1873,Z1873⟩,⟨(R u120 Z2884 120),(R Z7433 u64 64),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4561,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 Z1245 120),(R Z5496 u124 124),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2097 u102 102),(R (R Z7063 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7593 u28 28),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4846 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1477,(R Z5791 u102 102),Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R Z7255 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3574,(R Z7736 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z152,Z3861,Z152,Z152⟩,⟨Z1027,(R Z5039 u124 124),Z1027,Z1027⟩,⟨(R Z1672 u80 80),(R Z6808 u28 28),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2588 49),(R (R Z7363 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z315,Z4274,Z315,Z315⟩,⟨Z1139,(R Z5360 u124 124),Z1139,Z1139⟩,⟨Z1890,Z6950,Z1890,Z1890⟩,⟨(R u62 (R u26 Z2959 26) 62),Z7457,(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u78 Z498 78),Z4652,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1316 26),Z5674,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2203,(R (R Z7136 u28 28) u64 64),Z2203,Z2203⟩,⟨Z3357,(R Z7629 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z746 u16 16),Z4871,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1514,Z6174,Z1514,Z1514⟩,⟨(R u45 Z2330 45),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3619,(R (R Z7762 u28 28) u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7790 u64 64),(R u65 Z28 65)⟩,⟨Z906,(R Z4934 u124 124),Z906,Z906⟩,⟨(R (R Z1567 u90 90) u126 126),Z6366,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7318 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z185,Z4032,Z185,Z185⟩,⟨(R u87 Z1071 87),Z5247,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1780 u102 102),(R Z6853 u119 119),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2681,(R (R Z7386 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z354,Z4477,Z354,Z354⟩,⟨(R (R u87 Z1198 87) u119 119),Z5397,(R (R u87 Z1198 87) u119 119),(R (R u87 Z1198 87) u119 119)⟩,⟨Z2020,(R Z6996 u28 28),Z2020,Z2020⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7500 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4772,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1393,Z5720,Z1393,Z1393⟩,⟨(R u107 Z2233 107),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3463,(R Z7657 u119 119),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z969 87),Z4992,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u127 Z1608 127),(R Z6730 u64 64),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2517 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4109 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1104,Z5270,Z1104,Z1104⟩,⟨Z1852,Z6905,Z1852,Z1852⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7413 u28 28),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z383,Z4520,Z383,Z383⟩,⟨(R u87 Z1232 87),Z5464,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2064,Z7032,Z2064,Z2064⟩,⟨(R (R u62 Z3181 62) u64 64),Z7567,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4796 u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R Z5758 u124 124),Z1447,Z1447⟩,⟨(R u43 Z2252 43),Z7229,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3521,(R Z7693 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z5015,Z1005,Z1005⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6774 u16 16) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4220,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1126,(R Z5304 u124 124),Z1126,Z1126⟩,⟨Z1877,(R (R (R Z6929 u16 16) u80 80) u119 119),Z1877,Z1877⟩,⟨(R u120 (R Z2889 u119 119) 120),Z7442,(R u120 (R Z2889 u119 119) 120),(R u120 (R Z2889 u119 119) 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4570,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1255 26),(R Z5655 u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7069,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3317,Z7600,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z705 78),Z4852,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1489,(R Z5804 u124 124),Z1489,Z1489⟩,⟨(R u109 Z2314 109),Z7263,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3591,(R Z7746 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z1031,Z5193,Z1031,Z1031⟩,⟨(R Z1676 u80 80),Z6820,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2616 113),(R (R (R Z7367 u16 16) u80 80) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z4294,Z330,Z330⟩,⟨Z1143,Z5367,Z1143,Z1143⟩,⟨(R Z1939 u102 102),Z6962,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7467 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨(R u26 Z1326 26),(R Z5682 u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2210 43),Z7152,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3375,Z7639,Z3375,Z3375⟩⟩,⟨⟨Z750,(R (R Z4880 u102 102) u124 124),Z750,Z750⟩,⟨Z1518,(R (R Z6246 u16 16) u80 80),Z1518,Z1518⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7301 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3635,(R (R Z7768 u28 28) u64 64),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,Z7777,(R u1 Z8 1)⟩,⟨(R Z776 u111 111),(R Z4895 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u26 Z1524 26),(R (R Z6258 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z172,Z3876,Z172,Z172⟩,⟨Z1037,(R Z5200 u102 102),Z1037,Z1037⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6828 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,(R (R Z7372 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z335,Z4332,Z335,Z335⟩,⟨(R u87 Z1175 87),Z5375,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1959,Z6975,Z1959,Z1959⟩,⟨Z2999,(R Z7476 u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z545 107),Z4735,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,(R Z5695 u124 124),Z1360,Z1360⟩,⟨(R u43 Z2217 43),(R (R Z7176 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3395,(R Z7645 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7796 u64 64),(R u65 Z34 65)⟩,⟨Z932,Z4946,Z932,Z932⟩,⟨Z1584,Z6582,Z1584,Z1584⟩,⟨(R u113 Z2506 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z4074,Z190,Z190⟩,⟨(R u87 Z1084 87),Z5253,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u107 Z1815 107),Z6869,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2712 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z363,Z4490,Z363,Z363⟩,⟨Z1213,Z5443,Z1213,Z1213⟩,⟨(R (R Z2047 u111 111) u119 119),Z7002,(R (R Z2047 u111 111) u119 119),(R (R Z2047 u111 111) u119 119)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7522 u28 28),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨Z593,Z4777,Z593,Z593⟩,⟨Z1401,(R (R Z5729 u102 102) u124 124),Z1401,Z1401⟩,⟨(R (R u107 Z2241 107) u111 111),Z7193,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3489,Z7669,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z981 87),(R Z4999 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u127 (R u87 Z1613 87) 127),(R Z6763 u64 64),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R u49 Z2523 49),(R (R (R Z7340 u16 16) u80 80) u119 119),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4194,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,Z5278,Z1109,Z1109⟩,⟨Z1861,(R (R Z6917 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u120 Z2877 120),Z7421,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4536,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u120 (R u87 Z1237 87) 120),(R Z5470 u124 124),(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨Z2082,(R (R Z7054 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u127 Z3241 127),(R Z7577 u64 64),(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4808,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5768,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),Z7239,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3546,(R Z7704 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z5023,Z1019,Z1019⟩,⟨Z1656,Z6784,Z1656,Z1656⟩,⟨(R u113 Z2556 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z4234,Z285,Z285⟩,⟨Z1131,Z5322,Z1131,Z1131⟩,⟨Z1883,(R Z6936 u28 28),Z1883,Z1883⟩,⟨(R u113 Z2928 113),(R Z7449 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4596,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1304 u90 90),Z5663,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2177,(R Z7097 u28 28),Z2177,Z2177⟩,⟨Z3325,Z7608,Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R Z4860 u102 102),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1498,(R Z5823 u102 102),Z1498,Z1498⟩,⟨(R u109 Z2323 109),Z7285,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3610,(R Z7752 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7781 u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4926,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (R Z6278 u16 16) u80 80),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R Z2456 u64 64),(R (R (R Z7310 u16 16) u28 28) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z176,Z3976,Z176,Z176⟩,⟨Z1041,(R Z5205 u124 124),Z1041,Z1041⟩,⟨Z1755,(R Z6846 u28 28),Z1755,Z1755⟩,⟨Z2652,(R (R Z7378 u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u87 Z342 87),Z4350,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1182 87),(R Z5382 u102 102),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1965,(R Z6981 u64 64),Z1965,Z1965⟩,⟨(R u43 Z3015 43),(R Z7482 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4743 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1384 u28 28),Z5710,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2224 43),(R (R Z7180 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3433,(R Z7650 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R Z7829 u64 64),(R u1 Z38 1)⟩,⟨(R Z957 u23 23),Z4955,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1600 87),Z6694,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2510 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z4084,Z194,Z194⟩,⟨Z1097,(R Z5260 u102 102),Z1097,Z1097⟩,⟨(R u107 Z1828 107),(R Z6883 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2734,(R (R (R (R Z7396 u16 16) u64 64) u80 80) u119 119),Z2734,Z2734⟩⟩,⟨⟨Z372,(R Z4502 u124 124),Z372,Z372⟩,⟨(R (R Z1224 u23 23) u56 56),Z5449,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2051,Z7007,Z2051,Z2051⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7530 u28 28) u64 64),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z607,Z4787,Z607,Z607⟩,⟨Z1408,Z5738,Z1408,Z1408⟩,⟨(R u43 Z2245 43),(R Z7201 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3500,Z7678,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,Z5005,Z992,Z992⟩,⟨(R u127 Z1617 127),(R (R Z6767 u16 16) u80 80),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2527 49),(R (R Z7344 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z251,Z4209,Z251,Z251⟩,⟨Z1113,(R Z5285 u102 102),Z1113,Z1113⟩,⟨Z1866,(R (R Z6921 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u120 Z2881 120),Z7425,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4556,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u120 Z1242 120),Z5488,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2093,(R (R (R Z7058 u16 16) u28 28) u80 80),Z2093,Z2093⟩,⟨(R u127 (R (R Z3261 u111 111) u119 119) 127),(R Z7588 u28 28),(R u127 (R (R Z3261 u111 111) u119 119) 127),(R u127 (R (R Z3261 u111 111) u119 119) 127)⟩⟩,⟨⟨(R u109 Z657 109),Z4840,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1467,(R Z5776 u124 124),Z1467,Z1467⟩,⟨(R u45 Z2300 45),(R Z7250 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3569,(R Z7732 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1024,(R Z5031 u102 102),Z1024,Z1024⟩,⟨Z1664,(R Z6796 u28 28),Z1664,Z1664⟩,⟨Z2575,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z300,Z4254,Z300,Z300⟩,⟨Z1135,(R Z5355 u102 102),Z1135,Z1135⟩,⟨Z1887,Z6944,Z1887,Z1887⟩,⟨Z2946,Z7453,Z2946,Z2946⟩⟩,⟨⟨Z489,(R Z4628 u102 102),Z489,Z489⟩,⟨(R u26 Z1313 26),Z5667,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2197,(R Z7117 u64 64),Z2197,Z2197⟩,⟨Z3351,(R Z7626 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z722 78),(R Z4865 u124 124),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1503,(R Z5840 u124 124),Z1503,Z1503⟩,⟨(R u109 Z2327 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3616,(R (R Z7758 u28 28) u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7787,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4930,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1548 78),(R Z6310 u28 28),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7315 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z4012,Z180,Z180⟩,⟨Z1067,Z5216,Z1067,Z1067⟩,⟨Z1777,Z6850,Z1777,Z1777⟩,⟨(R u120 Z2667 120),(R (R Z7383 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4470,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1191 87),(R Z5387 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,(R Z6992 u28 28),Z1996,Z1996⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7488 u64 64),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z565,(R Z4748 u124 124),Z565,Z565⟩,⟨Z1389,(R Z5717 u102 102),Z1389,Z1389⟩,⟨(R u107 Z2229 107),(R (R Z7184 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3439,Z7654,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z962 u23 23),Z4961,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1604,Z6722,Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4100,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1101,(R Z5265 u124 124),Z1101,Z1101⟩,⟨Z1847,(R Z6900 u64 64),Z1847,Z1847⟩,⟨(R Z2757 u56 56),(R Z7410 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4515,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1229 87),Z5458,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2058,Z7025,Z2058,Z2058⟩,⟨(R u62 Z3176 62),(R Z7551 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z614 u80 80),Z4792,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1412,Z5754,Z1412,Z1412⟩,⟨(R u43 Z2249 43),(R Z7226 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3506,(R Z7688 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,Z5012,Z999,Z999⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z6771 u16 16) u80 80),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z4214,Z270,Z270⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨Z1874,(R (R Z6926 u16 16) u80 80),Z1874,Z1874⟩,⟨(R u120 Z2885 120),(R Z7434 u28 28),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4564,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1246 120),(R Z5500 u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7064 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7595 u28 28),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u109 Z664 109),Z4849,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1484,(R (R Z5793 u102 102) u124 124),Z1484,Z1484⟩,⟨(R u45 Z2310 45),(R (R Z7256 u28 28) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3575,(R Z7737 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z155,Z3862,Z155,Z155⟩,⟨Z1028,Z5042,Z1028,Z1028⟩,⟨Z1673,Z6809,Z1673,Z1673⟩,⟨(R u113 Z2603 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4276,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1140,Z5363,Z1140,Z1140⟩,⟨(R u45 Z1892 45),(R Z6958 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u26 Z2962 26),(R Z7458 u119 119),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z500,Z4656,Z500,Z500⟩,⟨(R u26 Z1317 26),Z5675,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2204,Z7139,Z2204,Z2204⟩,⟨Z3359,(R Z7632 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),(R Z4873 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1515,Z6218,Z1515,Z1515⟩,⟨(R u45 Z2331 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3620,(R (R Z7763 u28 28) u119 119),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7791 u119 119),(R u65 Z29 65)⟩,⟨Z921,Z4937,Z921,Z921⟩,⟨Z1572,Z6458,Z1572,Z1572⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z186,(R Z4038 u124 124),Z186,Z186⟩,⟨(R u87 Z1072 87),Z5248,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1781,(R Z6855 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2682 49),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,Z4478,Z356,Z356⟩,⟨(R (R u87 Z1199 87) u119 119),Z5398,(R (R u87 Z1199 87) u119 119),(R (R u87 Z1199 87) u119 119)⟩,⟨Z2026,(R Z6997 u28 28),Z2026,Z2026⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7502 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4773,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1394,(R Z5722 u124 124),Z1394,Z1394⟩,⟨(R u107 Z2234 107),Z7189,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3464,Z7658,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,Z4993,Z970,Z970⟩,⟨(R u87 Z1609 87),(R (R Z6732 u16 16) u80 80),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2518 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4110 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨Z1853,(R Z6907 u28 28),Z1853,Z1853⟩,⟨(R (R (R Z2809 u23 23) u56 56) u63 63),Z7414,(R (R (R Z2809 u23 23) u56 56) u63 63),(R (R (R Z2809 u23 23) u56 56) u63 63)⟩⟩,⟨⟨Z386,Z4528,Z386,Z386⟩,⟨(R u87 Z1233 87),(R Z5465 u102 102),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2067,(R Z7033 u64 64),Z2067,Z2067⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7568 u28 28),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z618,Z4801,Z618,Z618⟩,⟨Z1456,(R Z5761 u102 102),Z1456,Z1456⟩,⟨(R u107 Z2269 107),Z7234,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3524,(R Z7695 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,Z5016,Z1008,Z1008⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z6775 u16 16) u80 80),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4224 u102 102),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1127,Z5315,Z1127,Z1127⟩,⟨Z1878,(R (R Z6930 u16 16) u80 80),Z1878,Z1878⟩,⟨(R u120 (R Z2891 u119 119) 120),(R Z7443 u64 64),(R u120 (R Z2891 u119 119) 120),(R u120 (R Z2891 u119 119) 120)⟩⟩,⟨⟨Z455,Z4572,Z455,Z455⟩,⟨Z1292,Z5656,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7072 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3318,Z7601,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z714 78),Z4853,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1490,(R Z5808 u124 124),Z1490,Z1490⟩,⟨(R u109 Z2315 109),(R Z7264 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3593,(R (R Z7747 u28 28) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z1032,Z5196,Z1032,Z1032⟩,⟨(R Z1677 u80 80),Z6822,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2617 113),(R (R Z7368 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z4296,Z331,Z331⟩,⟨Z1144,Z5368,Z1144,Z1144⟩,⟨Z1944,Z6967,Z1944,Z1944⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7468,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4682 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1327 26),(R (R Z5684 u102 102) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2212 43),(R Z7172 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3378,Z7641,Z3378,Z3378⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4883,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1519,(R (R Z6250 u16 16) u80 80),Z1519,Z1519⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7302 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3639,Z7772,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3656,Z7778,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4921,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z6265 u16 16) u80 80),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7307 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z173,Z3878,Z173,Z173⟩,⟨Z1038,Z5201,Z1038,Z1038⟩,⟨Z1731,(R Z6839 u28 28),Z1731,Z1731⟩,⟨(R Z2649 u56 56),(R (R Z7375 u16 16) u80 80),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u87 Z336 87),Z4344,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1176 87),Z5376,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1960,Z6977,Z1960,Z1960⟩,⟨(R u43 Z3002 43),(R Z7478 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4736,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,(R Z5699 u124 124),Z1371,Z1371⟩,⟨(R u43 Z2218 43),(R (R Z7177 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3399,(R Z7646 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7817 u64 64),Z35⟩,⟨(R Z933 u90 90),Z4947,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1593 u23 23),(R Z6590 u119 119),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2507 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z4078,Z191,Z191⟩,⟨Z1093,(R Z5255 u124 124),Z1093,Z1093⟩,⟨(R u107 Z1818 107),Z6872,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2713 113),(R (R (R Z7392 u16 16) u80 80) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,Z4492,Z365,Z365⟩,⟨Z1215,Z5444,Z1215,Z1215⟩,⟨(R (R Z2048 u111 111) u119 119),Z7003,(R (R Z2048 u111 111) u119 119),(R (R Z2048 u111 111) u119 119)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7526 u28 28),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨Z599,Z4778,Z599,Z599⟩,⟨Z1403,Z5732,Z1403,Z1403⟩,⟨Z2242,Z7197,Z2242,Z2242⟩,⟨Z3491,(R Z7672 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,Z5002,Z986,Z986⟩,⟨(R u127 Z1614 127),(R (R Z6764 u16 16) u80 80),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2524 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4195,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,Z5279,Z1110,Z1110⟩,⟨Z1862,(R (R Z6918 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u120 Z2878 120),(R Z7422 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4542 u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1239,Z5475,Z1239,Z1239⟩,⟨(R u120 Z2083 120),(R (R Z7055 u16 16) u80 80),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u127 Z3244 127),(R Z7578 u28 28),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4810 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1464 u124 124),Z5769,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2277 107),Z7246,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3547,Z7708,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1020,(R Z5026 u124 124),Z1020,Z1020⟩,⟨Z1658,Z6786,Z1658,Z1658⟩,⟨(R u113 Z2557 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4236,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1132,(R Z5324 u124 124),Z1132,Z1132⟩,⟨Z1884,Z6937,Z1884,Z1884⟩,⟨(R u113 Z2934 113),(R (R Z7450 u28 28) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u26 Z479 26),Z4604,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R Z1305 u90 90),(R Z5664 u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2178,Z7098,Z2178,Z2178⟩,⟨Z3327,(R Z7617 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4861,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1499,(R (R Z5825 u102 102) u124 124),Z1499,Z1499⟩,⟨(R u109 Z2324 109),(R Z7286 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3613,(R (R Z7753 u28 28) u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7782,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4927,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 Z1534 62),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R Z2457 u16 16),(R (R Z7311 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z177,Z3984,Z177,Z177⟩,⟨Z1042,Z5210,Z1042,Z1042⟩,⟨Z1756,(R (R Z6847 u28 28) u64 64),Z1756,Z1756⟩,⟨(R u120 Z2660 120),(R (R Z7379 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4352,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1185 87),Z5383,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1966,(R Z6982 u28 28),Z1966,Z1966⟩,⟨(R u43 Z3019 43),(R Z7483 u119 119),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4744,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1385 u28 28),Z5711,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2225 43),(R (R Z7181 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3434,(R (R Z7651 u28 28) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7842 u64 64),(R u1 Z39 1)⟩,⟨(R Z958 u23 23),Z4956,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1601,(R (R Z6715 u16 16) u80 80),Z1601,Z1601⟩,⟨(R u113 Z2511 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4086,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,Z5261,Z1098,Z1098⟩,⟨Z1833,(R (R Z6885 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u62 Z2742 62),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4504 u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5451 u124 124),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2053,(R Z7008 u64 64),Z2053,Z2053⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7532,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z611,Z4788,Z611,Z611⟩,⟨Z1409,(R Z5740 u124 124),Z1409,Z1409⟩,⟨(R u43 Z2246 43),Z7215,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3501,Z7683,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,Z5006,Z993,Z993⟩,⟨(R u127 (R u87 Z1618 87) 127),(R (R Z6768 u16 16) u80 80),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u49 Z2528 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z263,Z4210,Z263,Z263⟩,⟨Z1114,(R Z5286 u102 102),Z1114,Z1114⟩,⟨Z1867,(R (R (R Z6922 u16 16) u28 28) u80 80),Z1867,Z1867⟩,⟨(R u120 Z2882 120),Z7430,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4558 u102 102),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u120 Z1243 120),Z5489,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2094 120),(R (R Z7059 u16 16) u80 80),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u127 (R (R Z3262 u111 111) u119 119) 127),(R Z7590 u28 28),(R u127 (R (R Z3262 u111 111) u119 119) 127),(R u127 (R (R Z3262 u111 111) u119 119) 127)⟩⟩,⟨⟨(R u109 Z659 109),Z4843,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1468,(R Z5780 u124 124),Z1468,Z1468⟩,⟨(R u45 Z2301 45),(R Z7251 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3570,(R Z7733 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z146,Z3859,Z146,Z146⟩,⟨Z1025,(R (R Z5033 u102 102) u124 124),Z1025,Z1025⟩,⟨Z1666,Z6797,Z1666,Z1666⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z304,Z4256,Z304,Z304⟩,⟨Z1136,Z5357,Z1136,Z1136⟩,⟨Z1888,(R Z6945 u64 64),Z1888,Z1888⟩,⟨(R u26 Z2950 26),Z7455,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4632 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1314 26),(R Z5669 u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,(R Z7128 u28 28),Z2201,Z2201⟩,⟨Z3352,(R Z7627 u119 119),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4869,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1510,(R Z5854 u124 124),Z1510,Z1510⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7295 u16 16) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3617,(R Z7759 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3688,(R Z7788 u119 119),(R u65 Z26 65)⟩,⟨Z883,Z4931,Z883,Z883⟩,⟨(R u78 Z1553 78),Z6314,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R Z2482 u111 111),(R (R Z7316 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z181,(R Z4020 u102 102),Z181,Z181⟩,⟨(R Z1068 u23 23),Z5217,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1778 u102 102),Z6851,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2673 120),(R (R Z7384 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z348,Z4472,Z348,Z348⟩,⟨(R (R u87 Z1196 87) u119 119),(R Z5390 u102 102),(R (R u87 Z1196 87) u119 119),(R (R u87 Z1196 87) u119 119)⟩,⟨Z2006,(R Z6994 u28 28),Z2006,Z2006⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7490,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z567,Z4768,Z567,Z567⟩,⟨Z1390,Z5718,Z1390,Z1390⟩,⟨(R u107 Z2230 107),(R (R (R Z7185 u16 16) u80 80) u119 119),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3460,Z7655,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z967 87),(R Z4963 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u127 Z1605 127),Z6727,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2515 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,Z5268,Z1102,Z1102⟩,⟨Z1849,(R (R Z6901 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u120 Z2764 120),Z7411,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z380,Z4516,Z380,Z380⟩,⟨(R u87 Z1230 87),Z5459,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2060,Z7027,Z2060,Z2060⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7560 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z615,Z4793,Z615,Z615⟩,⟨Z1444,Z5755,Z1444,Z1444⟩,⟨(R u43 Z2250 43),Z7227,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3517,(R Z7690 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,(R Z5013 u102 102),Z1001,Z1001⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z6772 u16 16) u80 80),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4216,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1123,Z5298,Z1123,Z1123⟩,⟨Z1875,(R (R Z6927 u16 16) u80 80),Z1875,Z1875⟩,⟨(R u120 Z2886 120),Z7435,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4566,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u120 Z1247 120),Z5653,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7066 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u127 Z3300 127),(R (R Z7596 u28 28) u64 64),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4850,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1487,Z5797,Z1487,Z1487⟩,⟨(R u45 Z2311 45),Z7260,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3578,(R Z7739 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨Z1029,(R Z5044 u124 124),Z1029,Z1029⟩,⟨(R Z1674 u80 80),(R Z6817 u64 64),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z328,(R Z4282 u102 102),Z328,Z328⟩,⟨Z1141,Z5364,Z1141,Z1141⟩,⟨(R u109 Z1930 109),Z6959,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7459,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4664 u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1324 26),(R Z5677 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2205,Z7141,Z2205,Z2205⟩,⟨Z3372,(R Z7633 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z748 u16 16),(R Z4877 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1516,(R (R Z6234 u16 16) u80 80),Z1516,Z1516⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7299 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3632,(R Z7764 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,Z7792,(R u65 Z30 65)⟩,⟨Z922,Z4941,Z922,Z922⟩,⟨Z1573,(R Z6494 u28 28),Z1573,Z1573⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7320 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z187,(R Z4040 u124 124),Z187,Z187⟩,⟨Z1076,Z5249,Z1076,Z1076⟩,⟨(R Z1782 u102 102),Z6864,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2687 49),(R (R Z7388 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z357,Z4479,Z357,Z357⟩,⟨(R (R u87 Z1200 87) u119 119),Z5403,(R (R u87 Z1200 87) u119 119),(R (R u87 Z1200 87) u119 119)⟩,⟨(R (R Z2043 u111 111) u119 119),(R (R Z6998 u28 28) u119 119),(R (R Z2043 u111 111) u119 119),(R (R Z2043 u111 111) u119 119)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7503,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z589 u28 28),Z4774,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1395,(R Z5725 u102 102),Z1395,Z1395⟩,⟨(R u107 Z2238 107),Z7190,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3465,(R Z7659 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z4994 u102 102),Z971,Z971⟩,⟨Z1610,(R Z6747 u64 64),Z1610,Z1610⟩,⟨(R u113 Z2519 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4111 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1106,Z5272,Z1106,Z1106⟩,⟨Z1856,Z6908,Z1856,Z1856⟩,⟨(R (R Z2810 u23 23) u56 56),Z7417,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z391,Z4530,Z391,Z391⟩,⟨(R u120 (R u87 Z1234 87) 120),Z5466,(R u120 (R u87 Z1234 87) 120),(R u120 (R u87 Z1234 87) 120)⟩,⟨(R Z2072 u56 56),(R Z7036 u64 64),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u62 Z3183 62),Z7569,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4802,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1460 u90 90),(R Z5762 u102 102),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2270 107),Z7236,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3525,(R (R Z7696 u28 28) u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R Z5018 u124 124),Z1016,Z1016⟩,⟨Z1652,(R (R (R Z6776 u16 16) u80 80) u119 119),Z1652,Z1652⟩,⟨(R u113 Z2553 113),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z4228,Z276,Z276⟩,⟨Z1128,Z5316,Z1128,Z1128⟩,⟨Z1879,(R (R (R Z6931 u16 16) u64 64) u80 80),Z1879,Z1879⟩,⟨(R u120 Z2892 120),(R Z7444 u28 28),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z459,(R Z4578 u124 124),Z459,Z459⟩,⟨Z1293,Z5657,Z1293,Z1293⟩,⟨Z2155,Z7073,Z2155,Z2155⟩,⟨Z3319,(R Z7602 u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z715 78),Z4854,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1493,(R Z5817 u102 102),Z1493,Z1493⟩,⟨(R u109 Z2316 109),(R Z7271 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3595,(R Z7748 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,⟨Z1033,Z5197,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6824,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2626 u119 119),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R u87 Z332 87),Z4329,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1145,(R Z5370 u124 124),Z1145,Z1145⟩,⟨Z1949,(R Z6970 u64 64),Z1949,Z1949⟩,⟨(R (R Z2996 u90 90) u124 124),Z7469,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4684 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u26 Z1329 26) u28 28),Z5687,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u43 Z2213 43),(R (R Z7173 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3380,(R Z7642 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4884,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u26 Z1520 26),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2356 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3641,Z7774,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34679 ok34679)
