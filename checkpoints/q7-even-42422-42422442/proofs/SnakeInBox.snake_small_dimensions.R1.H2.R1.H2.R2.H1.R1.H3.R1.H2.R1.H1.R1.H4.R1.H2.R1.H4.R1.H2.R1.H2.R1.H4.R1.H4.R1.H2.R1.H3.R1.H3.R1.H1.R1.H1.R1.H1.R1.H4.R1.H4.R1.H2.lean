import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s39250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 8707718990081450033212) (lf 57349)) (node (lf 7315365925) (lf 810743593928343580) (lf 7315365925) (lf 7315365925)) (node (lf 130305886871749) (lf 864790090944610356) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630988) (lf 7674611221371986198536) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1646729) (lf 3490145) (lf 1646729) (lf 1646729)) (node (lf 64325255864341) (lf 1080980466318344220) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 8855365002464456196160) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 7010609501709550452748) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840616371454885892) (lf 107212987383838) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139101174472885) (lf 8855301933377975222302) (lf 139101174472885) (lf 139101174472885)) (node (lf 1663131) (lf 950349690455752712) (lf 1663131) (lf 1663131)) (node (lf 17114783975) (lf 1153055654958497812) (lf 17114783975) (lf 17114783975))) (node (node (lf 10847144904496058220550) (lf 927851487487967304) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7822338331541218279556) (lf 7600977385056530694184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 950357389318963242) (lf 16040927463) (lf 16040927463)) (node (lf 115457101795695841518534718) (lf 7674692304856976687146) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 872488965) (lf 3506485) (lf 8781713131959281877052) (lf 872488965)) (node (lf 96218744414351) (lf 927840484519739420) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 1144013269855109172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856897103) (lf 7674728314962298044424) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 756691602709479454) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002017000365523092) (lf 9298276011418640646208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1153049057351761932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 927848736896958504) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 9150503881753393463326) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353229) (lf 122604942196748) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315284712) (lf 9002812838871671652388) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2751782921) (lf 1080977173353726030) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874309) (lf 810743596881182766) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 122608297689144) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304358969585) (lf 1153035865225297962) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 1153051260133146692) (lf 11074183301)) (node (lf 4362461225) (lf 139646432919580) (lf 4362461225) (lf 4362461225)) (node (lf 8191291231262545068174) (lf 954875276826345530) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 1153002877862707212) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 3375485) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023593) (lf 7822203200455068467230) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 8855392030659290234956) (lf 2023623) (lf 2023623)) (node (lf 136905641320661) (lf 9003056021156922195982) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302559) (lf 107214463778868) (lf 1302559) (lf 1302559)) (node (lf 4362592313) (lf 1134993975838244894) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 950362885400789012) (lf 1876163) (lf 1876163)) (node (lf 68727329366077) (lf 7674728330355460833316) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104447402121) (lf 1135039060579942512) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 8855301942174068244526) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 140752455172156) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293443) (lf 8707718984583891894322) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188972292462395396) (lf 3293521) (lf 1153055660864077932) (lf 1188972292462395396)) (node (lf 1482805) (lf 1135017065582231580) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078771784) (lf 7600959383852160712768) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946281) (lf 7010528436916257636364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114358739894408) (lf 107214463729692) (lf 114358739894408) (lf 114358739894408)) (node (lf 4094124085) (lf 9371756724247253647390) (lf 4094124085) (lf 4094124085)) (node (lf 1007709) (lf 1117009263874277460) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 8707664924895688933396) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 417827) (lf 139651063988282) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 810740298346299432) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1044957720103157796) (lf 7852564549) (lf 7852564549)) (node (lf 141304224522429) (lf 7231970444888118886438) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 499755) (lf 1116979577059786780) (lf 499755) (lf 499755)) (node (lf 15772262603) (lf 1135002771931267118) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 6936615357632695353352) (lf 15906726059) (lf 15906726059)) (node (lf 3227925) (lf 1044939574134423608) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 8560172059089269456956) (lf 1106053)) (node (lf 3154468903) (lf 918829986595848220) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 9371810779537410097204) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 846751500763332616) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 3260771) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 131948912312348) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 954868680561950784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464107210014928) (lf 8707709956493916209164) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117110136283283) (lf 900827138461597726) (lf 117110136283283) (lf 117110136283283)) (node (lf 16913006781) (lf 7527172388865490616350) (lf 16913006781) (lf 16913006781)) (node (lf 6510321749) (lf 122604673761288) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 6567806592340562624548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11342766215) (lf 1117002671837872200) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 8855364989270316662824) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 950367284923760682) (lf 16577847527) (lf 16577847527)) (node (lf 141304358887615) (lf 9002857878166480322602) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1153055657642852412) (lf 1409392645)) (node (lf 131403384971407) (lf 1116991671687872540) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197556239) (lf 918839882200645690) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438324271) (lf 8781587002582412951560) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13758472331) (lf 3277173) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319574676) (lf 7822176178857304195102) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 680007) (lf 7822338331533634011208) (lf 680007) (lf 680007)) (node (lf 68727329415221) (lf 1153055654421626892) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3959660571) (lf 1144021519011135528) (lf 3959660571) (lf 3959660571)) (node (lf 17114341567) (lf 927828391100006430) (lf 17114341567) (lf 17114341567)) (node (lf 1040479) (lf 1062965519932293132) (lf 1040479) (lf 1040479)) (node (lf 1153058410180968664) (lf 1062939679261130788) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 3825541157) (lf 116561319559252) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874249) (lf 927837185984905262) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 129757338239032) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751809) (lf 1153049059365027882) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 8781695128555888640080) (lf 1006706695)) (node (lf 925737) (lf 954868679756480540) (lf 925737) (lf 925737)) (node (lf 1712209) (lf 1144027563506122810) (lf 1712209) (lf 1712209)) (node (lf 131407411798191) (lf 6936714439023520940044) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 13892968591) (lf 3506557) (lf 13892968591) (lf 13892968591)) (node (lf 34638576050203) (lf 9297942726354516951070) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 1080976068271931468) (lf 5973385289) (lf 5973385289)) (node (lf 134706483601589) (lf 738671706507608084) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 122056462254222) (lf 107214464090164) (lf 122056462254222) (lf 122056462254222)) (node (lf 4362575929) (lf 9372026940224896368670) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 1004393987374891044) (lf 1990891) (lf 1990891)) (node (lf 14020088513050138345532) (lf 8707800041680603316260) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1044928033423917192) (lf 1144052856904466556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 900815589428756526) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 1062965524495695952) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211529) (lf 8781713126461723738162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188989886728839172) (lf 3424597) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 64325255864371) (lf 112156629106716) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178595529) (lf 9150485886046581620800) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211025) (lf 8707628891700623392780) (lf 7584211025) (lf 7584211025))) (node (node (lf 13959790728) (lf 112163272884252) (lf 13959790728) (lf 13959790728)) (node (lf 8389107771) (lf 927828389891883038) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608356753915930) (lf 9298239993616737894484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040562678857908) (lf 1098959680723943444) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517145063557) (lf 927847081589628992) (lf 99517145063557) (lf 99517145063557)) (node (lf 42336097181701) (lf 92365419659304) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241477) (lf 1098994318561935396) (lf 15638241477) (lf 15638241477)) (node (lf 139104127525053) (lf 8781496947082539794470) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2885984269) (lf 810740295393411100) (lf 2885984269) (lf 2885984269)) (node (lf 15772246155) (lf 864790088797077556) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 738665109437841416) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 1044949469739221048) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 8560226102284798001212) (lf 1138823)) (node (lf 3154436111) (lf 1080959575597105180) (lf 3154436111) (lf 3154436111)) (node (lf 121509793800333) (lf 918833286473154612) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 7010609499510527197192) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10403029131) (lf 3211625) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995749) (lf 1117024657037197340) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771093) (lf 9371900858127027437632) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731804368) (lf 9002866868873060663308) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 117110136283269) (lf 107212987695134) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356244527) (lf 8855337962174994251806) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820749) (lf 1044951121154342920) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543862660726840) (lf 7674611236765148987428) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15503581351) (lf 954875284275494988) (lf 15503581351) (lf 15503581351)) (node (lf 13893181639) (lf 9150539916047970631720) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 1071972721200316458) (lf 15503777959) (lf 15503777959)) (node (lf 9445881521099734106334) (lf 8781505956480817807402) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 9003056047545201262654) (lf 4630814725)) (node (lf 131404458745999) (lf 109955995090972) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 1080969471201902650) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110620845065368920025317422) (lf 1153052355618258952) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43433863667727) (lf 3375481) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577454247) (lf 9297915704756752678942) (lf 16577454247) (lf 16577454247)) (node (lf 1777875) (lf 954873078608461896) (lf 1777875) (lf 1777875)) (node (lf 66528306045013) (lf 936826793187803150) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671579275) (lf 918841538044854318) (lf 10671579275) (lf 10671579275)) (node (lf 12819226783) (lf 9371873817837565493278) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 950349690858405902) (lf 1826975) (lf 1826975)) (node (lf 8523833403) (lf 7231970443788607258660) (lf 8523833403) (lf 8523833403))) (node (node (lf 57728185999397) (lf 1144030866671910996) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527523827993837576) (lf 1116988373153038382) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835915945) (lf 950373883201585212) (lf 136904835915945) (lf 136904835915945)) (node (lf 1157564759124410560) (lf 1153052357899960362) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1153052360450097232) (lf 11208302727)) (node (lf 1466419) (lf 1135012667535654940) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1135023662652096570) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773255855) (lf 8560027917512914272268) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 94905178124558541550600218) (lf 7379508364282998194206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 9372062994310682837068) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 1153011674492731412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 999903581552459918) (lf 1144021519816441908) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953567420) (lf 7084333443002902364200) (lf 12953567420) (lf 12953567420)) (node (lf 1876069) (lf 116009483042852) (lf 1876069) (lf 1876069)) (node (lf 139105067245805) (lf 1153049058962374692) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959808043) (lf 86865311154204) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443753096) (lf 9150503890549486485550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579047833768) (lf 1071986467847127148) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326217) (lf 855787287454646328) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11342520455) (lf 3359067) (lf 11342520455) (lf 11342520455)) (node (lf 29140480991253) (lf 1144026463994478620) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 7822338327135587500096) (lf 14027432137) (lf 14027432137)) (node (lf 7584161873) (lf 8707664920497642422284) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013756563) (lf 116561319460892) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 1116979577060016158) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056413) (lf 1117024657037197408) (lf 2056413) (lf 2056413)) (node (lf 8523800691) (lf 8707800032884510294036) (lf 8523800691) (lf 8523800691))) (node (node (lf 125356406538405) (lf 105559559266368) (lf 125356406538405) (lf 125356406538405)) (node (lf 97926681115943859833552900) (lf 8855301938875533361192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 950357389050527782) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513899808129212) (lf 8707664936990316838954) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7315218445) (lf 918826688060915740) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162629) (lf 1080962874132086836) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722712141) (lf 8560027915313891016712) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522845) (lf 1099005860212703288) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 1153035866433257532) (lf 1597579)) (node (lf 7449468943) (lf 98959939239964) (lf 7449468943) (lf 7449468943)) (node (lf 8117504253868195217548) (lf 9150539922645040398388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 8707709954294892953608) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476787339) (lf 3178861) (lf 11476787339) (lf 11476787339)) (node (lf 134702322573477) (lf 1144050653250650140) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834406084) (lf 1144019866924875840) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846332147) (lf 1153029266142167052) (lf 16846332147) (lf 16846332147))) (node (node (lf 14496727176) (lf 1144021518340046878) (lf 14496727176) (lf 14496727176)) (node (lf 69823350956079) (lf 7600977379558972555294) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241755165) (lf 1004392886252634124) (lf 6241755165) (lf 6241755165)) (node (lf 141303956283625) (lf 1153014974101405732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2751782949) (lf 1135019269370642508) (lf 2751782949) (lf 2751782949)) (node (lf 13893165191) (lf 1144006672785342504) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 1062965522482430002) (lf 66528037642281) (lf 66528037642281)) (node (lf 9408965512754617893054) (lf 8560172049193664806954) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 1153052359242137662) (lf 13221568645)) (node (lf 1071961176664227982) (lf 6442926108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 113813078204559) (lf 927851479636181050) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735783) (lf 6272559594774731063308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 3473785) (lf 10671480971) (lf 10671480971)) (node (lf 16510337190) (lf 7084333437505344225310) (lf 16510337190) (lf 16510337190)) (node (lf 1728711) (lf 1144024264971386952) (lf 1728711) (lf 1728711)) (node (lf 112434676557187077582389300) (lf 7674692289463813898254) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 4093878293) (lf 1080971124630487086) (lf 4093878293) (lf 4093878293)) (node (lf 1144019871287591070) (lf 9298113863140357341214) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 106994141370981130044981282) (lf 950349691261059092) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114816755) (lf 9002857874867945439268) (lf 17114816755) (lf 17114816755))) (node (node (lf 7046766601) (lf 136352529055840) (lf 7046766601) (lf 7046766601)) (node (lf 110514274869385) (lf 7527136368864564609070) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 1071972722408276028) (lf 132506789388457) (lf 132506789388457)) (node (lf 3187075) (lf 140749434191922) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 9003083092232709718120) (lf 13356032135)) (node (lf 16308936883) (lf 954873077803057180) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 138546787385402) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762365821102) (lf 8560036924712169029644) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14026924173) (lf 13087014947) (lf 14026924173) (lf 14026924173)) (node (lf 35738222026805) (lf 810734800788160542) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711885001) (lf 1117005965339394126) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461493) (lf 8707628896098669903892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6510092317) (lf 116561319460922) (lf 6510092317) (lf 6510092317)) (node (lf 1597507) (lf 9371729708147047514152) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1004407181514620964) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719069) (lf 6936741474914936373286) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 128654538793098) (lf 927828389891653660) (lf 128654538793098) (lf 128654538793098)) (node (lf 7181295691) (lf 8855392014166615818286) (lf 7181295691) (lf 7181295691)) (node (lf 7449960491) (lf 140753864745076) (lf 7449960491) (lf 7449960491)) (node (lf 3162383) (lf 1062952873400696888) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13490004101) (lf 3375457) (lf 13490004101) (lf 13490004101)) (node (lf 33538930286613) (lf 1117005965339246620) (lf 33538930286613) (lf 33538930286613)) (node (lf 696403) (lf 9298077853035035983936) (lf 696403) (lf 696403)) (node (lf 132507192107217) (lf 1044912086343680012) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190509573) (lf 138551552344092) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094074909) (lf 7527136360068471586846) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1144050653250650208) (lf 1728715) (lf 1728715)) (node (lf 16712130791) (lf 1153049057888632852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368103) (lf 1116999922857476160) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 7527172394363048755240) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 950367284655325222) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14093884496544902529118) (lf 1098971775351849002) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 499725) (lf 1080956277062172700) (lf 499725) (lf 499725)) (node (lf 100344237589254090412032012) (lf 7379562419573154644020) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389533805) (lf 6936723444023752441864) (lf 8389533805) (lf 8389533805)) (node (lf 3490079) (lf 140753863868472) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 9002866895261339729980) (lf 155653)) (node (lf 7315169293) (lf 95661404307484) (lf 7315169293) (lf 7315169293)) (node (lf 112713566560397) (lf 8855301945472603127860) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 8560054936911655288840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490266249) (lf 3514795) (lf 13490266249) (lf 13490266249)) (node (lf 33538661720085) (lf 1117009263874179100) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 9150512907644345892928) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 7231970430594467725324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981059645553156100) (lf 864777994168983582) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12886450356) (lf 9150449838557864919070) (lf 12886450356) (lf 12886450356)) (node (lf 2056347) (lf 1004392885984198664) (lf 2056347) (lf 2056347)) (node (lf 2089207) (lf 747687701855387684) (lf 2089207) (lf 2089207))) (node (node (lf 11745435815) (lf 954873085252239432) (lf 11745435815) (lf 11745435815)) (node (lf 8412634141899923931268) (lf 7822338313941447966760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 116009885696042) (lf 16577798375) (lf 16577798375)) (node (lf 141304358985975) (lf 8560136020396645777450) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 9003074060844199149628) (lf 1409359877)) (node (lf 131403384971431) (lf 954862082686615580) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 9150666023434607001652) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 8707745983091911983112) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 7084306415907579953182) (lf 134702322458773) (lf 134702322458773)) (node (lf 729171) (lf 9372062987713613070400) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 9003074034455920082956) (lf 2007157) (lf 2007157))) (node (node (lf 2080612379) (lf 107213658783784) (lf 2080612379) (lf 2080612379)) (node (lf 69823216607263) (lf 9298077834343338311710) (lf 69823216607263) (lf 69823216607263)) (node (lf 138553297895628) (lf 950362884863918092) (lf 138553297895628) (lf 138553297895628)) (node (lf 1153058410315284696) (lf 1153019372147982372) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7046766631) (lf 1117005970372755534) (lf 7046766631) (lf 7046766631)) (node (lf 44535120437257) (lf 864786790262194222) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 127557509644344) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304358969537) (lf 8707908131370195288106) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 1153052359644790852) (lf 13221666949)) (node (lf 7583686697) (lf 900825483422728220) (lf 7583686697) (lf 7583686697)) (node (lf 8781650092566125297806) (lf 954876376337989690) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 6272631652368769122316) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 13892706439) (lf 3391869) (lf 13892706439) (lf 13892706439)) (node (lf 1405158271937314856) (lf 783713203023888414) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1108007568621060294) (lf 9150539935839179931724) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 136905641320629) (lf 1153052356020912142) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 4228112399) (lf 878307492533633076) (lf 4228112399) (lf 4228112399)) (node (lf 4362592313) (lf 1144001175227203614) (lf 4362592313) (lf 4362592313)) (node (lf 1925351) (lf 1062965520469164052) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 8560172045895129923620) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104447385737) (lf 1144046259834699888) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668971721) (lf 9150449847353957941294) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803241) (lf 1062965523690389572) (lf 136905372803241) (lf 136905372803241)) (node (lf 3318163) (lf 8707908135768241799218) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 3342673) (lf 1153055660998295662) (lf 9740205152082650513412)) (node (lf 33538930286643) (lf 1144024264971190300) (lf 33538930286643) (lf 33538930286643)) (node (lf 114912858317001) (lf 7822320312737077985344) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 7231889365801174908940) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114358739894408) (lf 13086703644) (lf 114358739894408) (lf 114358739894408)) (node (lf 33539064504349) (lf 864777994169171998) (lf 33539064504349) (lf 33539064504349)) (node (lf 761883) (lf 1135023662652194900) (lf 761883) (lf 761883)) (node (lf 9298276040563618382004) (lf 9002812830075578630164) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1351717) (lf 900827140743299136) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8855247895680004816936) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1062965521542905892) (lf 6778560549) (lf 6778560549)) (node (lf 139104664527069) (lf 7674692302657953431590) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 352269) (lf 1134993975837704220) (lf 352269) (lf 352269)) (node (lf 13758980235) (lf 1144009971320225838) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 7674512142180183867400) (lf 16846282987) (lf 16846282987)) (node (lf 3277077) (lf 1062953972912341048) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 8707746011679214305340) (lf 1138821)) (node (lf 4228243499) (lf 927837185984806940) (lf 4228243499) (lf 4228243499)) (node (lf 130306960662733) (lf 900818887963639860) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 936823494652919816) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885804043) (lf 3309923) (lf 2885804043) (lf 2885804043)) (node (lf 93091568025198314593337364) (lf 136347495694364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 8855392024062220468288) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 8781496932788888633356) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147925125) (lf 918841536971112478) (lf 12147925125) (lf 12147925125)) (node (lf 16912982196) (lf 7600959365160463040542) (lf 16912982196) (lf 16912982196)) (node (lf 6510321741) (lf 950362884595482632) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 765702100364902436) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15503532199) (lf 1135017070347386952) (lf 15503532199) (lf 15503532199)) (node (lf 5302198343) (lf 9371873823335123632168) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 950373881993625642) (lf 16040911047) (lf 16040911047)) (node (lf 140204578889919) (lf 1153024870108856362) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2483134469) (lf 3326265) (lf 8560226103384309628990) (lf 2483134469)) (node (lf 105015105872015) (lf 1135006070465789980) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 927847081589604410) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291535) (lf 9002947931467330224136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758472325) (lf 3309941) (lf 13758472325) (lf 13758472325)) (node (lf 9002857884217955877012) (lf 756691605259616286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 974931) (lf 918844281589432392) (lf 974931) (lf 974931)) (node (lf 64329148440629) (lf 6936741461720796839950) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3959676955) (lf 107214061125678) (lf 3959676955) (lf 3959676955)) (node (lf 106115691307167) (lf 8855364983772758523934) (lf 106115691307167) (lf 106115691307167)) (node (lf 778271) (lf 1098994316951322636) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 1098968476816965668) (lf 2056315) (lf 2056315))) (node (node (lf 2751766537) (lf 1080980471888609364) (lf 2751766537) (lf 2751766537)) (node (lf 99135754527527676485877828) (lf 954858784151781422) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 17181696056) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224686273) (lf 9003074050948594499626) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 1153049061915164752) (lf 2617319431)) (node (lf 925761) (lf 105559559241756) (lf 925761) (lf 925761)) (node (lf 44535523156041) (lf 116554675683386) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 7010501415318493364236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (node (lf 94902964506261946789871642) (lf 9371729702649489375262) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 1117004865827766348) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028069) (lf 6936714443421567451156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 122058542669978) (lf 1080971125033140276) (lf 122058542669978) (lf 122058542669978)) (node (lf 532541) (lf 9298275992726942973982) (lf 532541) (lf 532541)) (node (lf 1925315) (lf 950352990869733412) (lf 1925315) (lf 1925315)) (node (lf 14020088509751603462204) (lf 1153035864822644772) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 127554691580040) (lf 756691601501437980) (lf 127554691580040) (lf 127554691580040)) (node (lf 8560226109437932765320) (lf 9150485876150976970798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063144) (lf 1062977069569114216) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227913) (lf 9003074055346641010738) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3473749) (lf 1122439) (lf 1122439)) (node (lf 33538661834789) (lf 1080976068271767580) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448521) (lf 9298059838636526469184) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695761) (lf 8781415867995595816972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 113254932439068) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860061) (lf 954849988058759198) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827037) (lf 9372026969911710318676) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 140747420925972) (lf 2023543) (lf 2023543))) (node (node (lf 125906229469349) (lf 927848738507571264) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 7379562412976084877352) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241445) (lf 140751649669156) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345131228) (lf 1153024869840420902) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7315218469) (lf 92362869375004) (lf 7315218469) (lf 7315218469)) (node (lf 8634004080183119200394) (lf 900818886352912436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 6936714436824497684488) (lf 15772246187) (lf 15772246187)) (node (lf 3440925) (lf 1062963868517138488) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 8707800054874742849596) (lf 1204359)) (node (lf 7449468967) (lf 1116988373152940060) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 927840485727911988) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416036) (lf 7231970428395444469768) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 3228009) (lf 11476770955) (lf 11476770955)) (node (lf 103915996995733) (lf 1135039055815114780) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330671253) (lf 1080969471202164800) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011597586640) (lf 1153025967607234572) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 954862087049461892) (lf 1080971123556745246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244511) (lf 9150485867354883948574) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 1062965519663857672) (lf 8389369941) (lf 8389369941)) (node (lf 13872496542763149099064) (lf 8560054952304818077732) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15503515783) (lf 112163273048140) (lf 15503515783) (lf 15503515783)) (node (lf 15503794375) (lf 1080956277062631464) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1098994318964588586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9445881521099733975230) (lf 9002866885365735079978) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9003074061943710777406) (lf 9463472261)) (node (lf 1071961176664260774) (lf 112155286781980) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967751) (lf 1116998268757737530) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735787) (lf 1153055654153191432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448981879698046982) (lf 3408249) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12752142502) (lf 9371702681051725103134) (lf 12752142502) (lf 12752142502)) (node (lf 1827033) (lf 9371900862525073948744) (lf 1827033) (lf 1827033)) (node (lf 66528305913909) (lf 1044913185855307790) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86871821664394) (lf 927848737299611694) (lf 86871821664394) (lf 86871821664394)) (node (lf 17114325167) (lf 954849988864278558) (lf 17114325167) (lf 17114325167)) (node (lf 6510288977) (lf 950352989393338382) (lf 6510288977) (lf 6510288977)) (node (lf 17114833147) (lf 7674692301558441803812) (lf 17114833147) (lf 17114833147))) (node (node (lf 57727112224777) (lf 131954482479200) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 1135002771930955822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 1044951124644003900) (lf 128108608430249) (lf 128108608430249)) (node (lf 1157564759124345024) (lf 846774590507515954) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 8781713156148537688168) (lf 13355786375)) (node (lf 11289920815357093109794) (lf 1144019866924613660) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 62127843434569) (lf 1144030862041055290) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 8707601870102859120652) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113811198828687) (lf 3441023) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178115550791936065562) (lf 7527082316872943042590) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368585) (lf 954876377143345230) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205941) (lf 6567806583544469602324) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 4362330141) (lf 107215269134394) (lf 4362330141) (lf 4362330141)) (node (lf 140750441922748) (lf 7600842277067709333544) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 122606552809508) (lf 7315726437) (lf 7315726437)) (node (lf 139105067245757) (lf 9003074047650059616292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 129204361715851) (lf 864777994168942620) (lf 129204361715851) (lf 129204361715851)) (node (lf 1663051) (lf 7822347324439237607470) (lf 1663051) (lf 1663051)) (node (lf 9150666052578913616040) (lf 1099008065611399276) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178765) (lf 882808885621522488) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13490004103) (lf 3391835) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 954876376337989660) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 918839883542921280) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992464) (lf 1153019370537369612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 945853788618653843) (lf 13087014940) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4362575901) (lf 1134993975837933598) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1135039055815114848) (lf 1810587) (lf 1810587)) (node (lf 8523800679) (lf 8707908119275567382548) (lf 8523800679) (lf 8523800679))) (node (node (lf 125355601207428) (lf 107215269396544) (lf 125355601207428) (lf 125355601207428)) (node (lf 117111747322053) (lf 9150449844055423057960) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 116009617260582) (lf 16443547845) (lf 16443547845)) (node (lf 9335178535360133824700) (lf 9002812842170206535722) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 499749) (lf 927833887449874460) (lf 499749) (lf 499749)) (node (lf 44535388872717) (lf 1116991671687921716) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 8707601867903835865096) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359007) (lf 140753058463800) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597587) (lf 3277107) (lf 8707908141265799938108) (lf 1597587)) (node (lf 61026049810471) (lf 864790088797028380) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 1080962874132398132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135039063399366860) (lf 8781496930589865377800) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13624270987) (lf 3195245) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 1144052852273938460) (lf 134702322573461) (lf 134702322573461)) (node (lf 8117540287063797563540) (lf 9150666030031676768320) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 8707800028486463782924) (lf 16443662515) (lf 16443662515))) (node (node (lf 1769620) (lf 878307491728326696) (lf 1769620) (lf 1769620)) (node (lf 69823350956063) (lf 7822338308443889827870) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369885) (lf 950352989259120652) (lf 8389369885) (lf 8389369885)) (node (lf 141303956283609) (lf 801730897383931940) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 9372026945722454507560) (lf 15503777927) (lf 15503777927)) (node (lf 62129453998121) (lf 1062972119552196658) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304359002361) (lf 1153029268155433002) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 385065) (lf 131948912001052) (lf 385065) (lf 385065)) (node (lf 131405532717199) (lf 954873077803057210) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 6936642381429482881036) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11745222795) (lf 3506553) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542185) (lf 7379481342685233922078) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023635) (lf 9150666034429723279432) (lf 2023635) (lf 2023635)) (node (lf 112434528969722038816768052) (lf 8707709957593427836942) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 4093878285) (lf 1116999921649516590) (lf 4093878285) (lf 4093878285)) (node (lf 1581121) (lf 9371900839435329765406) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1004392886789505044) (lf 1892581) (lf 1892581)) (node (lf 17114816747) (lf 1153024869706203172) (lf 17114816747) (lf 17114816747))) (node (node (lf 57728185999369) (lf 138551552344160) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 7600923345159537033262) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 1098994320172548156) (lf 136904835899593) (lf 136904835899593)) (node (lf 3219847) (lf 8707709977384637136946) (lf 3219847) (lf 3219847)))) (node (node (node (lf 891803995215036551) (lf 3408207) (lf 1153052362060709992) (lf 891803995215036551)) (node (lf 133602810945683) (lf 109957605818396) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192781) (lf 139646433230906) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762097385646) (lf 6567806579146423091212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14026924169) (lf 107212987154460) (lf 14026924169) (lf 14026924169)) (node (lf 4362575931) (lf 8855247890182446678046) (lf 4362575931) (lf 4362575931)) (node (lf 1777865) (lf 1135020364117311566) (lf 1777865) (lf 1777865)) (node (lf 139104664330421) (lf 9002776801278559600660) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 158333969612828) (lf 13087014970) (lf 158333969612828) (lf 158333969612828)) (node (lf 565315) (lf 810740295796162600) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 950367284521107492) (lf 7852630117) (lf 7852630117)) (node (lf 141304224719037) (lf 846767993437749286) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15704875146) (lf 954849988058529820) (lf 15704875146) (lf 15704875146)) (node (lf 5302214667) (lf 9371900848231422787630) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 6936606350433440595976) (lf 16040960235) (lf 16040960235)) (node (lf 3244303) (lf 1071960072789655608) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11342520453) (lf 3408225) (lf 11342520453) (lf 11342520453)) (node (lf 64325524332597) (lf 1135020364117164060) (lf 64325524332597) (lf 64325524332597)) (node (lf 1745107) (lf 9371864829330008408128) (lf 1745107) (lf 1745107)) (node (lf 141303419363561) (lf 1062926485121597452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801187861) (lf 139651063988252) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 7600923336363444011038) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 1144052852273938528) (lf 2056403) (lf 2056403)) (node (lf 2040055) (lf 8781713109969049321492) (lf 2040055) (lf 2040055))) (node (node (lf 10846892702916925472774) (lf 1135014321366990912) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125908377247941) (lf 900812290893873192) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1044957720237375526) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902398014) (lf 140748897321002) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 892989) (lf 1116985074618007580) (lf 892989) (lf 892989)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 8560036922513145774088) (lf 7584194637) (lf 7584194637)) (node (lf 3244321) (lf 7231979464182001549372) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 1153025970828460092) (lf 286725)) (node (lf 7315365901) (lf 864786790262095900) (lf 7315365901) (lf 7315365901)) (node (lf 130305886871693) (lf 9150449850652492824628) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 1153014972222357512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490266249) (lf 3162467) (lf 13490266249) (lf 13490266249)) (node (lf 64325524299813) (lf 1135023662652096540) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327135043605) (lf 9298086860234290741312) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347153) (lf 7674692288364302270476) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12147925139) (lf 864777994370547742) (lf 12147925139) (lf 12147925139)) (node (lf 138551351550132) (lf 9298023791147809767454) (lf 138551351550132) (lf 138551351550132)) (node (lf 9224371956932425629850) (lf 950352988990685192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023655) (lf 6936723459416915230756) (lf 2023655) (lf 2023655))) (node (node (lf 96218610196615) (lf 109964249792584) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 918826689403387944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 950362886877184042) (lf 15638257863) (lf 15638257863)) (node (lf 141304358985967) (lf 8707709972986590625834) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3178809) (lf 1153051259596275772) (lf 2483101701)) (node (lf 105015105904783) (lf 98962489376796) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806795) (lf 9298239976024551850036) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574767) (lf 8560226073697495678984) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5167620109) (lf 3178869) (lf 5167620109) (lf 5167620109)) (node (lf 846776247694688404) (lf 7379454321087469649950) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 729159) (lf 9372081002112122585152) (lf 729159) (lf 729159)) (node (lf 66528306159701) (lf 1153051256375050252) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1946378259) (lf 1116999921246863400) (lf 1946378259) (lf 1946378259)) (node (lf 12953575599) (lf 9371864810638310735902) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 1004406080392364044) (lf 794719) (lf 794719)) (node (lf 1121531563521933528) (lf 846766893926121508) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31338833174537) (lf 1135020368882270286) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 900815587818029102) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487591464) (lf 127558314950712) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304358904001) (lf 8781695107665167712298) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 1153055658179723332) (lf 13221798021)) (node (lf 7583834159) (lf 918839882200645660) (lf 7583834159) (lf 7583834159)) (node (lf 8781650092566125265038) (lf 1080977167783411770) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 6567779557548658819084) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11745353871) (lf 3416479) (lf 11745353871) (lf 11745353871)) (node (lf 1405189058262892584) (lf 8855220868584682405918) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1777753) (lf 9298113888429124780108) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 6272631656766815633428) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86441664369572064459407374) (lf 927848737702264884) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532543) (lf 9150666011339979096094) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1098994317488193556) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347516) (lf 9002893903664964468772) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 92919873962120) (lf 1135043458626453624) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107132035209) (lf 9298023799943902789678) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 1098994320709419076) (lf 132506789159081) (lf 132506789159081)) (node (lf 3350935) (lf 8781695112063214223410) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152082650513412) (lf 3375445) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579237) (lf 927853678659469340) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178595533) (lf 900825485033406528) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584211053) (lf 7674611223571009454092) (lf 7584211053) (lf 7584211053))) (node (node (lf 13959807116) (lf 107215269134364) (lf 13959807116) (lf 13959807116)) (node (lf 68723570860085) (lf 900806791725006878) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007691) (lf 1144030862041153620) (lf 1007691) (lf 1007691)) (node (lf 9150688575524852891828) (lf 846758097833099284) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3557105701) (lf 918841539252813888) (lf 3557105701) (lf 3557105701)) (node (lf 1613893) (lf 9150395800859894513704) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1062972118612672548) (lf 15906709733) (lf 15906709733)) (node (lf 139104664527037) (lf 8560136018197622521894) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 892971) (lf 1144001175226662940) (lf 892971) (lf 892971)) (node (lf 15772278987) (lf 9298239972726016966702) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819)) (node (lf 3293461) (lf 936856480001851448) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 8781532987974186729532) (lf 1204357)) (node (lf 3154468879) (lf 954858784151683100) (lf 3154468879) (lf 3154468879)) (node (lf 130306155323533) (lf 8855337974269622157364) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 1044909887320424456) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033287691) (lf 3342691) (lf 5033287691) (lf 5033287691)) (node (lf 93091568025196665124454420) (lf 138546787385372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 9150539929242110165056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 9002857861673805905932) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14295408773) (lf 927848736225869854) (lf 14295408773) (lf 14295408773)) (node (lf 138551351550132) (lf 7822320294045380313118) (lf 138551351550132) (lf 138551351550132)) (node (lf 8389402717) (lf 950373879711924232) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 6936741473815424745508) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 127004935774343) (lf 1144024269602144328) (lf 127004935774343) (lf 127004935774343)) (node (lf 6912811079) (lf 954855486422417448) (lf 6912811079) (lf 6912811079)) (node (lf 16040911015) (lf 1044951123436044330) (lf 16040911015) (lf 16040911015)) (node (lf 140204578824383) (lf 8560145027595900534826) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 8781587032269226901566) (lf 4630618117)) (node (lf 131404458746023) (lf 1144013269854748700) (lf 131404458746023) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 954868679756480570) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 1153035862943596552) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112159649513604) (lf 3342709) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098981675319459988) (lf 8855193846986918133790) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 974919) (lf 8855355999663247949896) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 8781415869095107444750) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959644179) (lf 878307492130979886) (lf 3959644179) (lf 3959644179)) (node (lf 140200686117039) (lf 9150512888952648220702) (lf 140200686117039) (lf 140200686117039)) (node (lf 1827023) (lf 140751649472524) (lf 1827023) (lf 1827023)) (node (lf 8523849851) (lf 140748494667812) (lf 8523849851) (lf 8523849851))) (node (node (lf 7046766629) (lf 1117009268907638868) (lf 7046766629) (lf 7046766629)) (node (lf 99135164195684672269221896) (lf 95663954542638) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404841) (lf 950367286131720252) (lf 132506789404841) (lf 132506789404841)) (node (lf 141303956250817) (lf 1153051258388316202) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2617368583) (lf 3490121) (lf 8781713142954398154832) (lf 2617368583)) (node (lf 7583834153) (lf 1080969471201902620) (lf 7583834153) (lf 7583834153)) (node (lf 53331750412365) (lf 1080980466318344250) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 7231862344203410636812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113810124955787) (lf 3359103) (lf 113810124955787) (lf 113810124955787)) (node (lf 94905178124558541550665770) (lf 810734798238023710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 1135019264605683788) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028053) (lf 8707601874500905631764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 999903581552459918) (lf 1116999922052169780) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532537) (lf 9372062969021915398174) (lf 532537) (lf 532537)) (node (lf 1990851) (lf 1004396186398179364) (lf 1990851) (lf 1990851)) (node (lf 141304224768237) (lf 8707908128071660404772) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 127554691563656) (lf 783713199668314140) (lf 127554691563656) (lf 127554691563656)) (node (lf 8560262138234951729288) (lf 7822338317239982850094) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 1071984269629177960) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260681) (lf 1153051258925187122) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11342520455) (lf 3490133) (lf 11342520455) (lf 11342520455)) (node (lf 33538661834773) (lf 1117004865827602460) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948559) (lf 9371846814931498893376) (lf 16174948559) (lf 16174948559)) (node (lf 7584194665) (lf 9002776796880513089548) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403094675) (lf 113254932701212) (lf 10403094675) (lf 10403094675)) (node (lf 4362575925) (lf 86867861520414) (lf 4362575925) (lf 4362575925)) (node (lf 1810643) (lf 9372062998708729348180) (lf 1810643) (lf 1810643)) (node (lf 8121147507) (lf 8707709960891962720276) (lf 8121147507) (lf 8121147507))) (node (node (lf 125905424130181) (lf 954870336271843392) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 7600923341861002149928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 140752454975524) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345131196) (lf 8707908129171172032550) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4093992973) (lf 864783491727163420) (lf 4093992973) (lf 4093992973)) (node (lf 1679437) (lf 927840484519788596) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 7231862342004387381256) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473693) (lf 1062977062656868408) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 8781587031169715273788) (lf 1597575)) (node (lf 4228243471) (lf 1135002771930857500) (lf 4228243471) (lf 4228243471)) (node (lf 130306960629901) (lf 954862083492184116) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152652) (lf 7674692286165279014920) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624254603) (lf 3309929) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460787) (lf 1144046255204073500) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206549) (lf 1116998268757999680) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679219) (lf 8560172032700990390284) (lf 7852679219) (lf 7852679219))) (node (node (lf 14563844233) (lf 1116999920575774750) (lf 14563844233) (lf 14563844233)) (node (lf 69823350956091) (lf 9298059819944828796958) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 950340894631034892) (lf 6241820701) (lf 6241820701)) (node (lf 141303956300021) (lf 8707628904894762926116) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1035923583082487942) (lf 1080976073842098252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512007) (lf 1116985074618466344) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 140751649718314) (lf 1908841) (lf 1908841)) (node (lf 9445881521099197104318) (lf 1153025969620500522) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 1153051259730493502) (lf 10000343173)) (node (lf 1071952929991475342) (lf 113254932627484) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405666967695) (lf 1135012667535654970) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 9002650696090946486284) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9961593105863866925062) (lf 3424633) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16510337202) (lf 6641611579735509680158) (lf 16510337202) (lf 16510337202)) (node (lf 1777863) (lf 1080973869248675912) (lf 1777863) (lf 1777863)) (node (lf 68727329300565) (lf 140747018272782) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 15944730714125) (lf 954870335063883822) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 8855392005370522796062) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 950362884998135822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599027) (lf 8560136017098110894116) (lf 16980599027) (lf 16980599027))) (node (node (lf 3825541129) (lf 136347495694371) (lf 3825541129) (lf 3825541129)) (node (lf 99135754527527676485861384) (lf 1144009971319914542) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 1062965523153518652) (lf 136905372803301) (lf 136905372803301)) (node (lf 1157564758855909568) (lf 1062947375842525234) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 9003074085033454960744) (lf 11208351879)) (node (lf 11289920812058490978322) (lf 918844280247222300) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62128917192783) (lf 131948912312378) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017710) (lf 9002749775282748817420) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574514024582) (lf 3473791) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 94905178124557991190806554) (lf 7600869293167915466782) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885013) (lf 8855392031758801862734) (lf 16711885013) (lf 16711885013)) (node (lf 136905641074869) (lf 765693304271880212) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 6509813789) (lf 109964249595962) (lf 6509813789) (lf 6509813789)) (node (lf 17181450430) (lf 783718700582027304) (lf 17181450430) (lf 17181450430)) (node (lf 7852597349) (lf 950362886474530852) (lf 7852597349) (lf 7852597349)) (node (lf 139105067180221) (lf 1153051257985663012) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11678343306) (lf 900806791724777500) (lf 11678343306) (lf 11678343306)) (node (lf 5302231115) (lf 9298086850338686091310) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 140753327874156) (lf 1925227) (lf 1925227)) (node (lf 3195149) (lf 936852081955274808) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122437) (lf 3490139) (lf 1122437) (lf 1122437)) (node (lf 64324987412501) (lf 113256140750876) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 8855355995265201438784) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 846753699786588172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 131954482479132) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 1144001175226892318) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 1144046255204073568) (lf 2056415) (lf 2056415)) (node (lf 16712130803) (lf 8781695095570539806740) (lf 16712130803) (lf 16712130803))) (node (node (lf 1026919682362613892) (lf 1080971125838446656) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 112713432342661) (lf 9298023796645367906344) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 122606687027238) (lf 16443547813) (lf 16443547813)) (node (lf 9445872510601273245884) (lf 846770192461004842) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 303117) (lf 954855485616750620) (lf 303117) (lf 303117)) (node (lf 59928551661581) (lf 1135006070465839156) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 1153011673687425032) (lf 62129722662989) (lf 62129722662989)) (node (lf 3408159) (lf 1071986461069115448) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 873778601320824964) (lf 3326259) (lf 8781695117560772362300) (lf 873778601320824964)) (node (lf 61026049777679) (lf 900818886352863260) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1116991671688233012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 9002857859474782650376) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 103915996881045) (lf 6420223629252828135454) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 9298239982621621616704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 1153035863212032012) (lf 16577880243) (lf 16577880243))) (node (node (lf 14496727176) (lf 900827139132686376) (lf 14496727176) (lf 14496727176)) (node (lf 34638576082975) (lf 918821191845249054) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832804045) (lf 1004396184787566604) (lf 14832804045) (lf 14832804045)) (node (lf 141303956185305) (lf 6936777502612443775012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 22542605918217) (lf 954876383787122766) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 810743594331045934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 116011093688376) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304359002353) (lf 8560226092389193351210) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 1153035866970128452) (lf 11074117765)) (node (lf 532527) (lf 136347495383068) (lf 532527) (lf 532527)) (node (lf 131405532684431) (lf 109957605818426) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058031) (lf 8707529812508821061644) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023605) (lf 7527055295275178770462) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827015) (lf 8855365009061525962828) (lf 1827015) (lf 1827015)) (node (lf 112434676543674628493180980) (lf 8781496933888400261134) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 33537050976269) (lf 1135014320159031342) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738356260921) (lf 1080950779504492574) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925349) (lf 950350790772703252) (lf 1925349) (lf 1925349)) (node (lf 1144052860663513322) (lf 8707718976887310499876) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 92919941079177) (lf 139651063988320) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 7822284274044454305838) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899561) (lf 140750105501756) (lf 136904835899561) (lf 136904835899561)) (node (lf 3252619) (lf 9002857882564526833714) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3440975) (lf 1153055660595642472) (lf 1122313)) (node (lf 16308920467) (lf 1080973869248479260) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 1135039055815114810) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372022478413690945710) (lf 765688906225369100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026907785) (lf 107213658325020) (lf 14026907785) (lf 14026907785)) (node (lf 35738222026781) (lf 9150395795362336374814) (lf 35738222026781) (lf 35738222026781)) (node (lf 2040025) (lf 1144027563506270286) (lf 2040025) (lf 2040025)) (node (lf 134705544077493) (lf 801722101290909716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 303139) (lf 136352529055802) (lf 303139) (lf 303139)) (node (lf 614467) (lf 7084360464600666636328) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 950373881590972452) (lf 7315693637) (lf 7315693637)) (node (lf 141304224653533) (lf 1044926379994841126) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 128654538793098) (lf 86867861291036) (lf 128654538793098) (lf 128654538793098)) (node (lf 99740291179273090748661770) (lf 1080959575597514798) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846266603) (lf 7674476113383164837896) (lf 16846266603) (lf 16846266603)) (node (lf 3293455) (lf 1098981670956531768) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490004101) (lf 3440993) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 1144027563506122780) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 7822347334334842257472) (lf 1728707) (lf 1728707)) (node (lf 132507192074449) (lf 1098955282677432332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182836931262867980292) (lf 878297595452440606) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570810909) (lf 7822284265248361283614) (lf 68723570810909) (lf 68723570810909)) (node (lf 1728667) (lf 9298276037806919712880) (lf 1728667) (lf 1728667)) (node (lf 17114783987) (lf 9003074038853966594068) (lf 17114783987) (lf 17114783987))) (node (node (lf 10847144907794660253730) (lf 1144021520621748288) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 117111747289221) (lf 8855337967672552390696) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 1062965521677123622) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544365527102) (lf 7010609518202224869418) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 892941) (lf 1134999473395925020) (lf 892941) (lf 892941)) (node (lf 100344827939109294114897932) (lf 7600923348458071916596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 6936741458422261956616) (lf 68726792429645) (lf 68726792429645)) (node (lf 3178789) (lf 7674701321951836094524) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 7674728343549600366652) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 900815587817930780) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 9298023803242437673012) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 7674647250169005228040) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 64325524299797) (lf 1144030862041055260) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632900) (lf 9371873836529263165504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314385) (lf 8560136003903971360780) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14295408787) (lf 878307491057238046) (lf 14295408787) (lf 14295408787)) (node (lf 138551351550132) (lf 9371810767442782191646) (lf 138551351550132) (lf 138551351550132)) (node (lf 1810525) (lf 116007603994632) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 8560036937906308562980) (lf 2039929) (lf 2039929))) (node (node (lf 127005338443943) (lf 1080973874818842696) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 7822347321140702724136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1004406082405629994) (lf 15638257831) (lf 15638257831)) (node (lf 141304358985919) (lf 8781496949281563050026) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630585349) (lf 3211577) (lf 1153052359107919932) (lf 4630585349)) (node (lf 131404458746027) (lf 1080962874132037660) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028331806735) (lf 900825483422728250) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 8707800026287440527368) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797112474035109892) (lf 3195253) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574692) (lf 7527028273677414498334) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974937) (lf 7600977402648716738632) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 1153052355886694412) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946378251) (lf 1135014319756378152) (lf 1946378251) (lf 1946378251)) (node (lf 12953575583) (lf 7822347315643144585246) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 950367282910494732) (lf 778319) (lf 778319)) (node (lf 1153058410315186392) (lf 1044925280483213348) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 57727112241161) (lf 1144027568137027662) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 918829986595946542) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 129756532932664) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304224751857) (lf 9003056036550084984874) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 8707908152260916215888) (lf 7231862348606289805445)) (node (lf 532521) (lf 927847081589604380) (lf 532521) (lf 532521)) (node (lf 8781650092016033906830) (lf 1135020364117164090) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485231) (lf 738667308461096972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13892837519) (lf 3441021) (lf 13892837519) (lf 13892837519)) (node (lf 11511308769138242388008) (lf 9150368773764572102686) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510288981) (lf 9371900864724097204300) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576181) (lf 6567779561946705330196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 105014032031887) (lf 954870335466537012) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362575929) (lf 9298239963929923944478) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 950350791846445092) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 8560226089090658467876) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127554691580068) (lf 1144050657881211000) (lf 127554691580068) (lf 127554691580068)) (node (lf 8560262142083443769540) (lf 9371810776238875213870) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835670185) (lf 1062963868517163088) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178761) (lf 9003056040948131495986) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188989886728839174) (lf 3391829) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 31339638579221) (lf 954875276826345500) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448525) (lf 8855337980866691924032) (lf 14027448525) (lf 14027448525)) (node (lf 7584211049) (lf 8560054939110678544396) (lf 7584211049) (lf 7584211049))) (node (node (lf 13959807112) (lf 109964249595932) (lf 13959807112) (lf 13959807112)) (node (lf 4094124061) (lf 918821190502924318) (lf 4094124061) (lf 4094124061)) (node (lf 1007643) (lf 9150666041026793046100) (lf 1007643) (lf 1007643)) (node (lf 9298262528114529304756) (lf 1062930883168108564) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88255274414891845003001860) (lf 927847081589604387) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 864783491727310888) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1071972720797663268) (lf 16443580645) (lf 16443580645)) (node (lf 139104664395965) (lf 8707709970787567370278) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4093992997) (lf 783718697226534940) (lf 4093992997) (lf 4093992997)) (node (lf 13893197963) (lf 9372080992216517935150) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 6272631650169745866760) (lf 16040943787) (lf 16040943787)) (node (lf 3375389) (lf 140750642249784) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1153029269363392572) (lf 1597573)) (node (lf 7449468971) (lf 95663954444316) (lf 7449468971) (lf 7449468971)) (node (lf 130306960629957) (lf 7822338320538517733428) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 140746615619592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 3178857) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 139646433230876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 9298113881832055013440) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731837136) (lf 1153024868095590412) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14295670933) (lf 954870333990141982) (lf 14295670933) (lf 14295670933)) (node (lf 1564735) (lf 900806793335734302) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1004417075240370184) (lf 6510321693) (lf 6510321693)) (node (lf 13872496543863466033208) (lf 7010528450110397169700) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11745419399) (lf 927853686511222860) (lf 11745419399) (lf 11745419399)) (node (lf 6912860231) (lf 8855392010868080934952) (lf 6912860231) (lf 6912860231)) (node (lf 16577781927) (lf 1062965521945559082) (lf 16577781927) (lf 16577781927)) (node (lf 140204310388927) (lf 8707718980185845383210) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8707908142365311565886) (lf 4630683653)) (node (lf 131403384938639) (lf 105557411708956) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 105559559241786) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332567834670) (lf 1153051256106614792) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 12819259559) (lf 9150341752166807830558) (lf 12819259559) (lf 12819259559)) (node (lf 974871) (lf 8855365006862502707272) (lf 974871) (lf 974871)) (node (lf 68727597867061) (lf 1153014972625010702) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671579283) (lf 900827139535339566) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 9298086841542593069086) (lf 140200686117023) (lf 140200686117023)) (node (lf 2089183) (lf 140752454778892) (lf 2089183) (lf 2089183)) (node (lf 8389615675) (lf 7010609514903689986084) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338833158153) (lf 1135023667417153620) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754491495030974873608) (lf 1080959575597203502) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136904835915977) (lf 936852082156765244) (lf 136904835915977) (lf 136904835915977)) (node (lf 1157564759124410608) (lf 9003083058147849257002) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 9597689991) (lf 3293515) (lf 1153051260938453072) (lf 9597689991)) (node (lf 1369155863667130408) (lf 1116998268757737500) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 62127843434573) (lf 1117009263874179130) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407143362735) (lf 7674584201973245181964) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 94905178124558541550665754) (lf 7084360459103108497438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967257) (lf 1144026463994642508) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028021) (lf 9002749779680795328532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122058542669966) (lf 1135014320561684532) (lf 122058542669966) (lf 122058542669966)) (node (lf 141300197744829) (lf 9372080983420424912926) (lf 141300197744829) (lf 141300197744829)) (node (lf 1089999768121016514) (lf 950357388916310052) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 141304224768189) (lf 9003056033251550101540) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1400875) (lf 810734797835190300) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 918829987938271278) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150634525732254580904) (lf 140753059438696) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293449) (lf 1153055656971763762) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13490004103) (lf 3539285) (lf 13490004103) (lf 13490004103)) (node (lf 64325524299827) (lf 1135019264605519900) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178579145) (lf 7600977398250670227520) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194641) (lf 1153014972490792972) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013707411) (lf 113262784528412) (lf 12013707411) (lf 12013707411)) (node (lf 35738221977629) (lf 1080950779504181278) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810635) (lf 9372081013107238862932) (lf 1810635) (lf 1810635)) (node (lf 8523817079) (lf 9002857866071852417044) (lf 8523817079) (lf 8523817079))) (node (node (lf 98967322140804) (lf 105559559241763) (lf 98967322140804) (lf 98967322140804)) (node (lf 97926681115941660810297348) (lf 864783493874843688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 950352991003951142) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513900345000124) (lf 801734195918815274) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7315365931) (lf 900812289282998300) (lf 7315365931) (lf 7315365931)) (node (lf 59928551710733) (lf 98962489425972) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 7674584199774221926408) (lf 1941613) (lf 1941613)) (node (lf 3490077) (lf 1071984262045827128) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 9002947960054632546364) (lf 1204363)) (node (lf 7449600047) (lf 1144009971319816220) (lf 7449600047) (lf 7449600047)) (node (lf 8707854109071898132676) (lf 8855392017465150701620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399416012) (lf 8560136001704948105224) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10403045515) (lf 3342697) (lf 10403045515) (lf 10403045515)) (node (lf 99517816152213) (lf 1135043453861691420) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1135012667535917120) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 8707745985290935238668) (lf 16577896691) (lf 16577896691))) (node (node (lf 1212552) (lf 1135014319085289502) (lf 1212552) (lf 1212552)) (node (lf 35738356146207) (lf 9371846796239801221150) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369933) (lf 950349690724188172) (lf 8389369933) (lf 8389369933)) (node (lf 141303956300009) (lf 9002776810074652622884) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1384489) (lf 1117004870861127756) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 1134999473396383784) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 140752455024682) (lf 66528037642313) (lf 66528037642313)) (node (lf 9445881518900173848766) (lf 7674728333653995716650) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 9003083069142965534782) (lf 11074084997)) (node (lf 1071961176664260750) (lf 116553870163996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532717255) (lf 1144019866924613690) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192090799) (lf 6051198665889813790732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961593105864873598982) (lf 3449251) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16510238886) (lf 783713200473751582) (lf 16510238886) (lf 16510238886)) (node (lf 2023641) (lf 1135017065582428232) (lf 2023641) (lf 2023641)) (node (lf 68727329169461) (lf 7231970431693979353102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329101) (lf 107214061436974) (lf 1946329101) (lf 1946329101)) (node (lf 140200551768223) (lf 9150539910550412492830) (lf 140200551768223) (lf 140200551768223)) (node (lf 843877) (lf 1062972117136277518) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 8707709969688055742500) (lf 16980599019) (lf 16980599019))) (node (node (lf 7046897705) (lf 136347495694403) (lf 7046897705) (lf 7046897705)) (node (lf 114912455614661) (lf 7379562416274619760686) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 1062972120223285308) (lf 132506789388489) (lf 132506789388489)) (node (lf 1157563659344281792) (lf 1098976173398360114) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 1153051262549065832) (lf 13355835527)) (node (lf 12148170899) (lf 927851479636181020) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 136347495694394) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855513644349823500462) (lf 1153011673955860492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722761) (lf 3506559) (lf 9597722761) (lf 9597722761)) (node (lf 1548349) (lf 7822230222052832739358) (lf 1548349) (lf 1548349)) (node (lf 1777877) (lf 9371900865823608832078) (lf 1777877) (lf 1777877)) (node (lf 139104664461525) (lf 6936741465019331723284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6510092319) (lf 113262784528442) (lf 6510092319) (lf 6510092319)) (node (lf 17181450428) (lf 8855220874082240544808) (lf 17181450428) (lf 17181450428)) (node (lf 7047258181) (lf 1004406082002976804) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719085) (lf 1153055656032239652) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15704899755) (lf 918821190502694940) (lf 15704899755) (lf 15704899755)) (node (lf 7181279307) (lf 954858784957300782) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 140753462091886) (lf 7449976939) (lf 7449976939)) (node (lf 3244301) (lf 1044938474622779448) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520453) (lf 3318163) (lf 11342520453) (lf 11342520453)) (node (lf 33538930286629) (lf 1080977167783411740) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360118984) (lf 9150503900445091135552) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419363565) (lf 855760899175546892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46731190509587) (lf 136352529055772) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723839311901) (lf 7379562407478526738462) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826971) (lf 1135043453861691488) (lf 1826971) (lf 1826971)) (node (lf 17114800375) (lf 9003056024455457079316) (lf 17114800375) (lf 17114800375))) (node (node (lf 125356406513796) (lf 1116998268757737507) (lf 125356406513796) (lf 125356406513796)) (node (lf 125908377215173) (lf 9371810772940340330536) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 950362886608748582) (lf 15369543845) (lf 15369543845)) (node (lf 2089087) (lf 1062942977796014122) (lf 2089087) (lf 2089087))) (node (node (lf 892965) (lf 92365419511836) (lf 892965) (lf 892965)) (node (lf 100344827939109294114947140) (lf 1144013269854797876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 747672308692598792) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473695) (lf 140753326932024) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1089541) (lf 3424565) (lf 1153049060572987452) (lf 1089541)) (node (lf 105015105904807) (lf 918833285130780700) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 1135006070466150452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929871) (lf 1153024867827154952) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13624500363) (lf 3342703) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460773) (lf 6641584558137745408030) (lf 134702859460773) (lf 134702859460773)) (node (lf 9002984002601856041108) (lf 9372026958916594040896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 8707908114877520871436) (lf 16846315699) (lf 16846315699))) (node (node (lf 1769608) (lf 918841537642201128) (lf 1769608) (lf 1769608)) (node (lf 69823216705583) (lf 8855355976573503766558) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353237) (lf 116007872430092) (lf 16980353237) (lf 16980353237)) (node (lf 9445854497302812360920) (lf 8707664933691781955620) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3825541159) (lf 113262784675918) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820840) (lf 122608163455032) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304359002305) (lf 8707800044979138199594) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 1153049061109858372) (lf 13221601413)) (node (lf 925743) (lf 138546787074076) (lf 925743) (lf 925743)) (node (lf 8781650092566125297862) (lf 1080973869248479290) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 9002677717688710758412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 3219847) (lf 10671480967) (lf 10671480967)) (node (lf 66524279119913) (lf 7600842271570151194654) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023647) (lf 954875277631717452) (lf 2023647) (lf 2023647)) (node (lf 139104933028083) (lf 1153024868229808142) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127663780156267462668) (lf 1144021519413788718) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592317) (lf 1116979577060327454) (lf 4362592317) (lf 4362592317)) (node (lf 1990885) (lf 950352989795991572) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 1153025969217847332) (lf 2072701) (lf 2072701))) (node (node (lf 128104447402149) (lf 1117024662070427760) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 864786792409727022) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474212521) (lf 140751649865788) (lf 128108474212521) (lf 128108474212521)) (node (lf 3285391) (lf 1153024870645727282) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134925950983) (lf 3457359) (lf 1153052362329145452) (lf 40134925950983)) (node (lf 133052988022930) (lf 1117002666804314140) (lf 133052988022930) (lf 133052988022930)) (node (lf 12396716465226540220488) (lf 7527172407557188288576) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1974385) (lf 6936741460621285212172) (lf 1974385) (lf 1974385))) (node (node (lf 9530605704) (lf 107214061027356) (lf 9530605704) (lf 9530605704)) (node (lf 68723839311931) (lf 9297969747952281223198) (lf 68723839311931) (lf 68723839311931)) (node (lf 761931) (lf 1080980466318442580) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 6936777493816350752788) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 319523) (lf 138551552344122) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 7379508369780556333096) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1044951123033391140) (lf 7315693605) (lf 7315693605)) (node (lf 141304224653501) (lf 1062940778772758566) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 352293) (lf 1080950779503951900) (lf 352293) (lf 352293)) (node (lf 13893214411) (lf 1116988373153349678) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 8707493781512778776584) (lf 15906726091) (lf 15906726091)) (node (lf 3195157) (lf 140750105313336) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384585) (lf 3473761) (lf 1384585) (lf 1384585)) (node (lf 64325255864357) (lf 116554675683356) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 927847082797678656) (lf 1990867) (lf 1990867)) (node (lf 141303419363537) (lf 140746884055052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182981059645083369476) (lf 878300893987373086) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107741) (lf 864777996316704798) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 9372081028500401651824) (lf 2056395) (lf 2056395)) (node (lf 2023667) (lf 1153051256911921172) (lf 2023667) (lf 2023667))) (node (node (lf 88859811084653856798556166) (lf 918844288233209928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 9371846801737359360040) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 1098994318696153126) (lf 7449927719) (lf 7449927719)) (node (lf 14093884494345342271550) (lf 7231970447087142141994) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4093943821) (lf 1144006672784883740) (lf 4093943821) (lf 4093943821)) (node (lf 130306155323595) (lf 7822284277342989189172) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389501005) (lf 7231889363602151653384) (lf 8389501005) (lf 8389501005)) (node (lf 3195173) (lf 8560145037491505184828) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p39250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ec24e514386e612628a0c46707be106289fc5650c2544f61e9841ea277028c06f513988f61262440c883110144de2ed8675214d442e2da910a9a1f16042b28d0e8c9b191c326854e8da71b0c369854ea26b1cbc16f8746a26718cc31c854ea26318943be512f8a620c9c0a5512d826202e40a4512b89b217043934867a21e219a894c879224f233c46651258a4218343b8512387220f3a890c8c51185447e4639115091544764348747116e231a88dc3b52233219c4628846a22f137408d5115916e21a2889c5290e5a44043bd91119186443e46288d0a21b16043c85081a102230a885c6f70a5e16a42a7873b0c661e42884c47b0da2422c2a751078d7e1b2c2a747f991061fe23f4c8c50fd1441644088831175440e38182b4a2031cb43a350ff8dee43f636a90fb89aa1c8a87cc131029543de28e8373093543d604990f38446196a403c063100e22f43e350f18b22163c26150ef8bce1952876c7030f2543ae2a480f104bd43662a190cf80a20652864c03b015943062b285caa15b159c2e550a78aca1852846c7650ada1862835c09d0a0938b626c84c29c57137437b87249c5315cc3704e2781de0a6c8574e218a0a41a420180ac908321dc4204e0b815a381e20284150a0937be1c983ce86df0e5400e410186b612141b74003800637bc0fa81df03ee04026f1c4d3098537762b385cc9a1f19d42e648ad808642323e2cbef02aa2862394c7c511591c8639084b70e51224e45788929a1b176c30947d5917e1f5244cc54904bd2066290876e8f73179c0eb425382be094a30dc5710c25000e00185711c4e0794700853d03fa37742a8c09303b5000e0018e1503f207840fd81019bba380471380ff81261f92002c6670b3d000e3dd8de301fe000c002801f005200bc0bb8ddd1c42154471381e5020238022a8c4130c35040614f8e2b0522381c34a8551032e42b404980ad07da104c0808e2681ff1eec6f180ff1c4e07f40f28ddd1c0200f404981770f7202b23e1c5e90a091ee61f682911c0e03ac14f8e2b0d2a058471380930aa2065c856810183b617542f3906b03aa081c080824f0f722042080c69502c2156c19d83090e7e18043dc889881ff1eec6f190ad0202377401e8177053e0a447158e071032186c1f684131c4203fc3e1461b8f76378c01e8177053e38ac40c8d0d1a1e02b430d87690eaa41a230dc29f1c560a4470386951c1615440cb90ad0c3618642ed8e291c5a38940e585550e121aec85388a7117e2242716c6811c5922ae867824e9033120c2428e21070f0d7c20983868f870d6c2b0848506e104063dd8de303c638042f081011c560a7c86c81da8f77010414e817682031a8c0f18e010bc241cc2a88197215a343468780f50f8605dc1488e071c1603ac35e8e2110320fb420081db0eaa021c309865f026e029c08087d521821eec1cf85c51122389438485a48203040405387e1115e1f5a40cc35f070e1864862851f09a61272200c40f080214123dcc7b91032095235ec0eb0d2a0d6c2b0848501fe0dc41f680a50c321cfc35e47c383c61efc70045518aa205cc005803d1bba078c0fe90c91c0115468598e2106b642b42a885710aea389c71581fd03ca07ec6ee8e011c2a00f48708093053a0a446f18e07015a121401783ed01fe0dc23bac8bd10311af635e81010f8622aa3b6c76d09e21dd2874c35f070d439e02c84c2915316042e6483f907e227445450e58ae2438e2f081730f7f002c0ed40ff81d620fc3df87e301fd438601e816ea1bf01540ca50dd917a201a405c0450aee05d23dec7bd1015223629c87c51119436e01e8176a1b3002c04981771bba15c40fe8e26a15b42b47038e0b04c2099c1348de31c56435e02090d58aea05da869c36100ae10f42c5839ca1a317742ef8504a15b42b46f1826101de010485e50cf900e22f440850cd8a9e00740c9854f21971c1415c50ad84c242b2864c7e51c4d431e004800b032a150c0ec481b8f7e206a862c35f008a15dc1c150c38f121ed2860c483090a388485fc35f008a15dc1c247e58bc2076a3e1c7c30fc942f608990bb89ae047a85cc51d082d108621084ef083542de1f1841ca16b136c1e7483d915e20f2859c0450aee05ca858c5eb013e076a857c69b04bd42b670582670502381c71590ab8aea1a6c12f90a9801a05da853c1bf053e389471586670aaa15ec2cf46178c2e14f430d47f3919e1fca852c5810b91428e2b485c8a14315bc3b5509ba1360e9c8225063a0c6417284fc04b0afa05fa831d0610cc2418a84ec1cb038a15ac2e4509b9c1e1c247195099896612c404b809b0a09425e04c90958bc207722e9c5d3154a2c4c2cc8b10a12722e4425c8a31095174e2e98aaf0b2e2ab22e9c59b0b3a2d122e8c5d30a76174283dc52d20f54246111908f8bce195a0a8d07102a20f46098801c87970f4425a83caa11b0d7c24b8573070d422e2f285e30a09422626d811ca10f136c08f508590f6169e46288668b4b169c29b85a4a10704c40505081918a21ea83fc3d507f11e2e29784c30f16141283ec52d07220f7c2318440a0f70e44222507987be105a32dc5e703b9196632d85430cb141de3818338a0eb137408f5073813a076a838c12f02a141be2b385c8a0db181c307854e85e70bcc16d8a38a0d738a43328e26a0d3024404a8504a0cf14f4832c04102ed) (ReplayFast.packedGroup 6 0x45ae14b81bf056d45962e383cf223f1304392510b80860e0a884c3df0881427e0c182b2919f0ffc28248c58b8e0f2a45fc72d226122f60b5816921d122de37d8724916b187422248af806a00e424d48a780a6130a451c37b227119ce29386728837149420d46bd84d21af244fc5a922c92276360910890db135c436489b89ba482a0a8c53102a1225e3d0910a91070a1c88f48398a5a45aa3c0c1a7213d05ee0af817a84ab058412a417f82be05fa0bec15f02f90db61ad836c86e30d6c1b8442d8a4e10b2245c4790915121e23c8486891b11e424645358a4a14d23bdc5290ef5051629581448efb14a43be47798a521de2218c5290f0110be29384308857149c21541678a4e10ba0aec15d02cd20d641c8834904720e441144e9910613a23f7c8830fdd2136441884c8fc322bc3f047cb915e1f2a439c8bf10e5222e45f88a6907722fc41d47df917e1f7a3ffc8bf0ffd222645f889a90ab228c42a4887916e22d240fc8b7103d213e462884e90a323144284871919e21c2416c8cf105920de41b889e90ef20dc44b4863906e218a421c83710850f7643b83dc90c321dc43047dd90ee1f723e7c8770f9d20a644e88288fc722743f14885917a22123ecc8bd0fb114e64448538910b221429c4875911614e2439c8870a7113a643a84e890e321c4274484f90e613a21eec84f07b906060af8180a2e714948b9522b83ae15240ea9229802e097a8a1c4d30a3a450a3bfc5290efd126628f8498a21b14bc88651e789ba479a8f9c4db23e5471639991c4a1f314c487c50ab853242aa848c58d21210dfe1af837e870b0d7c1c246a188fe1a82079c48101e5128623d84a0893711ec24d449f88f6127a1f5c36307d50e061af838087070d7c1c144418a5a11021cec3610739110e2968442887f14b421f44458a5a1112223c52d088d1e6629787988f2314bc3c847958a5e1e520a7c531029d05262988148829714c40a547938a5e1e4a3cbc52f0f2d46fe39991bea44f0ca48c0514b8dfa452a838c53120e14896391872123821bd48b252238e761ce431c910b0da61c82910c3310299487e1c984c2a43b0d9c1d6521b872211ac1e7521990d200720a6c5310299485e19a919ca407143439686ef2405126623d86d709314436380910ca42b1b5c3629132a427180c8c352118b06173a896c52d0722130a88fc28105123c92436c11b023e041c8cb48698a6244b2429c3bb0985122635b911e87fb132423c851b0bee0d9c908848910da21a444188b71192214c3a4813b07f9484628d8139026e1d241fe88c910af220c42b511f88f2146c17e911ea41f4724464520d8ad6173288fc74701f6447a905c6f70e461c9c361910aa41344641d55207817202fc00e5203899e480a902c6ef0e5a146c17e86af240746b43a3520191661c2a8ffc10f234547f622891daa3f71cdc39a854ea3f3119c20b51f789e6140c3b94849916e21228fac60923e91fc641c87f0a3eb180c2a751f3810204628f8c733066e47128f7c6c70db244ca8f6c6ef0e620c548f5c711116223364678529119a1dea8f4c6fb221f1b3c391482fa21e20ba8f3c6fb0e4d44f6367872087a314c406280e7029201ac03a812f07a119ce339842b0bde44f28f2c52f0c7e1c0c3c851498a620e442359148a2ef135c8bb50ed8a620cd487651e3815600728f0c4790911477e1ea83faa3bb0d9c81f51db87160eca8adc4d522b5476639385850985475e3cd91d58dee1c8a3e0c2a7239a0aa2003c00710ee1f028bbc6db22ed474e2b2854e893b11ec28f849ca3a3020423a80e6a39f11e407a848aa39b01040b951cb89b6020407480e7011e02b401d8118a393220c4364859919e21628e2c52f2389456e23d915aa38f11e426580fb0d661454245514388f6450a87bc47b21ed47163ce86410f29228645188a0a3871484306876aa2c714143b591630c1a0faa8e0c6f90b521c7a24cc377093146fe297879b0dee1e4a8adc6cd22b545de23d851f22ed46e62988149023e046c05c91b8a37b1e9c89251bb8a421dc28dcc105232d46de234907aa36b11ec8bb51ad8e1e230e8d688c28223466438741098222042400e51b38a3e1dca8d8c3df0a0946be32087b6a35b231445951ab8fde220c46451a98e5e1abc8d3c2e50e8d46968b4870aa3031c0c8c051a389ae046a8c0c52f0f3e46028d0c4790d5a122a8cfc0c101cd44ee057913aa33b13cc275814aa337020484351998b4e22ca8cbc07500d600728cac7ab06ad464e15e91918d661c3a8c7c11f023600d48af518d8dde444a8c5c8c5105d191e3239186a313449c45851878dfa1c042a7449d89ae12728c2c8d510bf228c42f51838c1a11cc20e51818e661e4a8bfc6db0a3e1dba8bec6af0e1d45ee1808356a2f3132c28d84790d5a1d1c09c848aa2ef043c24e517589a2165c38851318a520c8c8985173899a117429a5171818e41f28b7c5870b9945b6834801ca2d711b42225169895a0eca8b3c6fb0e4545962da854f22c7180c39b876aa2c315ac0b8515f8a620c9c8ae804f029d45762988327225e43e4097801c883711e42638535091211241b2841aa2b7147c24e5159819241f28abc1050039455604085cca2a7140c3b751518df21bd42a7514f8a5e0cbc3c985030295453639d87390a9d452e23f87390d4145260638440a28f11ec28e849ca28b)) (q (ReplayFast.packedGroup 6 0x4ffe72a81fd1ea54ff672b81fd1ea940d60b282bf1e593cfe83985049d273e540ef81e503c63cfc81a93b71d254d469a88710a7f72e840e88beea7f3055451e4f099e1207940ef8f1ea7ef005c0894f099ee207dc78453f5a272044a9f9d3f327ea3c841408ec6a7eb09fc13e8ee2a7e73edc76e82891e354fc60f181df1c894fbe72d81f51e114fb69c780c70cad4fae2b88170a7d300ec08953e78a32029409f53e58a3e182436b876aa7c71e543cb870122994d362e2934ca7c3142c29a53df8a16116c29a53dd8a16115c29a53db808212829ecc041008a126a9ebc5470a96195a9e0c77127821dba9eac4d326994f4e2d6863d0d214f46272842aa79f15b437053cd88ea17141e753cb87ce007287bc4d321ed4f262ef83eaa78f134c1e753c58a8617229e1c03b007e126a930c62d07160f549308430a40f4e8490353c18e66484c91653bf8aca0722903d207029d40e63169038a77b461c3cb53bb8176030400e53b980ee01b400e53b7807a4d729dac72f0e8d4ece20980e8a7634534323c7930c8e1e5292dc3670a1241fc428925aa75f0e2c90483ab108e214409b907ea75b1cc446653ab89fe105a9d4c41709fe470a9d3c399018611029d2c1f71e1d4e8e2a486e4a6ef020c9bb53a1825e052a9cfc47501d14e7609780f2a737168403193998f9e2252934c47524d14e5e0978504a72b11349c9c3d502cd0ff622c83fca723139c09f5385a70a3be25edccd70c4e2f6a9c7c32b271b03140a7538b896e453a9c4c32b029d4e1e320868aa70b04e480f53838e5e17dc3a453818a9218523fbc0b10fee05129bfc4e911914df60ea81db0452208639d87988517122c410828aa6f708a40ea53798bfe1d229bbc5c508ea0f2a9bac6af0d5a30529b8d37103be07d40f98e5ea6e34dc472181f91e194dce0ef81f703e63e129b8c1e303c239229b7c0af02894db602190e8a6d7032407353698efe4d9e8948534a6cb16142c184c2a6c71424245536188b2446a9afd19909154cde2b39336919b233429a535d8ae205da9adc0c702914d666ea87411bb14d5e1b391e0a6ab483c8805353910214d29a8d1050a694d3e26586ad0a264a92410d1c910414d361c88469079d4d2e0429086a69319043cb53478c1a41e29a2c72d06424904888877aa6431bec99048cd919a21e29a1c7ef10654d06290860d082d4cfe959842ea4471bdc3c992230f2d4cf68908746a67718943bf53398132007299bc5650ed94cd60698446a6671cb424453318bc2186a3fbc7f7085d4cbe398831f0ef54cb604981d8a657190c2328442a65344cc3c8532786c61412992c8590dd14c8e2ba86dea6431eb4895531f8c7e10fa98ec6b7234d4c6e2c0914ca6330c7c9495317a29a1e4298ac09903b14c4e377870e838f060c0e353118b6616fc2a7530f8bb6153a986c32d0f2547563d191d4a34f1cbc8d3484190ea21041b6530ba28a44e43b5810d261315bc1c15307826203340a45305873a130a981d1990e154c063978870a5ff2124979d2f307654bf62a286e0a5f70b3c41ac83511954be634c86e0a5ef18343048382a5eb13041e752f380ba047a978c391087d4bbe434886ca5db14748a3849b0d460d9491952eb89ca0fea847c229211d484e3049212a5d30f5443852e78c1a11cc34952e5807e0e02971c3810af14b86280841ca5bf00fc96ec57307094b6e1c5920aa5b3137496bc5c30e4d497628484c708ae0d9c92e52d581d2039c05492d381860072968c5c30e4148961c2856f0839033e3d392248197032c067801ca0f3119483c51a58b3a4692967c7a1259b1bdc39352cba21a1732964c07f022d4b1e3cd8733258b1bdc3c852c3a4da4b0607a92bf80ba045a95ec07f023d4aee25a8118a57302bc21752b78b7a153a936c849110e49b295ac57721d14ace42f887ea563165438552af86ca4782956c5db0c294aae1b286a322714aa619a814aa54f0d941fc511b86ce144488d91e0a54b044424552a38c3a1de2950c03f07054a7e9078742a30b10ac8c28778a53b21241d9529b8e060cd415a529989fe107a94bc703066a1e6294ac72d251b1bbc94647f790be1fda8e7c6a3239d4a4e312877ca5231cb43bc528f8e4a16541d9528d8c461de2945d06d07c2105a944c6ff04b21a82943c4e50ef14a16468912124814a0e39692818dde1de293fc5450dbd49f63288442a2334464243527b8e6249e6377877a8877422c21d83eaa4ef0e4422051c1a38249d68fd876ea4e70f8c20c5271871610b2937c039070149b63568597234949ae2b68612a4d3020c2e280e901ce0f2c01f9267811e02b2932c03f015942168428486a4c7020c26c85c7243549868c2842a87ef0d9c8f083f710aa21aa925c5090d66492a92fc42f230a1df292ed1e10b4e496e43d8534a41314441b3920923c144ee216913b07f5496637792578e5a1dea92ac501088d447e26c85c7223e0f32929c25701e549461ef843e8dd30e2c21746e38dd214fc371524f87aa10b2926c5090d5a492e29a908509154926057842ca48f0cc411c4007800e21d2922c7030f25490e2b48382a483146c39782eb0e8d08e60c18238a47f060c15c523d83120ae291dc093015948ce919870aa473165c1da52378bce076a91ac0450aee05da919c4ad075548c62cb8712a45f1ccc3c8522da42a1e42905c3d50855) (q (ReplayFast.packedGroup 6 0x6c1928117023e0d4426b83010225543e39888e2aa17542c0aa89b3124654361218936aa17237446f824311e9501e1af836109b60f320f6c1ed280d54263d4835709ba0d7ca28800f00360c04089811aaa0f11cc9a0550582c607ac1009422aa070994a7fc1df03ee3ddaa68c95b11e604a400a801b0032003ca68817705ae2524a7f89a90a2a03ec88b89b90dca1acc8e38edb1d9e21bc0f495018fe204faa7fc35f0a3e53f626b849aa9f714bc23e8361131f1c0c2614981931e113422b8980931f263c228897ea6830d7c1b19340a9f30d7c1b094f78102136c1e454f588da53c2a79ce7b03ca3972a78c36306c24c7aa77c155123147a626e91e8a9db24540aa88f6a9d7135424d54e989ba11f41b094e78df6130aa72c3292205538e0a988f2a9c31b3c26e91d6a9bf25941b3896ca9bb266c4c683671361536e05e83e7088150ae3d092c4a53f131c29a4de58a264a7c24544979bca50aa166c49707090b2e16684e705954ade2d892b68e9716042f1854e8e8b1d14270874aa49b133c926537b81324dea894c53522521df2a6ad4c1294e03fca64d4c91b0e07cc6a654c983c25322a53d4a703e607ec6b24387807e15bc1c34b7596ea5304a6a8d5703c207ec6a680ff1ac953565ba94c103e6077ca5380ff1b0d52be31e86370a9d520e20390c497170ce40c182b696eb53546ac84b316ea536c0b94b7589ea13ac2b885750ad6520c3b78b8b295e2dd2a6dc041023553660aa8a4ca9af002400580d4927b24f42a754d589664af2a44c1d503ae002ca4454d3812642523c0c15f0f0153460ed854b003953260ef8d56a94f36dc0fb8d569ab33564a5354ad807a505aa44c53d02e53566a6494ad053a53446ac84b3023e01fca4454d1848e14c4297833b067212fca568293056e060ca4454cf81260752a66c56b299700f40b954c9897e0c3c15a82932959531e0a98b42a98b07f46d454c38bc208940eb54c1a98234940f98d18a98307d40fc8d569b2f0a843914d2f9a5e078c6cb54bf8b861eca92dc0a509a2496aa5ec56b038652eaa41c4f5097e14bc27584b30ee6520aa5dc03702e552e640194b78f9e0182a5ac5430c2952ce34090c0a963055457854af9b5606dc6e754ad8966046aa55c32506a152a64b98da1920e05544724d599b4206a46ac4d7b852e0ada6bacd7b1aea068c6d24d7b833e06dc6bd54a786960d346cf54a595fa0d9c57b54a3977e055455c54a1960a527e0aa8a50a93b04149294d49864630da684c5872921340e6b08d091ac2065c6a9819f036a3524a4e8d029a13065c0cc81a9035635d4684949d80a24d662c3819497174d646e04b598a5a14bca4e8b590a5a14bca4e862717155276312862316a52e6e296852f17362d5c3168b88a9370124030549984ae0ad2a4bc30f06a152561cf8476a927133463154898a625224a465491832a00542a7548f82aa2a8aa46c9cb29170564555548982a6055c4fb548786422ddaa42cb0302aa3252a39c04b28e5520e39287b0a90316340ca547f80960602a3ec66728f715ec2d0547980aa08ac06a5477809a0874a39547580a20072a39c57f02fd51c664c946f82aa294aa36c339056951ae551815516dd51a639387230b521b4aa1bc6d5286d519e3e58814a8cb21dc4075463972e51860aa8ab0a8bf2a840aa89eaa8bb05544f650378b1a437a6b0cd611b4a06b46a94faf89ba1c9a7c9c27904fa3ce26b0c1a9036e358210bc217206e083c7c942178416085c7d7545b813208840ec5459877e4312a2bc8430fa13b76a2b8edd05063c6aa2bc26d04d63b22a2ac62d0ef94c361c58451085932f6313845502cd32ee26784cd197532be2a593d7261a194a656ccaf195a114465e5453a8a609f41338f1ea8a73ca41388fb4994f116c22a845d194d32be2268457195d3fae2ed86109de33bc47a4827d1fd5514626a851f0d9a44e231dc63b072e10fa066c0cd2105513e1e0856900720e12a1bc4dd021e451ca1b849ea89b15942b6871ea89713342288534a89303b404b801ca88f1334a22c50d0a694c663989318a8870c9c0a7544188aa188ca1f8779094e12b429a92b3085550fe46a88d710be220421584a50a6950f626b8075021a0462a1dc4cd08ba2332a1cc5bd0e4950de37d8725023a50d601c856907820e0aa19c5e1286315c430a4b7b8b32165c5bd542f807a02b2a16c8f50b2e239aa15d42b1e4e3c1c0d28df0a85750ac0cd81af1bf550ae706819d1eb950a628f852121d1509e2b785730ed9509652e859913dd496e22b925a96c727e42cb89ee96bf2d8c2cb8b5e9bcb06b40d181b91bc93c4e7898f8303be3cd2789c1e103e63c4a996c5e7265939467288f3503ea3a1a728c1f903e639420f6c1ed1e6607a474241ed83da079c72754079f0239940ff8f1083d75094a038e5f03d63922a03c1f1280d50967448f3703d23e12a11d42303da07fc78a54239cd2079c72954218cea4302a0fc019001e02b2a0ec16b0db20a9aa0dc9b90b2e2612a0cc037282f15c40b95415a82650544c3845b12fd505622e84571329504e4d9898508a6267aa08c15515d5503e2ba8170a8030594a00540d8d665002a05cf3303ea3a12a04c1d11ef9501e1018f0ca80b179c2a84e779fc64edc73b540384461ee2850c51f0dae428489c5401a38e03ec4378823051d3d4e78b81e51ea5) (ReplayFast.packedGroup 6 0x11ac9b555e180824d72aefc53d0a7e1cf2aeec0ef04bd576e04f81dcabb30e546f153818a7e4e02818d0b10a093b060f98f549baf40c40a18ec096b32d646eb55d7839a07142c3906eabab0d5c1a883290f5d574e32f859916bd490e1de9242aba3132c8d055cfa1ba05eaae6c57102e9572e25b82b4ab3b12dcace82b6ab931a6439e55c78a7a152437053cfab724f3aadfc72d2b7d491619492449feb3fb43338ff4ab8b15ccae1c03f21d13b861328ee0ab831c0c3cb55bfaa3a4962adec4b30a0956ee29790b10126141439d81daab0f1a6cac355b98a7e152430855b786520d42980c52b260156d626584d1196156ce1ea844d0c5a50fc3bf55b18bc2075aad7c44d27c156ae17d95ab2b514b4e05e92d2ab5b1e941aa55ab82ca231c40f828eab5317fc17d8744ab4f569c19083231759569e62d831d17c556962368442ab473e2c0f98f18ab43190c0648442ab3f14b41c88de2ab3b062400e559b899e142c3599084ab3307447c55583ab062302ac9d58f05d20744ac95597863e2332ac7c72f2b1d56563569084aad355a47d15593906a0b42ac8c32124f5563e1749378a09f40647d081ef209d5636377932eab17113464055898722536a842c45706ce421429a55878aea1b82ac2c56d1fd620843085583a24e496260bc6ad0d5e305aac0c7312aff115c46653a38a7a4e8aabec6b3091555ee1969180aaf3074416855778aea1dcaabac321275955ce4578118aae3230c386556f85e21abc3a3556d8c4e4e4a975c74910e7138497545f58d5e17dc3a245f18bea17c4439556b8b5a16e48a64bffaad61abc3568bfeaad7301c3598c8eaad33ddc3848faaaacf076c29e8176aabb0d8423e84c2a84b55742268a5696c750942ce8b62aacb142c8b955638a5e11ec28f873320d1558646d815711e5557e26b8107023122f645e81ccaabb112c22b8a74aa4f03040c79526aab712c408c4f539ea607dc0ef8faaa0ab41540f28fa6aab314f42a185ceaaaf12c408d5555896e046aaa9c681276e0732aa8c46d26d5553e9f581710aea1daaaa6c4bb08fe097c15b551faa3e047aaa5c34d06963f7aaa4c34d068a0d2c7e85527872a016aa03c0812a4e501aaa3c7330c821e743c8519189964642aa2c4790a22213aaa1c8f10039446632f85972849206e88c83aa8a73043c9644069903614e2033c067000201a2386c70d094e1c4aaa0c8b1224e4f2a980c12b260154262659508a47f0ccc381923eaa7f245c00e411189a214441b386b3022154f606e8116aa771ccc19b8792aa73032493bc46b24ed54c6198814ea70703243288444a6fb14040a453618a224d5a925c517270548c604c937ca41313249b0511b899e492a7c9c4c9223532b6264920891371e8444d4b9b899a48c25accb591735329e6538cac87bb0a047c9435d86ba0f72a94c52f2a6150be1809528a53f142494f42cd8ae60b32a10c581284103361f380cca1af024ca17469d8d3a15242a286570d3e1e62269c2a321ad12662698498a7971cc418a92788f2b188c9e8877c8e031114221839927951bf638086fd229a44cc3ca4de388f6378a088c111090d46b6228838b085510ee282809b08750ee637791ad2201014e02983b9073954de15682a50d361b7aa9ac11f10d2465aa99c3d5261954c623e836109ba54be37b84c2aa5b0b7c9c1552b888e11daa8cc35f06c2151c2a084d32a3154a63d486cf0ed93e7e7cf81e1202554963d68356aa3f12dc15b494faa3e26642fd89c0928f54944a386ad129d549e2a385410b9e544c2e555258d661abc4d7552380fe173288ec6b72239548626385130d5a447688e848aaa3f17fc2fc8994aa3b23448908742aa3744848805519878e0f2404185caaa2f1ab482e5515861e0d52a88c6f70f463ebaa87c47129f154362a0854b1172184aa85c35f0a9a150426b849b2272043c37055098d5a3792657c5470dee1e8c65754d189ba4752a00c085280d411e8238665209144c6a7c8986a17b1bbc9d64f45a7e63ba41328ece9d6319542234caf995e1e4246ec6270c4624fa45cd5090a8e15040a090bd010201fc2e788dd1e8a1eac45c8eb1001e0d8c23e801b0032150419283510e9e0c043b081750266542a758d50d136522e6a8490bd01023d143d595170f3e01fc46e805d02aa23d447b88e711f61bbc45c82bf11c20c048bb835111e20c3c284950f287522e6377845d099e05548ba88b1117222ec893884b1102476c29a88ef09c2142c3bd913111d2050c46f846701923ac27a2c357001e42f403f854122f605d446e95090a8e02042e7801b0032050416b81332a223d14a8b94d102aa26e44a489a90d660afca0054d18a9a150437288f711c223c4359905c9e8b54242a6854122f642f403f85470102173c46e800f02ea006400d814102665444372811306be4b9ca68815511ee239c47088f111d21acc0b283671e8954461af836308fa147c26b91390ea6542e6b08504a17b003c00d950b259254448bd90bcaa235444a8595090a8e15043d5934b0b9154462a0950b25920734a8895152a3226cc11f8936aa33055446f823f11e9545ea0d8155285a23daa0dd41b13655456a858183039554463dd9194aa175424007854b0a9a151c2a088dd2a161eac8bd81752a26173c24b95112921544e23a94f8aa175444a8548dd9246055446e5511801e)))) (q (q (ReplayFast.packedGroup 6 0x4b2408b807525f21084305830902e654da97cc11700ea4b2405483092c66494c12b84f305520a9420b856d02e54b0eb4b8e1d9176132c28991752d123874526919b148611748b9924d258621f270ec3772d1222ec356848322ea1c1c8cd8a432c8e1b8c50d92f90b3a27b403f92c901ea493418683a905f63872b23d69925f328bc26586ad0a264be43fa88b310f61c2ca258a4707be591ab4cc47311ca16542ce89ed00fe01ec96492bd01d2073408280a9052e5672b23c4af2c8e1bbcafe8a52ac8f04ac05780c9028a0c7450252f98e5e144c89082e90e8d22ee8ba88bb19122dee0aa8a4891775a64383837725f222ec3db84d722ea47fc95e85d102aa30046498b7b05fa591ab4cc70706ee22ec8ba9689149a133c286969910fa221cb4d52f988e24be2b4dc4d723fe4af450d89ed0d5e33a2b4cc53522e6112452192f9a1ee043408792f891770ddc239870709ae45d48ff92bd287a22ec28d92f92d325a6cb4e8c0116de592c4599121234e30bab4ec15511755a6e357815518015a6645d9697a2ea599e0aa8c64917750f426b92bd23fe0ddc239870722ea5a2450d89ed0a1a1abc97c8a432c9622ec45952f989ae147423d90f706e6020497c8107079212f41b7906907c6599ab4ac8d10b4e44848bc45f599d222cc89085f4a40b0afc90256918716112c1d65621a9b602f4b10863b09820654acac33905710dde1bb91752b2a322463991752d22466c6325693814604fab48c4cb0d5a5a2428d917506ce121c88a88c72d1956561bb91752b2a5a3e0aa8a44ab2b45d48cd81550a1a133c5249595148556ae95e8b6e86ef45d48ff8377180231cc357968922ea135c95e8b6f2b5622cc890968da48230baad5c2bf0d5e592c63291f301ea56aa1bbd1ff22ea133c0aa850d148a286c3578377149a116c29a887b117744848d38a2e86ef239428684cf287a0ddc45d88810a6a112422b844d1486291c8e880810722536c0618493aabe00721bbc4d7257a27b415f943d0d5e239423d870d0e1e592c2ca86ef1486294c23a808123e614bc1e783cb2abe0e4c1b7837709264534834939e86d315bc2b69138800f0da4003568b8c3a4b6ab44d175149544262339108ad0f0c745e352a787aa4a9ab42c15514355a0e2cb859d16e15a062ce945c988b05545214c3f8a86184a61ccc3908ba11446224c399872115461f567f865256b2b3ec8d32cf7221c385567980fe03a2b25c2bf2c9559de2f09072aceb115c6315673a4b2219cae856718bf2408ab37c32906a959b6440944aacd717bc0fe94f2915f0bec457566985d21d22b33c47106e6106245ec0830b8a22f49bb566580ae130ab31c8c9110245ca9abc45926ad5986027801ca2eb58ec8ba565f80ea045ab2ec2df1471595e23980e8ac7758ec8ff815702a65974964965714fe445428986ad118e44d451c565dac76466c8ff834d02ae054c4fb8a3914fe296c28986ad0b3a55c489a565ba59201fc14e81c4a44b489420c407b80f6042c08b565988124b92b2bc0f52ba229fab2ac6ad2269594e239842097172e2c15a51af8e060ccc8d75651815e02c4073846d14e9128636e837b86f61282975c4e91065232e1ef8467083922be2fc874486f3020c074404786f222bc9e193d9008d215612089f88fdb1fb43f8885511964baa96dc44b25b5593e326961eaba3144cae8564d82ae2a32b25c59d0e1958eeb1d815702a62a34b2587070dc60bc435782bd06760c1c7ee564b89ae4af4b24c15702a6091c4fb5647860e407ab22c5132269590e26b92bcac83023c07452f989fe13c48a1837325f215b420b563f8c82587ab1ec0f523e538a624d8e29228958ee0a98157144958e623a8692a2eb055cb1c47138b2e13444438713095a45d2919c459246558e60a98a8ca49f11349274ce9857e33a2b1bc5990b2e2daa919c51106ce165c9195629ac524dd460f521f8e0a487a919c4d1246558d63ce91e4ac67465c08b5631810a4222b17c2b52c5b060c19c562b8a2e44d2b14c26126ea1acc67156278db21b1c2a756258dde04ac19087312bce49e446888d32316221c385827b04d20b3ab11c7bd0fad58863218442a467121c43585a7109622cc9194ce98b321c321f5c5eb07d5309630e961e982f33a460b8c2486df0d841b753578a22165c9ab8cad0b4e12b44599174a5571f543e44713910e212438992ab0755587e38183330f314d263818333269158760c181c4ac3712a442756198e061e42b0bc5c50d1958560ef8f3aac271cb43978c36ac2315942e4558f8a2e563ab07c7810096201ab06d60d17ba09345aa560d848209145c9560b8d5a1d1a376c6ed000d582611e8b54a35f1e4c8d78798ab271cbc28b9592ac0f1b5c8a256058736164a83dc46b20f5573eae787c6a38b0ccc8e25603889e02c4ab6560187aa216443884a9241557feaff8c2f0636316aaffc31306423262afec63f2b4957ee074843501bd57e618b8313175957de18e8bbea5fb14ec97e55f59fba0a0c7954edd9dba3c947d982711dc933a660b86b319d157ce2c681caabe315042a385c89d63151c1b0854b06c63ac2952c4cb254957be223867f088157b6187927aabd70ae415986ff04bd4e7e040939ea56b011495a51dd8b2e47721bfc38106fe431401c8569039957a6a13837eabcf1bbc398832123d557960208174abc7) (q (ReplayFast.packedGroup 6 0xddc16191772cce13442908eb50e0e292c524850920f229342cb845d22e621e443d887f10b2169c45091e106ca4abc7128467148e0e2c97286730c3a188c3138a53140a1cccb0f52e591ca02a406c801d00b608fc0c78a04a55f08fc502923383065a72712ca4b149a11741cf85d113da3fa40da8e24a0f33ad41bb82c3149645dc5248509022e03d4b3384d10a4218346128a530dde28bc19095750e62114493c8a4711a241e42d392aea45b4c0c24551dda132030402a95949d2b11546304cad87be489406b8440984b3874b5082a1022d209e18196a0904b047c08d807500d6041400e83e301524892161ceb5104a31cc41288271d6a0b0c6008a4b191203ec8e3812316f721bc3f88b7a916b0e5c2614827904e0ddc26b966709a24af475a8825116a2dbc64c82bf0b3a579c6174b7b85f24f9a413c37709ae599c1cf92bd1d6a209438194fb16de209c4b8c2491925209e39984d70a3e209a45ad1771801209675a968f116a2094b338eb52b362dea4b7c59d0e230afc38848b59d6a0b0cb4248259d6a5a3c2858eb52cce0ddc26b92bd0586209445a946f0dde115c4b782bf28b925be267853510fa221cb408710916b3ad4b42482589ae11ec297870329f6130c1c488b52d1e133c22b850b0a6a209443e48b58e66135c28f839f0b2e16745b888278f3a48b498548259092135c97946b18a1656ca2f8cc25177d0fde26785090d664d7c674438d88b6562a161ceb52cce0b0c1c68c730be20fdc75a807f16de1674035805d06ee45dc644897302821ac407a81051f26465c224844b18fe0f9cb1046b19d6a0ddc8bb8c8906ce01fc5b7859d00ba13440a0811b2aaa12d441283b50d622112412c9730892112c63f94db232e095c92982b5056e140419c822b088117c6b338eb5071a31cc1bb91771912292c16184d1192617c496480f526c22194358d1270d4b3264aff927b185d17c62cb87070f6a0e7c2e891dd07024b940858ea1026e3be21fbceb505860e3464c86ef2cce31cc1bb917719120d9c268811f022e426425a80f5020a042c9b0886510d6169c893884b11660fdc2f88b6f2d3a060c5df932f185d17c6268859d0e2206d41da43f792e611242258c7f2aa2536c5df801d0646030c45a877e871b599c75a968f06ee0e3475a815509a2142c22b853510fa212403f805d22ee29241b396a907690f5e39891ea871b0ddc8bb8eb5022e0554b5342c3acce0ddc75a946d149631cc8bb8c8906ce13441cf87070e060b0c964811716de017403a859d07020e3464985d108b2482481d813701ba3a521c6d3112d1631fc42e88492d210b0e3818c7322ee322428c897112de134413080f526c2219442c968b1926165c22c923324124d5c65686b10d4a0e34b5581970586209441388850be20f5c1fb56ab836a2dbab45c7330f3a4c443c8968b18fd51b60aa966706ee3ad48bb96a7022e0174aaa92c909a20e7ca368a4d2cb6165c52293e110fa21241da8367149151b639984d10f3a4c443c8861d148e11441c5946d07665aa62ce89eca8db1144422884910b221f496d946cad4f03d4522925d1491599e8cd9666ad47041408c5667ad463ad4b3356a58c46291ab51ceb52336290ab50c7330f3a44928f7c7330f3a38748f78790ad3f028c216563588924942988c7332c694a2e83480ac8b671484238808322860dcc36283cb0b664a2c98846fd8dfa1e4ab46c3df274d596e22e845b18bd59468c582d0ac931144640562d88ae2eda874c56f21d151b694f8c70a707547c0e280ef0082044a994c36713253ad60a9834d2c92055c9c18eb526522a242cb84d12d194ca6544923f23cb0914507514b80860b3275ad64906ee050475a82bd00fe4b240ab8a25229601fc96492bd096e5a748f2962d2a91452e399879d2a960a7415082932ac207348a587030b724ca28f2d2bd096e4b24149962f2cb546260e581c50b7205da84cc4b7023d3ad60ab964900fe4e0c26892bd259212dc26b946d1d6a28e45128a7f23122a3a75ac37727061344b24807f25924af425b946d09ae055c0a087330f3a48fcaa591e5144a29fc50786b32ca23fe475a87671c4e426415b818901a951b60ab81412d3e5a342ca81cb039a060c14b946cad3f48fc11e8a0ead3b072c8b581c4ad3720dc4075699821658cab4bc31306362902b46ca8f2bce28e28f5c6ef23d55a26ab180e0ac8f01040b75527a51241b43b9404789b604340235383a3364c02216c0df01d202bc224842ca3131bbc9e5918923214c060a9815714b54be63ce86410c1a11cc34752c38b8a1ed28e1c1a128e546ce1c89382a34301bca9351758d8a593a36dc6db236538763ce8733238520e60648643107122ee425887e86ef45d41bb949f192d0dde8ba92c32c8e324c70e88bb0d5a466c63292f918020ddc224968d0996144c46488c7239249b496091a0a5f3132c244872f185d0dde1bb91752586591c64988bb0d5a38748cd8c650b2e25cc38387b70996144c23c8c2f24822304464930123920f4c8d0848701ea0d9496492f90ba204dc750564782aa3872961d17506ee22ec70e815523364b0c23981230d5a144cb238c0101f6471c17e886f0b4e1fc4459813f2c96028cb3c8b6eac8f0ddc8ba88bb1c3a05544b9847309961ab4289848308f21c1c61792411182232498091c907a6468424380f506ca) (ReplayFast.packedGroup 6 0x394c0fc8f36ad7f43c498256bd8bd2075ab5dd4af0d154ba6293850b25d13c067808ff904fa3d5a99dc31926755ae63818798ad6f10bc0b384ad250d5ad632191b0ad67286c6008155159d2266006800b1132076ab58c3a706d93b967728ee9050a3b228dcd1b9025e54d2b57c6f70f424b62b56c5130d6e4474889c4a722254b9697282a8acf7421c03e915eac9f143426786ef24b22334adf88d30cd659ea624d14d2c9d16ee2dd85af2299210642083210626321a420cc2b06363122355c5610d562102b55c7a722555aa62868fe091471b4426a88a2aadb113cab65363898e4d8a7f4c4c71fd156d626795b4a6c313249b056a7825e0522aedc5eb2bb54bfe26892fea5db13449765163a606458a20dc50908351af601686bca4db1324936530b8a3e4c2a44fc7a7113d49862259260a4471e84911552d8a2e54b2b47c3e10bd95a0626a9680ad170a64b42c69b0dcd4a8e1c484ad2546111ab40c7a90d9a459ab34c5b50e49599ea278039070a15cc39256498d0e1a04210464f8c9e111ab17c61d2361546ea8d944aac4307f472455ff8d6e22baa8dd51b10f5579e3118b6ca0cb15ac83255b38bc2184aacac4d32bc21dca1bdd0d506f605daac4c72d0e9155f63519100aaa319448d8516f8ad606fc8b747958efe12b43ca54d98e5a1df28eec39708813a5674a91dd18cd3a5622e8e94a8df17e43a4546d89aa451a43ac5c107951ad635386b510e951761919454a6bf16d4390517d899e45f27a5c1f31e954d5eaac868ca36711ac8d94fe79fce0e9c7f9534188d65622993c5b7264d48e61b39238a65714348d453278b56153a991c0af26194c7e1f180a0a60711f499352f38a1a1d22972d32305494b5681181e51f114abe2a0854d0dc9494e2869100a46718fc3db51b181924666233918987be110a8c1c451177545f6284957ca12742043a44fe98a12121a7f0c72f0bf259a20c2c18500b53f1e15e917c9d6714b48d8437d86fa126a73cc3df2655389641d8890904b1ab4385446387be118c9784233a46208ca352c70306521e5a232c3df08ca4c7a1bbc46524a10b36236931e85870e4441c413b8b560f2a08ac70706ee3ad416185212cce0e7c08a82cd00fe1a944b98c0116de167415f88251496389403f886d07c630942e88e7902760c0c7eb4e2599122e6e35991c723321c32412c07f16de0afc2ce897300ba02a406e80d71496465c17c8165281a322426b8107228e126c351836508062e6c1c4838b104922ee45d91da8d4b1a9471282cd00fe0454b33839f06ee0b0c75a8eb329b21174b428155231227b2759c0750a4211cc3068c25084213fc1c2857306061dca712c11506ee0b0c75a8e251f8e5a140aa8eb52cce0b3403f9683073e1c1c2e882c313da293415f845d1fe63fa43da846701b6291c759814301623f841998a049f8f11cc612934107c621b2712c0a902aa23944364c258a42460a352c2cd00fe0454b33839f05863ad438380dd0d4a1744b4181551c492e6e268870d21260ec2352c2cd00fe1a924b8c1651ea10b366128eb5058604545cd8c0124663224359966712e2324c2cb84d1073e0ddc29092c901ea292c0918515238e48b4432886b10de169c25686ef10b222843f888b319321c3491f8bbf24a64abc021838502260b342b4857701de3d3c1328fc6a55f4abc8a08c7ea55f114c3138672a4a7028c17c813ea467135c95e8c259d6a2e6c4b88c25192525c675a82c3022a2e6c600966706ee050485d8c890d6648ccb25897116dd48ce75a8c89022a300445985a7238e292a656c46725a92e6e5cd8cad022a599c75a92bd2592135c07a8155149a286c524845d2235477622e9648a3132924359929f220a592a5cdceb52cce32b408a815513da42ec5268a1b1492117415f86b3253e44145cd4e25815627b45268a1b02de11740b28f46995b1a94161814106ee04544b8c4732cf202ac95e92c9104e12dc26b9189022603bcb1746a582aa0ddc16181152cce134475a8827143627b4529859d2c4a28ba2f8c2e7185d04561bb82c32cce0e7c75a81410be201fc352897316de04544b84c2584922dba412c44118fd04568bb852108e618346128825015212dc08a919723de095c92982b7056a140419c8417045a513c34646a582aa1a92612c075244a0d8c28083e3104a465c08a92528d4b17c403f807500ba0ddc16191772cce13441cf85211d6a29244f685090b3a1a94526845d22e621f442491db0766291c1c4846719591a9675a837722ee0b0c524850911ca17c403a966709a20e7c2908473104a12d425b811523de294c37786a5244a14041f192532c651a9647280a901ae58cc9298a2f0a0255d42208451148d17c61bb966705863ad408f9099022e12d4082810b1c4a1a946128c930be24774957823f24662efa957ceb5192625cc5b78243177e4eec06f51dd92e602a406c801d00b608fc0c78bbe8be303a46498973022e042c08280f5023e12cc2588141014602a400e85f123ba039a2f8d17719121454091852102821ccc617813305ce141409f83d307be1f9c63f885908a60e2c11f85f1085530960aa8e248d4b389409181170216041408f84b506ee0b0c75a814108e630949a09657015200748ee805b031e055464c8bbf064630bc35282e70e62074483cd65111a1389608b810b020a03d484c811f096a))) (q (ReplayFast.packedGroup 6 0x122abdacee51bf15ece238841ca6371bdc35d931b0f25225e37b88971f5d5ec6281814aa84f101c98451c1a8a21b3428f942723815ebe23a91caaf5b186434557ab8032006c0999302af53503c9ed816ea783147c39993c0af4f159433a8612af4b01241d3806327321692921c4092485388601f8e20af4715a495057a189ae44e20c0c04b0afa069c0c0579f8a5e1ed2bcec039261153ae2a48618891f1eec14f979b0dce53ac24793d8af370a7c86a579980fe41d2bc9d79314e15e5e03d801caf2b42cc24f579382b2333aabcc2db2af14b363cd92ccaf230e2c92f5777aeee4d82bc7c7ad06a94f6e02293daaf1b0ad434e825eaf174aa42819296af130314a984ddd8df613748f38ddd0e455e1e38182b8ad3f0e2c1ea969f20fd5e1603f80dea4bf18b492f57838e621df2b88d711253d5e0626784512f024c3442c885f10f2235429a84e124f15e0626786ef09ca137c466577f8dde5deabbec73525114de628d82ff26f15deea25862d10f221648939287a50e46b2bbcc31f2e415dde432885925b5475626a86d523a95dd636a946caee704248a257718a3e1412bb7c4dd23713e4e39096c90b2a3e4a8d5d1ab027d5db626e9534aed700dc08b5769863e5d9e4689765a3165c82bb1d3650b991ac618c86b0a23b144c264911cae37142c226971aaec31404279847106ea02ac20c575f863e18b43988430abcb15d4af256b189860eec08f54658aae5ac2821c17f28ca167a718ce3120b60e9c8214f978dde1dfa700cf97074e3802344c8970d115d7619b80d32e121e62badc2bd0dde5d6635992a4aeaf144c356918ca97f43eca5f8724aeab1e949a4563b8e7e58eab42c6fb09ba479c39185672d095d4e0829116aea3032c11293a09f27555484c80f500ba3e4a79fd0b10bc23cfaba7c3012e971ea41ab4fcb84ca3f2a4a6d74b12995d3635b8cc2ae935d2c56e494dae922b7a4a3c94712995d2eba58b4b0d6e2cdaba5c6af0d662ce2ba4c6ad15ad263e297898e987f14ec61f574797fe328464686b7180925364d6894d0d6e2712611c6ad0d5e2b5a60bcc1719fa308c35b8ce6ae8b103430b5743ad7a1ee43c84e2d8b9a172c37d8e2c9e1b4dcc79b81e51e195d060639442a41f1ab4920920f2ba15cfe0988148ae7b1bbcb3e9590abeb40a4384901e9dcb06bc0d28f0491073b9444195f4850b0a1478d426f84de3eda7d9cfb304d209fc78e4fb39e4a09cc7d946358c6a4bc2b9dcfaf0ace5342b9cc2130c615cde42c9127241612b43bc57358dde4412b99c6fb056951be28d82ff28dd44f63d4913cae63445c83a803502255cbe29d85870dce1c923fbc38b0fed5cb618f971f105e4cbab95d6e322e55b9e197814b2dce053ab94c4cd08ae563cb93d08127c15c961938350ae470c941aa572182520b9cabc571f8e5e0ba4abc571d8e5e0bac09482cea5271cb4949571b8c5a0f54a1f9454ae3343b4b8bc50325515baeb75814eae2b01640ca4897912e1ce4a1557138e5e4bec3a35711ad9621e2ae1c76f0e421c8c2c191fa80e701cc84354238c16153a7dec5650e410f5e18f83d6907f11349f092e910f10c1639983048d771bdc3cb43e98442161c86f40a187d217b428180a08cc715a41c24101890a040441f86ba88bf198c213845e9e43184c141c5430b9909b62b495c284d709b41418fbd050a09ac771426da84609b479c82751e3909b613682871e41508e7638ecb04de3b3a7dec2831dbe09cc777428385120a0c1388fbc83d707aca11820503de390a12ac69504a95c3e0058172ae1b066c0ae570bad725c26281814cae0718fc8c39316addb15a42e7569989b60dbc00e8073079149ce0218418924b2e54b768aaf124a49cc5b9492590d224949c7912f28860c9cb81812f2d32481a8c0c32f23015b46063846d2da15c1e43c9705a24e4c623cad12710b2188cb6581430f294d0e9a1813eae070c9c0a5812f2dc257ac25b90df056a151412f527382b227ea87bc0bf02910dce04084db0a3a0dcc87b8471008e0f24083836f015249cab80c0eb01f95bfe70f83a7201d15ce2b992a0a0bf199c336905eaa03540443756fd81da04cab7dc5090a16143c53353f9a7f22bc2b7ccb4702aa2a4ab7bc15516915bd60aa8b36ade705545a556f182aa2452b77c15512254d4626793508beb0bf42fa56edadda27ea2fac6af0be95bb60aa8b94ac13091cb0454578aae0e9c033945706d95baeb70814aa20b133c2cb9173220a1c2ab74c8c911024a7a8a7c7a30dee453ab73d14f096e5b82b72c455253e5b8e43d91212d515b8608f811b009e00d4a2456df806e5b762b58174adb702640ea55d3a59201fc3dd81c4981b120423d811296bf574c5af859d18195b5eb6b8116adb34b2403f96d78f760732b6ad555056955ce26b810d2ae55b4e9039197015603a2b68c8690292039c0979196ad9f1ccc3ce90ecabcb0a8caf256cd80925b060108062ac43155c3c0836d107620228dad6c12c413f7626b91b48bd317a40ed4fb79fba3c847de82771f6d3f76b668f3904ca3f72b66c26304d63caab65c859224e5ada1a9c32706a54d7e84092408deb1be437a854f220e4d7ab64c4dd0e4553ae37394eb0dc15b1e148889904be005cab356c5809a08440bf56c39e4e068c7814ec99d9209d479556c183ee07cc0fa8e88ac435b040fd9620ad83) (q (ReplayFast.packedGroup 6 0x19ce4b98673129e25e4370887f1c6250048df92e89c63114471852e992f225f43778731099e233418f92e890ff253c33986e110fe4c0c9f9c54b0a8e5e2432b978aa60750044bc487f9b4221fc718d40712c521fe4bc84512d9e25ec286944710f644848d4894311ca47fc92086ad12d919ce4a789790dc225cc339835f26ee258c22884cf022a241c718887910fe449c4be93f325d35e244964e31a37e14d243fc115120e11f41b0898f2d9e4b2426b88e512f603d4907896c8ce7253c4bc94010ce61b844a7897312ea1154981887f12f519ce370894f0ce6152c4bc897512e6133c03f835f0a8e25f432992e90c4657c47188962a60725d44bc9203899e1434450d6e30a6921fe370894f0ce601fc08f84b7245e54ec9eb467392e625d422a89792406133c03f835f2f3e1ed43db8733023e135c26d896d12c6142494f838b10f221ec43e887f10b21fa442488a10756537c29093030242500447292c901ea0b9c09f80a301be19cc06286271259500608a8906a7e71cc4377862d0ef14f8639997aaa5d31b844a7865f12e611542a589790a8e25f432987b50e62188c940905111ae11c444093e112c94abe19a970aa4031d1c8909200a40716542cb940112c546fe28788e4a1ff0cd40a74f0f866a5c248764ec9898e4212725c8b9122109c613893f304d209cc76441ebaa0a07aa657d8071e1e078c72542859f6e32bc1428fb2995f3edc13d8fb2934f1eb496c49a38f461aea4a7c4dd1346269c4a78caf2f3243fc47a980f2ddd43fe2a389569dc705544844caf9346269c4a785471366267ebcc89578f5a137437d91172f9e5f448b3494f8dc2253c43c899f08aa32bc94f8956933f267c7714caf933e253c43c865f1346269c8b9919b195d3d160aa890b122e3736175924a995f32bc4c6499f929e21e42a585470cbe1b8426e87770c46194c4cf8455253e255c8b9980f233624240aa88e692af14342878956933f197c26e85470a8253a495e919b124617344c2859b1b99253e26e86e1224e253ca9489bd12d60c84c078910929f1b844d189a71e8a253c286899e9e8b449c2a6801b0e6225ac311830f0ef21bac88b82b504be0a4c1a8494f8cbe1b844d189a7129e543c657898d289621ec8908f450f523f844e44f458cbe13742a392bd1bb932be2a385410f465344a888caf0b9a1ccc964835705420c2a4a7c65f0dc2268c4d38f45129e266c3d190ff22ab0c2c1ab4dd5825604a446d499b88aa266c4e48f2b11f604a417592e92496128cb93494f8dc2268c4d3865f1e8a253c3d1899b13623cac47d847902524ba24a7c5410a96197c4d189a71e8a18444a78dd529d13d161af800f0a96151c2a094510f521854a1797f52592555408b91551f5d269e4b988e509ba0554c0789069347268cc0894e3134d3cae398872f13913b8ea9489bc934f24444d1d8111345269618a896a9347055c0ac88da934353e44c6499f8a1e14244ab499d82b2550a4b5c7310c461df24abc35f001e006c00c80152a86514447c4945866a46fa490c15911e11b86370899e921b4484b2248ef8daa24ca370c6e112d6056447746e1933e1b844a28921134a0c0447781552e4a2432499c4d72fb924864cf980d13461b844a2895723fe267449089a706525e1c477920f02aa03d4486938f25925f7a490c8ef301a268c0aa9285121a0c7c9c789328dc3255c2a6801b04c2097c771899d0a9a60342a0826112421b842a585471172243419384d7257a4e3ca4882b292430d7c490851f2f412486c0689a3133e133c4d282e50d5e4cac28688c9118e2204443853513420afc490950b269614744c049a1b01a268c9018ff90e1a269c3d2867113413b8e00d854d04c2097c7714271a7e63d1413382711e553b8ec06826109064abc4d186b3001e006c2a088ef022603ec7718ee904ca05dc76756df83865b7ac06c99f301a604629894e8b01f1becc07580db01a2432c07c5312ab960360aa88eeb01713ec27a84c2a3fb13348fe5809815601e4074580783ea077c73058058bc2516ac01c155169d60060aa8b06afff05545a657fd97c60c4462d57fb8a3e44e2bfcc041053a05bab45c5752d155fde1489566add31434b74931c904b13242cb88249cbb391c0ef8e5ca50b49643569284a38347041af9450a38313548e041f1ae3a0b443a48251055203d40f8813eafeb006c08957f390da2f5abf8c92f08a224ca773d4531dcd5fbe2908eb2afdb1eacbe243538f560d4a99fd44b07164cfabf5c45d253d5c4622a86232e215fa62e18692afcf05242809148afcb235442f92daa7a30e2c229862327a24a02bbec6c72ef94b5e37d92d6afc7140420b57e1801605dabefd443206e5e2abeec10f093d5f6e19b938caeeb043cbba561b8e5a1bbc22783d5252a188cb0d9184a6ff4dfc92557d99182492abebc0f5241d586eb0d88d0ad7f0cd4ae053d9a7b24352873d0e72d7d206e264836708960e2c40d539789024e5abeac0ab0cc54d1e290934683a7074c11a57d38a265edabe8ce27056d5f3e08f9723219d5f3637c85a90e4d5f2e19290ceaf930a7ca0757c786560d5240cc73510324e02be2c32706a95f0e2a2870504be0ad21a9c30106a55f0628f84d50d9a033abdfc01d017e037aa32c02728c95ef61809194af770ca415c45bb8dee13642dd8726af7306b47ae57b78992) (ReplayFast.packedGroup 6 0x3e610b82c900be055448980f7865e5e1cbc5814f045e4f5a02fc217129e1b8429389b311e604a449389bb0e5e146c1758931137a24d4310861f0c4e24dc8df89a908f2132c356920f248203dc07c88c11192231c438884d2392221c1ed8425090e132c46c835908fa0d844c7923f09b6248ca0d898523b61c2c1b5805f0dd924d6479892713760bac28d872f0252085c4d9894f0dc2149c49a89a9085a264c22796012fb124d6479892713760bac28d8129042e26cc4a786e108f2132c356920f2172490407a899311922134a87941b2826261495f91da926326ec29392952c3623444c99121085a1d1c497c6ad1351249e10b89b305921b841af892f137a249c398928d1352234c26b91770a3e221c89c89490d4633a495e8922925f26cc370854b0032151c00a879f230255ec4888657126e035431380b11d85249e479851508f204a42a5821713660b244a786e10a4e151c32989bd0e62188c94688d10b4e213c8e383d51292264c180950f2be2506c173901c923f44443a44909a3024f8247fc6ef1241085e16486e12a26247c267821711ce0e2c228967f11f61bbc47f88df121255d49c788da9213142c28688e92a0e23e247fc6ef0e62248431684df2309085e48f82c90dc259fc10b88ff0dde53ba47fd513124e143ca89832506a20d5416b87ab1e5605544848917289621ec890932b0e8e23fc35691ff121d249ea77850f02aa2424bbd88fc842f1b844a782c9123e59fca89854b0a9a00642a38541271e077432e8327233a0d543d5950b0dbe085c49397f1125e24d449e94470d5a4d7a493c31f0c5a07447c84217927e22c410b4921899e1cc4acb491f8dc2253c16488f3123e24442a580190a8e00544908329064a26f40ee80d5126e1974058862d03a23ab2490d5ad06aa26f43d586ef064226ec942934513521abc8ff8948923f4e3c49b8327233a0d54ad687ab137a26eca85831f250a26a248ec32f0295243645c82c8916326c435689c890ff3e040f98f108ce71ab490043ab89b64af4a0342c9a33619cc4a7887f0ce60b2448683ab0a3e0d7c26b917722721a8c48e84cf1162247c0ac942c923f1c3438582bd0dde46fc4a848b19162449c9e58159237e23ea48ec3ab129e0b24af8941b237e251a1d5c2c91242505423b8673124e56d44a795f106be0eac4c389b3135626542848367210a40ec3848fe487570b24490941508ee19cc4868927129e57c437089810e66247430e862707560d7c2cb903b123e0d9cb0f8934923f587c498491d929e505423b95b52be21b841af891d0b2e40ec82493d712fe260c91f824d123d260e9ef92b325b525fe99489a8923b505423b8985130625fc94f887910b22474370854b0a8e24bc32b83112c0640b419a8908923b093491f891c9303505423b86e106be152c2a386530f6a414481e862329b924863398981124226a24c0c673075619cc16489272b6a1b844c088f30a12114429a8879133a449c9e593f311f52676ab086729303243429086730592253caf881592836251c297873327e65eaa4a3c54b0a8e26cc37089bd0ca61ed4311905a924f253c43f490d929e19cc43f854d0a82253c33982c90f6e260436f95f1121a506c4dd9517135124362a685410dc2253c33982c90f6e260448686df2be20d7c22a899d131626bc2cb929f207e417443e8485128e212477c91fd124e407c16e88f8924f01741af829d1fce0b040e68926933b1b844a7867305921edc4c0890d08aa56d4007801b00320054286853510f6448489a86ad133924364c389bf136627044d58451253e1ab4486887a9303253c370835f1302261c4df89b313821144397850d288e21ec89091352ade252e3518933129526064a786e1130226e44c489c508aa5b8ca234981929e2604216894f2be211dca0a904b02b2506a4c0c94f2be247b428e88f3285a260423b904aa3db253ca8550b98e5e149c1ea937e9d6b03140a442c98ce60b241d5c8e702b22612164c673075605641d582c90dc219cc4a788f72ac21334ad78879224e4f2c47d885925b61874a9980af255d0b26370894f0ce60b241d54dd59f16079481242c988a20d7c2a5801921724ba4a83847303b60c240ac88f90e5e0b7c2868eb520323e046ea87b105920cdc7fe50b988a247b485c92e982b223a285cc54b003207742a685470a82541c239893d11f20c2416e90b8a3db152c00c81dd0e7e0b7c0ac88e908e6237c18490b983a23e021d5c673129e26e41d589932a0e11cc4dd88f30e5e0b7c09490b9118220b48f68937242f0c44abc51ed88e6541c4dd88f305be42e42a5801903b647b285cc51b0e5e0d7c1b192410e921ab42f790b9135147b64609127279626f40a9864112220cdc06282369d6b149c80c90071b5e3e043d881e303ca190474290130e92405434088c1202221c41d384290006035c75c442d8a3a542a1d5c94f0dc219cc4dc84d1085a248c160859d1d6a24441d592db0c3a5e2c8f689bc875726e42ce844b09a20e2c42e885f109223541d593cb06ce26f490b96cf2a1626a28dfc47d06c2135c4c7442d93723ad448888f305ba04a403f842d237e216c46892db27961874bc589bca37f1fa442891be885b01fc1ea838b014604dc216885b0b4e4d8485d89a8a37f1464225813f20fe03d41b3811909ae26a2718c157122921fe4dc815911ed))))) (q (q (q (ReplayFast.packedGroup 6 0x101c2be8d931b1e1c24336859ea07700ac0cd8fb780960182032c5a31a3600ac0cd80650cd700e40218d051a7e012c7db40659b16201443b88030f9e13e423d84ed00ca36342be866b073e48941c0466b8ce21682032c47b289e198c682839f00c9168e402887710061f3c0cd847b007e168c6c5866b1b1a513c3318d05073e0094032c04b00c9168e01f847b248610246c695c5070215f46c9839f0e12168a335c47b070e363c01f857d0cd616842cf839f0e124b746c9503788f640dcb8680310056362468d838703ee363a81bc47b0ac6157c6c48d8f070e3f9e0fa8d1a9fcb00cc23e8481011e59827e5c4b12b793ede0ce802504fa52e4b864fa58afe51dc318d69b0c613e4640687dd01693d760f08e889e8b07ec0f28e5f0f7638e2795d4b710193c46b3594f303c63dda729ce5303ea07f40f18f149ca7390c72981df1cd1390e0f281f71c853c1e0fa81fd1ac53c0e13f8fca9ddf5e4c63d4e5d8a7614f432a488389b6021489143dd89821e3c21f42858a5a12e421c850484f7220c13d83dd1d9609fc777426f84de3ecc7db426f84de0a1213dc88307ba09dc13d8ece926f39740fa81e31e1524b628684cf26ce4a0a47ed1272505237e49b88fd125a056446f48fd9e0623f449b815511bd3c0eba0805e9dc7009cb104ec9804e515a761c72d2c9d263622c898c9d63541c8f74ead8042526a6fdc7a72381206e23898088a23144440d418580e206126fbc7032e85272637b973a9383142c76449b1890255324d5c8992fed26862ed97a68c6b0f9431a4899852222621f5ceb100bd027e04f83ea91471474451499da9e2017a4cdd4f500bd266611090df0a86516a4cac5212a4d26362659238904f489c413498b899648b2293c5272c01262626b930a86f714741bd496f89a225ba4c3c5132639261604193cc930701b48cf4981956a05545d0497f8b0e0704be5495f83220ae24aad43d240d25460aa8c20929f5f24bca494b89ba1eda4a3c03f070e104c9e39308927f08bc81b493d852a03c4857493ba1d6422a1bec51d06f924e606296da926b3ca40fe8e46926324c449a81b7036a37ea49ac9311bee06e47ae4931833e06840d18e0c925f24bc0cc819f2d8524be49781a92f7124be78181b71e0d24ae04c814e8f7f05c40b7853d0f7d249eb6d81d502620532491c6af2e99245eaac868a921b01f408c4909873e0e7246ecb3316821ab459f48d9960a2bf43568b02909b0c6494946ed8ca20cdc069975d029a130492a46e1898e1222310c86d022503de49789ba80bf017c07b862112b503de02f80f712b5085e1a683451fc503de37682170e0e017c42680f70dc20eac4aa40f78a62085c02f86eb0dde55744b0938b0f4a03da370c05f271e24ac10b86e111c6114426787070a1e14d4bbd887910f6258442c85a722420cbc8c0814b029e257c27980af2a164c344ac88b189ca45e2450d1390546126a426c05f109a254a1fcc62d06321dfa164c2c9122104d696d885b10a214641ea852706ce5ddcaa2813507f1085e10b805f12b521360ac88e28e17113428584a7095a14d4959920a8ddb017c480462182aa238a30fc50b07aa50fcb9b877910f2129c29a43db8a160f543969440842f0f6c10b44a38c464a1a1edc05f11c61374c07815512010b2646d8159120d085e4ae805f929e017c1ed89bf13720b2410b84a3122a46044e387310dc24e3c47b893b0a1e4c6418f971b11ae265c440950f28962622251c90d042d0f6e10b82c911720b2410b87ab00be253cbe28914842f253c02f82c90dc223dc10b89bf13720f6ca8584f302aa44bc48a43db938a0f6c175851b02521cbc1af8363135a11e4263929f107e21e443d8997105a44843a485ef02aa24549c784731276105cb8f84f3061e052a1edc4512a26262210bc94f00be271447b82eb0a3604a43708217085a26e44cb924b21722324251888127bd085e4a7805f11ee1b844dc89c50a3626b426380f988aa228202fc0f900be1b84164821711ea0f6c47c845524050f6e22a84cf07b621e429a850709c2137c45c842511b623ec311928d11aa217c0b380af28850f6e893835911f646041b5c8b911b503e6370805f01f2143c26784550a6a21e4893835910f644844a7836b07b627244cd9241085a22c21edc36b00be1b8416480f907b6143c26784550a6a21ec890887910b2152c2a685470a823d149c7832f029e02bc7f089992ada24f21edc50f099e115429a887b224221e442c854b0a9a151c2a0950f02aa3f844c5891707164e3c197893d029e189c95c436ba3360dac37082c9042e017c07c850f099e115429a8879224e0d6423b8521084a0f6c4c644258a5e24221edc05f0dc2143c1648217099e03e422a85350b2e0e2c4a795f110f2449c1ac88590a96151c32983db271e53ba1edc54b0032077446e893f085e08347d2436b85921b8410b805f01f2143c26784550a6a21e48938359129e152c2a394f92be20dac2cb904b0f3e0554329891920924e3c46e436ba9f226848c08ee286b31cc494640f980be143c37082c9042e133c07c835911ae220429a944b089244c21acc155122646044e186ef2ebe0daa07cc2170dc20b2402f81551226253c4e08359132a03e44e189c1085a26ac942831f06d74e3c49c43598e5e04a4267835f2b5e20fc43d8479224226ac995894b2481) (q (ReplayFast.packedGroup 6 0x71c6ad8d671abe199c69c847b0ada35a42428b8f0c162e0c05289f48d7b071c6ad8d671abe199c2f084f908fe11f423d84b91332111c69881910a9e15b46b48485171e2e1c2138d5d0d0a35aa2aac5e10c32094e3af8d6a838f17846b384f908fe11f425c84bb0ade153c2c98999088e34c410c8191133234c423d90c716a643a421384071ab9061e00281e300ca3c1c014c1c72b6100162bd81e300ca12e425d8253000a00a40b1882b1f6e164a014c187000a094c034857b03c6019425c84bb03f2058c8598d411b7236cc2b8882b1b5a00a433381730b2600dc4cc8d0b2f4a34d20c3c00503c601940c390e502c5061e002816302d61c1c002847f08f6061c36f875703f236fa0c3c00504a607e46d98d9d0e1236ea002c2530af6078c03284b909760a7c0fe80050aaa1784415818721c9155635e8dca800b07f42588253053e12ec39281e300ca01a423d800521662e4487280eb9a86374c2428dc2800b07f414f847f03c60194b6382530af609844028dcb1a8637446cc8dd31b4e03ac2aa8005111e1dd412a480584a612ec0f180650af612e42f0882b030f164c0c381d68d7b374c3848da684a752f4aad416383f22d92034c069033e07f46d38069034206640cf81971aa25064683406984a6065c0f1806508fe34f4402816303f207f48598d7700d235f46bc96c70bc215c46b886bd1ae520161298d47035235ca129c1e300ca201412985871e0e200e23f847d10050fce1f683f307ea35746b186830bc2429a129c8051116094c6af488b835206b46d1480583c60194402882b03f2222c0c2821f114a2d960fe8db4914b11fc25d96c70569222e0f18065100a20ac44581fd1a25222e0f18065100a20ac0da888583fa369a415c47f08fa17842b8854e900b161c40281b50372368a402c587100a34440db8d06900b14ec0cb94ba900717848e9480183461f8a373c58d04460654008865a8af7078c2bd80648d2b07d40fc8d548af712ec3dc8223044e0ae2015c02b005234e2129c1b71aa100162bd81b70e1200120c2c1bd219d05f60c2801c820315fc0be40699aee35fc14f8d4680cb01946a587fd297a01946a580690ffa1a546c988011b12363423d84bb0962360c39281b70e120404373829d1a7e121403f8b90820301946a581011a3615c412946e780ca352c3fe803702ed1a5623f847b097612c42ba829f0dce1b943ad8726820304040328d4b0ffa00dc034979b1b2620046c48d8d08f612ec25881031a7e360c392848505021c2460c410180ca352c3fe803700d25e6c6c98d8d100236242ab8261053a0a446c18d3f1b021c240178695020203741d08d8a900311ec0328d4b0e5342fc35cc7fd0aee158601b808302e50f161fa8ec884a707f46c7416188fe120412f406980ca352c40095570546364c14b8d810d2a360c5b282611b0a11ec7f3819700d2094c1c38d890ac20ba40b08fe5297a06f46998d8d1ade1f8c384880911161ae20b0c1611fce01a46c282e700ca352c40095571b060a8c6c98b651a0a1ca46c688050e120f1452f472980ca352c40095571fce0d1e25d916a858b1034a1841619b0a3f9c03482e900ca352c40095570546364c5b2847b04a60e1c6c4856106b60a5c6c0869502c2098423f847d097612c43838725256e1ae40df82c50baa22946b78d910afe2212129c8031b0901a603480651a962004aab84bb22d6065c6c280651a962004aab8d83068e0a8c6c982971b021a541308d8d0aaa1c2435c872910560b1a034c0651a962004aab8d830546364c6c284bb09620bfc0348d8d0e4a1c2451e406980ca352c40095570546364c5b2847b1b0a1d046c783871b1215841ad8571295a365439f82971b021a540b08261037e0b143408d6f1b22184c129857f0baa01a27f3c0651a962d946c294ad10053ede25881bd02393b8e86e855e96cb36140fc8d1a900311fc240825f00ca352c25d82b710023414409c037037a05ba402c47b097212c41e683cf08124ad2401c1fb1b1d200602e87fd8962047a3f1c57d2d8919ae2b286830b99157e10991c2858b1604162406580ca360a1e2c47b0cd50efe1d38ee280cb01940f98d84858b11fc23e8565261d01967f384b1023e01946b7847d00a20d340d4855f077e11fc23d81f71b1e0e1c6c480310ac6057440087ff1052204c3f185870382159416281950a9e0f1410385db1b16093c3348d908fc70d346c69557058e0a843848d92858b161c0e08565058a173a335c39f074e0ea46c496591b15168e02480628abf157caab459f8e122d922afc47b096212040898035023d0efe23f826104fa099469f95dd1b01040e01d8c0c80cb05e40328261136101960cd847b206e200c3e780650ac6157c2ac8d891b1e36341c3944f1a3634140158fb680cb040c68d903700ca362401888030f9e1ff486e819b077e3414025817b0b3e0844699459f9a0a362406c80630746362a1dfc59f02f601341df459f84220efe7f28d32820740dc0328d89006220043f183bf03fe36140818d930b3e36042d18d3f026e5c022d1c03505423032162c7070589040e6c281790976040c69f82b708fe1204149825e820704dc24281028b3f11fc240829504bd0efe81b80651b1200c440187cf03363edc682406590061f3c2d18d1b0cd6201443b819b08f6019481d8d05289e0efc9378d8d25ba) (ReplayFast.packedGroup 6 0x15c4a187a3183a306c281891d15b21e0c3c2881f0aaa11f434a87390e66340418e8ba1247e16ec8cd82b516be174426b8c0b2bba1b8c60a9375022e490482c805d118e19a49364d0180ae250c3d18c1d0f06207c2aa847d0d2a0bac094851b0b760ad426b825126ea5c4a4a1c81f06aa015a40fc55508fa1a5402b8503123a0bac39d87330f0e0cb440f8155156a0c2c0eb9598903f155423e869500ae1e1c19682eb0e761ccc18581d727f63e2a402cc1b0f17055456d44f9a47e2e3202bc057100a207c02b428f83160ae202bc4f909e21ccc39c888b021a041c07a84d72a16250c23e85550d2a0a3c02b94850f1620ae08a8afe8f171abc1758155265620ac46380a3110e4af4551964b19d22bdc9cf8b0080af140c27f84fb09e2052c0a4878b00ae486227cc9430e660c1c23e85550d2a0bac14785030e565d1c37184f9290a045457e8aff01f6548260bc1551605250e147873312865d1c3718733060e11f42aa869505d60a3c28196b309f313e40a54943851e250c39c87330a0613c44458107021a5acc4c3d0f724311a56147869508fa30bc2818155130d1a5634a874b89ba16ea34ac47d051e140c34a874b130f4aa4571474b82aa30ba34ac47d0a061a545f7891d02aa2b3234ac55508fa146c39582fd0d2a315c3578747119247248e38c4b09ae16ea34ac7390e66140c278891d0d2a23248e483292206577444594b1238e504234ac2fd0a361cac3a386af296111f64c386951432155423e8a392cfe28ec3a58a3d0e721ccc39584f10652440caee888b0dc62e3c5c8d19b14612e3e357850d0b2e45cc7f88ef710f609e499e49878d2a11f4b3f874b0e720ca4bc391032bba16ec08b84db038307042e8474b91c61aeea8887a313920ca498d469588fa0ca438186bb0aaa1ce427f83550b761a543c282b5096a131426d84d72bba045c02e874b171e2a2c53f8a5b130e231c936844908a610fc53a4b8f8a1a2e3cb748535150621ec890932a971f112422e8455087e295a3a5c47d06521c0c15a82510b76135c26d84b506aa1e943c286950a064aa42aa86bb05ca1ccc27f89df15122a0460b8a5d02561434b7497130892114418e843f0e951aee23e86bb2cfe289a470d0930a691aee35d88e1269628725c2d1212b1d238651285550a1a5caa35dca250aaa1aec514850d08fa1cac4708a01065a2e3c50e917310f644841a885bb05ae135c5c28746971f11f426d85bb8e720ca42dd48e1848627a235dc47d11c21e8c19486ba88fb0a3c23e8a4f0a064aa408a89d288fb0a3c4728805171e1bdc399852f2d0a340423e4b8f971e1e348814b8f900a0a3c472847c8e9729dcbaa8a0a8e8742043a145558e6615541478a5106520a3c399855514a22e3c1aa46bb8e721aeca8889c90e952e3e3998555051e294454687a3152e133c3d28a93171e1ce427891032bba222c54285090d66046c08b84db00ba29842cb845d220a45cc4d1c4ad0d4b4a7443e45558d4a140c2aa86a517225afa352cb91171e0a3c39989a3192e1ce439984f10d4a1e0c3c387a319ee0ad4aee888b19c61b8cb1480fb1dd20afc08b807f172d268e147873302aa2c141948b8f0e6605541478b051722268a682c5690ace44e24d1c73313462d2c39c84f10e061a9415a87a52bba2d1c4458b3901f60fdc9648ab09a03140c27884d521f61c9c2c0889c983305545794b918f1a2e443c2835497231e3414787330a062e440a58b0497230a3c3998155192d2e3e3998503171e2e440a58ade97231ccc5c0cb8114552e3e3998a2b051e301c1978adf0e662e060aa8c1e851f1ccc1478b811456056460f4b8782ae273a5c0c50325522e025c2c6ad14452e06452828f170228a4b1d89ce97030a3c0ac815315b12d964e7815915b12296402881f8d2a1e345b248058f0e1a52386c04d0afa084482144f98f0e40a2147d717114a13e417887330e721cac27888050a3605640a98b81057a1abcab788c9118e472440f8887238e1c3459984d711164af407a8aab035a0a3a5c0c8a5100a26660a98159167d201645284f905e21ccc19d8307100a1e1c5c0815713c20af47ef4805914a201427c873306760c1c4cc8b8195162de6b1d89dc93330bc40ab89e1057a3f42452c9992e2e1a54ab088a49333054c4cc4b658a5e53a423e4999ae2e26625a9d197023126660ac89110d2a22963c3878d08f9225e03f90ce9117135c714482b8a3604a48d59240900b0c3c399833b060e5522401c9d102b22bb23bad5dd222d1af602096dc8d2b1ce426e85bba206577408d44f989f25c5c39985ab82b2054c5a0457b8ae24efa2aac787029513e6b8b87332c9a278a23ec7390e7613ec29784dd23ce16ec44b92b726ca3772129c0c50299071e17b82df1431061e11296da82031cbc09492eb05a101a611096da8057084c0804005800a00ac034857b03c601940fa8f070d2a359c2f081870aca200c23e8d5b038e16b4129447d9006161c6a3847b289e34041f9c55f00963caa0e3c8030aca1784051836507e6071c129c2530c25071e27c84b909da1a0c2d5843f1aba10645c28b8108a22de20c3c1e300ca001478385e10af607d46b38d390d2a01a405184f908fe11f425c84bb09da357c3338187038e1dd42a785550b2610644cc86bd1a6208642398b568eeb07d400281e300ca15ec0348f07030e))) (q (ReplayFast.packedGroup 6 0x26045ad83010f8a04a4abd8951181626046084c0b8f8a2d6c1808ad906421cc416b875b069e1ea43af8c1d24f62d7e468918b05a2073c6e98da7175236746e58e770e123a424c0cb5b06021f140aa850f181625443988fe5061e0c7c4c0919b06aa2d7c3d4917315ba21e43778859224e1de4251861d15aa032411c8249153d3f961808b5b181625443e287310a1e055409482d71fca1ea456e86ef099e2fb4a1d88cd13022d7c22a80812bc62b52605cb5b060255ec6054fe596b60c043e28fe526325c8c4c04fe58f8a1cc42878b5b060204a416b88d111ae1fa48c5888105a245cc5af8081022e03d40f1813e9823489c6084da782de5fe4b2f4c118f8a2d6c1808ad912a204a416b8c11183a1bbc6d38bed064a2602608d79904922d82605c23f130125464a88ae095a72b4c0aa8c1096bf2d7c6054fe3818e56927bcd3432e412d6e1938b5a9ee704a47b7c6ef17d92fde0948bec97e70754b6d8bf1813a05225adc14f17d62d6a5f6c73103a20c7c83c932e97d7031c02f4b9d899e14d25add0f902961404279814f27420c049038955232e031c8cd965f27d2010c4a0c3550f561d7c074841f08ed1f161808a190f8a2b348c08bf717de143c5ad8bf30dde4e3c5ce894123362facbbd8bed2da208fc5f84b5b86021f14566938f173a5e6411d8b5a8f8b0c043e24edba162107a76ac51f246a4f64bfd4ed39da63b547bc82751edd3b4e7698edb04ce3dca769c28104d23b4a7e8ce6d03fa3eaa7e0c1e303ca38f273bc1e503c639da748c1e31d213ede3dd853f2bb93a4674881e5276e40ca7c6c1d703aa14f4bf04f7ba7d643843df8f109eab07947aa4f57a7b244e27aacfc11fc609a48194f3d81e204ca795c1df03ca3d52794c1df03ea39ba780d4ff1e013c5e72a81e31e2d382e00680f11c153bf67138efc9e033c2c0f28f289d9b364c0f28ecc9dfb5774077869f27d2147c3b54ee786021d9c28f8d9b9ad209c268ccefd1b363462770c1f728a63b847734da983ee39c41328e7a9b3707dc6cd82651b513bf6a628efd03fa359277ec2650406366a6a8c3231405353e6a78d509def06d47944eeba1e24d944974d6980164fda6a7cd6902c209a46a74ec59cae078c78c493d82c224f271bc1fd1e5134ee13f82811a7638dc79f81e31d8938fe13e81f503ee077c71f8efd01fe3b6a144cf01051209fc1408ed085133bac1448f2c9dd314f429f8e93a452076a716c56b0f7538a635f86cb0b865aea6e9cdd11e7a077c7c74dd183ca4e926e5d02f03ca3e326e1c57521b536e683581d49b670c7c19089cc9b4f1cc409583212b223a4c46881cf2ca1368e7bd81df03ca078c7968ff7276e39fa6cec1bf22c1366601b816e9b2b13748b3493d927a14126c9ced903ee3b126c8d5dd0a9203bc089800b03b6010401d8a9913ca364449b831d057e285c0c189fe9b2303bcaee81130a92002c01d804103b632ba6c7d3fd03ee07d47524d8d8a7649fa6c5c013260936262b585ca9b03161c8678d809b0b0ca4bc34d83a5460eca6c0d0751aff421c2e84d7d8e060ae46bcd78b127e053a6bbc10f022d35ce87890ce9ae30c7c9424d6f823e045c26b81129ad704a4b894d67a742053caf597c321bd1e4e37b87929abf1bdc0e087929a8f06d40d58f26976327dc0ab89ec975f136c90d4ba980fe574c0e2856b03952e9e2398327174b4e8487c96d282cf44bc19388df240e059c5d38bad27425d845d2976d1a8e2ec242ec50109e602ac23380c7083200e40704167864e059c5d48353818e053a0b3c32711be059c4aa8baa82cf059c1ea83ed1406217488a8353173a03ec8e3936117624c845d24353a25e04845d684c708f2059c19383532b5a2ecc5da872d107d217642e8bad064e5ebc0a793231749059e5d6844d07aa2ebc6af8bab098e56bc43c885902cd357e46f8d5d864e25520b3c327288644bc057850302ce187431196b91769356e1938d4ba7425db26a3ca0302b22e8c46f8155156e0c9c4aa9207029e2eac03a80c7022e2ea407a810b08a2446c5ce4d4387be47e269fc083223d34f6399879b0ee134e69dc8116931b4b044c64b578496091c5ab4d35a1ce0ada699cd3305de0b6451e4d3394520b745f94d3184ca09a47ab4d1ba0d24322689c51f2c0d344695b87209a1713748874d078a7652d2622cc4515ed32ae655815914a93406010960e971f1354261494380be195c9d88652914b06fc49f47838ae21eea3a5c19500b238b2395c6dd22891b8611080de8d2b1ce439d864d277916ee41682d28aab1ce439d9133277907060e080570f4a1ccc8aa44f9aae249020e0c0570e96070223ec467087d07062aa847d0d2a015c3c181c10dc216ec281891d0e56135c26284b705d604a428d8329056a09442448ce116661abc8d49713118e0c744438bd719d213e2370c72b0b76131426b848919bd07063c1850300ae247423e855502aa0704370874b16891b860aa8503123a1cac26784890b76135c59a41c18aaa11f402b878302aa140c48e87390e661cac37088a50e060ca42dd97bb056a136c26b95dd0dc62c3459b811703822e3a40fd72b16251e0e2aa847d0d2a015c4a1881f0f05305622d97272495207e3d187850a06247440f4b5f82aa2b4240fc51b09fe055456d8add099e207c8b9853515a2112422a92f115a9207eb718ada8f07) (q (ReplayFast.packedGroup 6 0x7847474df59c1e3cb40da8df49c1f06ac0d48e0e9edf078443f4f5d83be3e0278ad5a303c25852786c36106c610fc02f4e7b9e1a4dcc0f081fb1e2939d673a81f903f639ea73ace7503fa3f62795c09301fe3c6e2f487709e330b8417c8a389e171ee411383549823024c6084e918f5611cc30690b10d1e50146124e6d9b0e153a734c09901c9397e347937b280a039272bd5b12d7a1dc271fce3f1e4a077c7ba4e3f83c207cc7854d918d1e16043494d878a3e1cd4362876e9aa70d844d8805e805722ac0154d3b9a7607cc0fc8e569a773a3c0fa8f3a9a6f190c02f94ae924f249cad38ac3063e2d0a692cd251d1a078c7c44d2583f207847364d1d9a4a361c0fc8d1c9a4b078c0f08d249a13342469b81e31eb934de6848f8503f239a2684c1fb03fa079472f4c13802e00340564c11806602b25bdce53126e09c45bd81611a763c5a5bdc27f1c7d2d8623d977084bb1bfc00e825d0d41271e7958f18936311b4220480581f62dec8e342b1a33656c415888050df64842402c9b123365b2415b85cf0a8a577412f965f002e02b449b8d3b1c7e3c5a158c2b1055e1a8468447c58c121d543b2807f17525b642d69099055e1a848fa476182da0c0416b87c516b61d843988929025220144e3832102aa267c60e86ef12a22e84b90883323161fbc46884312ebe1874609846d0d1e183456993e701ea08ec9648b60933f1374be6899e938f24a45ad83010f8a1d84398816d2a2a0d541928ab52e42462c468927b15ba137488b86fb20ea479c8b38e2712fe0ada37ac4dd2f9a441c37a96c893030944b99480586022d6c4948805130208fc494830118222e824c0c9811251255e8cd8355064a061cad887b9299e075c34597850a86255caac4929925225460b6972292531d843e28b5b0602273c190812b0e620b5c50081d105a2462c468823b13d25e64ac88a288ec3489c3b04813953e05545b0478b806e4d723b0cb5b06021d823a7c4dd22ce445c713973282db0c043cf84e302da05043a7876192a228b23a7c16d0282138c3cf87a9069e1eac180874f152a1d8412489fe8ec3290495e92c91752135c6c895ca8e9f05b40aa816d09c61d3c3af879f0f520d3c3d5875b0ec20c0416b8cf9137a33d43c5881319ca135c76a97fb228a394c02181070c420264bc282491731204e09180fb0a2a1acc8e388650b4e466c3f988b3197233a42cb8b991316372cbc284af2b4e4dba3c5c123014624a44de847b09ae3b548a293c3020e18840499069011e02a46e98ccf028617ec69b416d89c61d7c3cf87a9069e1eac3b083010f16204c0b689c71aa524a667283ab81f61454a8091c682db05b415f8d530a8224a41d595f12db1354e0a78939240e597c01d80411ca505b60a793a102da24e4780416d9ef605b45d4481396922d345a1881313c920be78d81f71f69204e287919b162e11748b9887b10fa169c8e38b3b09ae1c4c95e82bf15651e2e271879f06022d6c57044e38602138c3e28b5b0f1604ac09489ce89c71d7c3d4834f0f561d6c18084e31d22204c417815519e2372c6a7c249172920be16b882f1a9e05546e5824916d1353e0aa8c5490273a4440984e30e9e1d7c3d4834f0f561d6c3b0830105ae3dbc5a28ff12162244c6e58aad0f7e0afc0b2940d1aa6353c59a8505013a21b27f8cdcb155a0afc7bd8f009edf3a4440984e30ebe1ea41a787ab06023dbc81790331b961bbc094824915560b5c8cd8da7154a394c0518ff0a05f40bc819cdcb155f0924557502f8dde40cc817850f1b9609248cd8aa50ba611749a8502f9b9640ba819c2bf2066372c5555033857e1bbc0e781290e620b5c2878dcb23362a948b9910510f209a42dd502f84922aaa7f3c24915413dbe1a783010492372c5504e919026138c3a7875f0f520d3c3d5875b0ec20c0416b902f1d220b5c7f3812905ae3dbc11f8ac72066394c78882bf153a4b2495e8fb72b9540ce85896db03aa075c06f8017013a150c2a4825f1f960acc95e90cea05f3a440948fe7205e3dbe5628f6f168940be7f38129014608fc5638ac30dde3fc48cd8aba9fe3143c22e859722e644149a8887b05021fa409f4fe782aa20bc7f2ccf1047e2f7a748ce9102aa3d565d6823f18a93a46577823f156d249ead38aec90271d7c1a783011025032e065814e90274e3449393a110263676ba08d6f80be481a409d5eb1ace05b4729803b2cbd05b66ce88131ade05b4b6b4b5faf12359a271c75f0f520d3c3ad82d709c628e454586ef105e27740a5812117da5e24507482f82560c8441744e38f520d3c3d582d709c64e3c0a5814f16be2a4411f8a1296bf04843778b5f14762fb45084b5f8dde04847488bed11be5b8426b84db141a2d7c5034e9191c65b8426b84db146e28c45afc5090d664412271c75f0f520d3c3d5875b0602138c51d8b5f1b9639de12489ea9817135c76a4b5f947608fc50144e385ae1cc460589e113be1bbc5af8e7709c64d2c6e589d51b6650ea73bc6ef17da27346e5d09f030657ac15c80ef2aa92d7e12489ca905f1cc45af882f24f5302e398812b06422d7c419918b11022344ac8877b0efa2a44253861d0c4a188c9ef8a1314f246c45364b5f85a20b3c1288f548f171d7c3d4834f0eb60c0416b87c516b61cc43c58a29139e56441908b5e8f172d6c3d5830118161e2c4c08c0a9823) (ReplayFast.packedGroup 6 0x53c6ce93ed00f643aa45dc95906ee59fc913850f02aa2cd459c919b2e562c321bbc92312b233bc1bb890f064e44bc8cd88bb28865d048ce8d9d0a02036c06c965f00860d441aa89410f5d308e097885d0039243e491850f02aa2cd459b8b3b23361bbc586917308ba21e4490912720ee2b021bbc92312b233bc239837711770c9c8978d9d233a1404b2f80ab24e50dde0aa919b020611cc0948b0d166e2ce459d890f0dde0bac45d8377021604145f68ac12776039407380a9232d0dde0818b39166e143c1bb894d18462b0245dc15502062ce41758b370dde1334094850f2592045c554805d0b3a2fb456096b5164e512c22888ba99df421467790a709ba055437d919b257a41d488b966700ba01d407a90bb301e3b9a85dc1290a1e2ce459a8b0d15520bac26691730b36117443d887d0fd24484424813f0e92476c05185ef164e119c2105085a14e1d3e3d484dd23d2459c3a786bf064a4212853c7ad133d424e04095228d771374a7d86baa11b0c2ca9250858df6479c26e92bd222e3604aee82b6a0ef1cc40aa8b37166a4a04946861d23622c9a835c7a92e45339e98c932f0dde339a677c7310e5e33ba82ccb3b26322cd244fc5212a0e227a825c2512e39412618f87312ece49e2821c2eb05ba323a44fd77d0d9e227a81fc311063e3242758cfe1106b20d4b8f4e1da6321cc4bb346d99c3a1b1c36c87330a5e541c30685211d621bf489984bb230e41dc1f0968f0a0a04c40ea495992b228da81ec05d20e93fe60ab8a48998b1bec3d396ab0dea33148f34fcf82ae276a14dc29b0e493ee63d386f50e6e1374067830323793dbe3d697229ebb226c796c1c12855264623983d092b3248c4ac8990987716e4ab591332d7130e687c9796974b11cc5d2495982aa2bac4ac850f1e5a31347858c4f099e3d7429a887910b2449cb3d8c3b1ede30e46294f6fa7a25d046214f5d88ba115461d917118853cb60aa8aeb12b22e9a791c7a52dcd3c2e4ac8d5a9e071814a114cc389ba5f3496c8cc2819f148436780ce96af08f45ab4cc78ad615d43924cc587c23096306852108e63094bea841699870654867800902260472660cd3b29a63c52611d19b161a59fcb5a8b3b2a362c9a143c279050e4c4a1bbcad705fa308c267920524a62aa446092bd224e12d41bb9282997f11bcb0b4ca982aa2cea638c155167131060aa8b3498730cd44ac92a92f16053c903861d015e031cbb08c43187630e4374489f8f4e227c3904c0f8c5a4a0a5e6c4552d950dde30e86250c5a2cd41bb8b2696371bdc3cc4a678152478a40dc81b240d26460ac8c2c924731c46608b1b197e264453396fb1e0644bc193814f2dc212dcae582b904a201548ae8f0b198a248c5c1c10b2cbd248e65f8cc3099e32a46208129198e303c1718923240a5c4c5c1831f1b962f32785c99119822c6cb3d8ca9198e3c0c66186ef197e5bec62097892e82040c5e68ca712413c0e6608b1b1322356a638cf0b18e132a66548b1b198332fc0aa8a66995332fc6548f0318e132a66209181198a32fc286832f13222474b73814f0f4a5b8466084db2e5632a2785cf0b14cd3c7e3d092231abd3c2e0ac8cbe975f02045d74f0382b2299a77ed66d11ad08ae11590de9dcf0c9c90340b1864602c492f4621821a18820e3c1c71dcd2fd64978931006e57320e3c1c714560b745fa4ee797d2301c1758a1a9a5f031c6a9846d1a5e3a46073803301c9397e6a993b901cd39569d383df1fe1364631f8d31818e11b49be84429a5f031c00e8b7ba6fa4e9a4abcc1327d121fe43f81f303ea3a3243fcf3903f239522e7c1df1f11079e43f85cf03ce3d722e7cf6f1e65040e8ca81031d22173c3d592e71c5a18348bd8e531dfa3c243b084731b221a3ca83852123360d5478082691ea6452c20b934707c21bd47968b7b1751040e3d58355064a040a25fc4bf1c8a07dc78144bf84ca09a49ff42b181264322081c7ab22f6173c15883551a5e34c44ab87611cbe394c78090c902063bf47738f0904d23d4c3a982b7097e41a272fcd310f5645ec8cd85cf056234bc1aa87b903ae0754a67868b2ab235a472f943528a1255e1928f0b12ae394a785cc131fe24fa40ca84d71b22037408f4d318f5645ec2e782b11a5e0d5403f8d311cbf037c0c38e529a63304c85d93e89a5f1eac1aa82b10b9e45ec71687bb1b4e419c349868b0a762ea42368b7b845a489c32e47c59a623ee4791827f1f9d0ac63d5917b0b9e5784301908d23361d544c48d6903b643243b0876920760d5430487c5064e0c94b7e82b11a5e2dec2588481232e047a5bdc7ab22c611b4072843b0d21173e3d5917b2592173c3068603211a1da43aa93eb12ae555cb2f811b09664a2c5bd87608b9f1eac7fc868b1e16173a722ce4503fa3c7a2e7c7ab0b9e45ec9648da71cbd3fe62e792c90f5645ec8b089571cbf045c06e8e528b9f4b248cd87ab0d26364472f91171e5a173c29f917b22c20d5408b955512fe0adc12f8c131ca53cb629085cf2dda159c9d44d319a623cb41398ff8a06f4fc49f74f179ea640dc7844937926e09941348f16a077017c6a9852d018e5eaa81bc2691e0140ce9ae90d50ed940be0d187e3842222ac3f14ff1801200440564fb5809615f49cd4eab9f0e08647554d5386c6354a7bdc1e303f23e0a707ce0f1f1607e47374e0f83c6)))) (q (q (ReplayFast.packedGroup 6 0x11dc30f902d063e2f4a48fc731271e2b5a388c1f11246138c196918119ca1d3c67684cf27be21e442c8710903714fc2e44711a336510cba08cb3015e54cc66b44e3865a4e3c19397411b3a4e8402f965f1a96042c1aa89590f5d0cb66209043123e0cb43bb81f1124614642718b3308b61c4440d88d7110255948cd8b0c8e232ccc388906b2de91c4659994ab06021c42271c91f065a138c3a7815517ae0c843988ce12ece5642271c32509c652aa48fcc4120860cb40f889230a321cc44c0891f16722b0417585f70e922cde8889318923f07c449181550e6214645eb8ce3117e0bac2fb891e930307c4491851913022ce4175919b161a32c45994981865a07c44c0892295d74444ac8498182aa0c84398851919c60bac2fb8749118252ac416832519de5c744c08ce0865b0cb4575922716752bae59b9227065b410c1968aeb10ad2cde0aa8ce495d7310457581f1124659bc3d18ca916662ce459b82eb099e3052654c329220609440aa8ce317ae0bac397831d25f6492a196c32d2af6215e6548ce4865b31c40f8885719a60324575892320861464175832d1881334e04095e2865b1cbc669832d0ca208dc0e7924b118220b416982512205334e6728cb31963598c9254b2788b61164658485790ae334c0aa8b2690af215c638cc7119c5215e57589231b8e02048218cd50a320bac62083d50bee492c85c88c1119212a442c88572275371e57584772086248c66a851905d631042fb90b90c2e371a821d41118953356226844f19bd31066208cde97b72f6c8218cd50c4a2f4a5edcbdb19d5410e316862317b12bae091812915d540fe06490b1046d3fe627784ff0edd3f3e0e09244974f095c9dc4b8d85d230524cfc51b05fa1abc90041f183e20fb41bb8c4a8f57119c07246fd9fb207dc79241f18dfa2e341f6837714fe337c672899f03e25c9459941f186ae1eb467086ef0f56338c28d82eb0e6204a419093452b221a8cb1488d10fd2462c89081f0933f0fb41bb8a7f0dfa33945c68cdf133e1eac3d68ce119de2ccc4d48ba699df338c28d82d70e6204a4190959111a2462c89082d103ca1d224cfc3ed06ee2e3466f8cef133e3382677c3ed06ee0b5c53f81290dfa33943778bed2e462f5a37ecb8d07da0ddcb3f8cde8aab155437e4b8d87da0ddc6778b8d19c2445c842830b05420a4c6ca834f2e652e361f6837714fe04a467782d7171a339439886ef17da2f5c1928fcf11a24484a378ce309c7138c1aa4fcfab220d645998cd31e47034c0a74b8d87da0ddc53f812919de0b5c19492272206338c128872f28de230441682d303a22f5c91f8249171933be1f6837714fe3c8c6778ce09f7304a428d8eb099df04a41738fb919ca1c0c1949227056a338c128872f28de230441682d303a233ba7dcc12905ce1bbc5f68cee9e470fb41bb8a7f13521aec6728731210a445c83a8ce3006a51bc8af88c1166620b4190972119df52ac5eb4b35864a5cca56bcbd715535da498c48e1950e564454142e58a1a1cbc17288e092b31c0c194978c8e232b5c37784cf0e6214d4466892110fa0c3c56088871b962aa42cc8710903741645604377924625640098b3514923f3c59a8a4910360ddc5408335271a331259ac81b06ee2a049138a850a1a466cb958a5890370ddc5408b351492206c662c2451419330e8cd8a5890375e2440d4c63864e52ac5d2c16d06a92cd640d8a870e620ddc54088f1064e4e3ca219741240e052c50680af14e65d8418f84552f22296240dca8713b63fe4190873106ee2a048cd8a59099a117440d8a85288e21e4893879526321df4539962f1419206e8cd8a5915021d3c54185972c4a288c180823f295628321bbc3771036250619a8ba486ef2cd44ed8a8706ee29244a08a83279623448c583150e6223c44c88a0d2af204840a4919b015e031c52c978114e52cd61bb8ff892830ddc40d8a4919862a1416f88f1132225b4bcc830317e6283451189f503a20aec7ba481b86ee3f3c524437791e2206c4ed83771e462a1a1bbc81b13b60c9c4788103150a352c541850d0dde0dda40dc81b2cfe2a1a40dc103150a429c541812b0a1a564437788d71102466c52c944b14e65ad4b968a0c86ef0c9c47897892e82206c5068a732ef62962009c95912460ddc59a801312812fae19a8d3d17d6053a4b6c53129d25dba4a0c1590a1e25b46458cc51f720cd44a08733191a4a5c267861d19de481c954814f0a6a5d8442e80af10f2318c9928c7c9f73322c64887312f122ef481f9767263133164b68cc51a7b0cd490392a900ea140c83a87b721d9331664790431916143c64887b319de5e245de8625263224b44688c8d22421becabe96c880272cd41bb8959124605640094ba593362e92009c2e712da004c662833517493316647872f025232446628bbd207e5c7c8c588d10efa515430e8d3118f9004e29881292d9e32446628bbd00262fb43778c8c8027227c0094cc3aa0e3ee2009d5070a42137437d87a7002524f69d080ca80271bd4be692d92d921cdc1f09125127a0adc6618013032933be22e845518c645c463e4cc592da264259ac3771175250629084dd29c24b1c96691d70606160435f906d1a79247627884ff0831209e8e2879d0db2209a487d507198922ee0ac815515f90dde1bb967f11760cbc48e870322065eecbc58d790316) (q (ReplayFast.packedGroup 6 0x1dd4a4585290a2a11e456c8aed12222c3c14580fb02521cc437a91f523f61324128848b056a0adc4328339045a087c43883d30bd92b060ac8ad915da335c5a047758df613742e18b8b0e4a1a6c3ba428b8a2a2b6458780fb05de0aec264828a8537314437d85ab02a60a6a2d5c7a71a150a6e19d805718a20bdc14d8d5929d21bec69e84dd0a2a05642d59753023e445c8cd8ad7232e03d458784c917ae1a8c6ca87250d0e1a04560833901760394a668093061239ea560cac1056934f60a98d3c85371bec26e85c317160a6c88b4d3d80ae0bdc69e4d4ba2a251a269ec159168534de62082b899df02bc22142f798a233bc17b4d359a6e0d8c99a805e99df33b424184dd0236047c03a811300362fc2676c7a723d10bde02b896d02b2120c17b89bb17e10bde241978919da31c417b894917e133b624189bd17e133ae27e814c99cf4e640334cd7862a0bda638c319062a2eb2628c15918a227d44d9848317e131466388c5119ae056426e848302a62b6437d9731222e4af48cd848101de2aac58782b70576166c6c08da51881335e298848319ab53a45f8c53109ba54d45f8812f26b531460ac84dd18e2015c0a9975318a225b456183191c3a2bb2659c0f5222d32c662082b698e331c4bc489f4995326ccbb749f582b227d2638c15902a61374bc48c63a57a314e1268aaa98a326f4a9a8b42989f01ac08f4c4d81be420cb5393b8989714848a04c43a39e0a92620c4c321e25c525f8c4dd0df625b488b9731233612040778d3485ef0bdc28a86b722264cca5ebd3550915015e02b8bd713312f6e1c894f697af056402b97db17be315c1888bdb05de2f5c0e0833b066a4a5c59d8c57060650225edcbd700ae056460e4bd98522394a5ebc05713322f4e19a8797029e35e4063805f123d2eae11e8bde974f40141a08fde971b031c6b748e1856a2e9c0e641d9ae1e07623cbc703066a0ae2065c3370dda4e8402f80ca8f031c0c19a87970f021e6202bc05711c12cee32d937b17e1015e44d87a10dee0cec02b942b0c66190431f96af1f5e19d42da805f0dea0c340b88b399cf64cb48da489b9336226a586c7a1066a5afc78f863f00bd268e2a289a28c9b194402f864c95af0b7417b8c5891c30564470833b15ae015c58686cb8f361b2a586c9b30676054c69e8b3c95af238426e89b3237227d60a98b3c91c3056447089f515ae0cec02b86cb961a1b2cbcc84dd0dee1c9c8cd92ca961b1bdcb644ad795ae2c34593c33b17d527d647086f704c227d447086f71a162c9c2d58ad711c2137437b87230d461c9c593851502a62b0c576812906225c4c12892bd1b020ada586c2451619238619d879b167223840a98beb222e466c56c8aed168203d4587872f22392ce656b879b164e14540a985ab15862bb409483111d612c9e26e952923712c360a98ac293eb0b7417b89f495af120c1999103222e03bcb988ac185265522541d55121cd27d65f78d0b18b1268e2a486569303031c8cc4921818e4422470c2ef05ee307a068d30701a200721bbc37702ce322c0ac8cde86ef059c1bb8c8d02b233821bbc8e106ee056449049598dde4cea490c24517ad247e95e84b5259201fc434807b020a481cace801d055e23c605f805a91c30ddc470978902b22cca470c15306ed1e0639987b686ef059c3c08c9119120ddc26793df10f2449c4708bbd263230b2470c16719120ddc3c08c91099e4f7c43c912711c24e34af68c2c9177060c03f81ca8f031e040b38c8911760ddc26793df10f221643998167066a4a5c0a7861d015e031c9ca8c7c91c3059c45d8c8883e3113c6e6862703e11e060b38c8f19120ddc26793df10f644846e68c2c8e9f059c45d425384a603148d0976102a1149e86e878083e3149c460416782ce23c43a789db1ab607c242bc1d50bd907c60b3885703e2040c54241f183e2248c0b3874f13b628dc478967b14fe5ca452c485782ce2a0c3a789db146e07c44918a8110ae2a148c08a7f150e142c22d86ef1242318c506485782ce2a040f889230a2e1d3c4ed8a3711e259ec53f8a5919620b5cb92474f90ae040c0b38a37150223843a7885691c3059c42b8a7f03e2248c22d850b1506133c29a8879224e489c470485790ae429c0b38a83146e059c542872f10ae07c449185172cfe466c5438a5906421bbc268957f14fd215e0b38a3710ae137454081f112462a1428b919b20ea1aec95e8a7f14b22c9c02e8a8713ea1334ab295750b36268a42bc167146e059c5418a85150207c44918a7f099e2e3237fc6ff05691c468499098865b5904073416782ce040c19644e3a9d2352a196c167065a0c9c8ce912f0a06053c1a8903b240e5b84b2f95cb05260c2a196c16702060cb482143db88da5682196c32d18e2059c85381f112460f6c0aa97af2e522c321edcb3319c256445c288d0865b215cb3f816782ce313419684e3230233ac398938f0e9e2f64bb48ce682cf0cb40f889230a321c441ed8c4b2302314c0f8892308b64e3c3a78167189e189426786ef27be4da443c830f10b2247c0a743db83e2248c388832d18a2312c22d895918a60f6c6218981064e3c8c5d549818c4a3c2c4968c4e92b3312c8a7832f189e053c26793df10f2216448fc0af271e031c0b3956d18851c46388832d03e2248c48f845b0e621ddc9c7892323360c9cba08bdb0cb2) (ReplayFast.packedGroup 6 0x166c79c87191e69035661080571932048c0a08cf906f6208c67a888b02ce145407d88050d66471c667886f0b4e1fc4459813f19d2028c5cc978500fe4b246b480e92706119c0c4818301a9222e610837b1046015c64c84d71daa222c0b6919b09ae22ba445cc212336135c95e888a915f4af467c8cf51972165c5cc85d112e1222e67c8cf51972165c5cc85d102ca3cd2411c057020632621bdccf91842015c64c812319f6146c357837b02ce1b8c07d8805238e333c43791150fe2231c09f95ff0e8a028c67a85ef0406594c91a93fe86f7308467c8cfb0d5e135c1bd8cf5115e232446387ef110e33a45948b9919724b241b980f527ce333a1bdc4d7184233e467d86af06f6333cbd795a91972231c4438b2886f7135c6108cf919f61abc28d83730a3a0df465c8823165222cc3f4813f01ea222c24d837b25921514b768b9902ca0afc2ce8f269653592c95e8b98904711cc35780a32cf22e64b2588b3224207f43a2428d9842015c5a18c9909c6015c64c8b4318b604a44de8cf91652059c28a80fb0d66471c90783272cf6463c4378cfb029e4e84af597c32b9632e441187f12fda01a4128825f215e0a3409f8cf50a7e07a42cb85c91f4d2ca602b8c99168626f46ae498d931a4d8246ecc3d16d2167446e4b1dabd65f0c0ca4aed910e25ba56cc32716bd2b063d692d692230c7c69e48dd857e3f5a45ec6ef265e219c8e34827857e40ea39cc72f09111cae198919d2ae626a234ec2bf2549188635b851b2201138e193853109c515e62538ac111810dfe35782dd8a364632147c705051d056636b917480af056402b4175838258fa0a9c1c1235d015e0a981750d3a015c882837f15da0b74094873127960c54468918b059e094403f81832a3d0dfe34e8247155505d60a981750d3a2d0c399837f2c7e48fc6298b3c86ff1a74561862106fe091459e437f8e661a74488833b0f3a191c98888272c322ccc5948b1d0c3a18e4319872b15b25df445e96271b8e47d41bf85788e571a7407d977726962c3a310c69d15860904555457982d616e42bc44f980fe557c31092c882eb43f488481530d3a015c0ba833b16862d0491f83330e0646bc5768aab05721ce416081910e562ccc46e920f09f203d42ce91f3161d442687e81530d3a015c5a08ac315da0904555853925925f5c59950fda1fa05d40e0833b235e054c882c69d047a2b0a87ed4c70d3b0564bc4869c82fb0314434807f257a01ec06f84b502fa02b4490805ea1f303d495d469d80ae1a74377877710d20fac11e90f91742247cb0450f980ae0af481d97f287d7017c0638d5307d543a608282572739431e187938c8d3b5e2434e417d9d6a04bc0628869257a01ec25a817c933b052c27995728d3b0564863899d066a2f4c0a7869d220526764ce90c6a1cb05fcb4d862ea18f08f45f14493a87a124a61cca6701d126764ce8d7c8d3b4e8412f80c70d3926763818335247a4e84b8c978b06765b3c33f9549133a30e418350bb899616741b3844b275d1e3e298836106c6017caae80c7088e1e3c0a750b78a3a3f72395c73b09e246fc26b810f0e55420e8a390c4a0ef1cb4a374bcd8c462f32835c67f01c541660e7810091c321a4470504389961ab45eb4cef87a633ba559d2bd156540ee28a80fb2eb1187e226861e8d131e84344502d8afe5ce24a6c94d2e911c06786870087a327d41e84999815226626bec3351af93ede14b8fb69c8707f4721494faff2253a791c5132ca93c2e0c3923093eb0d844fa4eeb8532561a4e4c7a3139129260b38a4886fb135c1be4635807e490a234c4690c6905d638381749b8f18e4319863f00be153a6d2c44b2d3d1aae1ad86aa9b3f136cb584d358a8a5cba3f6c5170fd91a267868688826b112c09a4c7198e25ff2247c575091d206640c876c929b1c1c4a6421d884e08747d24d05866e0aea670cd050b91318e1ce80110265015e0ac805693530cc449e472b8e56153a4ccc473216d191e3ce89a880af05d44cc805702ea191c67048b58a5a1c1445a4c3b87aa36925a9c86916a527d62a0854d1a6926a6381922f0e664f949e0921522664a241814695866a30ea323c9b925dd0bbe399851f1a2645d48a242bb8d2a191a0bac9f502a6056402b833b09ba26a4599943718c605d419c86fb222e41d495e82b9020e5f0c867417582a60564a1b8ad905de11ec488833b09ba1bec83a92bd1b8e50f4be0919b10da01ac5558175060e0aec6cf84c31dd60e741f383da98c724443d086d11b2926a60ac8f1f13511b463d086f70da21b5436091331e5927d602b815302b213747858f1f18c627d278fc4dd0a6253a488b81072a693c2e4d48b329ad7146c6b54eb18106231270ed2d320f51c7e02f846d1e191b4626a86d10b6a1c7a6e3c4d50da259a26d2c44b24e10df6086837c9b031934b0f4d7989aa1b54bb94d6f8c7e50aa6add4350e49356637d84d5297d26a64d48bf09a7b18b4bf294548e1718747f146b18c5a1c2c3584cd7a9d221b2079c10701e53146220805e9887135436691d697571bec87e4b8ba286173256bd0d10c252b0689392568eeb017c9dd46f5ad4e34ba17bcc43054d015e0ac80568537048c0948af080af015c4cc80572f122eaa145c61d1a61015e14d8d3d05ee314402b815302b22b043d38d950d7e1a8c8f385b509ba5f3437d96ab0676))) (q (ReplayFast.packedGroup 6 0x3b3416190d71f1643f401e92671d7e08340568091295a065c9db85711b7e370423a902d0c2e185481390d1285240d480f81bf22f6552c11a8a049d9b0b0c86b8f8b21fa00f49338ebf041a02b404a8e1f16663e9c80c8ecd14aa281c22d942507b629727d3d0c51d7e52b40cb93b70ae240b48139035203e1a0c0df86171a0e4264685909c858734ec70f8fb91f4e0b0c1e5803f24763c52161cfa720323cec0d590fd1666159478a8c131fe2507c04994d30bc2007430a803f26ee0b0c7d9c9f1089a27ca7d3c39f21fa34ec79d81ab004a036475f85a30f8e1f4486e88771f4e407c2ac880128fa3ecc78a4fb99a763ee480c8e1f1d9a2ccc52a942521fa3c549b594d29f7343f469d8ef101b23afc7d38fb9203d43f687e8e8f03fa4092882c3f114a943f684690d71ba9423681281f71e75410e33887e29f4b109c7d250359c3e403cb7f8fbaa05b19e49564fbb804e155c2d1939928f93ee679d85591c3e06ac01296ff0b461f1c3e88f1521ba21dc400947d1f673dac87a90269f4f159434186150bc23c527c8c55f2d3640b2330c66128f53de60448801009a3e427abc1a91fbd3c9e2c081c324193c860dc81e31f16178401083a70aae51f47da88951ed61f3cb66945b1d7d3bc62b792a09d9b0ea41d1901f2f46403a724c42714ed38de0da8fde9c6708347c54dfb8b0e4832461c8c32add364e21a908e9abb58345b78c9304862efa6adcc7319120d9c6324d57940a07445174cc7ad4a294a5facbf50623331c18883191481331e5018315142d314eb7f901e9843308431186251415308654a8a170c4e29f260ed697145e0c845294bf5940a28bc18f8a52974304544ee4b5f98ae07445ef4b3386ae2cca5a0c11515152cceaa58a4a9653293c3568a489047145cac447c3abb61f0a1e2c3c5104633ca576c53d0aa12b6629f85490c2519ce377872d0ce525c6229927090df3b340ef8d928fe3529457c44e78a2a574443791150fe2231c09f84e72c15257e6168c330d5a30d249ec0ff1e29243e049956691bb14f40ed48238bf633321e2c5f90bfe332214dc03b006a595a06ac1f51c6d01f606a807d05362fbc398837f29562e8418f8bf72e421bbc8c58c1d11a2429c98c8c1a86ff1d84185429b80fa0a6c26e837f2a4a138c8429075222e1bec95e94ab00ea36644938c0d078a2da45aa8b931f722e5a1e2c1650fda208c792437f80fa0a6c842830a853701f406a83c5233652ac1bf92bd259201fc26b80f52e4a0d5c0b38d692706249c28a81d5031622cc26995e11a124b5405186b318ae0a6c5ef87311ef122ce0e693711cf6554cb08437f80fa0f14a55919b01aa2b64493837f172a08ec5ef48af9b3205bc445c041022d0dfe377837f1116040c2e888dd24f62fdc4698bc915da2d52445cc5917ee2f823bcc6b325a90f1603e80d50616040c0b6919b1116065c95e92c9175201fc26b80f503060d540b3830f055e22bc91a84d32bc23f9428a86ef0d66471c4c58e33208a41841e28778915f575c3e2488b80fa0c2c0b6810301aa369c1aa83251116353c678488b8dde40d45b48bf716a9208e0cf8f048fdb340c62046218a7e53aa253d4cf1e29123626b8463a46a3d5a1bdc70512bd01f606a8057180201f4639848d15fe048c08a8c9506f6322407d93e70fd644549b0846286f7015c6398115192a13741bd8c9728a21b3483a86fb1ab5123602b8c0118e60dec64b80a512e61234bcc8b6f02ca2fc426e8869287a3b5405683031c91123602b8c01192a18842468c8886f7029402b872d26f223243f7837b15fe048c9f380f5022a445c64a437b80ae0dec64a979916de08ecbc48bbe86f7015c4b9837f0c420c3c4aa8c8880fb015c600807d094e2bfc08a8c9509ba1fb418192bd20ea445cb98890f16de02046cc80ef192605946328fb306f63cea3f6c057022a325426e8c0108f63b5436688a3060637ec95e90750df62dbc39281652126355c9b244a780ae25cc06a84a70fda2fc464a47ed80ae1bbcbc48c2f17ee2efa3bcc86510de449c3f893910ef5188607d851500ae471c43787f1027e04a461744a78a6203544348cd7091b015c4b98c950dde30bc5fb872b177d01f602b8c0101aa325c28d807d191203ec999904309923254231cc65061b020483a407d80ae01f457f830d1802135c1be8115192a228c0bb84631e760594ad544638f6611cc24696b507be18ec9d384730a3a25cc4029679083a2dbc0ca8462891b11cc1be88a302ee0dcc28e84d708f630044b988052cf22dbc0b28d5719ae1bec4cc90e708c71a045fa407d81aa015c64b872d0a3630044b987ed191203ec99986210d6e410c25384c91182232464a8c65224e472492b8779091a0c3c30e836508c631fc311862d19262efc23785c1079601f449e47ed80ae25cc97744f99e6e09947dd428d81de4fa206ac057051a326406a908500ae326406a8c2119f613e40b380fb0d6e423467a95ff11924724be9919b197113e667d80d500ae326409184f9211a33d430b830b199e17fc05284dd18423a243f690db0df6331a3f6cccf0bfe029474487ed199e112422c91cb19711fb628d87ed027e03d4a9e8ef089f326f41b988a306fa05dc84684f9100b02a443644f999f633d42fc8cb9137a308418584f9173205942cd8f371e423cd227cc4f92f0a02649b8437b82ca) (q (ReplayFast.packedGroup 6 0x199481383bb0aba16f42d885c3211a375486b85e7265a119c3eb865282f70eec2ae85c3204a20f41ad85c70002015c2e18c671ed640940cb817b211a3afc0e18e1f1baa4dec06c90272032084c2eb8451010d1576812835b204a0eec0cb87bd0cbe199433790272032160431a900f211a070c70f909d073e157475f8d931ba91576013855d0b461f2441d85fb06d91ef600080571ed605ec75f908d007a15ac3de89751baa436c9bd90272592084c08293bb0aa51ef60bd8ebf1baa4dec06c868e82f7000402b8197009a084412788150f7a05ea599c213115722ac2af4791aad61e42452c1cb0775154e508805717810eee7b583bb171e407c0d1800100ae409433688a4877740945c7869307762e3c80f81a3204a154c349865f1c3e4234b1c8473218a403cb7f8b32877f0efc8074b8fa04a07f40fb8e8f299a3cea599c0271f6922961ab8b70912b068c0cf8fd6912313ccbf1488f80965b020d2c1a51fb1222626a84d9217d2186278929890ab13cc970484396e2015c4fc483d9926015c544421b977e015c507419d9ec63e0410d90148337066cbda8f5a8337066c0ce8ee51e49066e6f5819b1c1106c641e81b11fae066c79a427d84fa40241d48e1284fb0e841d18e1684cb06cc78e82671d9506ce132827d1dbd06c60d1883c835f06bc79a8deb03763c920d7c1b3035e06c470b41b39fae06cc704484188f62e3a41ecf651e0a06c47ad4837a0263ccc1018e849013089c15d47df9422215452647d78ca2017c113931a8fab16042c487268fa7210457d46a78a62130a330c3a70b4515fe2bf90e48c6300f4022841e8c5f0cccae045d98d5a059a22fc5d704390e0e6dd8dad090a35021b8c3711c2e06d47eb4371837206dc704420f9d56083c1068ebc858707dc80d417f873e0e0a0afc3a71f75021e2bf863128e500b612788150f960182000c2c307da021c1b8802d2032117c2ec80370ae2057c80f867102e6065c0de8f6b0002403c2098e0f26f63afc400821121ba20441278ba7044e56c2000c57d0ce2155c1d085a1111e224486e883b10020db475f800126f605fa0afc15f0bb3029c1b8445f805a40641b88087204e19a405380370ae205cc0cb81bd1ed6084c22f8f8b1c1e1764317445f8ae200dc0b981bd1ed6084ca5e901f01fe3a3c7668ebf084e3de2053c93d1a7500b61b8808705860fb4203840d201e3a3c016845f006e15c470794bd02e6407c0de8f6b0cc2409c9bd8ebf0112029c4004661810e117c1b88571006e05cc0de8f6b032e0b0c2068e8f080e403c01683ed0cc23afc0449477014f588c053466186e20b0c2068fb888bf0dc4161840d1a750dc68128371203e19b422f869306ae552c526462f9f4a035c75f445fa04a021c1ddc0dd06b50dc6846815fa97a021e16183ed1c3e0eec0af8371203218047478e0f0bc2021c80f81b90752117c75f937b28b6409c7b582131a01117e01080892d9a4aac05340879c3e0b0c1dd815f06e240643008e0f08be3dac043902726f6038a043c1a105861804747802107da19a42af8213101243743ea8811014e093c0438089212a3afc1128ba68c030fb420994ad201e065c1d186011d92407a300c027032e06fc7b5804b00c61f1c3e490dd10760db429b947e86e315c416183ed080e10348078e8f1c1e009c2f08601204e19e49bd8ebf0092022405387d70fa620f43ec9465203e0dc42c08f6b042202d42118943044e195a300c2c3081a3a3c203900f004e0fb4790901f08be3dac2af88090faa029c04387e488bf15c40df90e286e319d42c085db0ae222940df8d0f20fa195c116894282ff05fc1048f8a82bf40940af835b83fa3a3a0afd0250776375404992371c3e0d6c80c866f05860fb481385d702be42cc0cb8371203e154c1d48661111e225486e88610abe117c7b583a580d23afa1b8c197037e3dac2af82131f22437421388111d7e093c0c38ba686b7024c161840902be48dc813415fa01e157470f82c307da057c80f81b92dfe5194712866082bf175c33280270aba0d6c16183ed0ad6533486d81bf04c23dac0af855f0afe084c404880f111a22243ef883b106e18041b683710c5e1cfc35383a50906144c8148bd72d165c047df43bb9c3e0b0c8468d3b1e7606ac01283ed081a104c80c900f0ac60e8c1b68f1510861f442d180631d7e012cc028f6a858743f416183bb088b00dc2b8807f02e50eee69d8dc120323cec1618b3300660eec80f81ad088a02b404193411f65111680c901f0ce20b0c06b8ebf21fa2cccbce900f0742295452e94250d22190ca698e33140d0eee16180d71b82406479d90fd194e0eec7ab91371d7e406481384450cd239227abc2c301063afc87e8675236e409c2138f5713e5329e1618b3321fa370480c856501ae00cc8848ca7255a304c38051098586035c75f80331b82406487e8b330cea409c2138c130e0250945324dc18586037469d42c39b820b0c87e80e31f73383c766c0990fc90b0e6e082c321fa3b3423a8e6c9f4f055c4ef4ecd9c3e370474790fd058615c4862900f1d9a407c81690271e43199c7904ecda1fa1a0c736d4331c1d37061618e1f21fa435c01e93b7295a3e2ca0f92671d7e3b346e090191f4e0f2c4a392b5072639b42ed85dd0d2245fc30b4e6d8ae239b430c4fa7a26e06fc8138f6b0cd217642138f909b83) (ReplayFast.packedGroup 6 0x2a242fc8dd7259209244fb4dd781ea043ca848166865f59fc19745bba16e059a197cb83065e375c2dd8aef1d7e48fc7f345bb97060cbc39781291bae146c16b919b29ca3afc8ff8251052a0a4491f81670ba61744356960b1e9e23040ef85ba865f0cbc5c6cb8d029d375eb3f8e3502aa31544ad8b830652466ca728d8523fe3afc61e829504ae060c0b393bb0b2e17443568dd69c6b38d475fd4e51b0a47fc14a82930522059c96481170d5a433c86c8c3f03ae3d4a71ac72f1706048c28d82d729ca36148ff8251052a0a4412b818f02ce1ab4907960b1ad604dc4608143105a0b4c0e78f530c2e543453393bb1c693ab618e971e8473145c85c42338e06060c11982389cdb0a4cae544a18a3a1282317c6510c5d38de125823d0aa52436085890c9b271cbc09488709a831cb43988a3e9a1f0c0454b4cc7952e015c6504c8594f6015c6424c9d993a015c5494c81960a015c4f142bb86660aea5ebccc714992db663d8c7724f630a25b3d475056d2aa639882d0853f0a7ca5e872493b72bf402b89da92872bdc02b89d491bb1bec46e491b8fae2b22488c2bf139523762d8811a918712e421f48ab94ce1082441cb73022a2a8a41dc7311221208e190831f1571206606f8e5327765b6a404c53d27891f8e551948716cd1f5e3988aa88ca704544ef460184b20ad22d8c2930569034606881488af717dc41145378e5a1bbc4618fc6886b095c65843bf89961ab41dcc51317ad0db62ce867286b7144cb0542c594262a643168a788463144c35684cb077108265e18bc7178a2ef4289817b899619ca000c2c506ae387c000805706b605ec7b5893f204e082480f81b90cce2dc2104c35b058a05ec7b5893f204e01541ab8e1f0002015c9ac862f1c6e2dc45bb80c92bcd05ee1ad82c506ae387c000805702f606845b88231203e19c43339019204e03647728b510412425c7c5423186ae000402b82c51c3e06841ad817b0aca08c41df9018846305ec2b2800100ae2dbc118902702aa084c55180c516a10d6e16283571c3e000402b817b06b60db480f81b916e2199c81386e71e2a52b4707436d9c3e38dc1b6901906b60b141ab800100ae05ec5b88b6f0cd2115481387d716d90db6162817b0aca0d6c2c385cd058a05ec4048471295a39b21adce1f1d7e012416283570002015c0bd8f6b03422dc41ad901f100219c4333880d2032409c3e7883b081a52b49568f3b0ade0094b7f806286b7387c7b581a106ae000402b82c51d7e08445a8891b02f6159432985db0b0250846878d93044e0db429b8942858b0b141ad9019203e19c41ab800100ae387c1d48c670796324c0bd8435190211349d98c74886b406480f86710002015c1d4888318cd0b16162817b086a06fcc028f14886b05ec2b2835b20320b140cb8e1f0002015c7b583bf9e0a1804813435b82f60b1476680d91c1d08c62ed8581086a08c432b42c586ae387c000805702f60d6c80f82c5203219c41d48c9318ce038c1e58413128e31d41c8958a858b0d6c80f8e1f1d7e01240cb83570002015c0bd82c5204e199c10c90351926093c2b7840710221f6478e8f8b0116055405942c5877e16c40bd85db05890efe1ad901f1c3e3afc0cb800100ae05ec7b5857b04221f8c82186672032409c1df92ac86b73afc0cb83570002015c1ad90270432194c0df8809203219a40c18bc0901305ec78a85e10aca34ec20686148ca73afc813821902f6159470f80490002015c7b594771156203480c87cf0fba350432985e10c2a10347568e8e8ca705ec7c58e0f01161034765435b86b63dac0df8f150b63088c6fb85b086b716040bd85db0aca3afc1ad8c511b26153c4d091371032237483781d720fa20243294d938b0205ec2ed8e0f1e2a364c4d0435b8b0205ec2ed85651c3e0db42e489a1226e1484206840706b6312c02f4f1d82f6178430a42c582f6383c1628f149d9702d421184769077387c7478d3b2d9a42ccb7f453798a2176c83e839108823b2c7f5436d873e06840bd83bd1a82403c3e387c9004e437441d96c50a6e0db41f691369e0b084c455460182f64dec9568f150c02383a772c2291c1d0efe1f68407077d22ae33488aa9a830e7c1de85a3004e403a13ec27d1a813b7e02b8a5c914b22948a8912a9d97441c7fc47d78bb615944d0858d2842343c235927709b2314427787d6971f2e3c22b844d18c1364e2b893b71b26153a75ec4b509825132755c1bd01bd3a365dc962d177d392602b946a846308c44a14e3b9936015c5484e33982e293a404c65100be2022712c3771501385e64a80571515384e01b80e89b834edc0744d93ac4e20626a0d0111c2a0e9c8034d0183c63a12628c36106c631423c8c5650f21329e6aa81f51a452e9e71d8e83090a3a321eec43f07ba0e5c98b4b8f98ca112c63f4791a30e1e4246ec6bf103122962b68fbc83d33cbc7be81e91d011f5e88395c2874b484c917435ba20e49d20bdc17b204a37541d28223265a0d6a1d2c357211a05ec3eb81bf203e40946ea868b0cda0e9481382190306154a3ebd08d1baa40940fe8e8f0f7b024c46e94ca877715ac1dd474b82aa2c022d8c58d044643ba2aec31f19310eee2c3874a837706ec7ec417b86ae40941ad817b203e4094336800100ae3dac1dd81970aba035c3f18ebe8abb22940bdd02506b640940bd866f2032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad2159c2b305720a4caaa49c3962e11445984343862a208a07cc643207e0f6a069c0d301f2316406980f916f2034c07c8a8d005e33ec67983430f5e1f5cb918be081f3034c01780f918b600bc06980f913861cbc01780d301f233d454783430f5e51bc460882d1652353cb918be2965325845a149c39932209602b8a8e81f303e4184420995fe015c4ee40f98412034c16b8825167a31545448321068633c4ac882dd11a20cbc89080f8904b082439680d3005e0d0c3d788251472315c4e19076904b0b5c41289dd151617e4ac888d1224215ec3a2832f14d12096094872d05ae1f5c83b88c1105a449c41283212b221dec1678bdf0dd6094419282b4904b41dc46388870a362cfc07e8e350dde0b5c0bd88250b322c3cb188aaa8413034c104883d01a608240178c55151247fc66f8ca919e21ebca8a928484130824184497d9472015c617420981a600bc8ff816709c61ebcbe3820914722eb462b88fda0ee189447e88c08413144c7f088c1118e449c443931917be237cb3d86ef104a2f2207cd58f1991034e10480d301f232040ab949e841300bc06980f9041208c665280571535082606980f9193a03e4104823101a603e41048c348463015c51f420981a603e4104823114a2331c9e588d7110247fc8cd8a852fd62982118c4dd11f246e2104c0570a1e08c465086ef0e6200bc16b91ff233631ac22e8597287623fc86382088463015c4bd976e81a703e401780d30ce6034c07c96f9005e0d0c3d780d301f208c416b897d1a1e278c377812b17da5c8c50a497d8e62143c0aa87d716962b2437784cf06aa0c3ca1d88cd162a11546698b2e8ce7600c54d4231983228fa069c0f9005e034c67f938f047e2f9a069c02f06861ebc07c82d701a62a4c62e8cfd02521bbc5f6938f17c9034e8ff81670462034c11f8bb281a74e2406980af2e22311a118c2310ce6081c0e8831f17e60c9c7ca4673864e28540a780d3015e5c4453d42318fae0c9c0a780af2e224e340638bd481f319cc11880f9068638ec08a897d16022bae02b89de92fb38ec8ff97890aa625f47d98c3092fb3e9418f8a4d250a322a339c23101f21cb416b91ff0686059c4b086731476277c5488aeb06b519ce4b091ff02ce131c286815515de2d1407e867323364b242e9490d90d20fac8cb423184620d0e26e802f222e23741508d95069e1eca169d70722e508c607c82d705a625f419d805702ae47fc51e890d06320d0c11889db2f1228324bec02f01f21ebc16991ff1652059c4be8a3d02aa25845784b29a3fe1434619895f2e6a466c61349c39182449ca8a927885a71aec169490d8a1a015c39686ef2eae50ec66142d3805e1ebc07c890d23fe059c4b082d312fb1ab4a8a8ec285a71434b5482d311920554440919b22e62c4a4b0c32717063672486c0f9005e0b5c4868e33022a25f44e9490da3fe14344b0897d11ca2ca4b9a8ec314862fd426d890d135125f626791ff0a1a0ddc90786ad0ce64a1407a97350b320c3c18f811b2aaa136c15c8bb703062daa4b0c9792f12247c5e1824316e503e601780f9152a00bc07c8057193e270c5c18ee72ded03e601780f90676015c3d98a4112c23654150911692c3015c19d850d05ae2a642678c151dde258489a88c9110245cc8cd8a6292c31a8c35690b7150d03e601780f9186e25845208b831dce3cba07cc02f05ae3ee4a1b84dd12fa138c0b384c7182a5aa446080f9105a23744f28d4f064a285a4bec02f14a625f4c004fb98e5e143401782d70f5e0c24be28f211d965aa4464888122e6046c26d8a6302aa2c5a7d9c05714753e9602b831505ae5d5c7c8d1ff15013dae02b815713c93d5e4a9976e8d6b299c07240f98e5e14340aa8b252ea62464a3780f917062324598888107be4b4c8b99277162d0d761ae86b492fb25f4bb74f4f94823cbe0aa8af49e435ffc54c46bb86760c22017c3090d7600ba78ec23f1e0b09245a84ee5898e524a14fc4dd053a0a7c08b4ebf945e3ab60aa8ae29cef4ce40a84dd7acea004a6a7c12b1d5918be36a84d5116d0aee15d862f00bd1b0e361928897a3248452341f182521cbc28d81f097971a343c4869296f3325c582c05715192abe0aa8b0490e72f44b948bca906b055c4f047fb863a4ed409588348fc32de452540f98a1a03e2119c333046516ee2ff80a50a3614d443d8851224221cc9bc44a1821e1282197c6a30d5a16ea07ec0f5021e483c0b3402facfe03f40178a9306521c0c2d892c9049227f207ed67f01fa00bc1948bd30e0616c49648155168e092455840fdacfe00bc67983290e0616c49648249172d00be01780fd147a2a2c169967f15210b4e28688f72d522324440917314be136c5c1808100e65a8c6bb801d02ce4d0494f845514f103f6b3f80fc82b7136c9cf808100e65a8c53340fd805e03f45e994e505264b240aa8aaf168903f60178cf129ca0a4c9648d4e805f59fc19782d7005e28e451d85f901fa059c29c8e7681fb14343568745119222048e491732ba258f4518402f9c6a0cec16b832f0e5e375c75f815b0ff61f84267850d04c21ab4a90960b05a6232409691c901fa00bc2434ecb81ea043ca9081669d7f04ac1698e35a3fe059a169c32f1bae143439782d70d5a5484b0580f5118247cc964882d16c6174439782d729ca094414a829105a6077c7a74dd78e5e) (ReplayFast.packedGroup 6 0x5ee01783010aa6237c48f8f0482b7237c8cb413587be119c46593a714cd0236090935a805f023409a802f16f103e60ad97ae805f04d404680d3005e26ec54681d319ee2e0c192919b23fe16c407c829d176632dc671806b19b64eec5cb85152176245c666402f81a60234017813519f631643988a8d17c25de48c588d1063e429c93c8cf6826b00bc09a808d0ce600bc09a808d12c208c209ac6bb011a21cca50808d01a604d443982d702f60d6c47c8d41147e2a5c4f183212b2204ac468918b15520b3c0e7825117060c948cd829d213e16c41488355195e374c9dd80dd0cee0ad21adc873026a05ec2878155011a2d2c26780d3011a0c948cd80f9176616c458a8b2f15620174228944b07161674352417b8c6e034a09ac873011a528404680d3214e0b5c09a8a15147e2a5c33e89e2826b05545798ac91ee62d2a046c02f026a0234412817b005e023409a8c991706034c1ad8cf9137a0c948ff85b123360a745d980f919ca01ac65c93bb17323374356859d0a22245c667417b805e023409a835b19f205ec5a18a8f18b62f8c8ff8d4f19ca20b435688c124810d6e046802f026a2ca464c417b811a00bc09a89611931023618481350c8625840468c57147205ec51c851b05ae466c8ff8325187a059c5d9860082f704d401782d7124e47fc2ec82dc811b034c09a864312c21cb416b808d02f62a2c47989dd02560c84ac888d123164484554958f06b6073c5348167065e135c29c88050e8a253c721417b8a3625845c182d7233647fc192816701f22ecc14e829108f2017c9dd835d250a05ec1908b0f0b3a2aaa1aec1290a361cb416b8b3f19b20c841ae918b22422aa43a481cf1ba10d7619081290a361cb429487f511a21dec3be84af0c3a051411b842920b1023609a864312c200bc49391ff02ce023454589dd141e1bbc095972c811b04a428d872d0a520b5c23c9285136e26d45af8bdf167e04045548bf72b2620cc8c5882d095e1bcc3fc88d1118205143be945524820234314835c8c0318045b4467d8dde04ac5f6464396520c22150c8f300ae25ca0e9c7ad09ba2e0c1aa9753189e0a8433e897f0b6a074a31bc7ad09ba2e0c1aa9753189e0a8433e897f0b6a18dc1ed80c90c8642c411a463780be074e00e93bb1a9618dc0e94b29a14e034a39ec61d0c5a34c463f4135805e04d4439873d1e9d270e4f28057160d1cf643981350e7a015c0ab89d0922f11cc35a473d90e604d4069891702aa0c24396850d05ae429c51e8ecb259247cca2f873d1461245e396850d05ae2b8c4e890a715e21bbc2678ecb259247cca2f8ae50b3a48041978ae708ae16ea439c96106111cf62ce817b1c6918062ce817a8b231eb45d5458faf12243209ac13506110f8e1f5976e826b04d40698355064a258485386010e5e00bc16b82952592045c0358bd9183220a4069813506aa045c964832500d62f645c191ff005e035c06e8d5317ca02b42918091012a1cf214acecb1e4104d61a7829d0c0200bc8ff8167098e034c853872f0a1a0b5c5c183e301f2017c9dd813501ca1124239853510f64484ac7835b19a104d6300802f069e0f8c14e8b8301a603e402f93bb0b620acc02881911766466c1488961214e1cbc16b80dd056a19dc31b867b026a0a540aa8ecb15310f8e1a78bb323362e0c2d882b300a20a741488601005e25848ff81670e5e143406982d721b2433c0eb853b0a8a151c2c68591219a163c5948e4308e60f8c3a4843f118223244168881253e270c0aa8d4f142d163e533858e85433ebc39082a12aa919f626e90991b2e045a300c67d064a0a7414891ff02ce034c7b789610e5e0b5c5c180f900be18049dd80e5089211cc94f887b2242563c1ad8b2102aa29b214ec10504ae5b52148c29d05225b52300c67d064a0acc0698f6f0306466c2d880d701ba0ad4a0183550cee03e44b081350642374a15ac23701fe4d5c2a8413580be466c5c191ff02ce0c941598191031e034c1aa8f6f0e5e0b5c30e86770c6e19ec14a8ecb020a27845898b2d14ce04d45904295a3fe555415a860104ae0a542a78a6725c520a65f395b11b1d1f3641487cc9033197434645b1a13216c408b467d92c2034c5b9834f122e466c8538b830e5e0b5c9648ba900fe0624765829d020a0734a76801d065a19f43418819299e299c047887303a23ec410c8eae922f2dcc8cd80d3214e0d3c3978bd500d62cf45ec8c1917ce56c43dc891703ad306614e82912aaa0ada5f3cf291d892f664bf90d9032a2f6429d858d08e65eb259ec72f01a62dcc1a7802f214e2f5403591ff23362e0c16b80d701ba354c5ec8be50a4602b40488095167a1cf6aaa955702360adc2598fcb04b21cf42f190d10d1d2f965f29555020a299a5f2c2b704ae299a5ecc97f032a16343484bd585ae045c765829d1bea24925b9c0d31706258416b82b3233647fc0b384c717662dcc5ea858f01be436486781d71651163e8ff852317660acc5c1802f015a3fc40488095032a150c2a2858f0e7a16c47e5811a97ab5b6c86f926716512dce2398b731aa6039407380a900d6433c00e858f29312ece95e8e6d25912dce02a96db08e6143449f90df26b21c7c29d858f0b221a340b982b524a217bc12b958914ce23246578881063e0c8429a8abb08a22afa59ececb124a08ec4394b298a76150c2c7861917b2)) (q (ReplayFast.packedGroup 6 0xeee0df83ba874b1e741d247c189ee154a294c1fd0a511cf6046893a8e1b02343e042778e625de20d9c27703650c4602b831086ff02341bf470b811a01f20afc1b902bd1b6e02b95608db30234a0e46bb82ce276a352d177181519f604686da8ce7023412f4305811a0c12155c08d05550aa604682a8855b023415642a7811a0a9a152c08d05490c2e046830a860702341814307811a0c1a321c4131de118ee04690e08c6f0234a6a4601811a2dd22ecc7a71c5116c600b8e0a82030bac08045ab811a2652069c0d32ba90bde04682f684a70cc412941a7834e3ed22c7c08d1b4d154e2408d8a8a533d1472145118df24762274c6f91a6900be01792e4895b00bca9b443185d635aa1f1c161127509762a6825c86bb0c9c6ce435b93ea2642180c1a30e190ad69b887e523690ace6288e91240d0a7609482e717d905eea6797b302f5056e0468350819f0d5c046c02f0602033c0ad808d053a471414fca4b047a086a046c15b019e00bc180808d13ba2d040178ced05390236bc4802f02b6033c547829f14d228e418082a105ae086c8cd976f14b62a2c377883b17da023453a429f856600bc067815b06020a741508991113e0a7a159c02f0602033c0ad8a4b04360a74150889f151604544ee8241123e27da14fcba115150a7601780cf060220f40178301019e056c1258a4a82f7148485895b102f50a4e1ef8467274e3acc0988c2285230c7c554417b83ae0754a67809d083e14f40058b610709056e0178301019e015c0ad94e1192a20ac5e9815b805e0c04067805702b632540bd9789105505ee017830100ae033c6178c9902b63254377817b22ee322428a84790e6214a4094821b2ef220cc8c584e911a20f4cbaf8c7f05220ce423685b1056618ec44b429180ae086c3778c2f0e625de48c588d1063e1cf4218417b819e015c017830102b6325464c8c2f05ae0a4408a821b2f122bfa0adc02f0df616ac37d802f0d9e015c18080cf193230bc150883d22ee13748f4829f023e445cba988dd191222dc3af805d01ea042c14985950fae2d9c15b821b043e394c8cd80a918ca4824639413588923a5406383df01c201d491240f981f2117461340f988aa116c6159171185103465db81d1184d033e067815700ae056c01783012ac204d406880f913aa0d744ec838b08a245dc4ed850913a2512c43c887d224e0d6c4f093cb13861e74aa384b724264bfc2ca9386826b056c067815700ae092c4ef40cf805e0c040ad80d11b4205ec4e98135149a0d7407c8a471486114415a802f22ee292418084dd0d9e1e9c0678f93148904d6017830102b645dc0bd8a490a12131c4e98ebf022a293c26e86cf29c2294c60e87312336290c81e813482f7056c017830102aa03440bd8b0106ba2bec6d080f915ee45dc4ed835b1606496c57c92f9053a2c1a1aec52d2d6a20e423683db019212e427784ff01ca3a44945429d805e0c040ad815502f62c041ad8b030dde3afc3988da101f22bdc8bb89db098e143c228925b119a2be418785210c1a266414e91970b610d6e676802e86b31e9c6ca417b805e0c040ad917702aa276c23c8ebf0252143c068817b1606466c57b8359247e09245514359a2e621e4893887d08ba165c2928b070e6249ec1ac928110e21f4c30e83d30192111c95184b525fd05ee017830102b645dc0aa89db098e143c75f84dd0d9e5384583873123362bdc83a88dd00ba0c3c09a415baf12034209ac45d22e650ec43e86eb095a212494740d181a2015c0ab8135047a273209ac0d100ae00bc0ad81352d9e00bc471976f147a466c5189177146e14245018a410dde5decb688a34826b00bc068815b2d9e00bc02b831102b645dc8cd83e3047a0fac5068a13142e281c26385090e621bbc466845708a2282450585210c1a031cb53813482b700bc1808e3681a300bc18080d11b423afc0ad817b140a355c4e9831d02560d6c52994e105690d6e017917714920c0416b8aa91062462c88a88d124f6293c26e85ab2aaa033c07a8a4523364d84521417b82b600bc18080d11d7e36848bb815513b605ec58394e126221e745818afb0db22be492d919b128505ee01783011572074409482d710462aa4419918b0fde234493d8b0309ba16acaaa80cf01ea4f9c57c415b805e0c040688ebf05ae056ca70817b059f274c15ac115149d05ee017830101a20554580823f1571056e0ad8a051aae29345298bf513a61cc498c812b20f1056e0aa8b0716021f5c55c40d1805e05ecb6790e912da2fcc1809177233621a41f5815b01a2294c6488c37194631b428781d10b1e54d448f8117096a2ddc085859d003a02fc87b85011362321c85d845118f611cc6128f9c81a3466c874802f22ee0c040688a2f1492293c52195350a1223fc25a845708a22f4452240d18a1e466c01796cf21d20c0416b81d31866309c2c795350dde5dec08b84b51856042c06380d10a0226c20e9c50f0a4a0744398831f02522fdc55484ab0dde20cc8c58c69110213a4468944b07a61df43858c8282b700bc180917723363b940bd96cf07d621a4874896d178e28145d18bc3177a2edc0ad95350a1e1cc437781170b6212d407a830f24ba23345dc845112422eea0bdcbd312da05ec017830105ae074c15a8291047e293215ac02f060208fc64f429197ee1f5c3778c9a83a700bc180823f1861) (q (ReplayFast.packedGroup 6 0x3460aa808d00264c6406894ab157d03461a8830f12d5004e009835d01a2015c61b80f912a60cd44aa40f981f2082cb67842e8417004c1ae820b00ae257c1838c35185a034461b8c3301f236446158bd317d21b8c07d82fd249a139c8148449089a5e2c95480a3185219dc42a40f9885e004c1ae80571862004c1ae805712a621a4436850f0416004c1ae80571866133c07c853510f6169c61691c717a62fa2217c35d01a2015c0098c3684173c7c009835d00ae254c5f841d38a8e152c32a8f0c81a3004c1ae80570eee082c068851100260d74287805712a630cc6168be901f6446cbc480f9233630c4b6881d2871f18949b441eb8b3a4d42068c0d1011a07ac009835d0a1e015c4a98c2d10d2466c613838f018e052427984fd0a02140c0978293232e30a44e0925d0d4603d441592bb2bde1ed21c7d78903a507ae0f5801306ba015c105c95325dd07aebc4835d0a22004c02b83eb186e466c0f5801306ba015c4af8c2d184e031c4e08149185213cc27e86ca83d7015c287835d0026074e5d18c33184e5dfc615413588ae511a068c05706ba004c7ab401fa17e452c1534013803e1bd402f92ef2336004c00f842f026a0d7406897db03821c1c02b96cf066a5e2c8768307071e2ffc3719003167619fc80b8f8904163a32068c42f026a0d7406897890d55034600f86f5026a0d74bc4850f00ae034462f8c6f18f62ee422888fe81a3133c2878057171e14d443d85a7238e2fe45fe8b9f10763022009c01f085e1bd409a870706ba015c239835b06060b9c5f980132d422ffc37190171f1203440e891828027007c5f9835d05ce0c0c02b83ed002611cc217813502521f9c0e983ab014659e40f541d3826a1c1c00f835d00ae2e7c0e98c0883d714843068831281e07aa3f3c70717fe1b8c3d89028885f04d45e983d901ea0d74bc486ab241e042c1f590e9011a1c1c434801f00ae54d4903801d232e12d418780bf21ee25fc27985010a06064c4d8842f0fce5df48fa87730d464d8c43285a7224e21ec5b68b8f253d1f9e63c925d18d51aae28780571bae2ef447f8c90885f2f4cbc483eb21d20f640858869003a465c4bf819321ee140c28084f301ea04d4383801f02520d7428783ed08e6489400982e70146483c09f87e70fd6449c88a889726c61a8c2d54135a336007c09a86f500be4bba09ac35d00ae3b9400f97890a222f0c6468135180a0b8c39c8cc72d9e074c651413586ba015c28897891786007c5e98ca305ce074a00fd19b085e0d7443486ab00ae300c1718975003e04a4429886d06ba015c633870706ee566c1d580fb18ea028c88d8521026910be8cd842e913f0c1c3db8000885f0d7400f86ab0e0e015c21792bd259212d426b80f506ee227cb2d911b17f249745fd489faf12248474a911b047e2e7a217d789003e1aac383842f01ea227c1bb84d7020e243419a94fb12a9243626b978907d654d244fc35d0a1e015c44f917317f20fdc5b5442f8e0e10bc8d183768d97140c149442f80ae0d7421787070ba25e24287889f253e45cc3658bf901f63be244fc35d00ae21ec2d391c716ba090c5cf48538e0e015c183838f0f6e000403f85d1085e407a355d19b124a2434bed889f00fe065c434801f0e0e1aac0878377020a042c07a808d099e04a41ae850f00ae0b9c0ea800110a614d443d87e90b4e4f9c09f936323c2028c351894f1d921c24704494fa57a12d403f8869011a25dc4b28bb9003a253c0e890f7031a25cc7c149779242017cbdf490d913e007c383807f011a0d743da890c923f5e245e983eb123d249600f8707113e01fc046835d0f6e24361738000913f007c383835d00ae1744217808d003e1c1c1ae8bd30f6a0b9c80f46ab97a61aaa429c4491d2a031c0a781490f12140422146cb88923a54b2d80c707be110c1a9d0c306a51aae00f870706ba1ed4046870700ae4b242e89385085f58dcb418c6687b321a4bc490e907d658ca1c7c2e3038d061e38b8852803f1b2c1ae8057030e227c3998c9b2fb60d7402b8bc312f225dc287833517a64a5c0a7920712aa301430e80af018e007c6468c83098e03ec22a853510f221ec42c85a7197a10bc9c9936323c20f641c5838f0d551b2e0c3889f0e661b2a44fc35d00ae14446518c9b0a1e5e245e1931911ae22048b9919b18d11e3e06397e68a2321a42988cd719a9061e1ae8057060e227c288835d0f661edcbcc894b0f1e5dbc08f95352dd604bc0a480d7030e243244fc057113e0bac17184dd180e25ec8dc4511800201fc0408511193631a449285d10b36407a288c4dd010201fc6df85310a2237724c8c30b2a4925fe08b810b07d6253a4b9d61123ed2586af2880b00824fd24a8c30b06ad253e8dc84b510d2045c4789156921b0c2c6cc937086bb0d74a72912f0a064a5c1938d7d051e49143d28327029e44bc4b090eb27d9206e4a894aa86bb0c9c9d084e3271e466c4b0890d06ba359cbe1811f022e00ec02095cb039a0d54074825f0d0e206a49dcf151e5634ea493c7a31abd1bd606388690de9245e290892109723aca46ec32711970c2c1a8489f80ae30cc1758cc6912f015c6638bc52b1a3292439c03d1cf520c630687732d7a3422415c4f322a5209641682768dff015c17f82e71869096612c86fe904739fc3848ea88ff357d47ef47f5811a54923e9c51b1b25) (ReplayFast.packedGroup 6 0x2bcc1be8aef23fe2b341d5d67f257a2bd49028aa086fb004c039837315ca135c28e850f22e6165c22e887d0e26221c42492ed021e2b3415f92bd28bd0b4e0aa807301f2133c009850f05a60eac8ff8adf08e60dcc58a8707085a0df426b967f257a468c4028b4f1562041c072859d057e4eec1eb8ac887570dcc58a84d70a3a2d1c080859708ba21f4389888710924bb40878adf057e4af455842d385a603e403984d72346041c8ff8707085a147495e896108e621b440280e501320c2c9b8436d95a22c5c9028aa485a703e439780732346041c8ff84d7099e1c1c28e847b00264af48cd85d30ba225841d587af1fe63d440d4881315661bbc4cf40f985a659fc07c42d381f2004c16994b100265bcc0aa836c875714bc6c28703257a2a0c620436d80e6004c2878b4506e6207a169c07323aa1e8c0e09511221a5344009851d0a5e5eac962807311461474009909306e62274402955f115204cc04b978481f303e44c8801305a64fe216ec0bb01c90b4e03980f9132210b41be851d002605545a5837308e62c4c26691ff15ba468c402886d020e03944cc92d30bde2cb422882e481f3004c07c97ff01f21ebc0aa80730026143c57883732e460b4a07cc07301f20554009850f16922bd45a796a9119222041b99173162d03e60aa80730026143c07c8af315de41dc464888122e60dcc57240f981f2075e18594aa81f3004c1d582dd06da0c2c039850f2346041c0eb86a3234e2304464882d110209dc562917301f10eae48d8b4683af1474246826f04be152456c81d71cf50db635a8ada85bb5dd4039420bad921c8499b91508217131c9994101968e45cc58a40d18d5a082a067c10b022e00dc01a82ac80e7059c03980d102aa004c0808af50f4a3f3c0098101019e2bd2080c01302062bcc2639333159a02340808af10d5a0d44187820bace604e416e41018026040c57984c726661fd456640d182aa01cc081810101a201cc0b38013129a082c14ac7a51f9d082e26380130416004c26382950a1e466c19294ab1b960b5c1b68adf169e2ac407d86ef0d390db626380130a1e1ce45708ad106da2a7a14ac29515be2d3c45e8ac8852b1ce45708d711569082e56e8739169504060aa80732f7a01cc08080cf8f4a033a080c0d100e6023400994ab02022d2c5a790491591040604694ab23360d441878b830252059c009850f05d61cbc0808b4d052a1ab496481172aaa5c4c0358251056e0aa46c68194820311e4009928516262b1c00989150e5e04a428785252e3e564c0e8883323162c84080888111a211cc1e9944b0efa2cb430e8443087e4b4c25a810502350346853807382ce01cc06884a302aa004c5778acd15e203ec88d845d041501ce0aa807301a2059c263801307562b6c39c9227168d0eae06880730946489c0948167002625342748b4b15be03ec17183f70756446c55880a3089259e2274c4c70026143c39c9241119222048e4853522e63fa4224845515a20d945ed8ad4894701cc06887a309ba2724a8881c1221a424c08f40d1811a01cc068829d8f3e0d5a068c0d300e61e8c067407382aa0a7406881670026143c5778af115ea01cc56686b32e6a082e8cd8ae480e7004c57886ef12022bbc0b384c70a1e02345c184a323e601cc082801d04164d0443c8ae9224e188ca4b877e89472e0c57886ef12022bbc57291732e6a21e443d887d0d5a216489385a710922bcc251898d15d22b9c290846707be4e9c9128a67020a4b247f3429d81a2059c14e8155002613a432a8ae1169203ec88d845d0d97466c58b465589d2004c28786ef0caa2b6c8e380fb0d6640ec432898b057e449c2ca8aad265e22ec5624655a336195235ac7d7156919562748655064a52ac1aac3550d5705b418546558026143c32a8ad11576471c43393188cab5cd422e86b311fe2ad2274c4c70026143c56e8b4d2666466c5a5881b05a50a760aa808d00260a745a48013295608fc565429d81a202348cd94ab05390b4e5a28ac705a62c4a14ec01309d21bbc32a829d1589195600984e90dde1cc4287865528760c3c0ad46558fae2aea274cb450fae2b1a068c0d1210a106e26e8c4f257a5cc437d911701de2cd415b835d89d20652068c16701a25d3cba98b83011a004c79784dd189e131c0aa80130a1e2bbc57989010e5a00741058879224e0d44187877d0c4a52ac55b420b8a6a45cc22a8ae526822ba2068c08d01a21ea489e8d0b266e1be438840d181a213745c18c4f2ea605540b384c700262d3c5a4891905d630545928a672dca2cc496987aa81a313740b3975301a21cc40aa8129011a059c23c80130a1e1494105887910fa20b4893887110920f4c1ae94ab04ee2b121aecb832ea61cc40aa808d098e004c98c852d09ba4af483a94e9295603e454e805d25a6166c22e8d82841713746278b832ea605540b384c70026143c29a84490416244c969801d26822c4422b86b5163d082e046850f00260554263853508ba082c468918b04ee03e2105d31901f3466ca558aba81a3017c39881550252131c23c80130a1e14945c18c4f01a2234446b85a72242213c44083d301f22cac5a3883f289600741758b1f162202a43a491f30bde03d420d40f98a1e131c29a844900be0554009917327be11545858b19010230e2068c73102aa023400980d1165652ac562831f28a9)))) (q (q (ReplayFast.packedGroup 6 0xfbe14d80730a3e5a041949177091a466c08194ab0ba205542e98f13299e3942194c29b174a0a6c9138329210a040c8cd8929061e0c9426887e71076277c65d83ef1521134651e8a3b14820c8441843298536040c04680730536147cbd49681244e135c19484d1069e0c940aa919b0ba2174c7f98f5103522a7455987d7155913465d2829a8653517c0aa824915dd0a6e46e830b2b6e03e406989e3147e0ca4bcc8a9711f20c2c54d95912336590c03f92c911a2235c530835702ce03d42d388810f5e142492e917d289629bc5158a7b05360414656432981a603e44fe830b295608ec50a40d38e7e2374069873f0651034e44e81670e7e01cc8cd830b2956034c853835706a20c3c14a8b8309a201fc95e92c921325a7407a8105055e173cace832d089211cc236924d0d39173e0b387c32ce623da268c73f06160d44187816700e6134435681eb0476284a268c50d09a227945208a1705d21fea268c4c70b9e0ba451e8a3113d6167426845cf8e5a131c1dc925301ea2304464811b224e220425a877d24b24a7c433861d2c6a0b1214ac73f06160a5437188a90b9e22bc7c6807f10524b522e7c87f1e72533c2e740d38e7e227403988cb01a6227439f8073061652ac0b384c70df61374bcc911720ea03d448087250d4622f43f34901a97a2284466cc3f0aca424a465c73f0616059c14a841b0f5e1b8c4549028917b1cb41dc8de505d217e451d43298652232a454c6ad0d6e28a2450d1b5299e39ea44ed1ff03ad1a7654c8a6d058a29e4396861e83af590c0eb449f9dd6127a0ebc1d70e7e0c2c0b793eb0f7e138e01e8d0883af590c0eb429585f60ba450c41d78e7e0c2c0eb91b51cf652aca6741d789c6075c39f830b01f20a5423d84d706ae0d44a55811f0d020c3cad894c91ae624bc4f589fb13d21a744ff46b581321ad2414c6851b811eb691a84732ca61a4c2dc90da827f0a6409f4591a1662282271c1d70e7e129e18595d486d315ac85242d38a3a0da20ebc6fb03ae1eb487d859109aa2b04a07873f1ede0c2c253882883af138c39f943705a603e4a1b850d03ae277c4e789e50bf20becac488c9110245cc8cd89d483af075c26a889d14224af411d89f8913b075c2fc9437113a0bec45488bb847e285a454c50d2b1223044649127110222fc8b9919b140d227611f8a00912f228c5c541d78e7e075a190cdb306422742243c4c70a1a1ab444b872d0dde134492c95bf119a23442d384870742441244bca63138229c2433ca5f026a29b23fbc44b24c218b425787f6831b06340e24853947629acac08a5c8c4b133c3778a01143a289c312845d26d120ee4188a13048627ea418c4cf2232207c3989625122247aa40fca03048627aa409c51d2f411fae07782b68eeb03243ba4435890210d23f3ca17152a090c4ff447d9c3a017c2358f0c84f311aca8c426387be11f20d9cedd036609e41318ec68f8723ec03989bc8f5713ec27a936523f51ea6548931914791d0e5009319143115e62bd857918291c4e1f895be8e2317dc3a193de8d970f5c54646b58f860772038c071023d1a9e28d80fb0d6e5eda34ed5832655195615680ef054d00be0828257005d0c861908d508beb13a41a84187830e5d8a07ec2eb01fa01f2274c2d70e15134637786ad2cfa4962254c4fb23f6162c35344a385c601f221fc51521750fde26891ea87df2d8cb1243d780fa0f5c62c82e3183d0f5e17e82eb17dd0eb62208443072e43ba1d5c07901be03a423594d686fb27a44fb89fb13e2566c4f7437b8dde4d3a1b6c2fd00f907ae5ca807313f504061568101055104fe14b9083093d040614b979481f301cc26b8155027e004c1be8adf02022d2c07c8b2306da143c14a8b4f0dde466c95e8b151562115c15f81ea86db04fc080807308f6004c0aa8b4b06fa2b7c26b919b257a0b942e88ab10ba61ebc15f8ff285cb0ca40e0837b2d7104fe07c815507560df417283ad07ae04fc14a807309ae133c00997af257a0db209fc72f05d6143c09a887910f621f43f49121109204fc3a443d7875a01cc26b80130a1e2b4c8d486af2f5e231c5848887257a592c55343ad899e0bac009850f075a305456d91a9119222048cd813516210eb603984d70026143c5698b1f23521abc46488c71102221c95e919b22e633a455242e58202004c0aa837d15ba03e459083ab05d60fdc5a297af1626133409a845710f221ec43e82e50fd2212409fc457099a01cc26b82eb0252143c292811f2346017407a813f07ea0fbc1eb83ac87ef3054266919b16250eae0aa810101f2004c5738af106fa2b34009807309ae133c95e83ab28be17d4577437da3fe01ca1bdcd850e0614bc8cd92bd21ce1944620410180e604048ea82d2820303e4080815500e61354009837d257a429c1bd8aa115de090c55b43d789521f4a080c15507ae004c5a780f900e6143ca1b919b214e04045a3837b10f25c1456443d782aa03e44c886fb06fa1cbc03984d508f6004c1bd83d716922c7c56292bd23360c7c588971b026a2cac43c852d105a412c658437b89aa047c8d186fb08f60c941bd8b351b96389caee87250a7e50d42e68d9f09d65e821ebc2eb0026143c1eb84cd22e6305443c8b252e0a2af21ebc0130d96004c8cd8b0915762cdc6e6437da86e01ca169c329124d03e60aa82d300e603e426b84cf0026) (q (ReplayFast.packedGroup 6 0x25240bb91c701f6445476784e7118e080c3a243b987720dac03989bb05fe0c844dc80f70a9a150436f854b20521e944d986132ce10ee61b5807313760bfc19089b902ce132c07b8541001e01f43e183b901ea12b4964817286d70c841f0805706d626e4039897886d70f8402b836b28020f841b583e287c30dac46d88b90642045447b436b86d65e241f5436b87c20dac47283e70867017c37688df1336107612288f487cf0f841b586db11c90dae8c0836b07c30f848c083e380e6392a1f0c057064225e4150801328010ede1a5834d1fb10e761b089210db50cfe47280131b410c8602f852d29d10c7626693dc862f01cc03e4313838235ba177c3e121a2105a16cc2d9156e2ed418d8ba285b30b6418b8d4885b32bd418c8ae285771dd406f42b7899e42f214dc6ef23250a1e22b921c845f131c284871083db1cb435984c70a12234446985a72242221c8be82870e8d07a60de82b683231e944a84189a4661ec20acc321071d03860fd81e51f063e243848f74814337540f081fb1f59026e41e85fb0509014e0c8851f08f6135c4c787030312567c0ac83350136014cb7e81e880a711ec26b898f0312147c8df8191045e026c04e81590f12025cab180a12f420edc381959f00a6038204dc22f02b21e2419987030312567c26b91bf03221ccc14d851f08f6263c2978b612bb607b41b7956301360284bd08053023d0a16639805714d1097602b8a6483db064428f84d7020e07a624d80530239056639996b90e0614bc0c495d92b3e126426b91bf0322123414d851f08f6263c0f481590c9a5e848a1825d00a60edcab181ed087603820f6c29b0e0614bc0c495d90e6646fc0c8848d2b3e07a40ac84992d72193412e956308f6135c4c7851f2f420edc02982ef289203820f4c7332d7206448bb851f0a5e195c1f19102831308bc3cd84d7237e06440c4848d0e66489c14d91770a3e11ec4c7852f19c20aec1cc8479050a1e243288433086e141488181e901e20e720f4c52f08f61ccc28f85050f3645dc08396fd2ac6027485795dd2f4214fc88591770a3e10743af86a5063a015c16c81ed067e11745188943062607a219fc05713ba57e40f442d99a660bcc16c845d0b2e0cfc81542d980ae28c416c8a1c863b07b418e81e904fe286c1738be8863b0f9c22e8c27176e0c7457b43e7985e57dc57f4285845e0aec8df847b09ae263c14d819107320a14399851f0a5e468c083801d0e02558c1f38505013a0284bd09427244e0a6c23d84d7131e0aec1cc91bf032208bc14291a3020e0074ab1852f0e66147c1f38505013a0284181877281431b5c36287570142153a142c29b08f6135c4c783990e66064428f91bf087a10e41429449012e587c24e8d130d8a1d5c42b854e88f31e0419a90d302a10e76857849c857711ec26b898f03220e742978703114e047a117d1bf03221ccc913851f08f6135c4c787030a5e43b4917822f2116191415d855318c50aee399851f0e0648bc8df847b09ae064491390a1057608bc29784790e7a4d2c65844798a3e1dc46c3930e831346fc24692270312015c15c9227002620f215ccb0102aa324a117c4d72142153c1818d8683131ccc0c8829b0a3e11ec26b898f237e1c0c297818905de0564199961f0ca2041cbd082b921ce014c117836f076e5a220c4d1bf091a11e49138a4d0e66062494b8fa6831346fc0c88703091a0a6c8bb851f08f6135c4c7852f09a2277c19a929b0f2e0f8c62081890cae10f40a844d1a37e12349138a4d02ae11e2246d2270c8d11e6913883c87df30cc02b8a3c87a7055c50d42e198020b8c617427f85f20b841768a2e83275234551419187a61c1426b91770a3e11ec1f790f10b1a06440c9818b0b0e14c429784f52f52358423c849d0e4a041c13f848c898b2d4402b89e684ff1d7c6d58dd91ada373c13f859e891b1dac0b68339163911e63ad87650d162d621f7c7050a8a45dc15b95dd23450f4e38285450a860a6c26b917708f61a941e982b729aa487c261839b1d26151c26b851f08f64dc473d86432f42126c3a8810722d90f4e87881912982529ca6994c8871f411c334866f20a50c86333867120990b56009807c8537147cab941d383c238e42428e62825704ac0e9964300e5074e14d922703a6040c54a881b1175074e16a812b0536074c0818a3b2c864af48cd979902ce1314518881b147a142422e832114061bbc1c741d387a6074c09592bd0652137450943d3853604ac16a873103a61bbc08196432336059c284832906422844a1d8a0686530c940ad8dca83a7074c095829b210a4d2c52f81032c8613343d48a9102ce235c22e850926a5074e09581d32c86059a0e9c31f24f6235c440929f089223442d3820702564d2c28482d50536489c9648103257a01fc07a81d3096e0cb4074917d2dfa4324312949d14ce0624b4e42d585365f140b69724825704ac19382d510360a6a16ac15b1acd04ae19494ab0536040c1f79085025627e411f89e682570a6c08183ef05aa04ac40f8a3a85ab2a441218a1282570a6c08183ef0256277c12189cc82570a6c08183ef244e04ac1248a94825704ac14d810323360fbc5b184cf0a4a1cc419086ef2c4a5cf4ac886a311a2235c8c588810492289c508917703a2059c16a84790a124a7c128884f10a61124154870d003e0f4c290860f082d) (ReplayFast.packedGroup 6 0x379a017c197013a05944578b8302e614f42b8856b005e10e421b85510876067c44a81a303f63fb221dc43b1eda06dc7af443b83f607947ac4437886e342221cc93101ba39d40db819f1cb207f47b6417b801e22aa017c165032e22bc5c181730ad614ec04e802f02f606141b8812b1eaa0b9c5078325847e2a220b2c09d06a200bc0cb81651cf646d404981db0a7a150c19285cb125e087c4504325832e13746278325125e466c2e64325843e06520b2c09d005e065c0b28c3f02f60c9449790cf06ab41d4aea4325987e4304466907482f70274a554165813a0d44192809d06ae1d5cba5802f02ca09e4153809d06a200bc0cb919b0ba20abc4974165801e0d5c3ab826104de09ec91595dd26e24e04402828c813b00bc0cb858f06aa0d3c1858761013a1d94842919b0ba224bc15787c4813b065c2c7802f013a0c2c290835502ca42c419296bd1a0605ea0b2c30b0ec205941aa834f032e163c4e3402facfe040c0cb830b005e10eca55835706a22e0c8ff84390a4605cc2b594890a7615c4aef8d091fe202b40ca8091012a35d47e58505023612ec6bd402f801e11ccb3f8103032e429c185843b29560d5c1a88b8323fe10e40b9856b291214ec29e853f0ae23424017868d14ce395432e431785fe0c5a21dc197115e0d5c1a88439869e10e4a5594cf1cf638fc34081b71e2510e61a79371236a178434284379cd2076a17dc2fb05da2942219cc810bfe10b657c805713ad10961cf85cc86870d0cb438b06883b3a546328c7f08a6324a1f1ce4907c50f9e02b948e87c72ec44e543e189ba1c921dcc2d700e61c2a144cea91d321214720428198ca015c52d41ff9e9207fc74d41718616003c04e83e70f7614fc020808d20ce05c41f0828106fe0a240b683b91a22559c05686a502ce10741f1807314da17ec548441d8d6607947e843eb8d66415484d906319690f9e9648171813a02340b7800d02e214fcb2383e105020dfc3df825f03ca3b4a1f1cccb0bf633c21f0c00f013a134cbcd800b2f92003469c43d383ca0f4c133852887a707f472d43b98d4a35a2158cf110772099c15843b99ce2078c7b8428186fe027414486ab1fee0a0483084d321563bfc1338fcc85030a041348eff1f6e3f32158cfc11db109c63e682c6813b02741bf40d5892a148a04ec27101aa0274144808d0616304c0b6825f215e1a7c3b5851f12ae21bc7a982811e0109c606a809d0aa21524609867281ab023404e80d504e20d52139d4c51a4109c6192922a81ab0a24729409d85120274729809d051202347848f012a0609a41338f5310de255c864830b012202543a98b611a9a07946b2409d86aa0354144834f06161d9c3a983b9013a09c4608811684e339141398ed0813b0ee485882b11a3209c4282809d2dfa0cac0ea43b99dc20ac40fa8da884e7099c49a42719e0e345a06ac27105620a2425f882f01aa39f41398e468513023430b816d0eaa1da43b2876105121784a19967721621f9430a8fcb1dd242846cd42898c2e0f4c3b2816d27021d843aa808d05121d84138816d011a0ee44ab919b13110f4e04687832ed64d72144d5dd05110ee649b9036873b004c0aa8b2484cb14342678536836706cc132436b801e176c2c491fb0a9e1a5c3b7436398360d86513801315b60554513435f89e24eaa190c0570642300219fc057170d0c8600996b285930b2402b96b285930f4c4e742a1a7d6138c0b74279825609e2101c203180109e61018c01144a017c3b0829c8407015c512418994562e0456f8013183d03de0e590650389017e03e82e717dd006626b96eb001f0064101800f0256006200ac2f900f9003e00a800f0a3e0064212895b05ce45dc03e40198312006402b890700260a8200cc18901ee006402f836111ca236c471892104f223a415088e7063a21e489393cb086623ea0c4c115003103de0078019020604541b0805f06c60b3441c83eb001e040c164400f8642062407b800f00310c86190805703120d8402f8363059a20e41f580192c76236a190c18906c2017c1b182cd10720fac07b94a88313062407b80190642152c2a385410c2209e42e4833f12c625ec4b289750b2e17dc3db9056867f015c2a0832104f206242a5861101ee23d447c88e90bee1edc19f4279802a0c8413c805e867f006419085470a821724a16905683130c84216801481ef0054190842d0256152c2a08619283e26ec479899305fe17fc052830b1d11006619089b911ee004cb78401581ee0ee419f801511be006402b88f5064203dc1b587b70a820e742a58611002a237c2a686df00be0d8c0c490610cda4174a9c95f08313015c1f0401980be0d8441c401586d603dc00c83e7002a003e0078d52803300541f3839d00be0064b1d890b018e354a00cc01500321c7a00dc31924b1006600a805f0c7e03dc1b58321031218741f3805707720f8c2a685410dbe0d7c1f088fb208a24b418c8712802b015c20e400f80be003c00d8019002a031c08a953e87cf0e741dc832106d626b44e28997098e0f9c4df93df10f64484a96895c87cf0ee4190805f1aa6031c718439d877203dc19f839d00bd0f8e1b585090a1a26ba1f0c36b0642003c00d8019002a23e447b86ad2a850ee615080f781ee080e09588f281ef0dac03989bb05fe0c844dc80f702ce15342a086df001e006c1dc808d0226))) (q (ReplayFast.packedGroup 6 0x35c339865d013203e407b96a104b6176435046738b5a57ca20bc4730bc6191c20b85010ca3031c0628473246a1eb421090db0a76052c326c7890cb9179632380c7018a11cc2e197e90d1a1e8432685e30cba14ec91a90db0841105e2399235082d178e05c80bf0bca178c09f464d818e031405c80bf0a6202340b4937b003a3424240812f01ae422caf9865c85d3173c51782e914a1191e239862f276e384c9ae462f817202fc312c169003a184608292c88beb3a040f18f7c8bb30a8c775939c8ba71ec4707413f8a624e5c00e834f008a106207ec0fd027e4e722e7c2f505b628fa2e5c557074e069a26ace731c8209d47544361885a0a1415cc15502ae29120ebcc9700262aba039c07303ae293415c81d7149a10bc2d541d780ae16ac1b085cf0b95003e45186d509aa11ec317800f26ca075a2e5c0571476172c1b08a912796234489085d315263c8c7c845d380ae172c2d5836114762a443da93cb11a2169c2679177150214240ab89df0ba61a8c24580f507b1174e046882b293a033c24a45cf92da3e9a1b0c5ab06c2015c2e78a91057a172c377815713be5e2451d93cb11a61f7c44392bd2322135c54045cf8b56015c0ab851113bd172e64f8057152916ce0398555907a04ac2aa8155025515560ab8a4c8257155409585b30b9301cc58045b3802616ae039883c82571554526812b1511155602b8555152a277c5938057151216ac5e983608b571ccc130859fa52e0cd4bc493a1029e031c4d1825f2205163e39682f12d5915563bb80570676277c28887b48a9f5cfc00e454d864e1c922a5c06503c2077c6aa454782ca1034728454183f63a7a29bc5871b1114a63f28f1a89cf3f64384901a89c707840fd8fa2895312a40fc81fb1d2e3a8c2428e3c83a734940e98ba703c63b5c2428f7e83a707e40e944d189a615d4a5d8116897f12d42608cb0858742cc9f590e10585107e20f8170895b02ac5c6432b86562e92254cba703fa3bb480584852045129e80981f71e65126e2f38098801f003c3d54499801e12a224ac00f130d124e0078c488417003c105448d801e39da149c00f0525121e007879088f3003c45243dd801e0f721d2c00f074910f600793e28877003c4704439801e124a20dc00f0e550fae0078d0487af003c34a43b9801e2d4a1cec00f13510df600786d086af003c9774355801e31321a8c00f1af1094e0078252869f003c533432f801e3c0a194c00f0bb10c9e0079150864b003c6884317801e1552172c00f27710b5e0078f5c852b003c9694279801e5d4213bc00f2d3107b6007970283d7003c99341d7801e16aa0c8c00f0b65062600792b682db003ca24415b801e21b20a8c00f23f5042600786d28207003c8cb4101801e441a07ec00f021103e6007918681ef003c8a640d3801e0542068c00f20d90266007854e803b003c00e405f999e0e74538402f813201cc0818191005e04ac02f808d2955017e0c48a2505fe01f2017c12b00be00bc0688351061e01cc081819100fe42644d38099259203d451280d30a72059a02fc02f00e6040c0c8807f2132269c07c805f18b22f8467b904919f5017e017809900e6040c0c880f900be14e40b380d106a20c3c96480f501ee03f4b398c5a81ef0bfc017809900e6040c0c880f900be14e40b3851501a20d44187807f2132269c96480f517be33e462b812904ee564c4198ccb0fde5a4cb2b40d395162a34b398a8e81a300bc039810303220264046964302560ee4512407380e602641bf802f00fe0d52039c81b001e026413c917702ce00bc1bf83570f3e5d2c1a8807f21324b2407a80d100e6034c5ef832715862f8c5d68bdd0996466c091959105ce5a745e488d103160abc2cb87e90db25cf49f391fb0d4616ac5e740d3813209e48bb80d100e60dfc1ab879f2e9608fc67a8cf120923152068c0d102560c92068c12b141d026601782610132590c20d84a72cfe00bc04c964302ce04ac130841b00fe4b2407b818306160f5c1ab82950d950266017809906ae0984842810300fe4b2407b919b1036062cb218d6901a2075445940d189a609847c695e10256059c78c87791fc902661309085020600bc03f92c901ee05b45d2809909ae136c0b38d69244e04ac194818b055e07540688e2d0f7648d472e8fe52bc2134c1f540d1839a575cb088f1681334af4017c0d1103600bc04c812b172608fc5aa40d181a20c2c04c802f025652ac4fb8b9317322d543eb8b6881a302644a887a3094d02660818191005e0b5c04c830f01a60b9204cc0d105ae00bc08180990202056c4c881ea82b7059c92c831713ee07b44f440d1805e026408082d702ce144c068815b0fea0c3c0f5832f0dde495c468912122020bfc17489ea820327fc0398b988133003c0688805005e034423980e505ae040404c937117ce0d3c172808d03ad0b962fa89f68133003c04c886c85af040c0178b9713fa004ca3040d185ca040c01797af02ce03441a8978f02b656b416b837d062e0b54a3140d185ca040c0b397af005e0c3c18583572a4a1e940f5843900e62e5c0688b98887327f424389f685cb040c23d84d723fe0b92080c4d7115e2e0c08781010dba05ca172c02f05ca04ac1eb89f6886f0784ab44201844e4cb20ffc83703fe08041028e4e85872184aa7416582ca0b0c79a416583e607ec7a6409d83c2) (q (ReplayFast.packedGroup 6 0x9fc0be82e705b6286a2f8c6fb09ba34da24cc4991a3517969bd80e48b3f32540098a4e89d33b3407144ad80261d2a24cc51f12ad099e24c86650cda3bd47e282671fdd12667fa849904ce3bcc3338efa89333f0c3338fc8890f137445b44398cee4a5c3d843438cea1a0424342d986860b62217c1c121d9105e22c8c648773102c46743ad846e0abc11a438fa4ba1aea1c6c1b91a8d0dfe00981550859097e32f845b08aa097412f4309883a015c31242f389b21c9212fc38d08aa31ba0c3caff15f61154580416182c21374857825f2d920f8429f81868587041c00e420380fe0aea0a0c08d02820dfc10141d38a2644020a0c37f03a6050417941d383a6004c161808d06fe286a16bc64105ad0c16b67859e85e7023416442c386760c0a0e9c02f011a2d94567417d9432015c5f441698cee21cc68440cd801e03343c4817b075a1ee418182c3001e03341d681690f720c0c0be87850a4256549644169875a1ee4046800f019a1e240be8169171906460c881fb03c23e3a0c8d00103ca3df20bec00f019a1e241d682f3032242cc007801302f615c41708757295a05cc290879b27b601040e98a49198a3892066c3ad001e05ec18285710bb60b842908733019a195c18187b90b1616343b783b909a642ac9ce817d05ca52ea0bec17d11e20072182c3ad001e05ec20b838f011a0c241828d5f0a4203343b589a30aea302c372438f882e003c1c78f0e882f0eb4007878d06061ee48dd813f1ba90ee605c841685e7003cbed82f2875b5f6c007438fa6f60642179c17b0b5608fc10d42e985e617c452540d381a62a34b2e8a4a85870b840c8c4ad1a1104fe37f82e881a7015c61782eb192d03361ef8467274e003c2908733122e04c409f400f82f6003c01780730322033421784e90586034c23383df2292015c61782eb000240647938671203d034e16180cd00ae00bc007817b085e13a40c88659018a30bc1758001006e034c183d6a70205034e0628011015204c498f822701a50b0e017800f02f601cc0668057085e326416184e903220bfc81342c38c3a188c4c08c7e819b05ec03980cd0c3a2604bc48c20819b05ec039802f05860334525830708ba11545219159148d0c1e01780cd1496294c0c8892d0a22293a066c19102f601cc007802f019a0c1a1b5c31514710c1e18485f905ea409c81282e18ae23432161c17b00e600bc1618a17048a294a161c19102f601cc007802f019a0b0c52583070cb2291c22a82e120a213342388a42860f292c0398467018e46241ef83ad22923974521845d0612343482742e18a1a1cb422a82e10a690b0e0c8817b001e00bc06682c30e5a04845fa877d11a2462c1838a0f242e28e2183c72d17ea1df446b8881060e04bc09880730a1a45cc081800105be2e42161c07306d614341dc887922e643dc0a48869015e031c32c82c3071e179452c905101b610e21c7c47106e60e3c82843b98e5a449c3be884d061e053405780c7179a282a1b5ca4b23ca01ca170c879224e2fd43be42c3ae22466c52b4191819a05ec01785e314a2092c039417d807a383a066c17b00e6092c06640fd805e0c0a066c02f019a292c17080cd005e292c2748521001e05ec61780fd0ede1db439a87370ae20b9c00094bd29760c943fc8c9481fb0334017800f149613a46178c9902f601cc2ba8a4b05ce1f5c000821b02fa52ea066c02f0026294c07e80cd0a4200bc007817b246a0b0c0c880ab060640ca0c8c01318960644bcc8a4e819b00bc0098a53019a03f63988a2e819b00bc009896d149e0ee4290800f02f618bc0b5819108ce031c8c483df12424e9c25a84c101fa033424c40fd924212d41ef914908ce4e9c04680a906d60d3c07e90be8323133c529807317ae291c940845511aa235c42f8881253e14d452484df032246b4521436b8a42119c063918907be24849d38d4306d612d424cc499027d18be4f6824900e50ee60178303077218bc2818eb48c5f003c29085310ee2181c2a88f3f1b7e07e469643b98a42003c72b808d1f19003e017800f001a01040bd87b509ba0ee2312c5e514ea114c52d45e588ba115452b438f88aa29ca007c17b0f66003c23887b509b20e3c36785e52166020c8b245e588e20e3c36786251a7e505a1c7d2351d6205ba007c17b001e1ed41c7862521aa0c0c29085e48c4b148404686cf0bcb1dcc8fb835f10c2176606c8148871f05ec3da896d26b9003e0bd90bf0f6a1ecc298800f246905660ac866d071d0b8602b842f05c201f229dc521216605cc31d835f2aed105e0548131263d05ee239817b01ca096c0a494ad2166224212dc47301ca02a412d43798ad61a3212dd6a71cbd05ee0bd825b082a11ccb3c825b02f610542b88473297603a20bdc47302f60de48598421095a53345e54379817e105c2ec417b84b61474239817b082242cc1bc90be82f7176423980bf018e0314210817b0c22532ca66853b0a7a20622f1c0570026325a2ecc25b09e611cc91a842121b6438429e856b0ca21a3212dc25b0bb20034a0b812f0902031c06284730a6242cc0b982ef0a7615ac34686930c9a2e322ecc473017e0d3c05c8e130039096e05c80bf08e6191c12d801d008a05ea12dc64708e6096c346856b0c5e42a220bc0b90c49096e2f28647018e031405c80bf08e6178c20b808d02d605a49bd801d1a12) (ReplayFast.packedGroup 6 0x296c39883f6865703b428242bf8412116c21642758b8e4b0a134c1bf0a6d064e15f819283b7015c2474141897627b40ed83e6811b015c50a8245152500366c7832b03fa07e40f190251f5a05040069061011a010444c8274811b07f40fc9025011a0034830814103c63eb40bb853f2d8e3f341348ff686570cac75281fb1d1e02340a0800d1d5213540bb853f2d8e39cc1348e7e89ab0504020889909a917ae46c8af915ee2bf44e08afe8bcf31dc02b8a6c8bb7188c17d83628a7700346e18d0884f309e4b5344bb96de015c4fb44a780b2539a242cc8508a617aa1e6c4a703f607cc7a442a583660a9416643c7807a14ea1c1c2a7059909d67e682751dfd076e0ed8b6e836706cc76e4347adbe1c9a14dc6a103f2329a14cc5e70bb639ea0b7c32707c1059eaa0829a82c70c8c3fb40058d72001202dc0850395001602d800502de02340b3867302c6348c0fd8d2882cf12c40b384b90d95059e00280410ad603ae9a5817280b70014020816f011a12e425880eb0c5e024c35f80d901ba016c1e6813d837e5332075c4b9096203ac1e680dd078d03ae0028673068e05ba002d08902de001414c8575097607a4a5d40a58d0650ca002c005014a05bc046862f2c6252b2052c6c521ad00160b7808d0d8a12e425880a5079a0f2409e80eb000a059c341943300c9059e23d84ed02ce13ec3b98d2907062a1402b8c8e814b029401b85712c6205ca052c16f011a1b14052438388f612143a083831245121624283f51b8a1d046d644859a461d04695413d82de03ac242800502dd03ae0028d2a814b13ec2768773014a04f41c180eb0d660814695413d88f6248c5428a490bfe0bd46da40a589f613b43b9847b027a1acc0b380a512451ace1c180eb040a121668a84851a4d029623d8057014a323c17f8d2282df1acc01b808502dd04f66a28d2b027a36ea359c6b321111b462b590da8d9702141e646c588e21afa032c06503c6078469146bf897212c41e494bd078d1ace0208c0c8d431a8465346ab9cce0784743469b8d36078474386671d151a6e73586671ccd17d634d85f48d4b2a640098cf88d4307cc68b40ef8d161954077826f05991a7e0f98e4c8d3b34047c040f1812e05b40788132813b07cc04e469b83f207847304697821e53f234ac68921a22b5c30a874d1c0d1a2e156827b05991a263ae84150c2d016e25c848100b506ee80d81bb1c3119ce2b891cc8cbb208c75046518bc215c430c463fabb65af46dc43dd987e58421b1c14b1435071e0e38f14867f1a0c8da42b782960ada18ac01318010b360a5802f056f0c8450d41c781424edc707417d9e2a436c70741699ade13fc3d0863f08da0b343448ebd07b9052e02b8a2502960cfa0a6c79b258e475c3ea86450201052e0a5836300ae5e241228a008297050402b833b029628b4217879d0f4205d40b4414b80ae28940e3877700ae0534510865106765e2400c851102fa28041888a23171a052c9d08a290f621cc4b8d850900120adc50f834f0892183442a41c78eee015c0a68a210ca2071cbc48a01062240e20e3c6512f62187402b814d144219440a08315200a050402b833b02fa071c39891250c3e287a18ac057062a28620a6c651018e053483881311a5d194602b865123362872328c057066a28b419d817d0e620cc4500830f144a194451086578c5a515446a88d710be22048d684df2895194602b8a2d0ca221e489387430dea01ca328d30700ae0c7450f80c708ce0f7c0a496a7274e217400e407780ee2e3225fc057294512f625e84be860b1ccc182464d8346410a323c02f17d5172e01385ca8b9f015c2e742fb85f20bea2c8c59108c50f665e983d88c7708447bc45b18d36026221ec1970fd90f761ee843c877f12042d8437b80aa039a19ed673077e0cf41bd463198c2015c52b462f80ca07840f28db48c4b42cca0b84208c47015c17f82f9180d1886634805714bd0db6130836c8bd7298402b8c6a883f3424af0937080b7016c00e43d3901643849f5842086f30de46b181fb1aa90de60f981f71b690ca64e98b030d762e6c567430b861607dc0fd8dea861737cc0f98e18860707cc7a142b183e637b2154c1f31e8103c607882a884e707ec74d42678ae20de20edc01313d907560478055003905c602588070abd003618587670eb61d9400681712f36002c04692351b865f240a084d321560c0c15883292162107a006c30b02e25e6c005808d1b860504269876521560034158417184e60c2c0ed979b001617a44d585ef2f920504269875b065207543c98171037e43cc133807282e3076cbcd97c9006e05c20eac1db2f3600dc00597c903aa087c0b8c1710395076ebcd800b001a5e6c005808d2b8e076a006c00d03b509ce139808d1b8605042ba90ab07a5126e527848f992a167c60b400d8ece5e6c00585e9001a02342f593a31daa3f2c1818b5b026505c63b3875b2f36002c2f797c90d7e0ca40c485eb0c6205c4181441980ae2822195ce6f03ca3a92139d79b001602346e184191e2217a4139848f06560c2c3b39030891f221468f43298652170c32d868a88331d94185432b811a48d46e184f30a020cac3b29677091e188456c84190d0a02346d1432b86065e6c006800b09360754099832b0615126e0468dc31e210b9e2c0849a82d30cd4b8c978b171a1edc59d816884ff))))) (q (q (q (ReplayFast.packedGroup 6 0x20048178301101a203c19d87dd10ee16841d0901301ba3a2408a82c2830303f47b380311c32019c0c08e7b182246d20c0c0fd1ece00c4a5e8e1882e3067c7ec403181fa069407e802300ce05c4018839f0302402c8628e7b236a2bb495041bb81fa019c86297a32369060607e865f0b960e8c80d834d202505c607e8027004a402c8598f36806303f40188181203500c607e902501fa19ec0b89020804703f401183b7006101a66088e7a804703f401180692035008e07e81bb1c32008c6848e89032e019c2e281bf218a3d9c805834d2026038c1d1937b111e408477187c6869b03f4343902480d303f40dd8e19004634240338595039601a475d80e308ea40948628705069906ee07e80231a12197c0de81c31ece406c1e9902f1d764dec06d868c804703f432f84a72036008c70c80d7037a3aec7b383b7205d008e07e84a72036197c011900b0b9615147b3402381fa0f4c25380670cbe43141cf84750d1a06ec07e901b032e40bc7b390f51f0a0a5c1068023049e3bb440a84d3112603842d2454581fa129c80d854501b2409475d82b38cfe0aca2a2c0fd004e129c80d83a707a6065c32f868d21ea3e1414b81bb83763aea14bc20d052d129e07e819700ce1714a5e81bf2f4638647b3900b0096009c812867b0d0e4084809855f0746201a018c0fd0062406c73d91b50126019c60880ad037638640e4803f1d7643d41a6d00b0567057c810403181fa39ec8da8f37032e019c32f85b90b8a4a848058031182238640dd8ebb092219ec3439021202608641d18297849e519c2d141bb81fa019c0dd8d091cf600f493341bb81fa065c033865f26f640840348f671666386460880db236a070c2f2406781fa36d46db8473204a404c0338f37037638641598297005e39ec0d3867b069a170c2e283d3093604541048943074611448058afb082246c431f43d381fa0eda1a6c0fd00ce3cdc0dd8e19035600bc1f182b380ce06ec15941a781fa0094809865f20361a341d48559034e43d47b342b381fa11cc73d893901cd06ee07e80671e6e11cc809865f03760a5c05480d71cf63aec15992370aa2533c10f90210baa3d9c0cc821c852f03f403391b4837703f403f80671e6e00bc1f181a90df9019e07e83ed07a6386403390b32016594ca66901b03763b22033c0fd07a638642399013204a0fb40cb834d003e402c1d18ec900ce406c3e3867b037e4374810855f1ecd007e9648d7723360a5c00f43d380fe03f4a5e901b006e00bc0bd847320260f4c8598625201602a406b83a1020647444a181152ea618821a6c0fd08e60fb491a862f07a6402cb298e19032e3b241a6402b833e00aa248c0fd2049105632087b885df03f48da86811a75044e07e81132815035607e84d301aa4dc42f082ef24d634ec34280fd26e239a415a439ba12e0392177c0fd09a603549b8829b29821d443b18f3e822707cc0fc8e4e81ab03f4269856d0076035417787510ec60e6c683861502261784a64928a880b03f404980912992152c703439b85de181c3ab84d30aa20cae07e8f1485df03f406a803b09a603fc30b926b2e8a53242a581e7082610542ee82ef20d203b400e8f1501fa152ca64802f0e8a1c5438d87191c7e229c78981b7039a19c4421411381fa11fc2a585e10131035607e80d509a624f206ac32b01fa1d5c26980ff2992152c06a811325fa043c6c6432b81fa1d5c07f84d32992152c06a811306561e84ae4432b8a8a1d5c2b680d50c32105401d8e0720d203b4017801d06561c5438d84a70da50cae1cd87570ada36343d8849101f2130a06ac7570bba181406a8d1a822700bc07e875701fe134c2b68619080a152c20a94c901321a642829069022610e4b7e41138076026408486990d820cac089446381fa147c5b08fcb0c02118ca6447558c1a00f40568091005e4edc30094ad0c1200142e29377010611d4a1489471c420e4c0a8475396ae3c745e0823b16e11d3e9bd80e68e9703f43d88f148e8b03f43db8f14869b03f401e86d1276e1d12016c34d00591d1680d81e5121e3e0a3a1c0fd2a951a2e17f85e2870703f4345426f81fa09bc1c147418086198a39ec0fd236904760b9804102391cae07e8d08846714bc119863e823b52f4006871d02391ace6448c7d089a248a1c6c38d0d651c9696d871fa5660c72389c81302251c462d5801314991c3682f905b0cca415a2bdc21502860d1455c42c98af642049ef41938026015c164815503262c0a361c6c30131063e060818f046912de25b92f48e1715b4ad94709971e015ca124705a6f641aa37fc79d0ed91b962a891b48dc7050c58046df83563bda36ec1f91bbd1b6e04780bf00391b66337866d202110de80d86672041038636c80e1086e139a36cd2d503f607847d546d79fb206dc80d46ab9ef61aaa34dc69b03c6199c0fc8f868da71a0433b9605065d17962f2868c80e3043426b80708d9700f45c646c583ba196c41046bf8efa5e0cb098c348d73045410446b39c1a06b46f446a180262922339c0cd2d72003a20bc45b082d15766388bbf0aba30ba317c07f1b31188e31085ff822a250a293c4bf1399018e02583a7004e172c031823f0a4e1f1a0c0c04b100e060229fce7b280a46d229bc34f01c90b0e04480b2821b043416144d580261d3a247c0131d590fde2d584ad14990f9e4be8a8f1516) (q (ReplayFast.packedGroup 6 0x3f41df80ed04d504ae18882d8823b03f415782a481b30d8c0a58314816f12ec5458a5b0b3a0f9a05ac0fd1e964062053c0fd014d02ce04483a303c23812045c07101120e840f08fa8811307847cd407183c23e82033c15101ee1ec2031c1fd0021013607e81b0806303f40cd402b81fa1bfa012c213068200aa010c0fd1cf500460338011004202240e2402181fa019c0cb8011009a3d9a008c02f01fa009403180211d7600c4810821900220edc5e0402581fa008475d80891c3201240338197006240843348437202606fc79b8e7b236a3f6401280930c6a402c2b1806125921f2403887ff02ba098414684f8811301fc033c063002200bc3a9406381fa00c481080211d76018c79b8e7b236a019c334901301ba00bc70c81ab0112022c7b3821f20020d140a197891545022e07e80631e6e46d4018902100ce19a480980dd1c320094034408981fa018c0188067236a4084334901301ba5872033c06300ce03f479b807f1c3200940108ebb0092065c01890210432022a033c0670111022e0168fd881130044017884280cf03f40318e7b1e6e008475d801103323d9c10f90012f1200bc045406381fa018c7b38171009b03f40108ebb009a00c48109477101a1f3c0338669086e02cca6694bd011102ce07e90130386386404486352016009c03040898042037a033c0fd00423aec018902128ee43744088219076e093a031c0fd0022018c684821f2002019c04480b3005e0d145b840b380c60084755408981fa00c4008843704d206fc2b5811c80cf03f40cb801100ce37ec36b406781fa02041618e1880c703f409e901b030203f4018813d086e406c0108ebb2042018c0338e1902be402c0c190b280cf03f400880dd037a404c5be90b30742402a031c0fd006204f421b901b2042008475d801120f6060c8598b892016109c0af901301ba3862018c0fd002236d46db80311ece018c03383bb037e088ca668d0880cf03f480d80fd00c600c47b3858d00423aec00880671a12022406e818520265e241168671005e4004045c3450dc5022607e80311ece008475d8e19037202241169001029e0d140a1802f03062a8a044c0fd00c600440188f6700ce3e1470c802101ce022475d8659204a00bc3c49001029e15ea044c0fd0372008475d804901160834211846b08ce02d486287db20161f2c013866080cf16341119091265a0614afd406381fa00c47b38e7b236a024c14c822303b900c607e803100c606840cc8e19297a3cda031c0fd0062018c70c94bd0a7d018e07e803100423aec026805d01ce037c31a900b004e018407e80211d76013410895ce80b3159c2d8403181fa406c0188d091cf6016407e80dd1c32406c0d1817900c6402c0e590b280b303f40108ebb00220162018c0fd00423aec80d80110062386403380dd00b3404c248864d0ce201642d5406781fa008475d8801101a1f74108804d00223a24044863b0166108c0a19001044e19643c490248063017401080df01ce03f404981a300c6402c2049264804303f401880d91a124dec07e803101b6386406c8e89004234248da80111b6a36dc8108067086e02dc0348f66816f08841dd406983420fca018c0fd0062124401790130022155433486712042406c2c085692336173418480bd01864b240868740806303f4018901300ce19c480d866920421604248802f002236d403487b50f6e430c3c29001068a126c08a80b7018e423c68486cb1cf502de0c382bf11225fba034c0fd0b8e24fc7ec83b71ece067c0a0403181fa404c0338671203619a4810900b092200bc0088db51b6e434c18480c700621c7438b84c2806300c43114067892200442d9405982ae04aa018c0fd00220e8c1d08e192036035c2e881c32369008e02b84ad0b55004607e80691c320044805806720260e8c02c80270062008c0d28ebb034e02dc81241a781fa3864024900b20260e8c013865f20360f2c34681b92902168c103822d044619043e390011f0a2dfc3ec808b052e0c6c05940b781fa012432f867b26b2408410384270602168c3e387d10f9e1f644318817016e11840ab824e834b03f403380690062008c49f868d034a0fa4a668e7a80cf03f4008900b00d238641a69025203619fc1d38557204206e4673947c80b303f4008900b00d2386401880551d760cec1a690250566406a008c0fd00d238640dd82010062008c0338db7042e004402c822b06f63cdc0d38e7a86f7431495a84b71bc508ae100847502b6596210bc0fd007e42cc73d8093003a03bc45691f30ae506ee07e80691c3200c40118587037617041bd93591fb206d41e9822b018a00bc10b888287a701a41a680e686f70d3419dc06906f600c2180c0fd058706d47ec420181fa0b0a0d2c0fd1a120fa4071406981fa008c03480dd069a46d401784d12046121c1e984e7093501a607e81a50d1a01a4a5e91b480d30694346806701fa52f403441a581fa00c40288023290208b411186412002342473d803d073a0d14a5e901b005e1f8c0c0c1b71fb100c607e802300ce197c7b380311c320604805943520360694346830101ae3aec81790b3068a39ec1009000860303f40c0900b0587008c85991b4834b03f406e94592369060607e8f67030203f480d80311c32069475d80d701b6179468441a581fa068c2ab857d0062386432f804d0422) (ReplayFast.packedGroup 6 0x511452a894104b50506017863080df00bc1f18511005e050402b84bb13f60fe446b8881098a27e437a806f13e627f4286944b0ba5131601781410c320914262406f805e050402b84bb0bb627fc30c84c50dea27cc35889f102f62fcc03743f9805e050402b85db13fe1bbc30c84c5063225641fc877f13f20a2c4f94619805e5e241f145e38dee1e24322864b07ed176e0178d7d07c5174e8cd89ee8aaf226c02c4141805e05021dfc39f07da0d9c2ab83be8b631a0434183128aeb0e9c2484553805e2efc0098a04895b00cc01b873c86fb00bc2f18a50830700bc0c142af805e1c4208ec187095a0ea404e80fc81ab047415780d4868f1cf42a88020838f0a0c1a3935d00161f940e34347838e003486b87ad21c10c4e1df81a10746069a0d9d6dd0e79016626e87a10dee14bc16683131e5a18e4319912b259e1c8c2e1867506fa1c8c02c8553068e06cc9f4873c868f1af41a3811685f31cf417c872a85f700bc522801305090be607494bd0bc90b3e01782fb05da0be43d382ce883b055c54543db805e176a1b5c02f2cb6116c22e8caa84b700bc20e830900ae297453b84510b55065601786b9016f00bc0ca825b016e25f214fc02f06d6292a12dc195053e11d41e840b7805e292c14f80c506d61ddc2ba8707016e0f6c12d828487b700bc3bb857514960a7c062836b0e0e02dc52d93cb11aa217c1ed8a7525b6187492343db832a031c14f92210a020f6a2bac02f14960af4160814b123e27da0cac77703290a7e017829e832b00bc38387b5005e1d0c5254179805e0452004c02f0c3215d43038173297605e42b6872b0eae1edc38c85d300121cac61f819512620b842d845d3805e15b43d9872b0c361cec56c8d808b6300bc2e885d3108505e630c85750c0e05cc00585b10c32181c85981790a421d5c76d4179805e18642ba860729761edc9988719005e04fc1b88179108518662b1815f0e7a1d5c385460789a64b222d8c7e500190ba601782e8893700bc24d437f86fe29121fbc1092d9109be01783f681ab035413742ab8b62066a141c0a7033509f629e8282833709f40cd82aa84fb07ec76041898e421c9c37c810882df06240b740fd81fa09f22fac0fd0db1175607e86e48ba703f434d406581fa01922e8c0fd0d5503be07e80ee854b03f415245cd81fa2ce214dc0fd05350de607e83788b9703f434e45b981fa347214cc0fd05310cfe07e833e861703f418545b181fa330220fc0fd083d05f607e817c838f03f40e345af81fa5652294c0fd0a51152e07e854a8a8f03f42a340e181fa03822d2c0fd18a5168e07e85f4879b03f41e644a981fa12a20c8c0fd0321168607e893a8b1b03f42e9416581fa05920ffc0fd03fd0a8607e82a0814303f405042b581fa0ad20cec0fd0339161e07e87f8800303f4000457d81fa22522bdc0fd194d0dc607e8370835f03f40d7420f81fa083a2b9c0fd23ed15b607e8e0e8ac703f469d455f81fa361a2acc0fd2d4106ce07e81b28aaf03f4af4454581fa530229fc0fd299113e607e8f9e89cf03f4a5344b781fa3942256c0fd1e25129e07e8dae892303f4743447f81fa3d92230c0fd1e6910de07e876e884f03f47ff440581fa3a0a1f9c0fd1d6d0f9e07e8fd287a703f47fd43bf81fa403a1ddc0fd1efd0ede07e900886f703f47b0435381fa401a1a6c0fd1b590d0607e8772867703f43b6431b81fa1dc218ac0fd1d710c4607e900c860303f480a42f381fa386a16cc0fd20390b0e07e9026856f03f47ed42b381fa3da2155c0fd1e750a7607e8f30852f03f46f5428d81fa3c9213dc0fd1b6109de07e8ffc84e703f46de426b81fa36fa134c0fd1c21093e07e9010845b03f47eb422b81fa3d8a111c0fd1d09088607e8dda843f03f470a421781fa3d6a108c0fd1bf1083607e8fd4841703f47c3420581fa3e02100c0fd1eb1079e07e8f82838b03f47c541c381fa37f20ddc0fd1bc106e607e8e08836303f474741a781fa40620d2c0fd203d068607e8e1e833f03f4814406383f2018a0cdc1f70021061607e81e51ee905e6008866d02f106060c080fd030a07f47424185840a09ca0c0c01103f23a6a0b8c1e102e105e607e81fd1d0d05c60fd8f76827b00bc068c0fd027a01bc36780210c0e082c09e806f0d9e195407e937101fa04f4010806f01a210340bc879b00e61d3436782ad0076101400e8e550612079a068c6070c1e0c9c209840d0e9a1b3c31b852105e616bc15680d1007611fc834827680df00843078179027a0cac3ab874d0302057c2068413015602a40b88185079601bc00e418581fa04f40bc80210c1e0cac3ab874d02be05c4206818503ce06661a78e550612107471d80570ca505c631b848102e21a520c2c40d030e06141a98980831b12040978694830f03f40f34185861215520c1cc650026290a0c0c0fd00420cac3a6875702f204f431b93710a9606042028e0702e20d3c0c185d12c220b940c641838eae02ac3a68413030505c631b80ed02e1060e31b8277020a05c61df82aa82bb0f7c8ee413d81fa057409e817100e504f607e832b26e203f473d80fd0156197c166860f0eae1d3420994c90a9604f434a418181fa4dc42068e7a82f303f40b8c60d1cf5057e07e937082bb03f414e80fd0e664dc473d854b06561d5c15b80fd0156104c2978e07027b04f4389827a827b))) (q (ReplayFast.packedGroup 6 0x64e01784f509f6064c09a86930d1a019c2c58589301504d62f481348327170c346908b0a9a1b5408492df0b1626120c1c5c30a9904de2698116826b00bc2d680670141038607080f681f7104c07d8379024f11ec39440fb805e104c20184110a0a180491a84e680a700bc17d81830031011e77e9454800f00bc021820913a6011cb59800700de014c00c80fb2c862bf207dc0fb24b9014e0238007269601ba023d19b005e08240218019008e014c03792c90a7203d41c74047805e50dc02182090032115c4e98047004633b40934053805e274c0299177026a075a029c02f003203dc2ce80430412115c4e986bb0fe210fc57d804724ba008c09b813908da088c12797a306a5011e01786bb253e21f442484c700321fc492e80f5259201bc2cd92bf0769001e01789d30412010cb598007024e011c2aa8053057e0c3400c9075222e166c266831d00ba03d443e925d10922bf41da836528a1011e01789d3000e065c28787a70f3a03dc0c989c30dde209c57e851f008e4d442ce8124808f00bc226845715f600645d78081008e19ecaaf847c80a700bc4e98043000e049c0178555032e274c10480f703261ed42cc8053065104d601780f70412010c00c85eb026a21f444391ff2d661abcb254127824a00bc0eb82090086115c26685ba824b466c00c4115805e51c2085c02f1d5a25f203ec02f14a6004c64c4043805e0dfc6394007805e0b3400382e312fa00bc166800705c6123a003c02f000e0fb4166807d0026055408a89c3024a006408584d7024e03dca2886cd22b6010c984833a824f0c7443e88870dde25bc95e806e824b00bc1f684db0102000423a81a7089a2bec2348baf072216dc0f591f30792157c9b64115805e09ac08a84db0102000423a81a7089a1c0c8968afa822b0064029810b877e1aea03ec02f000e01f41828aff022a03dc02c8c43000232241df804981020062003c02f059a075c17e81b3000e01f402c80f7022a0a041044007805e06cc16681d705fa14640098155000e2c1c02c80f7099e1abc0cf95c725fa0124ad7831d15f600640f68567175d012601786af10f644849da8ae2800f00bc0aa801305fa1464085872d15fa135c0d88007003211d40d3844d0a662bec9a693d500de170490280f6800f00bc17e81a10e5a004c482890304e6146422b84cd063a069c43c887b08da2164428912115f61d243a3883f25b630ec6d285f30bfa1aa409381250c56012400341b18102006422b831d034e21ec06e9121036207f43a441b3859a075c17e81b303b5075e01781d683b700bc011807d00020b540aa80811386320400c84cd059106ce017802303820f6c000807f00ea02040378019082e166c0d381a501ba443433581b282d70bd4008411d823a05061e580188203040421b4085810a006207bc02f01ee09340a0849b00ae284c0ed815713c2031c0a4878f029e0fbc27984fd0a06006403b830f05261a940b5831d10f2449c98c9783051638ea07bc49b01ee096a147c451267d096e0a0849b00ae096c4f08423058a0a068cd807684b7126c02b89e12336076c0a0849b00ae284c00c807708a21334352831904b646b427284df2251096e42c885f10f22354a2584e128a909360178a7900ae320a0a9c02f02a505060178141149e076cbc480571069076e0178e1682d700bc2f3414ba5e200620a0c02f03b503de02b841c81a3169434280fc80ef09140a08335161a052c09f80771afa09340684077805e01dc0a08245161a04fc19a81c102ea10bc94b84390cfe19ec00885cd049e109c33990c5076e0fc41a282fa80ef00bc00c8141048a2c340a5813f066a16542ce806f01a207040ba842f252e10e433f80770b9a03f433990c481a300bc19a828f0e0648fc91e929b04ae0344586825b1dd605ac2c380e101ee10e212dc3350e0610ea09fc02f027d052e017814b0b3d093612c83d6848b00bc0a08bea83ff5d4c00e41839ab60d9c3504167ab62533c0ff414bafb6015c11e8a1282832f4c18240d1891a002c362401981a205042ab802f02ce052c02b86210306298400c802f01a205040b38d911285060e017814b00ae05040688167128647c412d414182823b7c0a540d181a209340a541418282197c017814b00ae0344531824502ae191c4a14141805e052c068805714c605043108167128a250a0b3d3010295050601785ff0296197c0b380c70281059e0a580d100ae43fc53140d1848a00bc0b38943005e052c068833c82cf055c0a5c02f048a060c62240d1805e09140ab87070eee015c4a1814b0cbe21a43da8a3101a2298400c82df018e0c1c13240d1805e133c3bb80572796235c44093df14aa1484007852901a1052e017814b0dde0914267805714ba28c453089432796234c443828106c6059c15e8a590e1e147c3519573093a5e8443492f7021a15cc87b428180ae28c49e588d7110209148bb8a59253e11241e8825b847a281a0a5c02f0eee09140a58942849b015c5314245805e0a020a0c0570282297412d887907b2298c126806f048a48fc503425b80ae296c12d8057253e0d5a1ecc057224e2694518433d8a221882132c02f113d0066017894300ae296c00c814b80ae298c132814b23fe0f6452c80f506790d5e1ab8a588033015c1f18a59066a00621f1c0571462015c52d84cf02823c8c46488812b5e) (q (ReplayFast.packedGroup 6 0x3c2110c5710772003c078c88b01e1056e07480df015e04cc341839102be15c403285b9101258441b486150b061614131800103261d343cc83b9028e025c00c80ed82be04c408b80f702b603b402081790576082435d817501de1424313828e826703a4341839100ca16e430b89a1227e30fc1ee840b08ce1774868800103421c5c38e8b1b0f82037c04b81470265078e11081e3038505de20281e3077503c6078817687d31d7400043bf8aca1a0c238861487233b3406f43718a4217a41a041e783ca19b40f3434f8cca19b416c428da1ae00440f281c303ce0e9c1dd41cb83fa08820ddc1cb006106d610882f3043e117c0dd41af8e7a530c0af41ad8cde06b20c4c419031106b63328300835706ac0da81a9052d06ae0dc81ab051903be10d83bf0726055c0c14031835a09f40088031216603bc06e8081003207943de826e81df01bc01894cd06e100c603781af04fa06b40108093015a11cc1a7803104fa06b403781af0042024c0568473069e040c04080ef0e3255641a3434f80420134373868c82cb0c2c0b283a705390cd61e681f707460a72116c57d08fd00c601883e901cd06be13e81ad095a00f40d7803100421a1c1f48e90842f48ec01041a3845a068c10b427d826209f40d6801100de0dc406e85f484fb09f483a8d7f04fb06b4040827d297a0d1a18bd23b015a1a2430b853f0a961d3483441ad80de06b412485b2835b01bc34081ad0d0252b423081b7051906b603781a9035a08b2068c5b101a103f61e580fd0031094e3e6806083a311d400c41c5ad4e153a0c7c391003105ae2fc816a8297112422c814a82eb0a4c02b89d881f3094c8cd813100260554003855903ae071400c84730a1e004c381852501f60bac07c841521623c2cafe829308a2512c18a84a7060221e421487d281f311cc014826f03a203e432081752c7e0ccc0c7910304ae0d3c48e426f877608141d183a10386079ca5e8681004107169a480fb07260bac6fb81d10389094e8cd807702f204d2098c25302620a04039425387f209ba098caeb0b9103363818335062e094c06692a90a0604c487686c5027a09321fcc1570b550b1653e8057058900be017868a804700bc01143f1805e1aca0ccc02f033104ae017812a80cf00bc03343ef805e1d2a06cc02f01b10f8e017846287b300bc38442bf805e0afa1ebc02f0ab909d6017827487a300bc35f43bf805e149a1b0c02f06c10ae601782b8876f00bc2424363805e0d8a118c02f046109fe017827e872700bc25f438f805e25f21c2c02f085908260178208819b00bc0664309805e0c2212fc02f04bd034e01780d286ff00bc2194321805e0c82142c02f0509026e017809a843700bc10d436f805e270a1abc02f0fc10d160178bd6868700bc642433d805e320219dc02f1ab90ce60178bf4865f00bc3f84329805e2362193c02f1ab10c5e0178780861b00bc4a54307805e1802182c02f12d10be6017896685c700bc63742d5805e31ca164c02f148d0b160178c86854b00bc5dd4293805e2bea145c02f18fd096e0178c88849b00bc3db4233805e325a0f6c02f145d07ae0178a4a839300bc52241bd805e29420d9c02f180106c601787b0834300bc3d94193805e1ed20c8c02f0671062e0178ba2831300bc5dc4183805e281209ac02f13a504be0178afe824f00bc57e40fb805e2b8a07cc02f157102760178b06813300bc5674083805e326202dc09d052e077c0e14055892e072403740458dde1ab4289872d2a3a4a42014c02909e613f427b8503008a104c02a8f3f02bd015602286050ade101c91a90b300aa170c4448189064e060c33b86d5021242fc1c98def037a164a02ac02f008a183420980550052140c27b84fd09e63cfc2c64045805e0154014850300b6215439e846f246a15dc02283850cfa50dc3d8800c80b7016c014802101060d6c5f9408381225bf479e82a480b742cc91a807f003d015601484f709fa13cc02a90b300b6008431f85032c7d016e02a90b30052104c302907302bd015601485030a0213f427980550c0a18cc11985ec80ab0154305819280ab00a483980550ada104c0504055805241cc02a8413004248d402d8dc70f12096202dc02920e601542098021246a1024279868d197e16b485f80990d923f7202ac0f90052140c395815f080e0d0c33b80450f3201fc0e5805b01ca015404b816d28f24aec232405b80ee04bc098836f216900a601781350342101c2b786050c1a016c3408029024e020c03387b10f0e03ec0de90ca81f7062c0e54083a46a22240c186d5021242fc0418dee805304d40d0805b01f6057c340802880b7068402d8191024f00bc91a81270c0210020c8c05b01f6064202dc1a1014e06842b78407026a03ec0d990bf005e1714306860508f21a440d8858d2806016a0edc65d03f2161a0d9d2350342103c203813501f613d427d8fdd0d920cbc9e9863f0ad9068623981a083631e3418b41a181f60be209ac0fb216604d4203873c826b42cc07d81350323151439e829b080104d609a90b301f6057c27a84fb09e21ad4072413581f60b7485982b501f7104420980fb133204d48598190826b104c09a853d032715dc1a341358822104c4cc80fb026a06462f48020826b00bc2098411133203ec204923502f6064c44481350d261a3403387850c7a17a419c812b0321) (ReplayFast.packedGroup 6 0x3dc02b851f0a4211d400c819d02f62a1c9e58a36833b015c53893cb146505ee92e89c101ea1a8c0bd40b78332065407b8057016e05e44ee402b8f3a00ac74e8679074902de0ca80f7016e0a045474199849604c20c6c05709aa096a0bdc51f0a4205ec3ae873d256a12a20bdc563256a0a220b3c057031905163f991270efa1dec30e84af09560514677887082070d743f5408d811a015c0eb408d951a059c0de8157067a21a404697db018a5a9c08185cf004902360de808d02cf06f40ab833d0dea0d0c0cc847302f60d6c0b384510249059e0b38186833306f40ab833d0dea0d0c537919b00ee08c435897891429065e0d181b7045906563d383590d9e071a08ac11506dd061626d801882ef0d2c0d34165862e0caa06ac1650532057c06b8235046e035401041658a92150c29e849300420574b0e817702ca42b430183ee82ef0a640af8177054e195415683ad00761dd20bbd61d00de09fc0d5416582ba01bc38c8df482bb0734037838d036e351c0d48df082b35d4c26e8c4f003904ce0988179057d024e010873d0126061418580dd02660594346808100fe040c1a397532ab104ce39e81850616008406e813102ba04cc0ac415d8e7a06141858021012603741e680d7182205740bb819b0e32195408141778e7a00840c2830b01ba3044448873d004206141858c1106f206540bb85212b750576098944f07821044184968d02ba0d448514195849a066a0c6c155000d0616010873d299e0174b0e806f001207ec36f41778326066a0a8c4b9000a54aa09dc39f07b2112c02d40fd87520e8471181ef1bfd034626784cb14fd026e0bc80f6810f03e407b402d9416015c1524027852a110a012c1a1000100260048025004e00fc209856f070e02b491d8091012a021c016832c810f185c683815107c500b60048025004e11d43214027801200940138001005a00f42b893b7060e021c34480310ffa184434a850301224a2c00e840d233641d44c180fd01ce06641b4916f212e06740774087831a1b6c073840d1fe20712033c03b259100b6012800901fe00940138001005a1d3400486890a9614fc09e8d1b022d018612f8285089e016e145805714e900b60048027000200c40129745049a03f446285bd003256cc016404b807a0cb4056402d80b6061c01683a303be0a72013c0250012034400c8475027621d4043937701fa52cc141402580220024030802500ce04c40d685f50b02026c05580a9004e15a433184112146012c3688165804204ce14c85d4809700442fa81ad0b0217e41a886d51caa04cc1db81e5246e0812013c01100c2009409885f500ce006402580270625026e012813100c20044004866f00d1019e0128061002200240008031013604c40d685f50b02171c2df806704ca079433783cd040a370c36382e6826705440f1406780ce078c126409b80120184012800100620044098809b035a17d413a806904be4d048d980ad265a00f4010406980220f340f290d7040900960308009004a00a403483130506021c00c406980c20094014800900624ddc034402580c2002401281330d1e1a342e28030826704cc01080610e9d04ce01280610012021c93490b2810f03f49bb94cc80c301842398475004b0024043802501e30a0c86b80a0810f00fc862821680c30024000803126960024008800100c206ec098834f21ea079a030c0090c6a009c010907510121542025c30b066a0042013c025026200240088665004e0614a0282b6804f0044332824b03ca00243688261006206fc0128087032e03c41dd820b0402009c1b4804b00c21c1c13840f18022199412580090da2098401881bf004a021c0cb80930aa248dc40482b306221c1c025802704a60b1a043c009002207940e180930262199491b82f280d300940088069043e19bc09840698012006400881e5005a024c0349237035901a60128130805b0eec1d18204804b197c00c80090062065c008802d08e603f42e1867b03ee079407b826f00d20a5c17981bf02f606e40da821104260094134822501dd01a600881f70032021c1d1802706020f340df80690455021e00c819706a60c4414e85d7037e0dec02582131666021c2bf805708a20652016c65f003200240188197002203c4343867b03ee07941378133005a0d4c188829d0bae06fc1f3837b0426021c012821d089611441e983f3044a2f3a016c1970746009c18083cd037e0834115804b042600b2099c1f721ae0a5a078c019001200440fb828d02c900260788011039604cc8cd801901d2003400481fd0d0e15d4202400981e200340998011026217e40bb88610012078c0d08221160a08ca110c0f1002217e48cd8077067a055c0de837d02aa0cf20f1c521068105de0788011026217ec074919b08ee026c06f80c702b505b69bd92f10192576a0adc2b9070904ce07880110e5604cc0748475077a04c41a7937b01bd04ce078873d218a42fc28e8029246a00247ee40f18722057c0748133290604cc00c839101e217440bb83a703c504ce06f83910b7203a423a815f0ae211c430a80650c2e0fa486884db026503c6074839100ca16e434180f1077e11c41e1861707d2434406f813382be045c627804102d903c607486830722057c2b880650b7204cc1f480df02b600043ab874d0e2e1c743cd96650442185423b90d1018e)))) (q (q (ReplayFast.packedGroup 6 0x55430f83730149011604880450b820284263836d0102422424382cd05460572050c5c109b21cb431688b70d4602843be945d063e02b4009838e815b015c07d40a580ae0bec1c240a18a3623442d39121091604e40e940458c5a1cfc07b81b109961ab43778c0f008a234c2f78887256258e2048c05700fa0242038c0710119025e2ab809a8047015c011815502ea03e40b480f68123020c0aa836e805f015c03b807c801f146c39f8057005e4de43a482fb0bde003c049406185fe0022020c005011900ae2fa80108043172c0fc81e11cc9007e3408282802f38041d083a91bfd002e7ce8f990746380a001c3cb00320024001801706060e8c0f98df080070f2c00c80090006002c1d482a880170ac4004400387420e9c0014007800e07e434f4007880a07d414e4005800a002c00f802b004200f405692670122010406e800902e20d240a4800720ea026a020c005001600ac010803d003e02b40488c1300d20104098819501ee05e48e58019092a0d8422b8208808302949a080608057002c002801f1822435c004809304fd007e0058005015201040498097003e04dc1b8401f800a007c239813108e2006400580410126025c00480ab015200ac050815901ee064c2cb873309c60d0430394cc803f025c00580410126001401583c7003e045c1af84d30681025e00580410126001406e807f078d010600280a9001600ac04b85e900820c6c03382e504fe00c204bc005001600ac010853b246a0d041af809584fe022606e800880830014055802b0902002c054837121aa139c31f82790bd20104033c27f00110106005800500560c6c02082cd059e019603f8030808300ac0058005063601fc13f827c8017001402080a90fca0104307800b01c204f2020c005001600cc056923b088a00ac29f854b20d21d34195400b800a03fc00290870c86002c020860d015a00f414186810d0a0472020c041027a0014055840d01ce4edca568065020a42640ea969c80cb4b24a5640418262002c8438005015a341c01e80a5030e0574033866a8017001400580a90082059400280a900820cb4048808f012a00ac9db8571060e50c4816815121a1010619680050152421c3218019001200ac30481950d0a03dc0be808902f21a5c02086bb06ce0d82020c0050122023c0a4401783e63d1a002c0050e5602d4015806500820d042f4800b002e0aec10194bd010201bc02580190117166c2ce807b826201c60ca80f680cb00acb5e83410083134c96484d0800b02d40158571008201c4002860d08e20ffc233808b0032034403d874d00ca425c07080de80cb15c4032850501c2037c05794d7012e4d740ac80ec800b01c402080b50ae200ac81680cf08ea001430a94330e6e177c2dc850501d6158400480df05d2051cbc580130672168a075c571075603aa067c0710082033c03d8685026208fc07740cf816a15c403d86850c2a50cc23b85df018e0d54a5d80de80f756c42b64071816a15c407080e8808302d42b880d1008201c42b6875701c201ec15080cf02e501ee03d841f259101ee03d86110575010625884810082038603f94ba8083046402082ba81a300ac25984f5060e1e2c2d7811880e3178405a857100563cfc3f290e30e6a1d343a8800b002e0aec19294bd00e102d614d85450e7a057c0158f3f0e9a1682059d0571c5e0e9c820408b848a003a031c25d05c5014e16d80088097018c2a0849080571484015808b009613bc059872b089217940728053026102ce0458521005602d428f92b5009602cc0248521011603c43ac80b521ae00ac025839f014a04c40ca80e08167112400483cb0032034486b80fd09c5012e045851f0a4202d495a802b297a02cc00c804b01a3002406883a303f61b72068c06301a1012ea5e8449009502ce05a94bd0a3e148495a802b089213bc0599377118a04c407b8061229204ca059c0b5297a15ac045851f0a424ad4015844900de53340b9800d0e56038c020875902da12a412383f0811702d43b1875d0a4200ac045856d2866065407b80b3297a076a059c56d089213a2045c0b50ae21d8c3ae851f0a424ad401584ef007a435c933814b032a1d5407b8019089202cca5e808b0b0d02ce05980088297112409892ad0886018205ac52109e213b427580b50e7a066c049875909320e0a05ac75d014d029600c836b08b20a12029c06126f6031c0a58360805700ac031802b014614843ae876300a6158c2b894bd0ada52eca1992d100e3076c07b4053805607e4004402b8a42014c01580a500d2014c01580a50a421d7403840a589e61762038c1a700e2435c05a4069814a01a2015c02b0a42001c0bc80f7032a5e64098824900dd02961e690d703f613e2029c0a50a3e148439e92b501a2014c09881810056141c0cc81a3149207240f5817b253e006443d846b10a2477c16441a3814a148428f802b0e7a4ad406880530262066400882e9033b004c0b341998bf6010a068ce9703f61012029c19501ee147c052818108ea00ac290805302f20cba052c5210eba1d8c74e856d0ac60294a1981950cba03da015c02b0e86015c290875d01a2304486b800901260bb41b140d181a213e40fd806881a3037405bc34b001100ae0cc80b70f3a00ac3b1800c816f141c28f80570332065407b80d1016e14d443c9127033a0d2c111419d832a) (q (ReplayFast.packedGroup 6 0x3c73c847305260394073845100fe04cc0654023800a023400980570072010c00a80450262008c2ab847308a203dc07280e7249a01fc09c80cb8062069a022c005011a005428a917310f64484065946e80730fb40ce8005011a00540078057008a08240bc80f70072020c16b813107fa032e3978058807308240bc80f709ba00541b383ed09920014046851509064ccc19083070df6445c08f979901a603d402e803900de0d341f391e1098621ac0db838910960ec2022d531001d005602b812704b60114002801501960704007810f0232228c094946d020e48fc19984872f86225a094c00f0d82360208cc0150196054c007410f80ae06cc04682fd078a004408780f7049a4f3c357819e821f015c0d9808d05fa0f1400895b90382003c37b83331b0256142b28e2a8197005402b917700b2034c08782d5286e04c40468129001e015c07b824d04e608e414586ed0195043e8bb8015001e1284bba80f7049a0fac065c179041100560658209002a45dc0d08bab0135032e20d800e808b015c093825b09ae003c022810f286e03dc0bc820901fa0462022c057001e06cc09e80f702f2082402c8045066e2674065413d801e065416b836d0119049e02b8013027a135c0aa8126827b004c0aa86bb000a016400981670a3a003c04682eb001201fc2c8813d017602a4072815f0e7a11cc16980e0827b0ad406cc0310505003e00780570aa60362099c00505fe0232097c57101c104ae10d800f03d5048e17f82f503d5047617882cc8237031c073411588da04c2052c73d067e1594212407d80fa04c2038cf9729b201c201cc0390149016602c80fe822307440a0410b83a204c2084c2bd0dde142cbad811101ea03e207fc0cd0011016607f807f00ea0e3c037805702ae01641ce82411405040e49988ef0d46469407b40ff83da003c0c5810b01fb01ac03a80c5038903ee1c4921d031d03e60c28049023103c602480e681db063c220406980d20602075c00506fd038600295b281b3003c1c940d1800a0b82067c0050c250336002813e816b001430b40b1800a30fa056c005134102961cf838080330f3c00c40998792006204bc37500310246238801880f301e400c40878b8a006203ec5c1003101de2db801880e70e5400c4059900603ea023c2f900ae23aa01ac30500ae23b2017c2f50011009e1cb864e801f015c023802f01f60014046803500ae011c0178027013204bc26b800f01ee1abc9958167118e4af41b9888700de592c00c400f806a011c0178027001e05d429682070df60164023802f000a023401a847b001e05d4296820702560644b9985f104a20c9c3518430806b001402b8047005e009c04c86bb025e131c04687390215009e02b802f008e04bc287800f02ea14b410391ff0d76131c01a870301f6059c011919b08ce0f7c002865f0032023422e917305d6069c43d827b061a09342d3807700e6047c03a802680e7095cb51843503d20bda01ac047005e47fc35d836f006a12d426e80f700ae00bc023812f001e05d40b3846724a21874002808d0e5a5a549414035805e015c023812f001e05d40b3811f0236313c2338035020a0a5429b4047810e47fc043805702aa011c041807d0a5a081c381817901ee016602c8072810f015c0aa825b008e020c381807d040e05e407b84dd0aae053488b90752f32313c8cd85ab01ea017401a806f0032166c90482d508ce021cba98159052a1c04a6d84b900ed021e88b84dd02065cc203bc4dd116a1c0c29686450bc6042412c85f1287205ba039c84108f6445c83a9799020e058425e404780ae055404d804700e650dc12d84c9024901ce3bb8155002b015c00a40478eee055402b8047002b00540d940478136137437d83230eee015c0aa807d0a5a048c0178207286e096c28a8073032a02340488865010e1a8c6ca84870d0e170c2d485b50cf601dc02388c281231cb4295846d0289021e04d805702aa50dc12d85151966122a039c15501361ddc0398005011a068445f8d9511a21a8c8909241071d020632f824c80fb003c0aa805a80ef064469b404789fe0f94361402f800a00ba022c01309460362017c057011a0114157802f01ee011c47e807c809b448483b4047849a5c62017c0450026081c19d8013071e015c02282af001e016c93187d7005d0116046800f0026016c10380571b2201f4396838f07ae5d94009800f00b63644069820707ae015c03e88d107a2187410380c71fc6576c107400f808a004c0b380450026015c007813102aa11542878005011a011c00c944b10f6090c2d3806f257a4b24bcc84d701ea0ddc1949362808f020426d837320ea04641bb80f701ea4932022c041071e1cfc02280f700ae003c09886270846081c17581f1008e0b540268179025d01360668076808f19640d082c2808b003c10384dd257a0cea007c057001e01141408097025d0116007865f00ae155c043400f8122003c28780450032512c43c912710b2114431696b7235a139410a8046801f011400c838b040e015c041800f025e048c0bc80f709ba4af488b81950df641d40378035011a0db439682cd02c602c40ac82d5089202a417f86250af60bbc21e804c801f015c0418005011a0db439682cd001e2304412838e808b010402b8045014301f408a4045808a0634050836d23fe0b32050c72d0c5a) (ReplayFast.packedGroup 6 0x5d2016d789006a00b40638097006600ee03581c4805b00d400a8011005a0b1418c8047004e023c05f80f901ea00ec086801d00c20414166858f021201ec0464047802a0b14008802d063200d42858457063a21e4416912700e21874023805911fe03dc043808d009a0b7c0e7820e808f115c28580d700b241d447f80f6806b14c400a850b002201a406380bf005a00d402382c506320164398807d08ae133418e93ad11fe21e443d86eb0de21bcc07b882d224e44840438071011a18a416f962b25e617bc2ad872b111a073c98a881d05a20b2c2a1812d1212095442086b700c101f60858075809203a2034c01501ca045416280e5022a00b4224850b00b223fc04980f6809b016416f814902420a4200ac44d0a16013405780150216012407480a300d214d425284cf249e03dc42d807d10a24a9a034c015089a142c43c887b10b22144927907f07120d9404c404d889a0f542858011004e0c7400a838b10f221ec4168859224e2144215806907f6022c03a8149029e0164090830f0122023404380f727960cc410c804c81231cbc16f81e505a1022e0ab801080eb00040754069804e0c7443e8849110e21ec890838b099a113428580110146037c02e807f00ea01ac8ed9691050e01bc0e2836507ea022c0ab808d06de1aecac481030239009e08580f0802b1c7c61d4011813a03dc052805900220284bc4802700ae0004021850b11fe024422b80c70292140422480ec8023000405297192fb65e2c044812b002a00440488068814b027405280f6813b000402180570126016204bc1150235024e043808d01fe5ca402440918002025a00fc01f012501f603e8090812f010c2268082804300040028021022619440c0407180e204c204ac65f292902460888130811336440984087832a04c200fc01f026101de133813080ab197c05a404b8f4204c2015c79d026100a63438130804b1a1409840158cfe04c2008c6770261003632f81a0801714bca974007832e01ba000c005000e02442398131000201bc2cd800b01fe151c06e80108003033400680290016001c2398025000201fc126801501620152012c089000d0006003847300fe0002006c00708e6003403f8024801b023400384730342012c233800d01a600aa025c00b000e11cc09880910812103406e85f9016500ae005800708e604c4386840d03f23a9a014c00708e602aa00ac6f7001601fc09b83e080231744097804a801b1d0c04e400b800e11cc09880a9021e001c067873d01260252004c04f01724e8400e4007802200ac0048015005200342109649000e1114071909700150036155856d001a01dc84b80e280ef01fca5e80e08057002400a801100521084015839b02bd00ae008800900521084302860b002a00ac2b69649012e044404286248057425c06081d88013029c0048011010e01dca65801f01b1004600a80aa8013029c00a8009015603fca5e801f0799002605380090022039ca5e801f00fe0362008c0d701fd0026002808d0262117400880d702460022008c13108a61174002808d0bf2029c00a80d105ea0044056802a81a304c422e812a814f005405380ab826202a6125823f004d029e0148015015202ac005807f014d002e00481e1001502aea69865b0d19029e002808d00de029c017823b004d029e07080cd006100ae8c4805a802b00ac00a802908420b7407f8445056900ae00a80d500561a4c06680a7006100ae01594ad014f01fc07f402b802a00a406a80a7000603340324015819a04c406a802b002a034405581070ce212da083c0d50262002403281068157035400a81870226092c114822701562e340118315028609da083c1a50ce2069a070c69328320a0a04cc1850092026206ac107021e033e2b2801f019e038406a4107820e043c049807f00cd043ea5e80fe820f041ca6680d9812609fc06c4107884242cc39e40d3801a03442b140078226001c1d084b6812f01e404b81408197557c00e40c1810a038a05dc0270c4e020a058c6e102bd005600a86710cd20b6200bc3af094a0ed2005c141002e002a052c1790045003e007829e813f003c1ab409d801e0d12041c00f059101860078a7280af003c0f5404d801e285a022c00f149100e60078a8e804f003c0c14023801e04d200ac24f0cce0c02009c09f27921caa007c00f000a02340248060801f00542648005011a003c02b8013015e02ec06480c1004603dc01c828b004e0b343538489027a2194272813110b225c201cc02301ee003c00980c1019202ec0628005011a005428a805702aa0a4ca25887b0b4e1a9c1908027aea62e0c00e4023801e004c06480c5015e001404680150a2a015c0bc82090526512c43c887b10b2169c89088b12619004e007953100ae004c01c8043041205e407b8023026204f423980e501ce0c8405580a900d607fa011c013041205e407b80570072010c002808d001e197c011828b07be119c013927d231211041b681a10c9213041fb83208047001404680610716114c32f8013041205e407b80570072010c00a84c9000a023402e806b00fe01d4037859b0766211442387950b4e448404186a70dee0c84ba9801d0152039401183e10d46490402c4023a97a1cf405880a48027015c002808d002a1454009815500460274022813122e6013443d404582aa004c02b80390086))) (q (ReplayFast.packedGroup 5 0x15c009850b0012028442d8859224221e494f8b9d008a03dc621808d286e0f6c00d4003801a020c1c4805700260024050814f02920cdc279800324161c9442c807310f2071494f95730089004602c80230136003402b80130a16002405081250032133443e8849003e017403f806f0022005c1b38045188650dc04683db0039007e002800d00ae1334046801d022e0f6c07a943724ba0112004c0050eee0024006808d001e015c006808d00b21cc488b8d951c4e1a8cb998021061e011400f91ff07b50036003800c801f009c0078056804f016428b801301ee2e745c2887a801f1cfc0078742800f0014003808c800702ec00140018006000404a4025800201540014021845e000a00fc5790005007660a80028037492c0014019a2e6000a00ac5f70005004e22d80028023166c001400f8102000a006c001008500260068002800f0004001805502d5000e00080110006009c003800f009600ac07b808d013e58ec2868385099e0174024807f063a115c037887d05821674424916926a1001e007800100b2000c04480270a5e0044025802b011a0b7c00487870f12019400381af01b6013c05c8147006e01dc009801d09021414291804901e6043426b817f093d001e0138059000600ac008808d05be01940728029004a12b40e2806d00a2001a004c0270012035c0a74009804e000c00a80370012053a00ac73d02be178449597db03b9003e3a180108007005400c8209013641d40008003002a0064142800f01b6035c00d80ef019204ec010401b80fe01bc12080108007042c00d807901d200f401f8067003e000a00dc0010216003c9338074803300540078011018a08f410d400f802a00e400a80190036003a013c0b70021006e02c80310021003e0008011004e016c007828504360014046872d1a7a006cb044027822a025c072803316f6071200cc015002208240bc80f7010e023400c807f005d0066008824700dd0056000801500320d8200dc10b010a039a00cc0010036005400c806300be009c0a78059061e1cc4bc48657031100c607e80528037000400a801900c6017c00880af003602e406280bf03120c64316807111aa235c42f88810062043407c84510dd100c600096fb28960492016c049023d006e000801502b5006600080150032031c1b04019822a005407280e70066000401d8360802b004400a811500320394073802700fe115c0bb834b0061006601680111ed600b400a80c9022a03bc00c831d10f2449c00d40198002030c05e818f0092061404c80e9003200fc065826c8037004400d80f720ea01fc120806e8037004400d8040802b00b400a801102ae) (q (ReplayFast.packedGroup 2 0x602c00584ed19d61e242f1826b02020f6a00dc003002e111c2808149002100660078040802f031c00840038022000c063800d00ae142c0088003031e006443e884910f6169c2668399002605240e284f3001a063cab9804501f64d8402e90f88007003402c80170712015c009808300060f549244017801a) (ReplayFast.packedGroup 1 0x3800500060044012800d00120284046800f002a015c00984dd00163724000802c8023003400c80090142006c3258645002e000c00886f709ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39250 : (runProg 6 (evenMask 217) (s39250,get4 s39250 0) p39250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h24 h64 h72 h76 h78 h81 h88 h91 h92 h93 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s39250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,Z7772,(R u1 Z3 1)⟩,⟨(R u22 Z1113 22),(R Z5102 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1975,(R Z5612 u112 112),Z1975,Z1975⟩,⟨Z2755,Z6812,Z2755,Z2755⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3762,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1323,(R Z5179 u78 78),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5770,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2877,Z7001,Z2877,Z2877⟩⟩,⟨⟨Z484,(R Z4212 u93 93),Z484,Z484⟩,⟨Z1558,Z5273,Z1558,Z1558⟩,⟨(R u109 Z2326 109),Z5970,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3042 107),(R Z7292 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z960 u27 27),Z4596,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1779,Z5390,Z1779,Z1779⟩,⟨(R u113 Z2602 113),Z6406,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3237,Z7599,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,Z7791,(R u1 Z36 1)⟩,⟨Z1186,(R Z5120 u78 78),Z1186,Z1186⟩,⟨Z1995,(R Z5646 u112 112),Z1995,Z1995⟩,⟨Z2793,Z6863,Z2793,Z2793⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨Z1352,(R Z5197 u93 93),Z1352,Z1352⟩,⟨Z2206,Z5786,Z2206,Z2206⟩,⟨Z2942,(R Z7030 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z618,Z4288,Z618,Z618⟩,⟨Z1588,Z5289,Z1588,Z1588⟩,⟨(R u109 Z2363 109),(R Z6064 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3100 u92 92),Z7442,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u24 Z995 24),Z4660,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1849,(R Z5516 u112 112),Z1849,Z1849⟩,⟨Z2651,(R Z6540 u92 92),Z2651,Z2651⟩,⟨Z3295,(R Z7622 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R Z7829 u64 64),(R u65 Z69 65)⟩,⟨(R u24 Z1206 24),(R (R Z5147 u78 78) u93 93),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2044,(R Z5726 u93 93),Z2044,Z2044⟩,⟨Z2822,(R Z6916 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z332 72),Z3873,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1431,Z5229,Z1431,Z1431⟩,⟨(R u107 Z2238 107),Z5824,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2975,Z7165,Z2975,Z2975⟩⟩,⟨⟨Z724,(R Z4428 u93 93),Z724,Z724⟩,⟨(R u24 Z1630 24),(R Z5305 u112 112),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2509 113),Z6198,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3176,Z7468,Z3176,Z3176⟩⟩,⟨⟨Z1025,Z4716,Z1025,Z1025⟩,⟨Z1879,Z5547,Z1879,Z1879⟩,⟨Z2671,(R Z6600 u64 64),Z2671,Z2671⟩,⟨Z3325,Z7708,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3694,(R Z7851 u64 64),(R (R Z162 u8 8) u12 12)⟩,⟨Z1307,(R Z5163 u78 78),Z1307,Z1307⟩,⟨(R Z2074 u8 8),Z5754,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2841,Z6963,Z2841,Z2841⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4140 u78 78),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u22 Z1524 22),Z5246,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u45 Z2300 45),(R Z5854 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,Z7244,Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4552 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5347 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z6332,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3200,Z7532,Z3200,Z3200⟩⟩,⟨⟨(R u24 (R u22 Z1097 22) 24),(R Z5070 u78 78),(R u24 (R u22 Z1097 22) 24),(R u24 (R u22 Z1097 22) 24)⟩,⟨(R u109 Z1924 109),(R Z5579 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),Z6739,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3415,(R Z7743 u92 92),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7777,(R u65 Z19 65)⟩,⟨(R u24 Z1149 24),(R Z5107 u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1982,Z5616,Z1982,Z1982⟩,⟨Z2771,(R Z6839 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z195 1),Z3771,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5183 u78 78) u112 112),Z1327,Z1327⟩,⟨Z2177,(R Z5774 u112 112),Z2177,Z2177⟩,⟨Z2887,Z7005,Z2887,Z2887⟩⟩,⟨⟨Z495,Z4220,Z495,Z495⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5277,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2330 45),(R Z5992 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,Z7412,Z3067,Z3067⟩⟩,⟨⟨(R u91 Z970 91),Z4612,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1784,Z5399,Z1784,Z1784⟩,⟨(R u113 Z2612 113),Z6422,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3246,Z7603,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R Z7796 u64 64),(R u1 Z40 1)⟩,⟨Z1190,(R Z5124 u78 78),Z1190,Z1190⟩,⟨Z2012,(R Z5709 u93 93),Z2012,Z2012⟩,⟨Z2802,Z6871,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z277 72),Z3847,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1356 u92 92),Z5202,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2216 43),Z5790,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2953,(R Z7036 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u45 Z628 45),Z4312,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u91 Z1605 91),(R Z5293 u112 112),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6086,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3104 u92 92),(R Z7449 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4676 u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1856,(R Z5535 u93 93),Z1856,Z1856⟩,⟨Z2659,(R Z6556 u92 92),Z2659,Z2659⟩,⟨Z3303,(R Z7626 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,Z7834,(R u1 Z89 1)⟩,⟨(R u24 (R u22 Z1214 22) 24),(R Z5151 u78 78),(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2049,(R Z5737 u93 93),Z2049,Z2049⟩,⟨Z2829,Z6937,Z2829,Z2829⟩⟩,⟨⟨(R u72 Z336 72),Z3878,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1480,Z5233,Z1480,Z1480⟩,⟨(R u43 Z2244 43),(R Z5828 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2982,(R Z7192 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R (R Z772 u75 75) u80 80),(R Z4452 u112 112),(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,⟨(R u16 Z1637 16),Z5309,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2515 113),Z6296,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3182 u64 64),Z7475,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z1038 u88 88),Z4732,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1885,(R Z5554 u112 112),Z1885,Z1885⟩,⟨Z2675,Z6658,Z2675,Z2675⟩,⟨Z3352,Z7727,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3710,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1311,(R (R Z5167 u78 78) u112 112),Z1311,Z1311⟩,⟨Z2081,Z5758,Z2081,Z2081⟩,⟨(R u24 Z2850 24),Z6967,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4160 u78 78),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R u22 Z1528 22),(R Z5261 u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2312 45),Z5858,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2998,(R Z7255 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z923,Z4563,Z923,Z923⟩,⟨Z1744,(R (R Z5368 u93 93) u112 112),Z1744,Z1744⟩,⟨(R u113 Z2551 113),Z6342,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3204,Z7536,Z3204,Z3204⟩⟩,⟨⟨(R u22 Z1101 22),(R Z5075 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1936 109),(R Z5598 u93 93),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),(R Z6783 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3452,(R Z7754 u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,Z7782,(R u65 Z24 65)⟩,⟨(R u24 Z1154 24),(R Z5111 u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1987,(R Z5627 u112 112),Z1987,Z1987⟩,⟨Z2781,Z6848,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3794,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1338,(R Z5187 u78 78),Z1338,Z1338⟩,⟨Z2197,Z5778,Z2197,Z2197⟩,⟨(R Z2891 u88 88),Z7014,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z505,(R Z4236 u112 112),Z505,Z505⟩,⟨Z1574,Z5281,Z1574,Z1574⟩,⟨(R u45 Z2334 45),Z6010,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3077 u64 64),Z7417,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u91 Z980 91),Z4628,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u107 Z1815 107),Z5405,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z6438,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3258,Z7609,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z7810,(R u1 Z45 1)⟩,⟨Z1194,(R (R Z5139 u78 78) u93 93),Z1194,Z1194⟩,⟨Z2021,(R Z5713 u93 93),Z2021,Z2021⟩,⟨Z2810,(R Z6882 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z320,Z3858,Z320,Z320⟩,⟨(R u91 Z1404 91),Z5206,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2226 107),(R Z5802 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2960,(R Z7131 u92 92),Z2960,Z2960⟩⟩,⟨⟨(R u109 Z659 109),Z4392,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 Z1615 91),Z5297,(R u91 Z1615 91),(R u91 Z1615 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6110,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 Z3121 45),Z7454,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1004,Z4692,Z1004,Z1004⟩,⟨Z1861,(R Z5539 u93 93),Z1861,Z1861⟩,⟨Z2663,Z6578,Z2663,Z2663⟩,⟨(R Z3313 u112 112),(R Z7631 u64 64),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7841 u64 64),(R u65 Z117 65)⟩,⟨Z1254,(R Z5155 u78 78),Z1254,Z1254⟩,⟨Z2054,(R Z5741 u93 93),Z2054,Z2054⟩,⟨Z2833,Z6941,Z2833,Z2833⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨Z1490,Z5238,Z1490,Z1490⟩,⟨(R u43 Z2250 43),Z5836,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,(R Z7201 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R Z776 u75 75),Z4468,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5330,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2522,(R Z6310 u92 92),Z2522,Z2522⟩,⟨Z3189,(R Z7482 u64 64),Z3189,Z3189⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z5062 u78 78) u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1889,Z5563,Z1889,Z1889⟩,⟨Z2679,Z6690,Z2679,Z2679⟩,⟨Z3359,(R Z7733 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3733,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1315,(R Z5171 u78 78),Z1315,Z1315⟩,⟨(R u72 Z2088 72),Z5762,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u24 Z2859 24),Z6988,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4168 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1532,(R Z5265 u93 93),Z1532,Z1532⟩,⟨(R u109 Z2316 109),(R Z5863 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3011 43),Z7279,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R Z4571 u112 112),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1756,Z5378,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6358,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3208,Z7584,Z3208,Z3208⟩⟩,⟨⟨(R u22 Z1105 22),(R Z5080 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1955,(R Z5604 u93 93),Z1955,Z1955⟩,⟨Z2737,Z6788,Z2737,Z2737⟩,⟨Z3458,(R Z7761 u92 92),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,(R Z7786 u64 64),(R u65 Z30 65)⟩,⟨(R u24 Z1158 24),(R (R Z5116 u78 78) u93 93),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1991,Z5640,Z1991,Z1991⟩,⟨(R Z2785 u86 86),Z6852,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1342,(R Z5191 u78 78),Z1342,Z1342⟩,⟨Z2202,(R Z5782 u112 112),Z2202,Z2202⟩,⟨(R u113 Z2924 113),(R Z7021 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z4252,(R (R u76 (R Z613 u75 75) 76) u80 80),(R (R u76 (R Z613 u75 75) 76) u80 80)⟩,⟨Z1581,Z5285,Z1581,Z1581⟩,⟨(R u45 Z2338 45),Z6044,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3089,(R Z7422 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u24 Z990 24),Z4644,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u107 Z1828 107),(R Z5411 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,Z6518,Z2646,Z2646⟩,⟨Z3263,Z7613,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R Z7816 u64 64),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5143 u78 78) u93 93) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,(R Z5718 u93 93),Z2035,Z2035⟩,⟨Z2818,Z6904,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z328 72),Z3862,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R (R u91 (R Z1411 u75 75) 91) u92 92),Z5225,(R (R u91 (R Z1411 u75 75) 91) u92 92),(R (R u91 (R Z1411 u75 75) 91) u92 92)⟩,⟨(R u107 Z2232 107),(R Z5810 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2968,Z7139,Z2968,Z2968⟩⟩,⟨⟨(R u16 Z683 16),Z4408,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R Z1622 u93 93),Z5301,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2505 49),Z6174,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3143 109),Z7459,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4700 u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1867,Z5543,Z1867,Z1867⟩,⟨Z2667,Z6590,Z2667,Z2667⟩,⟨Z3318,(R (R Z7696 u64 64) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7846,(R u65 Z130 65)⟩,⟨(R u91 Z1284 91),(R Z5159 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2061,(R (R Z5745 u93 93) u112 112),Z2061,Z2061⟩,⟨Z2837,Z6954,Z2837,Z2837⟩⟩,⟨⟨(R u72 Z383 72),(R Z3954 u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1520,(R Z5242 u112 112),Z1520,Z1520⟩,⟨(R u107 Z2276 107),(R Z5844 u112 112),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2990,Z7223,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z793 16),(R Z4532 u93 93),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1678,Z5339,Z1678,Z1678⟩,⟨(R u49 Z2526 49),Z6320,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3196,Z7492,Z3196,Z3196⟩⟩,⟨⟨(R (R Z1091 u81 81) u86 86),(R Z5066 u78 78),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R u45 Z1904 45),Z5573,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2694 49),(R Z6712 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3382,(R Z7737 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3758,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1319,(R Z5175 u78 78),Z1319,Z1319⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5766,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2869,(R Z6996 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z477,(R Z4184 u78 78),Z477,Z477⟩,⟨(R u22 Z1536 22),Z5269,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2322 109),(R Z5867 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3033 107),(R Z7286 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z936,Z4580,Z936,Z936⟩,⟨Z1772,Z5382,Z1772,Z1772⟩,⟨Z2574,Z6374,Z2574,Z2574⟩,⟨(R Z3232 u64 64),(R Z7595 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 (R u22 Z1109 22) 24),(R Z5084 u78 78),(R u24 (R u22 Z1109 22) 24),(R u24 (R u22 Z1109 22) 24)⟩,⟨Z1965,Z5608,Z1965,Z1965⟩,⟨(R u22 Z2749 22),Z6797,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3465,(R (R Z7768 u64 64) u92 92),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7774,(R u1 Z5 1)⟩,⟨(R u22 Z1114 22),(R (R Z5104 u78 78) u93 93),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1976,Z5613,Z1976,Z1976⟩,⟨Z2762,Z6813,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z186 72),Z3763,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1324,(R Z5180 u78 78),Z1324,Z1324⟩,⟨Z2155,Z5771,Z2155,Z2155⟩,⟨Z2878,Z7002,Z2878,Z2878⟩⟩,⟨⟨(R Z485 u12 12),Z4213,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5274,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2327 109),Z5972,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7401 u92 92),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u91 Z967 91),Z4600,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1780,Z5391,Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z6410 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3238,Z7600,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,Z7792,(R u1 Z37 1)⟩,⟨Z1187,(R Z5121 u78 78),Z1187,Z1187⟩,⟨Z1996,Z5647,Z1996,Z1996⟩,⟨Z2795,Z6865,Z2795,Z2795⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z1353,Z5198,Z1353,Z1353⟩,⟨(R u43 Z2210 43),Z5787,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,Z7032,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z622 45),(R Z4296 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1592,Z5290,Z1592,Z1592⟩,⟨(R (R Z2381 u78 78) u112 112),Z6066,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R Z3101 u92 92),(R Z7443 u64 64),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u24 Z996 24),Z4664,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1850,(R Z5532 u93 93),Z1850,Z1850⟩,⟨Z2652,(R Z6550 u92 92),Z2652,Z2652⟩,⟨Z3297,Z7623,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7831 u64 64),(R u65 Z70 65)⟩,⟨(R u24 Z1208 24),(R Z5148 u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2046,(R Z5732 u93 93),Z2046,Z2046⟩,⟨Z2823,Z6933,Z2823,Z2823⟩⟩,⟨⟨(R u72 Z333 72),Z3874,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R (R Z1434 u12 12) u27 27),(R Z5230 u112 112),(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5825,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z2976,(R Z7171 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z732 16),Z4432,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1631 16),(R Z5306 u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3179 u64 64),Z7469,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1031,Z4720,Z1031,Z1031⟩,⟨Z1880,Z5548,Z1880,Z1880⟩,⟨Z2672,Z6638,Z2672,Z2672⟩,⟨Z3326,Z7723,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3696,(R Z7852 u64 64),(R Z164 u8 8)⟩,⟨Z1308,(R Z5164 u78 78),Z1308,Z1308⟩,⟨Z2076,Z5755,Z2076,Z2076⟩,⟨Z2843,Z6964,Z2843,Z2843⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4148 u78 78) u93 93),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1525,(R Z5258 u93 93),Z1525,Z1525⟩,⟨(R u45 Z2301 45),(R Z5855 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2995,Z7246,Z2995,Z2995⟩⟩,⟨⟨Z883,Z4556,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5348,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z6334,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3201,Z7533,Z3201,Z3201⟩⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),(R Z5071 u78 78),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨(R u109 Z1925 109),(R Z5580 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),Z6758,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3417,(R Z7744 u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7778,(R u65 Z20 65)⟩,⟨(R u24 Z1150 24),(R Z5108 u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1983,(R Z5620 u112 112),Z1983,Z1983⟩,⟨Z2772,(R Z6842 u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1330,(R (R Z5184 u78 78) u112 112),Z1330,Z1330⟩,⟨Z2178,Z5775,Z2178,Z2178⟩,⟨(R Z2888 u88 88),Z7006,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u76 Z499 76),Z4224,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5278,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2331 45),Z5994,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3073 u64 64),(R Z7413 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 Z971 91),Z4616,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u43 Z1789 43),Z5402,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z6426,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3250,(R Z7604 u64 64),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3587,Z7803,(R u1 Z41 1)⟩,⟨Z1191,(R Z5125 u78 78),Z1191,Z1191⟩,⟨Z2017,(R Z5710 u93 93),Z2017,Z2017⟩,⟨Z2804,Z6872,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z286 72),Z3848,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1358,(R Z5203 u112 112),Z1358,Z1358⟩,⟨(R u43 Z2217 43),(R Z5791 u112 112),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2956,Z7098,Z2956,Z2956⟩⟩,⟨⟨(R u45 Z634 45),(R Z4380 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1606,Z5294,Z1606,Z1606⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6094,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3105,(R Z7451 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u24 Z1001 24),Z4680,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1858,(R Z5536 u93 93),Z1858,Z1858⟩,⟨Z2660,(R (R Z6568 u64 64) u92 92),Z2660,Z2660⟩,⟨Z3305,Z7628,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z7836 u64 64),(R u1 Z91 1)⟩,⟨(R u24 (R u22 Z1216 22) 24),(R (R Z5152 u78 78) u112 112),(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z2050,(R (R Z5738 u93 93) u112 112),Z2050,Z2050⟩,⟨Z2830,Z6938,Z2830,Z2830⟩⟩,⟨⟨Z340,Z3879,Z340,Z340⟩,⟨Z1487,Z5234,Z1487,Z1487⟩,⟨(R u43 Z2245 43),(R Z5829 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2983,Z7193,Z2983,Z2983⟩⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4456,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨(R u24 (R u16 Z1639 16) 24),Z5310,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u113 Z2516 113),Z6298,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3184 u64 64),(R Z7478 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5057 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1886,Z5556,Z1886,Z1886⟩,⟨Z2676,Z6674,Z2676,Z2676⟩,⟨Z3353,Z7728,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3712,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1312,(R Z5168 u78 78),Z1312,Z1312⟩,⟨(R u72 Z2082 72),Z5759,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2852,Z6968,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z414 1),(R Z4161 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1529,(R Z5262 u93 93),Z1529,Z1529⟩,⟨(R u109 Z2313 109),Z5859,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R (R Z7256 u64 64) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z924,Z4564,Z924,Z924⟩,⟨Z1745,Z5373,Z1745,Z1745⟩,⟨(R u113 Z2552 113),(R Z6346 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3205,(R Z7538 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z5077 u78 78) u93 93),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1939,(R Z5599 u93 93),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z6784,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3454,(R Z7755 u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,Z7783,(R u65 Z25 65)⟩,⟨(R u24 Z1155 24),(R Z5112 u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1988,(R Z5633 u112 112),Z1988,Z1988⟩,⟨(R Z2782 u86 86),Z6849,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3795,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1339,(R Z5188 u78 78),Z1339,Z1339⟩,⟨Z2199,(R Z5779 u112 112),Z2199,Z2199⟩,⟨(R Z2892 u88 88),(R Z7015 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z510 u78 78),Z4240,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1575,Z5282,Z1575,Z1575⟩,⟨(R u45 Z2335 45),Z6014,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3078 u64 64),Z7418,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u91 Z982 91),(R Z4632 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u107 Z1818 107),(R Z5408 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z6442,Z2626,Z2626⟩,⟨Z3260,Z7610,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,Z7813,(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),(R (R Z5140 u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2028,(R Z5714 u93 93),Z2028,Z2028⟩,⟨Z2815,(R Z6883 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z321 u8 8),Z3859,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R u91 (R Z1407 u75 75) 91) u92 92),Z5207,(R (R u91 (R Z1407 u75 75) 91) u92 92),(R (R u91 (R Z1407 u75 75) 91) u92 92)⟩,⟨(R u107 Z2227 107),Z5806,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2962,(R Z7132 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4396,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u91 Z1616 91),(R Z5298 u112 112),(R u91 Z1616 91),(R u91 Z1616 91)⟩,⟨(R u16 Z2453 16),Z6118,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨(R u109 Z3134 109),Z7455,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1005,(R Z4696 u112 112),Z1005,Z1005⟩,⟨Z1862,(R Z5540 u93 93),Z1862,Z1862⟩,⟨Z2664,Z6582,Z2664,Z2664⟩,⟨(R Z3314 u112 112),(R Z7688 u92 92),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,Z7843,(R u65 Z118 65)⟩,⟨(R Z1276 u27 27),(R Z5156 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2055,(R Z5742 u93 93),Z2055,Z2055⟩,⟨Z2834,Z6942,Z2834,Z2834⟩⟩,⟨⟨Z346,Z3883,Z346,Z346⟩,⟨Z1491,Z5239,Z1491,Z1491⟩,⟨(R u107 Z2270 107),(R Z5838 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2987,Z7216,Z2987,Z2987⟩⟩,⟨⟨(R u16 Z780 16),(R Z4516 u93 93),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1674 u80 80) u92 92),Z5333,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),(R Z6312 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3191,Z7484,Z3191,Z3191⟩⟩,⟨⟨Z1084,(R Z5063 u78 78),Z1084,Z1084⟩,⟨Z1890,Z5566,Z1890,Z1890⟩,⟨Z2680,Z6694,Z2680,Z2680⟩,⟨Z3372,(R Z7734 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3735,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1316,(R Z5172 u78 78),Z1316,Z1316⟩,⟨(R u72 Z2091 72),(R Z5763 u112 112),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2861 u64 64),(R Z6991 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z455 u75 75),(R (R Z4172 u78 78) u112 112),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u22 Z1533 22),(R Z5266 u93 93),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u109 Z2317 109),(R Z5864 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3016 43),Z7283,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4572 u112 112),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1768,Z5379,Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R Z6362 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3209,Z7586,Z3209,Z3209⟩⟩,⟨⟨(R u24 (R u22 Z1106 22) 24),(R Z5081 u78 78),(R u24 (R u22 Z1106 22) 24),(R u24 (R u22 Z1106 22) 24)⟩,⟨Z1956,(R Z5605 u93 93),Z1956,Z1956⟩,⟨Z2742,Z6789,Z2742,Z2742⟩,⟨Z3460,(R (R Z7762 u64 64) u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3559,Z7787,(R u65 Z32 65)⟩,⟨Z1161,(R Z5117 u78 78),Z1161,Z1161⟩,⟨Z1992,(R Z5643 u112 112),Z1992,Z1992⟩,⟨(R Z2786 u86 86),Z6853,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z5192 u78 78),Z1343,Z1343⟩,⟨Z2203,Z5783,Z2203,Z2203⟩,⟨(R u113 Z2928 113),Z7023,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),Z4276,(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92)⟩,⟨Z1582,Z5286,Z1582,Z1582⟩,⟨(R u45 Z2339 45),Z6050,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3090,(R Z7434 u92 92),Z3090,Z3090⟩⟩,⟨⟨Z991,Z4648,Z991,Z991⟩,⟨(R u107 Z1830 107),Z5414,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2647,Z6520,Z2647,Z2647⟩,⟨Z3291,(R Z7617 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,Z7818,(R u65 Z66 65)⟩,⟨(R u24 (R u22 Z1202 22) 24),(R (R Z5144 u78 78) u93 93),(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨Z2038,(R Z5719 u93 93),Z2038,Z2038⟩,⟨Z2819,Z6908,Z2819,Z2819⟩⟩,⟨⟨(R u72 Z329 72),Z3863,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1424,Z5226,Z1424,Z1424⟩,⟨(R u107 Z2233 107),Z5811,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2970,Z7141,Z2970,Z2970⟩⟩,⟨⟨(R u16 Z685 16),Z4412,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1625,Z5302,Z1625,Z1625⟩,⟨(R u113 Z2506 113),Z6176,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3145 109),(R Z7460 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1009,(R Z4704 u112 112),Z1009,Z1009⟩,⟨Z1873,Z5544,Z1873,Z1873⟩,⟨Z2668,Z6594,Z2668,Z2668⟩,⟨Z3320,Z7701,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3682,(R Z7847 u64 64),(R Z139 u75 75)⟩,⟨Z1290,(R (R Z5160 u78 78) u112 112),Z1290,Z1290⟩,⟨Z2063,(R (R Z5746 u93 93) u112 112),Z2063,Z2063⟩,⟨Z2838,Z6960,Z2838,Z2838⟩⟩,⟨⟨(R u72 Z386 72),(R Z4124 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u22 Z1521 22),Z5243,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5845 u112 112),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2991,Z7225,Z2991,Z2991⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z4536 u93 93) u112 112),(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5341 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),Z6322,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3197,(R Z7522 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z5067 u78 78),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u45 Z1905 45),Z5576,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2708 113),Z6722,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3385,(R Z7738 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3759,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1320,(R Z5176 u78 78),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5767,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2871,(R Z6997 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z478,(R Z4188 u78 78),Z478,Z478⟩,⟨(R u22 Z1537 22),Z5270,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2323 109),(R Z5868 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 (R u91 Z3035 91) 107),Z7287,(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩,⟨⟨(R Z957 u27 27),Z4584,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1774,(R Z5385 u112 112),Z1774,Z1774⟩,⟨(R u49 Z2576 49),Z6384,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3234 u64 64),(R (R Z7596 u64 64) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 (R u22 Z1110 22) 24),(R Z5085 u78 78),(R u24 (R u22 Z1110 22) 24),(R u24 (R u22 Z1110 22) 24)⟩,⟨Z1967,Z5609,Z1967,Z1967⟩,⟨(R u22 Z2750 22),Z6801,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3471,Z7769,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R Z7775 u64 64),(R u1 Z6 1)⟩,⟨(R u22 Z1115 22),(R Z5105 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1979,Z5614,Z1979,Z1979⟩,⟨Z2763,(R Z6817 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u76 Z187 76),Z3765,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1325,(R Z5181 u78 78),Z1325,Z1325⟩,⟨Z2175,Z5772,Z2175,Z2175⟩,⟨Z2880,Z7003,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z488 76),Z4215,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1567 u86 86) u93 93),Z5275,(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R u109 Z2328 109),Z5978,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7402,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z968,(R Z4604 u112 112),Z968,Z968⟩,⟨Z1781,(R Z5392 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z6414,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3239,Z7601,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3581,(R Z7793 u64 64),(R u1 Z38 1)⟩,⟨Z1188,(R (R Z5122 u78 78) u112 112),Z1188,Z1188⟩,⟨Z1999,Z5648,Z1999,Z1999⟩,⟨Z2796,Z6869,Z2796,Z2796⟩⟩,⟨⟨(R u22 Z267 22),Z3842,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1354 u92 92),Z5199,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2212 43),Z5788,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2949,(R Z7033 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u45 Z625 45),Z4304,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u91 Z1603 91),Z5291,(R u91 Z1603 91),(R u91 Z1603 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6068,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3102 u92 92),(R Z7444 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z997,Z4668,Z997,Z997⟩,⟨Z1852,(R Z5533 u93 93),Z1852,Z1852⟩,⟨Z2653,(R Z6552 u92 92),Z2653,Z2653⟩,⟨Z3299,Z7624,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R Z7832 u64 64),(R u65 Z71 65)⟩,⟨(R u24 Z1210 24),(R Z5149 u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2047,(R Z5734 u93 93),Z2047,Z2047⟩,⟨Z2827,Z6935,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z334 72),Z3875,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1437 u12 12) u27 27),Z5231,(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨Z2242,Z5826,Z2242,Z2242⟩,⟨Z2978,Z7189,Z2978,Z2978⟩⟩,⟨⟨Z750,Z4444,Z750,Z750⟩,⟨(R u24 (R u16 Z1633 16) 24),Z5307,(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u113 Z2512 113),Z6226,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3180 u64 64),Z7472,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z4724,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1882,Z5549,Z1882,Z1882⟩,⟨Z2673,Z6646,Z2673,Z2673⟩,⟨Z3328,Z7724,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3707,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1309,(R Z5165 u78 78),Z1309,Z1309⟩,⟨Z2078,(R Z5756 u112 112),Z2078,Z2078⟩,⟨(R u24 Z2844 24),Z6965,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4152 u78 78),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1526,(R Z5259 u93 93),Z1526,Z1526⟩,⟨(R u45 Z2309 45),(R Z5856 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2996,(R Z7248 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u22 Z894 22),Z4560,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1731,Z5349,Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z6336,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3202,Z7534,Z3202,Z3202⟩⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),(R Z5072 u78 78),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨(R u109 Z1930 109),Z5582,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z6779,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3418,(R Z7748 u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,Z7779,(R u65 Z21 65)⟩,⟨(R u24 Z1151 24),(R Z5109 u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1985,Z5621,Z1985,Z1985⟩,⟨Z2774,(R Z6843 u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z207 1),Z3774,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1332,(R (R Z5185 u78 78) u112 112),Z1332,Z1332⟩,⟨Z2180,Z5776,Z2180,Z2180⟩,⟨(R Z2889 u88 88),Z7007,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u76 Z500 76),Z4228,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5279,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u45 Z2332 45),Z6006,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3074 u64 64),Z7414,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z972,Z4620,Z972,Z972⟩,⟨(R u43 Z1792 43),(R Z5403 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2614 113),Z6430,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3252,Z7607,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z7805,(R u1 Z42 1)⟩,⟨Z1192,(R Z5126 u78 78),Z1192,Z1192⟩,⟨Z2018,(R Z5711 u93 93),Z2018,Z2018⟩,⟨Z2807,(R Z6873 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3849,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1359 u92 92),Z5204,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2222 43),Z5792,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,Z7104,Z2958,Z2958⟩⟩,⟨⟨(R u45 Z637 45),Z4384,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1607,Z5295,Z1607,Z1607⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6098 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3108 45),(R (R Z7452 u64 64) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u24 Z1002 24),Z4684,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1859,(R (R Z5537 u93 93) u112 112),Z1859,Z1859⟩,⟨Z2661,Z6574,Z2661,Z2661⟩,⟨Z3308,(R Z7629 u64 64),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3658,Z7837,(R u1 Z100 1)⟩,⟨(R u24 Z1219 24),(R Z5153 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2051,(R Z5739 u93 93),Z2051,Z2051⟩,⟨Z2831,Z6939,Z2831,Z2831⟩⟩,⟨⟨Z341,Z3880,Z341,Z341⟩,⟨Z1488,(R Z5236 u93 93),Z1488,Z1488⟩,⟨(R u43 Z2247 43),(R Z5830 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2984,Z7198,Z2984,Z2984⟩⟩,⟨⟨(R Z774 u80 80),Z4460,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u24 (R u16 Z1642 16) 24),Z5311,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R u113 Z2518 113),Z6300,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3186,Z7479,Z3186,Z3186⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5059 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1887,Z5560,Z1887,Z1887⟩,⟨Z2677,Z6680,Z2677,Z2677⟩,⟨Z3355,(R Z7729 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3713,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1313,(R Z5169 u78 78),Z1313,Z1313⟩,⟨(R u72 Z2085 72),Z5760,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u24 Z2853 24),Z6969,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4163 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u22 Z1530 22),(R (R Z5263 u93 93) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u109 Z2314 109),Z5861,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3002 43),Z7261,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z925,Z4568,Z925,Z925⟩,⟨Z1754,Z5375,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R Z6348 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3206,Z7557,Z3206,Z3206⟩⟩,⟨⟨(R u22 Z1103 22),(R Z5078 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1943,(R Z5601 u93 93),Z1943,Z1943⟩,⟨Z2731,Z6786,Z2731,Z2731⟩,⟨Z3455,(R Z7759 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,Z7784,(R u65 Z27 65)⟩,⟨(R u24 Z1156 24),(R Z5113 u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1989,(R Z5638 u112 112),Z1989,Z1989⟩,⟨(R Z2783 u86 86),Z6850,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1340,(R Z5189 u78 78),Z1340,Z1340⟩,⟨Z2200,(R Z5780 u112 112),Z2200,Z2200⟩,⟨(R u49 Z2902 49),Z7017,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z606 76),Z4244,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1576,Z5283,Z1576,Z1576⟩,⟨(R u45 Z2336 45),Z6034,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3079,Z7419,Z3079,Z3079⟩⟩,⟨⟨(R Z985 u81 81),Z4636,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u107 Z1819 107),(R Z5409 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R Z6446 u64 64),Z2628,Z2628⟩,⟨Z3261,(R Z7611 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R Z7814 u64 64),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),(R (R Z5141 u78 78) u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,(R Z5715 u93 93),Z2032,Z2032⟩,⟨Z2816,Z6899,Z2816,Z2816⟩⟩,⟨⟨(R Z323 u8 8),Z3860,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u91 (R Z1409 u75 75) 91) u92 92),Z5222,(R (R u91 (R Z1409 u75 75) 91) u92 92),(R (R u91 (R Z1409 u75 75) 91) u92 92)⟩,⟨(R u107 Z2228 107),(R Z5807 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2963,(R (R Z7136 u64 64) u92 92),Z2963,Z2963⟩⟩,⟨⟨Z676,Z4400,Z676,Z676⟩,⟨(R u91 Z1617 91),Z5299,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R Z2456 u64 64),Z6134,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3137 109),Z7456,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u24 Z1006 24),(R Z4697 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1863,(R Z5541 u93 93),Z1863,Z1863⟩,⟨Z2665,Z6586,Z2665,Z2665⟩,⟨(R Z3315 u112 112),(R Z7693 u92 92),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,Z7844,(R u65 Z126 65)⟩,⟨(R Z1278 u27 27),(R Z5157 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2057,(R (R Z5743 u93 93) u112 112),Z2057,Z2057⟩,⟨Z2835,Z6944,Z2835,Z2835⟩⟩,⟨⟨Z352,Z3884,Z352,Z352⟩,⟨Z1492,Z5240,Z1492,Z1492⟩,⟨(R u107 Z2271 107),Z5839,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2988,(R Z7217 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u16 Z781 16),(R Z4520 u93 93),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5335 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),Z6314,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3193,(R Z7485 u64 64),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z5064 u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨(R u45 Z1892 45),Z5570,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R Z6700 u64 64),Z2681,Z2681⟩,⟨Z3373,(R Z7735 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3739,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1317,(R (R Z5173 u78 78) u112 112),Z1317,Z1317⟩,⟨(R u72 Z2094 72),Z5764,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2867,(R Z6992 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z459,(R Z4176 u78 78),Z459,Z459⟩,⟨(R u22 Z1534 22),(R Z5267 u93 93),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2320 109),(R Z5865 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3028 107),Z7284,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z933 u81 81),Z4576,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1770,Z5380,Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z6364 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3210,(R Z7588 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u24 (R u22 Z1107 22) 24),(R Z5082 u78 78),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z1962,(R Z5606 u93 93),Z1962,Z1962⟩,⟨Z2746,(R Z6792 u64 64),Z2746,Z2746⟩,⟨Z3462,(R Z7763 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3561,Z7788,(R (R u65 Z34 65) u81 81)⟩,⟨Z1167,(R Z5118 u78 78),Z1167,Z1167⟩,⟨Z1993,(R Z5644 u112 112),Z1993,Z1993⟩,⟨Z2787,Z6854,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1350,Z5194,Z1350,Z1350⟩,⟨Z2204,Z5784,Z2204,Z2204⟩,⟨(R u113 Z2934 113),(R Z7026 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z4280,(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,⟨Z1586,(R Z5287 u112 112),Z1586,Z1586⟩,⟨(R u109 Z2360 109),Z6052,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3095,Z7435,Z3095,Z3095⟩⟩,⟨⟨Z992,Z4652,Z992,Z992⟩,⟨Z1833,(R Z5510 u93 93),Z1833,Z1833⟩,⟨Z2648,(R Z6534 u92 92),Z2648,Z2648⟩,⟨Z3292,Z7618,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R Z7822 u64 64),(R u65 Z67 65)⟩,⟨(R u24 (R u22 Z1203 22) 24),(R (R Z5145 u78 78) u93 93),(R u24 (R u22 Z1203 22) 24),(R u24 (R u22 Z1203 22) 24)⟩,⟨Z2041,(R (R Z5720 u93 93) u112 112),Z2041,Z2041⟩,⟨Z2820,Z6913,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z330 72),Z3866,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1426,Z5227,Z1426,Z1426⟩,⟨(R u107 Z2235 107),Z5819,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2971,Z7142,Z2971,Z2971⟩⟩,⟨⟨Z688,Z4416,Z688,Z688⟩,⟨Z1626,(R Z5303 u112 112),Z1626,Z1626⟩,⟨(R u113 Z2507 113),Z6178,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3153 u93 93),Z7464,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z1018,(R Z4708 u112 112),Z1018,Z1018⟩,⟨Z1875,Z5545,Z1875,Z1875⟩,⟨Z2669,(R Z6597 u64 64),Z2669,Z2669⟩,⟨Z3322,Z7703,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3683,(R Z7848 u64 64),Z141⟩,⟨(R u91 Z1296 91),(R Z5161 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2066,(R Z5748 u93 93),Z2066,Z2066⟩,⟨Z2839,(R Z6961 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u72 Z392 72),(R Z4128 u78 78),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1522,Z5244,Z1522,Z1522⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z5846 u112 112),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2992,(R Z7238 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4544 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5342,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2528 49),Z6326,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3198,(R Z7526 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R (R Z5068 u78 78) u112 112),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1913,(R Z5577 u112 112),Z1913,Z1913⟩,⟨(R u113 Z2712 113),Z6725,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3388,(R Z7739 u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3760,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1321,(R Z5177 u78 78),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5768,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2872,(R Z6999 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R Z480 u12 12),Z4200,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1538,Z5271,Z1538,Z1538⟩,⟨(R u109 Z2324 109),Z5869,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3037 107),Z7288,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z958 u27 27),Z4588,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1775,Z5386,Z1775,Z1775⟩,⟨(R u49 Z2579 49),Z6386,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3235 u64 64),Z7597,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 (R u22 Z1111 22) 24),(R Z5086 u78 78),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z1969,Z5610,Z1969,Z1969⟩,⟨Z2751,Z6809,Z2751,Z2751⟩,⟨Z3488,Z7770,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3498,Z7776,(R u1 Z18 1)⟩,⟨Z1148,(R Z5106 u78 78),Z1148,Z1148⟩,⟨Z1981,Z5615,Z1981,Z1981⟩,⟨Z2768,Z6833,Z2768,Z2768⟩⟩,⟨⟨Z194,Z3767,Z194,Z194⟩,⟨Z1326,(R Z5182 u78 78),Z1326,Z1326⟩,⟨Z2176,Z5773,Z2176,Z2176⟩,⟨Z2883,Z7004,Z2883,Z2883⟩⟩,⟨⟨(R u76 Z489 76),Z4216,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5276,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2329,(R Z5990 u92 92),Z2329,Z2329⟩,⟨Z3052,Z7406,Z3052,Z3052⟩⟩,⟨⟨Z969,Z4608,Z969,Z969⟩,⟨Z1782,Z5397,Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z6416,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3241,Z7602,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R Z7795 u64 64),(R u1 Z39 1)⟩,⟨Z1189,(R Z5123 u78 78),Z1189,Z1189⟩,⟨Z2006,(R Z5708 u93 93),Z2006,Z2006⟩,⟨Z2797,Z6870,Z2797,Z2797⟩⟩,⟨⟨(R Z269 u8 8),Z3843,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1355 u92 92),Z5200,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2213 43),Z5789,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,(R Z7035 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u45 Z627 45),Z4308,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u91 Z1604 91),Z5292,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6074,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3103 u92 92),(R Z7448 u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z999,Z4672,Z999,Z999⟩,⟨Z1853,(R Z5534 u93 93),Z1853,Z1853⟩,⟨Z2654,(R Z6554 u92 92),Z2654,Z2654⟩,⟨Z3301,Z7625,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z87,Z3653,Z7833,Z87⟩,⟨(R u24 (R u22 Z1212 22) 24),(R Z5150 u78 78),(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2048,(R Z5736 u93 93),Z2048,Z2048⟩,⟨Z2828,(R Z6936 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z335 72),Z3876,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1439 u12 12),Z5232,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u43 Z2243 43),Z5827,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2979,Z7191,Z2979,Z2979⟩⟩,⟨⟨Z764,Z4448,Z764,Z764⟩,⟨(R u24 Z1636 24),Z5308,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2513 113),Z6294,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),Z7474,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4728,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1884,Z5550,Z1884,Z1884⟩,⟨Z2674,Z6657,Z2674,Z2674⟩,⟨Z3351,Z7725,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3708,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1310,(R Z5166 u78 78),Z1310,Z1310⟩,⟨(R u72 Z2079 72),Z5757,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u24 Z2847 24),Z6966,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4156 u78 78),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u22 Z1527 22),(R Z5260 u93 93),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u45 Z2311 45),Z5857,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2997,(R Z7253 u92 92),Z2997,Z2997⟩⟩,⟨⟨Z907,Z4561,Z907,Z907⟩,⟨Z1742,(R Z5363 u93 93),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z6338,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3203,Z7535,Z3203,Z3203⟩⟩,⟨⟨(R u22 Z1100 22),(R Z5074 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1931 109),Z5586,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6780,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3451,(R (R Z7753 u64 64) u92 92),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7781 u64 64),(R u65 Z23 65)⟩,⟨(R u24 Z1152 24),(R (R Z5110 u78 78) u112 112),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1986,Z5626,Z1986,Z1986⟩,⟨Z2777,(R (R Z6847 u64 64) u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),Z3793,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,(R (R Z5186 u78 78) u112 112),Z1333,Z1333⟩,⟨Z2195,Z5777,Z2195,Z2195⟩,⟨(R Z2890 u88 88),(R Z7008 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u76 Z501 76),Z4232,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1572,(R Z5280 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2333 45),Z6008,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3075 u64 64),Z7415,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u91 Z979 91),Z4624,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u43 Z1801 43),Z5404,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2616 113),Z6434,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3255,Z7608,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7808,(R u1 Z44 1)⟩,⟨Z1193,(R (R Z5138 u78 78) u93 93),Z1193,Z1193⟩,⟨Z2020,(R (R Z5712 u93 93) u112 112),Z2020,Z2020⟩,⟨Z2809,(R Z6880 u64 64),Z2809,Z2809⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨(R u91 Z1397 91),Z5205,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2224 43),Z5798,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2959,(R Z7106 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u109 Z657 109),Z4388,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1608,Z5296,Z1608,Z1608⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6100 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 Z3115 45),Z7453,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1003,Z4688,Z1003,Z1003⟩,⟨Z1860,(R Z5538 u93 93),Z1860,Z1860⟩,⟨Z2662,Z6577,Z2662,Z2662⟩,⟨(R Z3311 u112 112),Z7630,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R Z7839 u64 64),(R u65 Z115 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5154 u78 78),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2052,(R Z5740 u93 93),Z2052,Z2052⟩,⟨Z2832,Z6940,Z2832,Z2832⟩⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨Z1489,Z5237,Z1489,Z1489⟩,⟨(R u43 Z2248 43),(R Z5831 u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2985,Z7200,Z2985,Z2985⟩⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4464,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨Z1655,Z5312,Z1655,Z1655⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6306,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3188,Z7481,Z3188,Z3188⟩⟩,⟨⟨Z1042,(R Z5060 u78 78),Z1042,Z1042⟩,⟨Z1888,(R Z5561 u112 112),Z1888,Z1888⟩,⟨Z2678,(R Z6688 u64 64),Z2678,Z2678⟩,⟨Z3357,(R Z7732 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3715,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1314,(R Z5170 u78 78),Z1314,Z1314⟩,⟨Z2087,Z5761,Z2087,Z2087⟩,⟨(R u24 Z2856 24),(R Z6970 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4164 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1531,(R Z5264 u93 93),Z1531,Z1531⟩,⟨(R u109 Z2315 109),Z5862,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3005 43),Z7263,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z4569 u112 112),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1755,(R Z5377 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6350,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3207,(R Z7578 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u22 Z1104 22),(R Z5079 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1953,(R (R Z5603 u93 93) u112 112),Z1953,Z1953⟩,⟨Z2734,Z6787,Z2734,Z2734⟩,⟨Z3456,(R Z7760 u92 92),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,Z7785,(R u65 Z28 65)⟩,⟨(R u24 Z1157 24),(R Z5114 u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1990,Z5639,Z1990,Z1990⟩,⟨(R Z2784 u86 86),Z6851,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u65 Z231 65),Z3800,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1341,(R Z5190 u78 78),Z1341,Z1341⟩,⟨Z2201,(R Z5781 u112 112),Z2201,Z2201⟩,⟨(R u113 Z2921 113),Z7018,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),Z4248,(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92)⟩,⟨Z1580,Z5284,Z1580,Z1580⟩,⟨(R u45 Z2337 45),Z6042,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3083,Z7421,Z3083,Z3083⟩⟩,⟨⟨Z989,Z4640,Z989,Z989⟩,⟨(R u107 Z1827 107),(R Z5410 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R Z6448 u64 64),Z2645,Z2645⟩,⟨Z3262,Z7612,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,Z7815,(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),(R (R Z5142 u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2034,(R Z5716 u93 93),Z2034,Z2034⟩,⟨Z2817,Z6902,Z2817,Z2817⟩⟩,⟨⟨(R Z325 u8 8),Z3861,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R (R u91 (R Z1410 u75 75) 91) u92 92),(R Z5224 u93 93),(R (R u91 (R Z1410 u75 75) 91) u92 92),(R (R u91 (R Z1410 u75 75) 91) u92 92)⟩,⟨(R u107 Z2229 107),(R Z5809 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2965,Z7138,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z682 16),(R Z4404 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1618,Z5300,Z1618,Z1618⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3139 109),Z7457,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u24 Z1007 24),(R Z4699 u112 112),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1864,Z5542,Z1864,Z1864⟩,⟨Z2666,Z6588,Z2666,Z2666⟩,⟨(R Z3316 u112 112),(R Z7695 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,(R Z7845 u64 64),(R u65 Z127 65)⟩,⟨(R u91 Z1283 91),(R Z5158 u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2060,(R (R Z5744 u93 93) u112 112),Z2060,Z2060⟩,⟨Z2836,(R Z6945 u64 64),Z2836,Z2836⟩⟩,⟨⟨(R u72 Z380 72),Z3885,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1519,Z5241,Z1519,Z1519⟩,⟨(R u107 (R u76 Z2272 76) 107),Z5842,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2989,Z7218,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z787 16),(R Z4528 u93 93),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z5336,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2525 49),Z6316,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3195,(R Z7488 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R Z5065 u78 78),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨(R u45 Z1898 45),(R Z5572 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R Z6708 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3375,(R Z7736 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3756,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1318,(R Z5174 u78 78),Z1318,Z1318⟩,⟨(R Z2096 u112 112),Z5765,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2868,(R Z6993 u92 92),Z2868,Z2868⟩⟩,⟨⟨Z466,(R Z4180 u78 78),Z466,Z466⟩,⟨Z1535,Z5268,Z1535,Z1535⟩,⟨(R u109 Z2321 109),(R Z5866 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3031 107),Z7285,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z4577,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1771,Z5381,Z1771,Z1771⟩,⟨(R u113 Z2558 113),Z6366,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3211,(R Z7593 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u24 (R u22 Z1108 22) 24),(R (R Z5083 u78 78) u112 112),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z1964,(R Z5607 u93 93),Z1964,Z1964⟩,⟨Z2748,(R Z6796 u92 92),Z2748,Z2748⟩,⟨Z3464,(R (R Z7765 u64 64) u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3566,(R Z7790 u64 64),Z35⟩,⟨Z1185,(R Z5119 u78 78),Z1185,Z1185⟩,⟨Z1994,(R Z5645 u112 112),Z1994,Z1994⟩,⟨Z2790,(R Z6855 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),Z3825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1351,Z5195,Z1351,Z1351⟩,⟨Z2205,Z5785,Z2205,Z2205⟩,⟨(R u113 Z2937 113),Z7027,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),Z4284,(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92)⟩,⟨Z1587,Z5288,Z1587,Z1587⟩,⟨(R u109 Z2361 109),(R Z6062 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3099,Z7440,Z3099,Z3099⟩⟩,⟨⟨(R u24 Z994 24),(R Z4656 u112 112),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1837,Z5511,Z1837,Z1837⟩,⟨Z2650,(R Z6536 u92 92),Z2650,Z2650⟩,⟨Z3294,Z7619,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R Z7826 u64 64),(R u65 Z68 65)⟩,⟨(R u24 (R u22 Z1205 22) 24),(R (R Z5146 u78 78) u93 93),(R u24 (R u22 Z1205 22) 24),(R u24 (R u22 Z1205 22) 24)⟩,⟨Z2043,(R Z5721 u93 93),Z2043,Z2043⟩,⟨Z2821,Z6915,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z331 72),Z3868,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1428,Z5228,Z1428,Z1428⟩,⟨(R u107 Z2236 107),(R Z5823 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2973,(R Z7144 u64 64),Z2973,Z2973⟩⟩,⟨⟨Z696,Z4420,Z696,Z696⟩,⟨(R u16 Z1628 16),(R Z5304 u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R Z7467 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z1019,Z4712,Z1019,Z1019⟩,⟨Z1876,(R Z5546 u112 112),Z1876,Z1876⟩,⟨Z2670,(R Z6598 u64 64),Z2670,Z2670⟩,⟨Z3324,(R Z7704 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z151,Z3684,(R Z7850 u64 64),Z151⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5162 u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R Z2072 u8 8),Z5753,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2840,Z6962,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4136 u78 78),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1523,Z5245,Z1523,Z1523⟩,⟨(R u45 Z2299 45),(R Z5853 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,Z7239,Z2993,Z2993⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4548 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5343,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),Z6330,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3199,(R Z7527 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),(R Z5069 u78 78),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨(R u109 Z1918 109),(R Z5578 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),Z6727,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3413,(R (R Z7740 u64 64) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z3761,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1322,(R (R Z5178 u78 78) u112 112),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5769 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2874,(R (R Z7000 u64 64) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R Z483 u12 12),Z4204,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u22 Z1539 22),(R Z5272 u112 112),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2325 109),Z5871,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7289 u64 64),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z959,Z4592,Z959,Z959⟩,⟨Z1778,Z5389,Z1778,Z1778⟩,⟨(R u49 Z2588 49),Z6394,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3236 u64 64),Z7598,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u22 Z1112 22),(R Z5087 u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1972,Z5611,Z1972,Z1972⟩,⟨(R u22 Z2754 22),Z6811,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3489,Z7771,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39250 ok39250)
