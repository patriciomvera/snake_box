import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27161 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 864783491727163416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 101165002326036) (lf 130303739125925) (lf 130303739125925)) (lf 134705007206597) (lf 16577781943)) (node (node (lf 900799099506311300) (lf 113262583201856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653868811560468630) (lf 129753781469226) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16980353229) (lf 140204243271870)) (node (node (lf 12013707411) (lf 8855355999663247949896) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 134153170223166) (lf 17114325151) (lf 17114325151)) (lf 136905372803301) (lf 3424633)) (node (node (lf 88255274378863047984037892) (lf 107761535320076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13893214411) (lf 8523735119) (lf 16913031292))) (node (node (node (lf 1409359877) (lf 92369580261406) (lf 1409359877) (lf 1409359877)) (node (lf 7449436199) (lf 104464611000356) (lf 7449436199) (lf 7449436199)) (lf 2023641) (lf 136904835801273)) (node (node (lf 1155085) (lf 116561923440716) (lf 1155085) (lf 1155085)) (node (lf 105565532897448) (lf 1507384) (lf 105565532897448) (lf 105565532897448)) (lf 1990891) (lf 3408159)) (node (node (lf 10671546515) (lf 78074452492296) (lf 10671546515) (lf 10671546515)) (lf 1663171) (lf 7449976939) (lf 3473791)) (node (node (lf 1035920284480454790) (lf 129751768203276) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 121509793800333) (lf 7584211049) (lf 1144024269602144328))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (node (lf 4094058517) (lf 9002857874867945439268) (lf 4094058517) (lf 4094058517)) (lf 8120901657) (lf 2089211)) (node (node (lf 918828891648401540) (lf 139652204838996) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819194011) (lf 134156257230956) (lf 12819194011) (lf 12819194011)) (lf 15906676933) (lf 3547567)) (node (node (lf 10671579275) (lf 129751499767816) (lf 10671579275) (lf 10671579275)) (lf 7822338331541218279556) (lf 62129722466349) (lf 13087637548)) (node (node (lf 92919941079177) (lf 103363622961166) (lf 92919941079177) (lf 92919941079177)) (lf 130855776895118) (lf 2007157) (lf 109960827043856))) (node (node (node (lf 22541666164743) (lf 131952938975276) (lf 22541666164743) (lf 22541666164743)) (node (lf 101717107957927) (lf 97867943788586) (lf 101717107957927) (lf 101717107957927)) (lf 2056395) (lf 139104127525053)) (node (node (lf 927820697673220230) (lf 9150485872852442087464) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16980091053) (lf 127555697705016) (lf 16980091053) (lf 16980091053)) (lf 15503777959) (lf 3375457)) (node (node (lf 15101075615) (lf 9002677717688710758412) (lf 15101075615) (lf 15101075615)) (lf 7047028805) (lf 139104127590605) (lf 14228414548)) (node (node (lf 11611234443) (lf 101165002326036) (lf 11611234443) (lf 11611234443)) (lf 7584096333) (lf 1135043461982863572) (lf 9298275985030361579536)))) (node (node (node (node (lf 1335429) (lf 1008900880973791256) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 103364025614356) (lf 103915460010125) (lf 103915460010125)) (lf 1098999269854716100) (lf 13872496543863466164312)) (node (node (lf 900812294115631236) (lf 136352327729216) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8120705081) (lf 107764085456946) (lf 8120705081) (lf 8120705081)) (lf 15101305049) (lf 3547567)) (node (node (lf 1220629) (lf 9298276015816687157320) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702584) (lf 129757942218856) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 136904835899561) (lf 3187075)) (node (node (lf 774711505958748292) (lf 1146892) (lf 774711505958748292) (lf 774711505958748292)) (lf 13893197963) (lf 132507192058063) (lf 107214598897704))) (node (node (node (lf 4630618117) (lf 109961766567966) (lf 4630618117) (lf 4630618117)) (node (lf 1360121175145234446) (lf 134151425392676) (lf 1360121175145234446) (lf 1360121175145234446)) (lf 2023575) (lf 9187586568371679461560)) (node (node (lf 81000834017446539126980612) (lf 138552156323916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1116998273120780456) (lf 129754989428796) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1990819) (lf 3522847)) (node (node (lf 12282159239) (lf 81372987424776) (lf 12282159239) (lf 12282159239)) (lf 97926681115941660810297348) (lf 15906726091) (lf 13087408144)) (node (node (lf 31338833174565) (lf 6936642382528994508814) (lf 31338833174565) (lf 31338833174565)) (lf 990904631520952460) (lf 132507124990184) (lf 1144037463741677664))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (node (lf 7852154901) (lf 107763145932836) (lf 7852154901) (lf 7852154901)) (lf 15101272265) (lf 14020088513050675347548)) (node (node (lf 5301739535) (lf 139653010145376) (lf 5301739535) (lf 5301739535)) (node (lf 1126004373065187498) (lf 6936804531906789441586) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 15369543845) (lf 3342661)) (node (node (lf 1302559) (lf 101164197019656) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 139104396091627) (lf 1597622)) (node (node (lf 128104447402121) (lf 6789140490831622602772) (lf 128104447402121) (lf 128104447402121)) (lf 6510207053) (lf 8121131093) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 12886392896) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015777091735) (lf 127554758180906) (lf 105015777091735) (lf 105015777091735)) (lf 1810525) (lf 1139548160517701820)) (node (node (lf 1187857) (lf 7600977387255553949740) (lf 1187857) (lf 1187857)) (node (lf 4362592287) (lf 8560172059089269456956) (lf 4362592287) (lf 4362592287)) (lf 66528037642281) (lf 3514795)) (node (node (lf 15033958558) (lf 6789140486433576091660) (lf 15033958558) (lf 15033958558)) (lf 128106595147973) (lf 9298240007368016167116) (lf 15033720928)) (node (node (lf 33538124898341) (lf 127553281785876) (lf 33538124898341) (lf 33538124898341)) (lf 6510157841) (lf 2023543) (lf 1490968)))) (node (node (node (node (lf 1597575) (lf 136351656640536) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 134150351650836) (lf 846771849111306380) (lf 846771849111306380)) (lf 1098999269653250196) (lf 13872496543862660726840)) (node (node (lf 11476770955) (lf 113263120072776) (lf 11476770955) (lf 11476770955)) (node (lf 35737953443865) (lf 134152364916786) (lf 35737953443865) (lf 35737953443865)) (lf 1892581) (lf 3293453)) (node (node (lf 5704425477) (lf 9298167931624653324364) (lf 5704425477) (lf 5704425477)) (node (lf 106115691421881) (lf 134156391448686) (lf 106115691421881) (lf 106115691421881)) (lf 132506789159081) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 8707691942095406694412) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 5167947789) (lf 1144046262788374758) (lf 131954483052656))) (node (node (node (lf 9463472261) (lf 123155906297886) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 9002812838871671652388) (lf 16308953267) (lf 16308953267)) (lf 5973385289) (lf 8523849851)) (node (node (lf 95117487743109) (lf 131955220676686) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819341467) (lf 1556542) (lf 12819341467) (lf 12819341467)) (lf 7315693637) (lf 3162411)) (node (node (lf 10330573028832560988180) (lf 93467615510536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 112713432342661) (lf 16040943787) (lf 1335320)) (node (node (lf 57728185999399) (lf 103363622961166) (lf 57728185999399) (lf 57728185999399)) (lf 1062970472097415308) (lf 16175186152) (lf 864770297587499024))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (node (lf 3825508373) (lf 93469628776486) (lf 3825508373) (lf 3825508373)) (lf 1007709) (lf 114852565098911132447113276)) (node (node (lf 113809185431691) (lf 138555109113976) (lf 113809185431691) (lf 113809185431691)) (node (lf 1126004372394033306) (lf 103366038880306) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 16040927463) (lf 3391829)) (node (node (lf 10671579279) (lf 104462731952136) (lf 10671579279) (lf 10671579279)) (lf 13490512007) (lf 139104127639725) (lf 13423370312)) (node (node (lf 128105521160329) (lf 9002749779680795328532) (lf 128105521160329) (lf 128105521160329)) (lf 7583948873) (lf 136905641320661) (lf 139647641436176))) (node (node (node (lf 92918464454791) (lf 14228570196) (lf 92918464454791) (lf 92918464454791)) (node (lf 100617327796375) (lf 6789203553321033809962) (lf 100617327796375) (lf 100617327796375)) (lf 6241820749) (lf 1720444884832141422)) (node (node (lf 1224988445433233416) (lf 8855446056262632734764) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953575607) (lf 130854501072956) (lf 12953575607) (lf 12953575607)) (lf 108807751488355205487591464) (lf 3309929)) (node (node (lf 303139) (lf 7231871351402665394188) (lf 303139) (lf 303139)) (lf 128106595131529) (lf 9298226494919463764140) (lf 16107462768)) (node (node (lf 59927477723179) (lf 1212436) (lf 59927477723179) (lf 59927477723179)) (lf 1744981) (lf 16712130803) (lf 13825064984)))) (node (node (node (node (lf 1335443) (lf 1117002666804314136) (lf 1335443) (lf 1335443)) (node (lf 8707709974640019669132) (lf 93469494558756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 581655) (lf 136905775456441)) (node (node (lf 13624270987) (lf 136352864600136) (lf 13624270987) (lf 13624270987)) (node (lf 106115288719529) (lf 127555697705016) (lf 106115288719529) (lf 106115288719529)) (lf 1876131) (lf 3424537)) (node (node (lf 116558232961156) (lf 9298239993616737894484) (lf 116558232961156) (lf 116558232961156)) (lf 106115624304824) (lf 8855486620552901755048) (lf 3359103)) (node (node (lf 127005875314855) (lf 103363488743436) (lf 127005875314855) (lf 127005875314855)) (lf 130305886871749) (lf 1144045712696983758) (lf 138551552819324))) (node (node (node (lf 10000375941) (lf 139648580960286) (lf 10000375941) (lf 10000375941)) (node (lf 3825623077) (lf 9002839860469435924516) (lf 3825623077) (lf 3825623077)) (lf 8120967257) (lf 16980599019)) (node (node (lf 774698310208405636) (lf 123159530176596) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16845873331) (lf 129757942218856) (lf 16845873331) (lf 16845873331)) (lf 16443580645) (lf 3408193)) (node (node (lf 1269787) (lf 103363220307976) (lf 1269787) (lf 1269787)) (lf 125908377247941) (lf 1941613) (lf 10940039198)) (node (node (lf 57727112224777) (lf 134149948997646) (lf 57727112224777) (lf 57727112224777)) (lf 131405532717199) (lf 16443662515) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 112161729380396) (lf 11208417415) (lf 11208417415)) (node (lf 7852236837) (lf 1359910) (lf 7852236837) (lf 7852236837)) (lf 1007643) (lf 139105067180221)) (node (node (lf 113810124955787) (lf 864791195288076328) (lf 113810124955787) (lf 113810124955787)) (node (lf 68723839311917) (lf 8560145035292481929272) (lf 68723839311917) (lf 68723839311917)) (lf 16577847527) (lf 3359063)) (node (node (lf 12819095695) (lf 78074720927756) (lf 12819095695) (lf 12819095695)) (lf 1646665) (lf 132507057823917) (lf 13691805772)) (node (node (lf 1044936279962468488) (lf 6789167512429386874900) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 7583948817) (lf 136905641205973) (lf 7379562399781945344016))) (node (node (node (lf 110510650499205) (lf 16912924796) (lf 110510650499205) (lf 110510650499205)) (node (lf 9076653869361651925158) (lf 9002839863767970807850) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 14093884496544902529086)) (node (node (lf 9731940489) (lf 9298113881832055013440) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117047) (lf 9003056047545201262654) (lf 140200686117047) (lf 140200686117047)) (lf 132506789404841) (lf 3482023)) (node (node (lf 1368227) (lf 93467883945996) (lf 1368227) (lf 1368227)) (lf 1044945627757707400) (lf 8523751535) (lf 16644333688)) (node (node (lf 59926403915789) (lf 97866467393556) (lf 59926403915789) (lf 59926403915789)) (lf 12544308438262711230484) (lf 17114783987) (lf 16643981336))))) (node (node (node (node (node (lf 1106053) (lf 954855485616750616) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 7231970434992514236436) (lf 103915460059277) (lf 103915460059277)) (lf 121510330671253) (lf 9372063017957968363702)) (node (node (lf 7379454313395251101828) (lf 116561118134336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1515577) (lf 134151828045866) (lf 1515577) (lf 1515577)) (lf 1135030266232471756) (lf 1148555360443678910)) (node (node (lf 12013723795) (lf 8265069196502723313736) (lf 12013723795) (lf 12013723795)) (node (lf 140200551833759) (lf 129755526299716) (lf 140200551833759) (lf 140200551833759)) (lf 132506789388489) (lf 3449251)) (node (node (lf 95119098552453) (lf 127552744914956) (lf 95119098552453) (lf 95119098552453)) (lf 15772262603) (lf 140203907735787) (lf 17046986878))) (node (node (node (lf 2483101701) (lf 94568603549726) (lf 2483101701) (lf 2483101701)) (node (lf 4228210703) (lf 107763145932836) (lf 4228210703) (lf 4228210703)) (lf 1777815) (lf 1121531563521933528)) (node (node (lf 42334217707533) (lf 123158993305676) (lf 42334217707533) (lf 42334217707533)) (node (lf 1116998273120780456) (lf 104466221613116) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1925315) (lf 3440927)) (node (node (lf 12282159251) (lf 6051198663690790535176) (lf 12282159251) (lf 12282159251)) (lf 1613893) (lf 7315742763) (lf 3506559)) (node (node (lf 8486322021408760414342) (lf 134149814779916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 130305886822541) (lf 7584194665) (lf 1144026468625399884))) (node (node (node (lf 13221798021) (lf 112161460944936) (lf 13221798021) (lf 13221798021)) (node (lf 7852236851) (lf 103365099356196) (lf 7852236851) (lf 7852236851)) (lf 15101272277) (lf 2056435)) (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (node (lf 16845889707) (lf 1933420) (lf 16845889707) (lf 16845889707)) (lf 15906676901) (lf 3195205)) (node (node (lf 1302683) (lf 130851011411976) (lf 1302683) (lf 1302683)) (lf 8412634141899923931268) (lf 68726792429645) (lf 1490979)) (node (node (lf 128104447402149) (lf 129751902421006) (lf 128104447402149) (lf 128104447402149)) (lf 130855776862350) (lf 8389566579) (lf 112159850332176))) (node (node (node (lf 40133852209159) (lf 136350985551916) (lf 40133852209159) (lf 40133852209159)) (node (lf 101717107957911) (lf 101166478721066) (lf 101717107957911) (lf 101717107957911)) (lf 1663131) (lf 1139548161054703836)) (node (node (lf 927828394321764490) (lf 7527172396562072010796) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 139101174472877) (lf 129754720993336) (lf 139101174472877) (lf 139101174472877)) (lf 9076870068535266164902) (lf 3408225)) (node (node (lf 15101075601) (lf 81373255860236) (lf 15101075601) (lf 15101075601)) (lf 4899512329) (lf 139104127590573) (lf 14227767363)) (node (node (lf 15772000427) (lf 103364025614356) (lf 15772000427) (lf 15772000427)) (lf 6510190609) (lf 1117027414004498644) (lf 10603446296)))) (node (node (node (node (lf 1597573) (lf 1116987273641295896) (lf 1597573) (lf 1597573)) (node (lf 130304812884133) (lf 104463537258516) (lf 130304812884133) (lf 130304812884133)) (lf 990910679573102740) (lf 13872496543863466164280)) (node (node (lf 2885787659) (lf 138551351017536) (lf 2885787659) (lf 2885787659)) (node (lf 3825541145) (lf 127555295051826) (lf 3825541145) (lf 3825541145)) (lf 15101296856) (lf 3293449)) (node (node (lf 1677893651) (lf 8265069198701746569292) (lf 1677893651) (lf 1677893651)) (node (lf 175926223028284) (lf 130857453863016) (lf 175926223028284) (lf 175926223028284)) (lf 128108474212521) (lf 3219847)) (node (node (lf 1026915284316102818) (lf 6789203536828359393292) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8634004080183119200394) (lf 140203907735759) (lf 900827139132686376))) (node (node (node (lf 2483200005) (lf 112160789856286) (lf 2483200005) (lf 2483200005)) (node (lf 1360147564766511118) (lf 1343524) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 135254427353238) (lf 1121531562716496056)) (node (node (lf 9887797121270128132100) (lf 139651667968076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136352328261800) (lf 134153036005436) (lf 136352328261800) (lf 136352328261800)) (lf 8929278100447367282850) (lf 3326245)) (node (node (lf 819742003734659206) (lf 90169080578056) (lf 819742003734659206) (lf 819742003734659206)) (lf 97926681115943859833552900) (lf 15906726059) (lf 878294295977984016)) (node (node (lf 22542605918217) (lf 90169483231246) (lf 22542605918217) (lf 22542605918217)) (lf 1062962225558880396) (lf 132507124990184) (lf 1144046259834699888))) (node (node (node (lf 9597689991) (lf 131952670539816) (lf 9597689991) (lf 9597689991)) (node (lf 4094107685) (lf 8781713118765142343716) (lf 4094107685) (lf 4094107685)) (lf 16711950553) (lf 14020088513050675347516)) (node (node (lf 2080497671) (lf 136355548954736) (lf 2080497671) (lf 2080497671)) (node (lf 1126004373065187482) (lf 9002839868166017318962) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1892455) (lf 3457359)) (node (node (lf 1288063580369010710) (lf 103363220307976) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 5302198343) (lf 132507057873101) (lf 12886237248)) (node (node (lf 101716168319113) (lf 6936714443421567451156) (lf 101716168319113) (lf 101716168319113)) (lf 7583948877) (lf 8389566565) (lf 131951059927056))) (node (node (node (lf 40134926016521) (lf 13423263816) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802505339063) (lf 129753781469226) (lf 135802505339063) (lf 135802505339063)) (lf 6510321749) (lf 9335178535360133824700)) (node (node (lf 1140973581) (lf 8265060173910305767468) (lf 1140973581) (lf 1140973581)) (node (lf 8523358271) (lf 107764756545596) (lf 8523358271) (lf 8523358271)) (lf 66527500509225) (lf 3539297)) (node (node (lf 123158188507280) (lf 9002749775282748817420) (lf 123158188507280) (lf 123158188507280)) (lf 110514274869385) (lf 9298240007368016167084) (lf 15033172035)) (node (node (lf 24741897609229) (lf 129752305074196) (lf 24741897609229) (lf 24741897609229)) (lf 7583899665) (lf 8523817079) (lf 12885426200)))) (node (node (node (node (lf 1204363) (lf 900825483422728216) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 91270471270436) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 974937) (lf 13872496542763149099064)) (node (node (lf 13624254603) (lf 116561655005256) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023593) (lf 1458226) (lf 66524816023593) (lf 66524816023593)) (lf 1925349) (lf 3490065)) (node (node (lf 10000416900) (lf 8265096221399022469198) (lf 10000416900) (lf 10000416900)) (lf 12953575613) (lf 136904835670185) (lf 3441021)) (node (node (lf 1368103) (lf 9002839847275296391180) (lf 1368103) (lf 1368103)) (lf 6241755149) (lf 1080995317913796814) (lf 136351656992888))) (node (node (node (lf 10000343173) (lf 131951999451166) (lf 10000343173) (lf 10000343173)) (node (lf 16308920467) (lf 97867541135396) (lf 16308920467) (lf 16308920467)) (lf 8120901717) (lf 8523833451)) (node (node (lf 112709673787525) (lf 136353267253326) (lf 112709673787525) (lf 112709673787525)) (node (lf 16845889725) (lf 127556503011396) (lf 16845889725) (lf 16845889725)) (lf 7852564549) (lf 3359023)) (node (node (lf 84628054252196339615170568) (lf 7231889363602151653384) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 125908377215173) (lf 16846250155) (lf 1597464)) (node (node (lf 57727112241161) (lf 107761669537806) (lf 57727112241161) (lf 57727112241161)) (lf 1695823) (lf 16175169768) (lf 954842291477086224))) (node (node (node (lf 10134610055) (lf 12215222316) (lf 10134610055) (lf 10134610055)) (node (lf 7852204069) (lf 101166210285606) (lf 7852204069) (lf 7852204069)) (lf 761883) (lf 14020088509751603462204)) (node (node (lf 87420906365063) (lf 139654620758136) (lf 87420906365063) (lf 87420906365063)) (node (lf 1548349) (lf 134152364916786) (lf 1548349) (lf 1548349)) (lf 16577798375) (lf 3424597)) (node (node (lf 12819095707) (lf 8707745983091911983112) (lf 12819095707) (lf 12819095707)) (lf 15503843527) (lf 130307900154029) (lf 13690830883)) (node (node (lf 828755251310133384) (lf 90169885884436) (lf 828755251310133384) (lf 828755251310133384)) (lf 5302198289) (lf 139104664576213) (lf 7084306408210998558736))) (node (node (node (lf 110510650499207) (lf 15033876576) (lf 110510650499207) (lf 110510650499207)) (node (lf 135801968418983) (lf 9002812842170206535722) (lf 135801968418983) (lf 135801968418983)) (lf 8389369941) (lf 1720444884832141374)) (node (node (lf 79724190736521) (lf 1116998272918945856) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953575583) (lf 134153036005436) (lf 12953575583) (lf 12953575583)) (lf 108807751488355205353373736) (lf 3342697)) (node (node (lf 319523) (lf 91268860657676) (lf 319523) (lf 319523)) (lf 128107668906121) (lf 9298240007367613317292) (lf 16107044931)) (node (node (lf 59926403964941) (lf 6789203541226405904404) (lf 59926403964941) (lf 59926403964941)) (lf 64327135043605) (lf 17114800375) (lf 14227767320)))) (node (node (node (node (lf 1597587) (lf 1008922871206674456) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 97867541135396) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 974871) (lf 136905641238745)) (node (node (lf 11476885643) (lf 138551887888456) (lf 11476885643) (lf 11476885643)) (node (lf 136902151184567) (lf 129754720993336) (lf 136902151184567) (lf 136902151184567)) (lf 1925351) (lf 3490073)) (node (node (lf 14228299908) (lf 9298240000213807661152) (lf 14228299908) (lf 14228299908)) (lf 565315) (lf 9150634525732254580904) (lf 3383707)) (node (node (lf 127005875298439) (lf 104463000387596) (lf 127005875298439) (lf 127005875298439)) (lf 112713566560397) (lf 1974385) (lf 918841539252813888))) (node (node (node (lf 11074117765) (lf 94569274638376) (lf 11074117765) (lf 11074117765)) (node (lf 3825623061) (lf 101166076067876) (lf 3825623061) (lf 3825623061)) (lf 6510288921) (lf 2072827)) (node (node (lf 918813498284261508) (lf 131955623329876) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12684976283) (lf 130857453863016) (lf 12684976283) (lf 12684976283)) (lf 15638241477) (lf 3440961)) (node (node (lf 2080595987) (lf 104462731952136) (lf 2080595987) (lf 2080595987)) (lf 117111747289221) (lf 68726792478797) (lf 13087522846)) (node (node (lf 57728185999369) (lf 1163278) (lf 57728185999369) (lf 57728185999369)) (lf 131405532684431) (lf 16577880243) (lf 94567664025616))) (node (node (node (lf 13356032135) (lf 113261241024556) (lf 13356032135) (lf 13356032135)) (node (lf 7852236821) (lf 101166210285606) (lf 7852236821) (lf 7852236821)) (lf 1810635) (lf 139104664527069)) (node (node (lf 113810124955783) (lf 7379562412976084877352) (lf 113810124955783) (lf 113810124955783)) (node (lf 8389107757) (lf 8707718987882426777656) (lf 8389107757) (lf 8389107757)) (lf 16040911047) (lf 3424599)) (node (node (lf 855771350710796430) (lf 81373255860236) (lf 855771350710796430) (lf 855771350710796430)) (lf 57729259987013) (lf 139104396091597) (lf 13825761358)) (node (node (lf 1044936279962452104) (lf 8707628896098669903892) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6510190665) (lf 139104664461525) (lf 7822320286348798918672))) (node (node (node (lf 110512261111941) (lf 17047142526) (lf 110512261111941) (lf 110512261111941)) (node (lf 9076653869361651925142) (lf 101166478721066) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980386013) (lf 140204511772910)) (node (node (lf 79724123619464) (lf 9298276011418640646208) (lf 79724123619464) (lf 79724123619464)) (node (lf 140200686117023) (lf 127556100358206) (lf 140200686117023) (lf 140200686117023)) (lf 136904835915977) (lf 3252619)) (node (node (lf 1400995) (lf 97865930522636) (lf 1400995) (lf 1400995)) (lf 1044953874296258696) (lf 7584211023) (lf 16643981379)) (node (node (lf 59927477723149) (lf 6936804515414115024916) (lf 59927477723149) (lf 59927477723149)) (lf 12544308436063486509076) (lf 16577880247) (lf 16912449560))))) (node (node (node (node (node (lf 1138821) (lf 1116985074618007576) (lf 1138821) (lf 1138821)) (node (lf 130304812884139) (lf 8560136008302017871892) (lf 130304812884139) (lf 130304812884139)) (lf 134705007206549) (lf 2039929)) (node (node (lf 900812293645844612) (lf 123158187999296) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362543145) (lf 101167015591986) (lf 4362543145) (lf 4362543145)) (lf 1843297) (lf 3252619)) (node (node (lf 12013756563) (lf 8855365006862502707272) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287656606) (lf 130855037943876) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 132506789388457) (lf 3506553)) (node (node (lf 125905692598437) (lf 129751768203276) (lf 125905692598437) (lf 125905692598437)) (lf 13758980235) (lf 132507192090831) (lf 17047249022))) (node (node (node (lf 4630585349) (lf 12215107614) (lf 4630585349) (lf 4630585349)) (node (lf 7449600043) (lf 127554355527716) (lf 7449600043) (lf 7449600043)) (lf 2023623) (lf 1121531563521933496)) (node (node (lf 9887652990688889487364) (lf 131955086458956) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136352328261814) (lf 107764756545596) (lf 136352328261814) (lf 136352328261814)) (lf 1925283) (lf 3473695)) (node (node (lf 10671546503) (lf 81372987424776) (lf 10671546503) (lf 10671546503)) (lf 46734412161093) (lf 16040960235) (lf 3539327)) (node (node (lf 1035927981061849222) (lf 6051198666989325418510) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 130306960629901) (lf 1657386792662171752) (lf 1117009268907638868))) (node (node (node (lf 7231862348606289805445) (lf 113260972589096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3422855189) (lf 8560145024297365651492) (lf 3422855189) (lf 3422855189)) (lf 14564368585) (lf 2056427)) (node (node (lf 2080514063) (lf 136354475212896) (lf 2080514063) (lf 2080514063)) (node (lf 12013887643) (lf 1949806) (lf 12013887643) (lf 12013887643)) (lf 16443547845) (lf 3227973)) (node (node (lf 1269907) (lf 1114120) (lf 1269907) (lf 1269907)) (lf 8412670170696942895236) (lf 68726792233005) (lf 1491107)) (node (node (lf 101716168335497) (lf 90169885884436) (lf 101716168335497) (lf 101716168335497)) (lf 1071970524325265550) (lf 68727597867093) (lf 113259361976336))) (node (node (node (lf 40133852209157) (lf 138550008840236) (lf 40133852209157) (lf 40133852209157)) (node (lf 135802102669491) (lf 103365502009386) (lf 135802102669491) (lf 135802102669491)) (lf 2056347) (lf 1139548161054703804)) (node (node (lf 927828394321764486) (lf 7600959372857044434988) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 138551351550124) (lf 134152767569976) (lf 138551351550124) (lf 138551351550124)) (lf 1908841) (lf 3440993)) (node (node (lf 12886196368) (lf 90169349013516) (lf 12886196368) (lf 12886196368)) (lf 57729259970569) (lf 130307497500845) (lf 14228676692)) (node (node (lf 1053936882281627786) (lf 104463537258516) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 7583932433) (lf 1135041812513980628) (lf 11274616856)))) (node (node (node (node (lf 1138823) (lf 1144008871808172056) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 107762072190996) (lf 130303739076749) (lf 130303739076749)) (lf 1098999269854716052) (lf 13872496543863466033208)) (node (node (lf 9597722763) (lf 139650862661696) (lf 9597722763) (lf 9597722763)) (node (lf 8120639529) (lf 129754318340146) (lf 8120639529) (lf 8120639529)) (lf 843877) (lf 3178765)) (node (node (lf 1677893637) (lf 8855365009061525962828) (lf 1677893637) (lf 1677893637)) (node (lf 175926223028280) (lf 134155988795496) (lf 175926223028280) (lf 175926223028280)) (lf 136905372803273) (lf 3375485)) (node (node (lf 8412490009117514285188) (lf 9002812825677532119052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1679437) (lf 140203773452495) (lf 107215270101056))) (node (node (node (lf 4630683653) (lf 113260301500446) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 6789203550022498926628) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 1121530463204868280)) (node (node (lf 95117487743115) (lf 116562057658446) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819341491) (lf 1540156) (lf 12819341491) (lf 12819341491)) (lf 7047258181) (lf 3227943)) (node (node (lf 10330428896601853558792) (lf 90169080578056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 117111747322053) (lf 16846282987) (lf 900827137522073616)) (node (node (lf 57727112241189) (lf 6936714440123032567822) (lf 57727112241189) (lf 57727112241189)) (lf 1062970472097464460) (lf 132507124990184) (lf 1135043458626453624))) (node (node (node (lf 10134560903) (lf 136350717116456) (lf 10134560903) (lf 10134560903)) (node (lf 4094107669) (lf 129753378816036) (lf 4094107669) (lf 4094107669)) (lf 16711885001) (lf 14020088513050675216444)) (node (node (lf 5301854223) (lf 138554572243056) (lf 5301854223) (lf 5301854223)) (node (lf 1126004373065121946) (lf 101167015591986) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 7449944167) (lf 3211601)) (node (node (lf 1288063580369010702) (lf 7231979435594699227144) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 13893181639) (lf 132507057873069) (lf 13087801408)) (node (node (lf 128105521160357) (lf 7231862348601457147924) (lf 128105521160357) (lf 128105521160357)) (lf 5302231057) (lf 8389566549) (lf 136349106503696))) (node (node (node (lf 40134926082057) (lf 13691699276) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107859607) (lf 134151828045866) (lf 101717107859607) (lf 101717107859607)) (lf 6510321741) (lf 1139544861982818492)) (node (node (lf 1140973577) (lf 8265069181109560524844) (lf 1140973577) (lf 1140973577)) (node (lf 69823350956063) (lf 127555966140476) (lf 69823350956063) (lf 69823350956063)) (lf 108807751488355205487820840) (lf 3309923)) (node (node (lf 123158188507280) (lf 90169349013516) (lf 123158188507280) (lf 123158188507280)) (lf 128106595147913) (lf 8855504637150434525356) (lf 15033983072)) (node (node (lf 59926403964965) (lf 130851816718356) (lf 59926403964965) (lf 59926403964965)) (lf 7584096273) (lf 8523800691) (lf 13422362648)))) (node (node (node (node (lf 1335435) (lf 1116998268757737496) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 93469494558756) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 729111) (lf 136905775554793)) (node (node (lf 10403045515) (lf 123158724870216) (lf 10403045515) (lf 10403045515)) (node (lf 66524816023577) (lf 103366441533496) (lf 66524816023577) (lf 66524816023577)) (lf 1990885) (lf 3375385)) (node (node (lf 14228299922) (lf 8855446074954330406990) (lf 14228299922) (lf 14228299922)) (lf 12953575609) (lf 9150666052579048063176) (lf 3506557)) (node (node (lf 10847144904496058220550) (lf 101164465455116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 7315496973) (lf 1144046262788374734) (lf 136352529563768))) (node (node (node (lf 11074084997) (lf 136350046027806) (lf 11074084997) (lf 11074084997)) (node (lf 1089971177395601554) (lf 6936804524210208047140) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 5973385241) (lf 17114833147)) (node (node (lf 112711552868493) (lf 138552290541646) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685041835) (lf 129755526299716) (lf 12685041835) (lf 12685041835)) (lf 6778560549) (lf 3350935)) (node (node (lf 10330573028832560988168) (lf 97865662087176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 117111478853765) (lf 15772246187) (lf 107213658325016)) (node (node (lf 31338833158153) (lf 127552879132686) (lf 31338833158153) (lf 31338833158153)) (lf 12322920480632667160590) (lf 16577896691) (lf 1116971880478343184))) (node (node (node (lf 11208351879) (lf 105564659515436) (lf 11208351879) (lf 11208351879)) (node (lf 7852204053) (lf 103365233573926) (lf 7852204053) (lf 7852204053)) (lf 1007691) (lf 139105067245805)) (node (node (lf 113809185431687) (lf 139654889193596) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362575917) (lf 9002857885863061717048) (lf 4362575917) (lf 4362575917)) (lf 15638257863) (lf 3490133)) (node (node (lf 10671546511) (lf 107761266884616) (lf 10671546511) (lf 10671546511)) (lf 13893165191) (lf 139104396091621) (lf 13691543628)) (node (node (lf 1044936279962468516) (lf 93468420816916) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 7584096335) (lf 139104933028069) (lf 7822176171160722800656))) (node (node (node (lf 110512261111943) (lf 16107618416) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015642742935) (lf 97867943788586) (lf 105015642742935) (lf 105015642742935)) (lf 8389369933) (lf 1720444884832075838)) (node (node (lf 9731956877) (lf 1135019268498227276) (lf 9731956877) (lf 9731956877)) (node (lf 17114341567) (lf 8560172060188781084734) (lf 17114341567) (lf 17114341567)) (lf 136905372803303) (lf 3309933)) (node (node (lf 352291) (lf 93467883945996) (lf 352291) (lf 352291)) (lf 1044953874296258756) (lf 1957999) (lf 16107724912)) (node (node (lf 33538124849165) (lf 6936777493816350752788) (lf 33538124849165) (lf 33538124849165)) (lf 12544308438262711230532) (lf 16712130791) (lf 15033171992)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135023662652096536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228210727) (lf 101166076067876) (lf 4228210727) (lf 4228210727)) (lf 1540295949652901910) (lf 136905641238713)) (node (node (lf 13624500363) (lf 139651399532616) (lf 13624500363) (lf 13624500363)) (node (lf 136901614297257) (lf 130854232637496) (lf 136901614297257) (lf 136901614297257)) (lf 1990887) (lf 3522841)) (node (node (lf 1237015) (lf 9298276037806919712880) (lf 1237015) (lf 1237015)) (lf 1614019) (lf 9150666052579047833768) (lf 3408255)) (node (node (lf 819747502366670982) (lf 107761535320076) (lf 819747502366670982) (lf 819747502366670982)) (lf 130305886871693) (lf 62129856946281) (lf 918844288233209928))) (node (node (node (lf 13221601413) (lf 12215189544) (lf 13221601413) (lf 13221601413)) (node (lf 7852204083) (lf 7231970443788607258660) (lf 7852204083) (lf 7852204083)) (lf 8120901705) (lf 17114816755)) (node (node (lf 918828891648401546) (lf 136353669906516) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16845873323) (lf 1900648) (lf 16845873323) (lf 16845873323)) (lf 15638241445) (lf 3506497)) (node (node (lf 2080595979) (lf 107761266884616) (lf 2080595979) (lf 2080595979)) (lf 125908377182341) (lf 68727060930637) (lf 13087604776)) (node (node (lf 10920724715757726105608) (lf 6936777490517815869454) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 130855776895174) (lf 16846315699) (lf 12214992912))) (node (node (node (lf 7305658333200028598407) (lf 116559775957036) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852040213) (lf 7231970444888118886438) (lf 7852040213) (lf 7852040213)) (lf 2056413) (lf 139104664527037)) (node (node (lf 711647915559436422) (lf 9150449844055423057960) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953559213) (lf 8781505964177399201848) (lf 12953559213) (lf 12953559213)) (lf 16040911015) (lf 3490135)) (node (node (lf 12953313425) (lf 6567707499954620760076) (lf 12953313425) (lf 12953313425)) (lf 40136939708425) (lf 139104396091565) (lf 13826023502)) (node (node (lf 1400875) (lf 9002776801278559600660) (lf 1400875) (lf 1400875)) (lf 7583932489) (lf 9298276040563618513108) (lf 9150485859658302554128))) (node (node (node (lf 110512261177481) (lf 109964048269376) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076626847213796245654) (lf 103365502009386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832804045) (lf 140204511772862)) (node (node (lf 10134659219) (lf 7600977402648716738632) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 129755123646526) (lf 12819292319) (lf 12819292319)) (lf 136904835915945) (lf 3375481)) (node (node (lf 1466531) (lf 101164465455116) (lf 1466531) (lf 1466531)) (lf 1044953874296242312) (lf 8523735147) (lf 16644595832)) (node (node (lf 103915460059301) (lf 8560117993903508357140) (lf 103915460059301) (lf 103915460059301)) (lf 134704738771141) (lf 17114783975) (lf 17046683672))))) (node (node (node (node (node (lf 1204357) (lf 954857684640038936) (lf 1204357) (lf 1204357)) (node (lf 130303739125901) (lf 9002857866071852417044) (lf 130303739125901) (lf 130303739125901)) (lf 134704470204565) (lf 66528306077753)) (node (node (lf 900812294115631238) (lf 131954281152576) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4362543129) (lf 103366038880306) (lf 4362543129) (lf 4362543129)) (lf 193520556802136) (lf 3293443)) (node (node (lf 801725406134829203) (lf 8855446071655795523656) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1581121) (lf 134153572876356) (lf 1581121) (lf 1581121)) (lf 136904835899593) (lf 3539321)) (node (node (lf 125905424130181) (lf 134149814779916) (lf 125905424130181) (lf 125905424130181)) (lf 15772278987) (lf 140203907735783) (lf 100066833752104))) (node (node (node (lf 2483134469) (lf 105563719991326) (lf 2483134469) (lf 2483134469)) (node (lf 7449600039) (lf 129753378816036) (lf 7449600039) (lf 7449600039)) (lf 1630359) (lf 1121531563521802424)) (node (node (lf 9887797105876965343236) (lf 136353133035596) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136351858475176) (lf 127555966140476) (lf 136351858475176) (lf 136351858475176)) (lf 1990851) (lf 3490079)) (node (node (lf 12282224791) (lf 6789068426640514777096) (lf 12282224791) (lf 12282224791)) (lf 97926681079912863791333380) (lf 16846266603) (lf 10939924496)) (node (node (lf 1384489) (lf 81373390077966) (lf 1384489) (lf 1384489)) (lf 1062970472097464516) (lf 132507192107241) (lf 1135023667417153620))) (node (node (node (lf 1006706695) (lf 116559507521576) (lf 1006706695) (lf 1006706695)) (node (lf 7852154917) (lf 104464611000356) (lf 7852154917) (lf 7852154917)) (lf 16711885013) (lf 2072701)) (node (node (lf 43432789811215) (lf 138553498501216) (lf 43432789811215) (lf 43432789811215)) (node (lf 855787295240175770) (lf 1998964) (lf 855787295240175770) (lf 855787295240175770)) (lf 16443547813) (lf 3293509)) (node (node (lf 1269899) (lf 97865662087176) (lf 1269899) (lf 1269899)) (lf 8412670172895966150788) (lf 110016824868412175078228012) (lf 1491011)) (node (node (lf 128105521160359) (lf 6567779561946705330196) (lf 128105521160359) (lf 128105521160359)) (lf 5302231113) (lf 8389599349) (lf 116557896908816))) (node (node (node (lf 22541666230281) (lf 139649520484396) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015777091751) (lf 107763548586026) (lf 105015777091751) (lf 105015777091751)) (lf 137453719077018) (lf 1139548161054572732)) (node (node (lf 927828394254614662) (lf 8265042159511796252716) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1564735) (lf 104466221613116) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 3490145)) (node (node (lf 15033680016) (lf 6567779557548658819084) (lf 15033680016) (lf 15033680016)) (lf 7047028745) (lf 139104127393965) (lf 15033172003)) (node (node (lf 1417261) (lf 107762072190996) (lf 1417261) (lf 1417261)) (lf 7584096329) (lf 1135043461982748884) (lf 11543085080)))) (node (node (node (node (lf 1204359) (lf 105565330604056) (lf 1204359) (lf 1204359)) (node (lf 130304812884109) (lf 130851816718356) (lf 130304812884109) (lf 130304812884109)) (lf 1098997070629994644) (lf 113643491687329514818043960)) (node (node (lf 10403029131) (lf 112163608428616) (lf 10403029131) (lf 10403029131)) (node (lf 8120639513) (lf 130853829984306) (lf 8120639513) (lf 8120639513)) (lf 106994141370981130044981282) (lf 3244301)) (node (node (lf 5704458261) (lf 8855446073854818779212) (lf 5704458261) (lf 5704458261)) (node (lf 175926223011896) (lf 134156257230956) (lf 175926223011896) (lf 175926223011896)) (lf 136905372803241) (lf 3391869)) (node (node (lf 1026913085091496068) (lf 97865930522636) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 7315497029) (lf 9372026984762366017742) (lf 123158390030432))) (node (node (node (lf 4630814725) (lf 116558836432926) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 6936777502612443775012) (lf 12282388627) (lf 12282388627)) (lf 6510288981) (lf 2056315)) (node (node (lf 112709673787531) (lf 123159127523406) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819341483) (lf 130854635290686) (lf 12819341483) (lf 12819341483)) (lf 7047258149) (lf 3424553)) (node (node (lf 10330573011789929414664) (lf 91268592222216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 125907840344261) (lf 16040943819) (lf 918841536031588368)) (node (node (lf 31338833174537) (lf 101164599672846) (lf 31338833174537) (lf 31338833174537)) (lf 8707854107422429315212) (lf 16175186156) (lf 9663873040))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (node (lf 7852236857) (lf 134151425392676) (lf 7852236857) (lf 7852236857)) (lf 1117015867454554312) (lf 14020088513050138345532)) (node (node (lf 87420906365067) (lf 139654083887216) (lf 87420906365067) (lf 87420906365067)) (node (lf 1126003272882405530) (lf 9002857882564526833714) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 7047274535) (lf 3375445)) (node (node (lf 1288063580368977934) (lf 8560145008904202862600) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 15503794375) (lf 139104127639757) (lf 13423108168)) (node (node (lf 128104447385737) (lf 8560027921910960783380) (lf 128104447385737) (lf 128104447385737)) (lf 6510207049) (lf 139104933028083) (lf 138548129792016))) (node (node (node (lf 79791760605864921497911300) (lf 13825917006) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802102669479) (lf 1392682) (lf 135802102669479) (lf 135802102669479)) (lf 8389402717) (lf 2089087)) (node (node (lf 1140957193) (lf 8265096202707324796972) (lf 1140957193) (lf 1140957193)) (node (lf 8523341855) (lf 129754989428796) (lf 8523341855) (lf 8523341855)) (lf 108807456308923179341512744) (lf 3211625)) (node (node (lf 15033958544) (lf 91268860657676) (lf 15033958544) (lf 15033958544)) (lf 128107668906181) (lf 9298240007368015970476) (lf 16107044899)) (node (node (lf 33538124898317) (lf 134150351650836) (lf 33538124898317) (lf 33538124898317)) (lf 12396716463577138528272) (lf 8523800679) (lf 13690830872)))) (node (node (node (node (lf 1597579) (lf 954873077803057176) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 6789167521225479897124) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 974919) (lf 136905775554745)) (node (node (lf 11476787339) (lf 131954818023496) (lf 11476787339) (lf 11476787339)) (node (lf 66524279021593) (lf 104465953177656) (lf 66524279021593) (lf 66524279021593)) (lf 1876163) (lf 3408153)) (node (node (lf 116558232961156) (lf 9150666041026793046100) (lf 116558232961156) (lf 116558232961156)) (lf 12953559225) (lf 9150666052579048063144) (lf 3539325)) (node (node (lf 100616656707719) (lf 8707709956493916209164) (lf 100616656707719) (lf 100616656707719)) (lf 59928551661581) (lf 1144046262788341966) (lf 138550680248444))) (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (node (lf 4094107699) (lf 8707691955289546227748) (lf 4094107699) (lf 4094107699)) (lf 6510288969) (lf 16980599027)) (node (node (lf 112711552835717) (lf 139651802185806) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685041819) (lf 1605700) (lf 12685041819) (lf 12685041819)) (lf 15906709733) (lf 3375425)) (node (node (lf 10330573028832560971784) (lf 101164197019656) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 125907571875973) (lf 9224444023324234301610) (lf 94568939094040)) (node (node (lf 57728185999397) (lf 130851414065166) (lf 57728185999397) (lf 57728185999397)) (lf 113813078204559) (lf 16846332147) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 109962706092076) (lf 13355835527) (lf 13355835527)) (node (lf 4093943829) (lf 127554489745446) (lf 4093943829) (lf 4093943829)) (lf 614427) (lf 139105067245757)) (node (node (lf 113810124972175) (lf 9371954882630858309662) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389140541) (lf 103366441533496) (lf 8389140541) (lf 8389140541)) (lf 15638257831) (lf 3539285)) (node (node (lf 12819095703) (lf 134149546344456) (lf 12819095703) (lf 12819095703)) (lf 8486430125394151096454) (lf 132507057823949) (lf 13690830915)) (node (node (lf 1044928033423917192) (lf 6567806583544469602324) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6510206993) (lf 139104933028053) (lf 9150341744470226436112))) (node (node (node (lf 92918464454789) (lf 16644489336) (lf 92918464454789) (lf 92918464454789)) (node (lf 7010591510958326464662) (lf 8707691958588081111082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305045) (lf 1720444884563640382)) (node (node (lf 9731956873) (lf 9150539929242110165056) (lf 9731956873) (lf 9731956873)) (node (lf 106115691372703) (lf 107764890763326) (lf 106115691372703) (lf 106115691372703)) (lf 132506789404873) (lf 3457393)) (node (node (lf 1351843) (lf 6789167508031340363788) (lf 1351843) (lf 1351843)) (lf 972888033719779464) (lf 69826572574799) (lf 16643981347)) (node (node (lf 59927477723173) (lf 9002812830075578630164) (lf 59927477723173) (lf 59927477723173)) (lf 12544200349672429617172) (lf 16712130743) (lf 16107044888)))) (node (node (node (node (lf 872488965) (lf 1135043453861691416) (lf 872488965) (lf 872488965)) (node (lf 2886000655) (lf 103365099356196) (lf 2886000655) (lf 2886000655)) (lf 1777863) (lf 136905641107641)) (node (node (lf 7453250302387237781643) (lf 113263388508236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136902151184553) (lf 134152767569976) (lf 136902151184553) (lf 136902151184553)) (lf 1892547) (lf 3359007)) (node (node (lf 2080579607) (lf 76974940848136) (lf 2080579607) (lf 2080579607)) (lf 1630403) (lf 9150666052578913616040) (lf 3441023)) (node (node (lf 1035927981128999074) (lf 127552744914956) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 130306960629957) (lf 7584211053) (lf 1135017070347386952))) (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (node (lf 4094058533) (lf 8560136017098110894116) (lf 4094058533) (lf 4094058533)) (lf 5973286937) (lf 17114816747)) (node (node (lf 918828891447050372) (lf 138552693194836) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819259563) (lf 130857722298476) (lf 12819259563) (lf 12819259563)) (lf 16443613413) (lf 3522881)) (node (node (lf 10671579283) (lf 127552476479496) (lf 10671579283) (lf 10671579283)) (lf 8412670172896167502018) (lf 68727060930605) (lf 11544059948)) (node (node (lf 101716168335525) (lf 101164599672846) (lf 101716168335525) (lf 101716168335525)) (lf 113813011087502) (lf 1126035163149394098) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 123156845821996) (lf 1122313) (lf 1122313)) (node (lf 105015777091763) (lf 104464745218086) (lf 105015777091763) (lf 105015777091763)) (lf 1810587) (lf 139104664395965)) (node (node (lf 7600770206283894702214) (lf 7822320299542938452008) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16980123837) (lf 107764488110136) (lf 16980123837) (lf 16980123837)) (lf 16577781927) (lf 3318163)) (node (node (lf 15100797073) (lf 6789068428839538032652) (lf 15100797073) (lf 15100797073)) (lf 57729259986953) (lf 132507057627309) (lf 14227767331)) (node (node (lf 10994736873683535806474) (lf 97866467393556) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 5167980561) (lf 1135043461982863588) (lf 9150539902853831098384))) (node (node (node (lf 756683911430455428) (lf 112163071557696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 9076653869361651826838) (lf 104465013653546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16980353237) (lf 140204511707326)) (node (node (lf 10403094675) (lf 8265060189303468556360) (lf 10403094675) (lf 10403094675)) (node (lf 17114325175) (lf 130854635290686) (lf 17114325175) (lf 17114325175)) (lf 128108608430249) (lf 3408249)) (node (node (lf 3020234789) (lf 103363488743436) (lf 3020234789) (lf 3020234789)) (lf 5302231115) (lf 8523735143) (lf 16912769148)) (node (node (lf 95119232770189) (lf 9002839851673342902292) (lf 95119232770189) (lf 95119232770189)) (lf 134704738771093) (lf 17114783927) (lf 100066832744472))))))
set_option maxRecDepth 524288 in
private def p27161 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3a60ec0c5183a0c2a63ccbe70d712d7e32082ff02862d7c6394bad88822eb263bc28f0c1931d662c860c98e7049c638c14302b531be213842504f531b61c0846698d7174c2554c698c1a096c0984c67887223cc2e48bc6988b11bc3188c44975b04c45d6860c8e230bc45cd42798e221bfa13bc277085209e2632c11f17b9318e593814a98c317fc6254c5f88ba117c1654c5d85fe2e6a62dcbbf0615316627886fe98af0a2462ac5c90c192f862f58be098a71bfc3064c51980a1bf236cc71b0db21072627c5f90bfa12aa360c44909151afe36086be8e431c84365c6f90d9531362ad83ac989718d433e4c4980d204d2623c5c70c1931163398c07090d2d7e5af82cc98870bbc5f74c4184aa04ba61fc0d7167530b616f8c2c987b152431c8662987712f40c54c1388fe103234fc6b70d7a1c6c374869f0dce304c0a54c3997e6047c375814b0d531b043544c3788ca199a61ac259146530ce3728c318e061a62617c5f50be212aa5e1cbc3029530b631d866698571adc35e871b0dd21a7c373814b1853114c2434bbf977e1c6231fc58b077918f631f863d0955309e01c8113002602fa368c63d0b7d1a9e35386d10615309632083010d05308e06b83be98430cb42044c1f87020ea260ec6bd179a053260dc4b70ad5306637486e696532ca4098408986a210aa043c0870006022260bc47b0ccd2f462808bd0982b03140a74c13882a121a608c5f30b9e175431a867b181f160c2c384aa981b121c370871b0d3e1c645ec4697850e1a5a5eec43517b9302e47983090dce1b4637486bc8d2f10d408f810f02621a5434b871b0e221a7c368814b08a60fe25fec46b17f93026226850d0c55301e3708c058e361c62601c50d0b65300631d8bff8902156c3344bfd821e2f8a5fdc6e111e52fe609a824d025d2fde229864c97eb14342d84bf38876121a5f8c6730e321c6c35b830897df15e433a4bed85da2fae2378bbb17c21c3c20987110dc6121a5f4c34d06f52d0e5a1864c97cf1c443874be58daa1ba438a864c8da71c0c3694be3885e0fe4279c4f311e52f863188bbb0ce62f7e38787110e392f761fc813117b71b44388869697b32cf40a54bd78c8217cc5eac2f50cf92f4e268867a96872d0c3874bd18be613d4255863f0b0619ea5e7c5cf0baa12aa5e6c6e90d4d2f2e2fb8626979310a43134bc78c1a2f1637386e90e092f0e1848bc18d3e2efe38d86b6977b17cc33e4bbb8c6219325dcc4470c4d06060178180976f11f4196840a976b0a542208134976702442b944df89c2137c2154bb18a6216425cdc641170b17fc33e4b4782f213845c242a382f20a8c137842b09c22e6a151c179033e0a8c2fa8b46975f00e405f4bad8e0a1a6e374869a9757024405c4ba9898a101c2f34ba7896e145a5bcc20f16f12dfe26b8b7e974b197425f8570818313742c840bd817a00140604ba3898a177a10cc52504312e8606e80530855147e20f84210a3d2e7e2688590973b11dc2064b9b80b606825ccc09703c92e5e18d839706552de601c80bf16f20b925cac17d0b7208d2363c6df0d8d2e4e1ce83a508cd2e461a7837a971f04045c6c03902252e2e1d0846697130c6c1f98328970f1114215436f86de14625c2c05b03452d1e270842a8c5b01045a346258c4a10843164b838a4a15aa5c0c147028a00725bfc05503492df6250859096f7130c2b54b798cc219640474347863a0e8c1a34b77863612cc1f9832a963305dc58c469d873e0e642334689826a19b6344869c8ccb199422e866c96eb0c741a34b7389a214625b8c177007608240c44b6f80aa0682356c177008613240c746858d0a1ab25b6c31f00ae0eec26d835696d715a45b4c5270a52119a5b3c5250b212d96094827e96c705dc26385b90322001c11a47098b72177a348c52b03c91a36348868c8deb0c7402184c906851ac618e804309920d12348c7090d610ec6211827e87570ec422d83aa8a8f0e141d640ab8a8e02ac37a86df0d211bee34786c58df61b125b0c177008613240c64b5f812e15ce29881e48adf15bc249857296bb1c6c34f4b5b89a21452586c4bb0a290396260866281c7038c00680e4947f16e42f147e184be0a923efc7df0b9a1f82502cb5b1619273e50289cf04b628fa502c25904ba28125adcb0f0b3a2c4249dc931125e087449d4b59813a119a5abc5b9097217725aac4ab0b1215b25a9c4dd16a314942cc4b4f861a2d3638087030d75147e33d84610779147628f84910a392d2e221842a86df0dbc1b4842a969314c42c945338a6607921bec6450c8612aa0a0cb2302b6050400e437986fa107c1bc4b47863a101c2628346968b14bc296846689e71b8c278c7110da11236279848d09e1027e0a0809e96871c443714b4188922cd459fc45b09152cf620d867296770d3459cc381077d2cde1a683c2966b0d341df4b338c8219fa598c47909152cbe31d866a965b0e041d34597925e24dc0d8893e8b2b165c24d85949657110408f8295029e04d4594c69f0e361a52593c673164b1a9c37487228d9b14d423342c98d861c2c36642c7859211941634b23824204fc0ad4b218972145258fc54f0ac212aa58ec5510ac612aa479c42f08d6121a408c811050e23ca047c08f0126119a58dc4a509262c6601f8190962f040411a4b1582e20602589c0390175292e25884b51495) (q (ReplayFast.packedGroup 6 0x214c6d2c29b1b470b7c6d0c2f10631322614b8c889b3f02440f24d9d806e2dd26cdc32108cd31de2e38c769b330a6418c4d9786b6183a6c2c2e7063130561778c14900f215440381631b0a1eea6cac11f1b2718c42f58b269b0b0fac42b8ccb07ca2162403c85f100e0f9c42b4d2189a218f2404c42902b5201e42a88070842113436387e710ba217c4318d8510ce34841f688089a4317ac08f8d209b0b0bd46254ca58a6a02740f2480790be21543638ca5100e217423588f30dc613c442e87e710a6361408783f89b0b21742e085c91b09364601d81909b1f17ac3064d7f89fe142c2554ca5900e35fc652885e9b1b12fc2f14ca590ba23cc37286db0506214c14c829b1076219c65288629b1712fc29284aa9aff318442946c790ba35fc432448f891e1b1c1934d898c820b2a34dc69b0269361e6028be29b0b2f2c4314d83852e13a43094d818a2618aa6bfc80710be23cc37184f10dce1f9a477c53d10b120263dd815d1045201e4048807087623ba404c435085e2022364c6c90d5535f655b83f313e135ee26083429af30fd462c86089aef12742ef4d75898a0cfa6b9c7051ae330642434d6f8b6e177a6b6c08d017135ae1a683bc9ad3156c2d94d6781aa00726b2c34509820eb26b1c055034935862f9862a9abf03d41df4d5d8c6a356e2f9867a9ab308c42df4d578a1212aa6aac4c916e9354e292856c9aa3013c0ea4d4f8a1e18926a6cc7507f1352e01e83429a931b543244ce399c60fe26a3c10f19c61b9e239810f0dcd351601b80809a87144c28483429a8318ec3314d3f8096020269ec301011134ee0408d39801e044a044c6410cf9014e02980889a6f043c5ee4d358c6219c2699c28f026234c620d860c9a5f00dc01883aa9a5b11841d68d2b874e00f41a24d29807202e25edcbdb0259349e1c184aa963f2c7c1c183a69a4b11643394d2380f60cd41bb4d21851e17240878bac9a3f12ac680c3870b0a0ef20cac5eb0c6210740ca871f0e261c146804d1d8c6217ac3384b27818a0bbc593814e9a3700cc0404d198026044a68bc0310751345624e85dc9a27025c2b94d118bd619ca687c5810ced34365a283b90715342e63e86390ccd34262f58c44868300dc1a04d07897e15aa682c38308cd340e21383be8ddb023405f412982521bb2680c6710c1219242ba84e50a7216b267fcbcd029d33f620f848a99f717ac6334cf98cb2119a67bc07d089a144c5f44cf582420072679c5eb19e318c43394cef898a0d0a2f3c381077917862f384950bc1314e21a85c508e60fe45ee84f10836314a676c4dd034933ae5a2859299d318d433f40018002123a673c5790ced3396288837899c72f6c0974b65832e2d92670c4770886122a66fc0430992064266ec4e70c25336e31a867a99b310943154cd780820d0a66ac0d71671334e5ed83f699a3112c5984cb58a260de25f1c63118852e5e25d833e96ab1ba42d8471b8a1a0d341ba470b806600dc205470380a210aa380c33908111bce1a683768ddb048c00e46e98a4a2d5236fc46b17c51b7612d8cb4830312d40c041df89622e5a0bac17503bd0c9e18d832686530c6c194432b86360caa0cac6e903291a4e37486928d871c2c361441d8e061072357c7030d5d1b6e38187008d671c6c35946b58d6a1bca364c6b50d911a2e36f868a891f1bb4247441d8db610720cac6dd083905ce0b98194999f16e4081826304693086222847d1841304e23f8c1296ef00b45bb4b7f82f22dfa5ccc17b17312dbe0bc8b6e976705ec5d94a3f898e28fa5a4c4dd169114ce0bd8532832305dc0c8418f82ee063a19fc31d067d0d1618e8344831705dc0c5418d82ee06320c4c1770311068e0bc81a2834b05e40d241a182f206820cfc179033d06760bc819c87170c841c54341863a0d021a1c31d06850d5e18f835683cb05ec0f2423582fa08d258bc17d162d31ce17e8c72999b18d45de4c6185f23182368c5f90da1332e2248b30999300dc03f4cc7869e10aa662c43b0d1223ca661c38107591a2634486ea9983113465fc50d0c4532f6628860c997700c403f4cad88de18c42f58cac9827176c6094bd38bfa2f4a65cc635193132560878c94996f0d342154cb584aa097451a4c9385fa049c13d46e78b9a0fe236ac6d50e291a665f986e70dca1ba438187050d32110414b806d09d6324a656c439195932ce13c864c99630e04657c479074d32b6387864c9957047c0a54c3b82ee30ea654cbbf0619329e35b830a8c7318e431b84aa994b13a42f58610994315546504ca388f6122a649cc93026932862a484aa993f11ec3604c9d878e23aa38cc6110dfa1c6c38c867299372f143084c0d981a10542098c6298470d346114c9986062e1264bc0b300390cce2048c21066615b264ac5c917b9324e20d8610992314946274c8f89d22af22cbc4470b2d1a1e3438622991b17cc31346878b4e0ab4332400180021b7c343457382f615ca645c11f0261322603381348dab1ba436a4c8788f63216225848a8d2300c405c413782f61a42096c137082a04b25e8c6230da22f42641c131190330c435d4b9b85fa2e6a37cc6bf061d1bde37c86f69793108c5e44c7f8902156c3314c7d8bea13d43114c258902198a609c33308112d7e2ff8b5f1849165e2eb8c128377295c0dd859698f717ac31882eb17e11c3e306827984f2) (ReplayFast.packedGroup 6 0x682748c0e901c53a3e2a984aa9d1b023406f4e8b89ba2dba57cc24d04a22902522ca4504a62be2744c1b9126d3a1e22680849d0b00a419386fb014d3a0e02d8055077d009e0138b149c6b1bd41a1803703b527ce71a89f304ae28b271ac241047e2722486c5810ce9241601880f31c6924064828901079e2432740c2510476286a47ec3e111f923fe1e583d111fd23f61ea83e711f924161e483db120939fe29285689cfb111c23f85d7081139ee2c48353077939e623e83810aae0ce41d3437186e212ec01b83449cef12dc25f86229ceb25fc50f81f9155139ce01b84bb06e20d0a736c52b098608042b64e5983fe00ec05f4e3d8eea139c3a84d8d8402390a628c28d051e1ffa3c7c45108da22ac3c4c5eb18a1039662585f9199a0b7c3c486651cda039424b86350cd211fc2f147899b1a120423f8e6d01ca002c2518017092e0b7c1838789017e1b1c72c81e5031a375a3c4cd8d08fe39b4072847b08d20b7c62585e9199a31842ae831905060d743c4878e9b1b39b407284a305be333471e8d8c9ce311fc2408b749cdf002400a80b89cdb05ec16f817d058d39ae26084c50cc939a644b84e91081399642584e71081393672681b9035a24ba072c0e51cc9399e7338aac9c9b39344954e67945607d44c44e6585be0c641ae8ccd18c20a9a731caa7144a07a45344e61954e260c0fa8a2481cb11fc0724e5f890215843344e5d8066021271fc0051c7d396e0d68a1e812b054404a80dc9937005c00580be8f2b317c3344791898606323c4c7890f22326c3ca4e5985be395e1ae83189c7b38f46254e55898e062a729cb7b0a2d394601d818899230d7415340e585be312c21086350cfe33346c6866901ca324271ec4210c6a11fc0728e3c9c8f2a4c550823d047608e456389f1103628aa072c47f0bb603942044e3d9c8e005c71e4e4f848e2842723c47f0c6a313c2ed8e470cc539360d98a12993710e42748c9b090d392e5308a8d03da286a71fc013023138f62108e3f1c8a313c0088e3c9c9339247258a3104aa271a725c25304a227da724cacb13e609745164e478842385c20484c11c8b006400d8c4e9c87130c0c54e418072046271fc0090016313a6b1c4dd1ac538f6089801d063a102a71dc439090d38e623f85550bb6198a71bc03d1c6b023405d4e33812202ea718c03f082138be01f8043081538b626885151c57124c2c94e29888a2fa2713c17d02f60b1a712c4410261388e2dc8e21897e177a70fc44308ee385e2048e170819387658e86689c37050c0b34e19881a10240808e178082044a70ac45d08be0b32628c60d18a219c2709c6391add0506591812502b605042318355077d04962138125077e38461c4801c9c1f0f0c1e084271c1b118c0ad4bb7888a2eda705c52907153826222837a9c0f0794298852b0b5d380e01c803d08152c2e2738b0a9c0318e43344dfb896e075a6f4c07700e200726e3c03b1b8d2f7604680e097ab19045ea46d78d6a1aaa336c35501aa0efa1aece011bf62f741ae8e031bd21724235810f07f213c437f86d70cda34ca702c4a10bc5339603e8ce49c070a644384c69890e1b9436d8c3118d1380614f829910ed37fe2e686de9bfb1b241934dfb97ba0a644394df9890237de2b386688de313bc037868b8d161bc209fc13f08cd37d628285b29be700c405d4bad8b822eb26f6c55d0cd12f761418299053e21dc0b08ded10e21fa443d84330b92043c6f385eb17ba04cc238886b199621b26f6c28305320a7c18b831510ee05846f688790b8e21c43f48de71bbb043c6ee4df18c760b2a6f7c5770ced37b623d8d8c9bd7051411a4d8d989618d42fc86671b1a19a22dec5bd046933d60928cf49bd30a643f44de7823e20926f2c5eb10f5378e17d867c9bc315743324c7598ea0fd26efc38b08cd31962398c649bbb11cc5ee4be597ca0fe26edc5450c9d37662ae821a9baf375c6ec8a6503ea25d26ecc1e903d625fa6ebca1f12ca07bc50a4dd583d207b45544dd3893a178a6e8caab130e07bc536481b807e1b6626381908c1f11ac632435d8872206a099c35d0d9e1b5c27886d90cda1bfc099835f0c1d373e2ae82129653047c5948caa9b9b18dc3344d9780ca00021aec3fb06ba04cc34a866d0db21c1c6cb435d86ba0d9436c86fd0c1d372e2288486903710cc220881a9b931354269842a96f712e45bd4dbb83d229ba61acdbb1b9230d45684dc98486091c5214dbb949e36ec5794dc7898608340c84dc58b9211c46a643f7864a0fda36ac6d51775370e2e38cbd8c6232f43394dc18b722c5a6dfc00503c936f610381369b7708fc5694db983c612aa40ec5c90b8e20726dbcc2b061136d66ce83749a5b327c23d855b1a5a2ffa6d9c55b165936c614d85f7181104b6033812c823712042ad83a6822b046c00381149b5f0a6c6d04dad85e60c6238dc44d0e3536ae2e2860c9b53113428683749b4f135c0d24d93846217925e5c29b1795338e01d80b880eb01d400e4b7b896e1992403c52b16f51b1e42a88070d8e058c0b087bb10461f9c430885d023e10d46c9847b193e215c034863b05be30b45ff85c110b2043c2388ce29b27208c08f87bb10ca369c43188530e22364c4334da788962cc442c8853053617dc60483df10ad1b1e42a86c70fce217442f885318c2219c6d3886318cf17ac1478c669b4f))) (q (q (ReplayFast.packedGroup 6 0x36aa7d9c8bf11360c944544fb19b9634426b2cd6507513e0e7c1830886730ce42084faf99020c3a7d6cc5d10d93eae29f864a9f53380c05d46a7866a1c2c7018e2f0089052e353814a8a3f147c2c5845b08ba0ef4212867a98c707941684c298dc230a46314fa788723e7a275c4eb0c153e9634f830a9f472e042334b4d969a0c227d0c5e108c211746b78339097e0e9a7cfc46f090d3e7635d86db0c153e6e2e482e90d2d3e661748f108e0f1be43834c53821e314a7cbc11f1bb93c4616b85c705120c2435d86db1a623c442298bc29a6310546984f839f062f0a5d1c40b174610327c1c6bb082a3e0a7cacc5d10f13e4e29e88c29f230a347c34f8f864a10cc23883f49f1b18046634f8b89820cfa7c4c34d1de1376e23a82d91bb535e62198d788d0b1a143474f8789d2182a5a7cb4f0c1914d629a838a9f0b0df42334f838db634c25cec44317391bce22486f286bf0d7c20e4f818bd6311a7b9c6391ee53dfe2f58f049b6b0d342248db51e0d3c3e35d830c8dff3c3c37f451f8b16147c2454f7d8a2216b25f2c10f17c93dee25b85149ef31714326407180e200727bbc2ef19e53bf65ae8c051df93dd631a8dec80e304a40cb807101aa01761aa805c9ee719a433385d316393dc603e837a9edf00ec7964d77892235da7b6cad504ae28e24f9c9f3146a2b2412289fa9e7f125c25385de9233171c2e48918878b06941a984dd07893b6e2488f3e9a9b125c24f851496ff074c5bf81da95b3127c18f84a306423b6a522ca4515b1200e2198d4c8f67200c03587b29aab010c6aa4f6b9cd60cfa7b4cbd31ca53d9e01f818e9ecb01f40ec4f63807e359a7b0c08d01b93d7e30085fb16392c9e08f8b268c0716ec3014f5d833a067c02c84de9eb7110c5ce8cef1d7d3d660d0805904f53d5e051898486a30d445c34f5580e2065c0e94f5382ee05ec1084f5183b635fc7a44f4f952a3d361208a849e971084211827c9e93076c0e984d716413d1e7a184c108ce19142b44f4582020b2a7a1c4c10a5215a27a0c4c3031d3cfe24d85689e7b1084211827a9e77124c25085de9e733ccc7104f37809601fa79ac6311e692e1617c8b849e37075478d81da9e6b3b946794f1d8b723c72799c495094215a26b3c4c3032103460688d669e6307841664f2f85de370a796c4c7031d370e2f58dc299131a8c6188c889e570d345c34dc5851e3712794c31715c93c9e17a8b32978f171c5e34d519aa2076a5e3c5eb178d3c962f089fe9e3f17ec2548f1e9e47153425543b188420ec26a8cd5101013c8617a83189a6710e424386e50db630c46994ec3869a3b0a78fc34d196e3b0c0944f1d898e177a5acc64116b20b32786c28f1e193c6e02781a49e3335bc2ef8231059538162498e048667111419946739d7a19ca78bc46d17e53c566458c3317e53c4e22c814c9e230b5c1848bc30d721164787cbe705ae171c3264ca985d632a46794f0d9b8a106c64a4eaf8bd615e41758eae9e1731e41854f098006001406e4f0788922fa2781c11f0bd60bb47818eff96ba301477f4f0585da2f0c22c8bf09e070a5435b8f03061132562388c949e070a5422086fd0d2a183412d8e2480eb11241a6837506f600dc03a4f018b8e14f43254eff85da3bf6688845919553bee22082950c2137565138dd514d523e62e385c911f139a618f842a9ccb39a42758e649d4702b4058801c974f2e9c25b8ea29df3268c123898e9def2b7c5718397132929b65148ac103da29b24c3c98707e6256a77acaa515560fcc4f14ef395ca28041f98ade9de30dec1bb84bb16e931562198c549ddf1d843b2801c8c271d243a2801c8c17182c209861298eb10f423883250b9231d2776c5ff0bf208d26e2c441021e37121fbc47107ed37762e68ddc9a8f10d46a34c89888232226c1c4411b05343622d8d0c99bb10dc66e4c1d85d2307276ac29f1da9240647e890091ff0f5447f4e89836e3a2257cc25515f1348e2228d229cb3024472c46e7889632320c0c4350dcd05c60b8818083bf00a40ef4ebf88863afa609c445182538461e183c106aa3842775c5fd0bf218f4607867e9dd3119c686c0991a191c3e2f5870f17753b9e0a1863b0902119a3d3c5c90b8e1e9a5f2c5cd17c93b9638e8be70c913b8e221847708113b7e19084a3063e127c76f4caf863a0c846574ee1863a0c7c24f849708920dd41bb807d0a2d3b7e2c883bc9dbb39244ff823913a13b6e2c883c49db311943344ed78836052a76ac50f03b13b4e00580171d9202fa768c2c108cd3b3e11c8ecd94c607b454d4ecb8c7619a2764c31d0642046a763c321063e18fa726ce4d127e28940d58a569b530c7418f8da89d8b111c2054e25852a3892761c0d107120efa760ce7f0ad2149c33d4d4988e635241fc4ebf88ee102a6abc4fd1aad194e268852d0955192e32584510ca5343e35487251a1d3af6228845918713aee3708eb9980a243275bc6a90e4a19d21a3c03d09820d1a75ac003000a039a759c17d02f60b3a6dec0911b793ac62df84aa9d5f0c345df86769d5b30ac1864eab801202fa3c8c03b0f213aa625e803b03193a9e26b819e9d4b0c141654ea1897a073c01a818c839307247504ea3893615b2750c4d7009e068a74fc4dd033d3a7602a819c9d37013c0d04e99809e067274bc4d703413a565a481d6981b18c46064e9389ba) (ReplayFast.packedGroup 6 0x15e482444d38cce189431384d30c7129f62f5829517e1290e5778a4303da29f2653c55b08f619a43328d2d08c2409a567c47b1483157440bc63b05c219a23edc2ed2092329a3eac55709551c2e23b870b1eb5123e25b862486370c6c24746818be61a023d9c7b30faa01b403387da8f671ecc40b4a3189760d1228bc51d0972333c2dc85171b9211142f149f783ce15b24e3c42304da271a151c26d054505d6045852302e927d62af83aa938f2d1c0d180590855020e0068005010508fe4e38acf13ea096411f89f6938f271c5188a41049228ba518c24104b628c24e3c9c71396090c4e849f5959e27d41238a06959f097412b8245159d280e006800500fd00ae71b802b005e280a71bc9cb005a28f21b9c373010d312671b890506ed1066093841908ca056a5edc43f18910fde5ed83f695d7043c5ed8180959b2bac128824515992bae500823913f106ae0d58a5895a32b4457589d3048228ca575c257047e27e2568ca4314120914568494b92960d945755095897218542ef5093801e004c0705045800a4112848c46b08da2282822c0972089423e2f18664a11b0c040a18089166610a4689815aa1173d0410b8188a11300d4843c4bd031d33e63308cf8a10b2af43038ac69c73168455e4c6b88fe38e46358662a0ef00140704e759cea41da404cee910111a9e22286a6959742145188acf04962b2a842d085148208e456a5085846e08fc51c5083850e37727efc1091fbd40862fa85f109562f3c81050818b16357283fc52b0a4e0b3283ec573001a068283dc5e51d8a177a83cc28b051a202a4e4c9c9049228e273ad079130a07d473a507983ee07e44bf5077944e25940fd8e74982f18d460b4721860e0a24408468388fe18d4331467994222b941288a4e81ff03fc089445785d6339a20cc5ff0d0505360a7814d0832106c22b8459076a1c8433c50758c8219ea839c61d097235dc28d507186ca0c9a837c2011acd41b64fd89ff04b22722835c47f0bae30b2834c2d705da419e14383089e6b14ac5cc460988de10e42f58cf31e6a1c7c2d186089eb309dc24e85fb1eb12cf61768b3c982330447e650658a0e13ec31e4b3d980a2d7459e47018bb2111c3804c9199220a92686c4631a193d0e16f8c00995b10bc6564d598bf635623c7c3991e850fde21883f6826710e43c74125887e04ca090c1210249418e20b8678a0c30e0c29b505f8bae308282dc44720b541762dc85e49e270bbc789505b8bae2f2a82cc46f08761b9461886e317ce1924327903b04b6322a66cc41f19b1412e17785792095410e176857720913c4e5ae9043018a3c4a60ec45918392cf60a6814f08b22cf2801c5752005415e142830ea0ab13ec829c34f06e941466b181d6a09f2e54165504d8a1e18aa825c6e120932d7460286750cee116476b5047898e17926e5c2ed0d6e1af46158c051832372c59e5045842e3d041085043980a2d741778b3d182941062fa862a9bef18ec6fb48df9aae076a3eac7d500d2237a619c4fb0c5504be619812ea07f12fc2f243398db20ce40c8503d8c760b3281dc649049e193a81ac6310c9d3106620813491c30bbc81a47d78fae01a4470503985b20c2a646c5f3191a188c28782a0a06f2d7480cc0cd203140d6318890d19fe1c8c20a903398323e7a67fc90d0e46033467f50318c6219d2817c353077d40b617785791d7a19d4391902b98322f345f98453195540a621d86f6a04f13141d3502585de2432811c011002e0c7c06e83bea0431404312501f823e053a80ec43b1f3d08ae062822aa0370a3c4074d73887235ca614cebd023e10e42f58efd185140462819010a0330ba40a750178a7640562a18000a027047c634501189ee12aa807c2891fa540360f78a6ea017157c1d6500988de2eea803c5670cd532b623583f4988f0a246234c69851e17ac21c846f0b8e31a465650058a220dd2801c0c320030e041e04ff7870239ec7fb433b8676102a7ffc3811cf62cb42ab8f84975b2edc610810917591bbe1ce83bc89df13bc19386c38d861bba7fec3811ad53fee1c0858d1f093fe673d8f849fef39e47c24ff5870218fa7f9c6690cce15542f14ff186a60f0a307c10f0c1d325608f828f19293fbe1178106989b12046264f9186a610aa5e2cbc51f213fb6004801902253fae04780be963f120403e8c21065a174c1bc84ff163e35fa775ceeb0cf93fa6235810f0b9234ca5bac4c116e93f9e147828d10012c865e98f7b1642198a7f2c5c90d2d3ec63068d738dfa3ec43824d719ae21af238cc5eb0e3218442288d728e3317ac38c4eff890202d42b38cc2887b00fc0c4435f852a047c21e85eb1dfe0bb437e8695195618445da835f0d453f8e21c86b70d7a3ec66028c191f613f860be817905013f7e2e08b9c9fbb3c0c4644fdb8ba635627eccc5d0fd13f5e08788c09fab39ac5ba4fd385d20c327e8cc5d10d53f3e4358c5d11393f3631a8c7e9f97157c10d4fc9870239e473d837d08ce19b45c04fc785de0532780cbe71e013f1662e88689f87130425f84089ee3109421085111ee13f0636783f49f7f21a42f58c5d11193ef624d856a9f733ee43824fbb8e3e182636d860889d70a342754fb998323e9a7dbc97d03e6298a7dac33b07513eae16d8faa97cb11cc5f24f15865a0ea261cc46f18711bde2378f148b4b1bdc2d24dab8866)) (q (ReplayFast.packedGroup 6 0x17743c287811dba3bba859c58105d619da76ec5c50b3216045884e6986423b9c8a68758941f0fcc5074e4998ba1d22657c0f706ed28b62c08d1c92330bac48c47ab82c636023c6c449063a002c18f80111c920ddc0b1807e8e5f1e34397873a8f4732bc89d90b28e6b17cc76e472f8f4628b43be875d0f5611e43978e688e571cd4395479d846a317a397c44b063a002c18f801102c61cbc1ba914906ed1cbe396872f07a61e72396c3cd078e1cb2734c7a30e991eae3be8c8514591e8e734877d145a1d243ae87a30b36453c3c247a398ba1eac6688da90f460f1c3d04e698efa28b47348c870f0139a6516877d0e921d7431882ed1cd2047467f514f8efa128c24f85f30b2641d23c6d14f22a21e34183816ea2a31df48a3c44b228d1e363be8a2d02c2112c4c8878ca29f057c516ca2d0ed945361e4875ca29712140b751498a2601fa516ca2d0ef9451e4c88612a28b12140b34fc7819a3f1a8a1c31d0016006c089914188fa3b12516ca2d0eb942ce18e8321216544fe00b801101c231ca89ecccb07a21d4289dc0b50ad544e618e8321226f11f41d44a81888a293623f831d0016006c089840a8f1729344d081eb15011cd63c5873493eb02d44fa50059d7e206c771441986061062724c31d063e11248024d81863a002c190801708f22cc466584431aca0e9c2af80b88f1701a4033878a9473113414f8d80945b0f3c1ea87511b521dd24e4ca391c9208f412389c88f372b2c3cd8a2d145d1e6e565824f145d1cbe3cd81630e5d184e005801b002e00443095135863a002c00d801700223bbc73e8780a26711ec6cd4e698bee39a26cdc63b1b3544c621a82d717c943fe1758d109dbb317469e90fe9b37050c6cd4a399c923b7411d8245147139a62258e68a113073c84449918bee049c734497792d225dc0f689909db3117c76c47958c761e52897c28f1a6d44b623f8408a2570b7c16e856e9e47156479151298896188a893c4c720b944960e58f2ca2473cb43115077800641da685cd0b063a39f2890cf9f082633c2685c4471a15447e2af85ae9b4f074c6d381daa23b035c2ca511b8a1e16ca860c63b2181320631d85d70ccd239e473885297b70c346408bda9e1f3c3c09a48e791ce446662e8866964318d4590511780d20fda88ac1a91531239e47387e6a15b2c948565113864a2ada473d11311ce44541758ce110ba3f94411511590ca321c4314fdf852e2522473c86510aa1b1c473905b05de218c2f58efd0dfa1a54147844119163f7c3065113a226058442a511385fa44461758ab0a21f112c886c5f70a1e0a74315510b8bf608c413d4bfba19e2fea826c44b2099442662d8674823300e408c43f7850e0fda883c287021e322a6cec44b0d82143460484770c4a10946ce51059c5e1b626cec37520da13146ce4d1f884a17c468f46cd8d9a0b426d9c4811b65440e2fa84f50c5544062fa85f11b1716cc6c585b09a7700cc69d4b13811a2c4a471c3f111c53ef60128fbca1ff004400d812b1cd143f6223862a9a4317cc3408d210cf943ee52a89b1043e299287cc6211c9943de65b85189fef099c74f43f7821e0fda735c47d1fed342e73e85d708fe39ac6854c9d9c8639543324c8999123052473c1611045238e087885c8d171a2c1e78c9c8d17239c1e488e280df011c1b2806f0d16123287ac4bb1a9543b60f390eca1e7308408a4b89805a2e22878c1e719bd05ce02484cf036605ca877c47d1c61046608c8013175d43b625e8d90a1d7079c874c0350311020604090e7801a02e2872c0371af5438e31185f721c317c411a50df8942179286ec65d1e7615c286dc7cd0146229a86cc5c70f9d1b0e361848ca1af12842b850d596321b642f2907b07fa38ba869c1e7017943465b0840ea19f0bb482450cd964a310a865c449167e35aa864c44d0bee0a746c04329896a0ca4364c6c902e1431e22280869c63010c71850c585c637b2861ccf508552f462f98bd0997b10cc2e285eb1979430623f85970bae39f433180410d3a35ea85fc5f3011142f60a18466a177188c3138d570541389614a8d311c4942e62218b30a16f00c404090b5801a02ea859c47907513ae61848eb90d6d42c623f8466a15f12042b38816a15b03147e3438b8a5e0e2a787cc311e1d1a4e34986bca15710547cf50a98976188a853d0a501fe2eda852c46308be0cc405983a8a0e30e0459d834d075203cc1bb506d889a0dea7b3c4c71ecd3f4e0be817904ed3ef625690709edb050c320830105993da62f586769d5f15e47578fd297c312dc2b4491d88fa0cb41d3491988e617145f048038b920a3c40148fb88fe30b23d3c17d02f60b423d2c7a70f49026604c80e091f307cc50a48f789223ef23efc7df0b921f1a3d6c8f911f6173447b47a58f4a17343d64917923224742e68916959317ac62a4a358c6a3da236ed06d0dba3db2516c2591459090e1218aca945f28d411e8253145d28d651a82471591039617a80e4a14700745c08f30a14316146b542a385463d7284fc29b0bee09ea84ecc1917e5426e1778d08a1330bbc6144bef8c622fba684c4391a11425e6b8830aa0cf0bac23790278876121c37586bf20cd3d6e1768f109d5f412435b4e37884234f2682cd050955372e14a8eae80b7016c0d04d2d8be634f2692c5f320e91a7e35b8dcb0d3e30142098d2495df) (ReplayFast.packedGroup 6 0x9068ab912d14ca298412089d4a2af25f44adc97b0476256a896c1ef152a278c543c23b150d3b360098007017d29e626185b28cb3197432c85bf194128767668a1c94e705fc50e4a71806a3a8436c862493df11fc66f91052259277623f841093b3277c4f7823d13c1275e4eb89d914f2092453849d793ae277411d8a7293af095411e89d6973f256c0f989ea92eb395461d862492cb441420448f9a2ae28aa3c5c5250b4e2e7a0fcc78b12ca07e447c496592ca07b44ba4e819b92146a566cacd143a3a044e251598026001c05c515794de07ac4c45155958607e44c451538066044a8a8c4f5179d19e633c915104a609544e951519402097451d514f898e36428a6c1c3187545260f689ea946300f45184d15892234526efcd1901fe377a89fc261058d44f60258a0301c144ee0a182cc96fb12745be45bd858e16f416650078c763bae24090069b571904775478988a21e22659c4730c620a542f585c5196636aa62dcc051832448262cc2eb18b633ca53ac98f146607ac53a4c5583ca32940a3846687f7172462a8c5907f5285e4bb81f303f2285a894cee902b5286e8948a1b152208e45144a1b84a608f450d5129953e28741238a84a24b11342f98cbea22b353c880862a99af0a7c6ab8624973b3b8c66b8b9c9f5f3ebc09a4d898602362287ec09701c1437e3fa83e10fed43463fb857b0fe142a62e785bea143159c5354eb182f60afc758509588fa31b2822c44708552f862928be0a047130c1058b1897bb35b40018bdc9a73000c69c4fe78abe02d41d64ed79ece3b5a7edc19904fd34660028d189f97111c4af85d90c453ede0878dfe9e533ca45794be5886a2f927c7c10f1105341e147810f0b9227fa4afc4bb0972102248ec95f123a308405a8d069a07340c0ad4f519e16193a79fc2d715cd3c562f9844b0dce12e43154ee1821e1fd276fcfed15a13b5e35684c720f53b4601f90869bf7130c6fd4ec7898612fc36e4d2b870234ac6614eaf9dae33c2727c24f049a1b7a6a4c65d1a0d2fae0ea873d10752e260ac816881531a340544b77806a072c03f4b7581ee3cda554c1cd210d29ae01b8b7487df0fcc5bb8b8907b622e2193c5250b250b2619382c907dd26164c28a6b12ea07c44bf4a6b83f607cc5324985930a29ac0f78aa895f33edc54d4acb886a3522517c2d717d5274624884930b210376008801701b926762f086dc871f0e3c4ce8395160526861db8466871f0e3c1c889a09397025c06e479b861a2efc33a46dd8dba092c57c89cb04a6281a121c243145e2b2a121c2430f3508662c88bb10431092e36e8af90496093c4e84e098bee17cc1824dfd85863b424c3c987130137de4be8a1d03d6298a6c4c1431b1137be1768eae867f0cfc6ba90a8980f301c68e4ded8b8a3e3a34fc2ed0d3d271e21489c69afb0234822471988721c623ccc02f0f310ca601783288e17110c3854c119d9230425acc48116b10cae25a832a900f08044034d598be644a26a6c38721410dce0e88372971312cc5c44cff8b6a425252bc32114ad270e32189c295b32b640634c779dbe031a3c8c035224914d61068790813b027429a470188fa1c025f7cec7018d2e665b7849b1731237e46f8f50867311f419c4b5985be37da588c44118ed2c2e0a38b58960b02d47e54a57a046031a529c43b1915270e2fd8fda92c30a247f3495f88fa3c524aec47b1bd91eae01f8112865700bc19547a9892212742fa84fd21fa17923d1c6431ab11e7e72a90d08f3312d46fe81708f1b00f41a383a31c1235ea3aec2b716890cee1228249149d06ee23e833a836335f456341af835e06ec52981af835e24dc0d98a98835f06c40d7893e8e7b1d7439e8a1d036228923aeca1314a606dc52b473d835a4452397c52b17491cb624990de8e53393c4e946f792be258411e895c8c270bac5f745778c620a5e1778cfe81bf128c24b87a2818f031c3ae82970f3d031e39686f70eda0a5c3ac85770f02184c0a4872f0c0a1d742518017092e00443c687750ad23b8429e80df0e52031c4e146f78eba0a5c1e48758852f184c0a4879902ce15dc3c087990eda1cbc3098fa70dca30c436d8733023e10e43ae831d0016006c00b801107aa0f3c3ba875119ca1cf414b86f7026a042402f8bb706f23bbc27285c50c151e6639687ab0eea44f43ae472d8e9a15dc309872f0f0239247ad87848aef1d742bb872d0f320f243b647999d921d62396c7990e5a1e860b1874c8e5b15dc64f8ec90eba1cb43ac47998eba15dc3cc8c9f1d921e7e3ac83c70ea11e663098149060e05a22bbce490eea1d7439786130f321e7c58884a3093e163c3d085770f091e866f787a90292181458286051a9a2c2c3d04def8bd60bb46f78723179a03340a64b118f321d32582cee102c91e7e3ae83d50ee91e66251849f01ca163c3ba87850eba15dc56246138c261e643b646138e76005c00886130f3e31ca507cb11141e2c123cfc15f01c11e6639d879902ba1e7a734cf3f195f044c2084a2d863a002c00d81131e7e103a3cfd13f0e911e6639d874d1c921e147348d9b0e5e1d743cf84450f321b847d387808f330c7418f8c0522961e646578c728f3328b43cc479f9cd2366c397913b1dba1e7a6cdc47f1b3544ee1e7875c9dbb0bac6844e699c921cbc302875d0016128c253801b002e127c24b80111cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c090805c93af06a439e41b581ae31cc0d38a7702ba0a843078a1705ca15541208a650f56082407d803502823cb4156880f036a275a407c28b101d299606b8c73034e29dc0ae8a6494ef3a7c5a383c294cb069c150873d034e0a840d44a37834e035c12081411c1e02c474f82150b4e1cf2307c15d142e0b9406b8c730aaa090410181fd056a03ec8a98de90c1d285e06b82e1142e079465285850781285e170815d0aaa035c1208a1701f2294400e803b05c2294406b8c73146e369c152850f14ca075a528c66d07021bc251bc2e101ae31cc12082a1146e16242c28dbb14a2156c5d28baf0cf1294663982a10c7628742d981b922a214045e49021095631c415690a8946f035c1208a36942f0b8406b8c7302ba155412080fb1bd23a648748a17146f383c1e182ad084a0d4c32c85ae942f0a842c48585142e06e46fb883b03522faa50bcbcf0c4a169c0fc810493c3278454f89bf84922a124bbc961050e0a1440248e58b160c04707460f85422b322aac0d718e61d120e4ca1714ee25dc0f58a36837325844084105835220ea011c02311ca0b8c2ae82170162199476c8dcf0c76205c167847f147e446c796402385be008a03bc5550ab639f46178041198235ea011c077004600ec024cd670db21992011c023039201dc082860f11ca28542d880f51356087c74f8a128047239430781c900ee04144df80f903d2008c73181b9095e166c07485b106ce012474f8a508de3000c00680be8093012426786f0837306b40dc8a511d3207a649c81e9126126fe41d8a2b157a06b40dc8a591da62512082c60f039240341ae86e900ee35a46138ad11d9a08d203bc1c911ca183c4df8dd7020a3a9c3748a95162e38044f28d19186a176c1ff8a4d00ee1954709903d0b5603f426e8de903ad01de4df88e51bae041430781c91d4e1ba458b8e01186a0ffc52685db13ca11fc6b486690a922d546508ddf0006001c03b81d709be0574095503d8caa384c2d584db09b210aa700c60f039226fc4728dd71c023a9c54a82a69c032fac8068e9f0b61041670088e5137e375c0e4860f1d4e1ba4082900d154241e441d500d83aa076c769c04f14c9041618a8ad1046a041481e4ea7860e1b1a700c8e5137e375c18385970d8d26fe0e489bf098e064401a8c9d0006183c5b188e5058e0c5453281d8937f337c3328f63137d37568428aa09a1718ec16749dd955a40344c4406f804a01ba4dfcc9d0cca07244ee835d137e342c0018d669a17183c532cced0b6126fe3328c9d0392076403b8d6684830c848ad41c9839226fc12049df88be0b3a120c1c913be2dec472860f03223644003803f04823744532912d155909065ca824093bf07240bb8b7b060e1b1c23f86e90e82062c4ef84f9194219a24dfc1cd193907264df81c911ca183c18a8a5a952b27946854a5b9d4e1a2a4dfc1c911ca071c18a868b94de296410e8ab0839323943458dd70c1e0c1c363874108fe1ba40d4883b152a03dc0e48a6f1376087c52c41b5937e087c52d41a9945606d40e48aa103522962345c8e5060e1a2c76980f914861b1c23f86e9152a36ee41d8c95945606d64a281b515412a565bd84f903a605e46508e008d1723943458a43955a36ec515468b860e1a2c37486c68d17290c2ad864711ce15242d38eab150e2dec25584d501ea0f0c3454a87863e0c841de80c69487183c332861d054e32541ae4a2794862a1c51381f114292a1e52181f71ba9277e0bb8a87031523b654a897d03f62a6a472c2df22c211fc8b188e5060e16bc6898bb301f6277c476516391ca458423f83070d8e15546de91630322399a8b1c54911ca36fa8b0c63b0cd223942a4860f03ca026c00980050cd215543338d1903222e5416583151599457e14f8624a2bb0ef482dcd13194a0efa76fca6b06e9270e24e859891db39d436348e985062b32472c17b02ba2b3c07281e311ca1574171866511d2183c43d88250e920bbc614887722a216ca474c60f0fd12396439860f8c1e368a3cac5af09a216ca374c47f0c6e174c333460f8c1e416c3ca816305be0c5414c8edf0aba156c2aa85490c76389c4e1915d059a0b1c231826504c6098437480f701ea375c41d8e4d0d163cac73d851a8d17031c808868a8dd3456c25586e90442169c26d8b8722be393407c8dd70d171a2c47688e907b623928afc83b22be26ac50a82231441294652a81e914a1457e6dd8aac844329bc52c822115891ba68ad86e907814576307847f0c763b7c2a4855d18a9456e18f83bf018d423e68c8013000a11fc70b89dd088a35ea76fc60f192b11fc5ffc2df1d9527960be8ede8c1f36948ad879502ba0b7c630811517fe183c64a85c10dba0c548478cfb0b921fe4177810f13c9325646985c91181183e630860f0506368a307cc95211e183c67dc8bd21321fca307c60f19f61fe264ac83911a622ac3fe8c951181423e41a88390fc6319c4174bff97fe35a42ad863716f6423a8adc16322ba368c14d8f4322b545760ae81631061456e46287f51146325445c4eab802a3aaa543c4f90c711e568ad855d05be1994543879492df247c4b781b313053d3e7a7823713c13d3e11b8f4e8f2b0bc43ca4a879b46205c14d847f147d277e84485b2846f08dc1268a86846f278c11b89dea2b70b7c64e91578532368a896c1ef13112996532825b13a9) (ReplayFast.packedGroup 6 0x30143094a7d85d629f264bc0990855322e8528b8098c30b7418c4c419c66084a61ac54110c915566c3870c80e315540b0855500e2228461a8c8b193e008c44983df0f8d30d63f9882f023e22fc6458c410f8e31844608c150d521c947bb88bd186a36c44384c8b80e2228445d8c4107ca1f1a630c71110e131060b18554986b1f1c03888a107be224a615c9a51b4d281e1a78598939b1e542cc45038ab2140c2d949a5800642d2327c5f31cee3b022aac64f0aaa0b7c6d788708c9f193c03888a1117205741f187c68c9f155407289cc8aab1fcc45c8c350c9e21c421d807102ba15543e389a5140d193e43887f3117210ec03885550dc62f9c45f88a108da0bc462e88c10c6230ac14d831905a60b74327854510b9273646089cd117130d645c807111420f8445d4a078dca1b6c45f8a07117930ae41788b918ba33ec460412d851604b25f5c46108c60b2a5e4c45b08c2199a53bc6250be2179250fc7950b5e28c41c08a1e80e329dc0388cd1117901c603882df14ee11e431d86690a9e42bc72f88710c0a0b7c31d866705e2178c1188c55058d01c653b847900e2321445e4baf85ea190433e8a6588422cc2038c87114ee058c3e3838d00e21c443f988c114ca365445f4b558e1a2d1e6028f7695df13443154a95a15a339a53bc38d00e222e2518c5b3074e28c41d64a65917205844174a5188ba11841d44a378b5e1e5450fc3830b31278e7f1828906190be617c90be8fab152c3ea41ed83da2b0a4e7c2e1200d26864fa86ad1609248e73388099b7a290a3b2d1010c4901c645088710fe626844418071117a278c14a843b1b960bac45d8fe31ae634241848d8f117e0b4c2e084810ab62cba038c9a111061fcc03888bf0eca0b5c8338d2d11811d963f98071117e20bc49189e280e3268444187610eca121431d8c5d1182273c639816f018603d406b880905d622b42ca858100e1273e46087f3110610ec417811f05da30ac441828706120b54857885c93431fcc21d89a1117a273c45f8f9f0dca1b6c503c9e313cb17ac58849e398ba23024e7cf431176273c0ae83ed0f8d273e4d08c611182273667d882e934326840ae87c7134a0fb445d49a5853617dc60483e9112526865eb88c11b4a22fc3f9882f124710ec7cf86e116ba0bbc4709049203e400c456480d8c6233c4338822714b120262ad8c4d0b6631fc1c191508e6f02bc64b46c985ba42322e5c2ef15dd170e2288d708a43190420a44198a1e445220ac143060234f44048b32865715e43ed4047823e0bb431890690b86172c14386b70d721aec5f88bc316ba433c5f38c31082617bc09d813d203e40d46208c8b0a42011c0108000832f10545e68c1482af02746fe4121857a0aec04e8466820b11e4636409980ae119c4d0809880e32abc0ac89b680df1b24195405d8b3603a40af80d7048204840ae807100ba069c39b810513ca37a407d81570b4e36f40ed81d7083215742af8ea3032e19b41aa82a508b61184231906d0f1a181476282cf172a278c50b880d1422273c12c8923139a01bc4d2480d901a281a4f1c9e3101a2bca4f1c2d7118e226c1ed88a8901b278c12e8a1e8833035c1208de903ae076c07d81a314a206941308ad082af035c07d81a30482400470783c11c22116c23083870162055c25585710cce16e45684157892a37ec76384bf04ce08d411f410582ee371c6f480fa80bb035c038815d0242090408281b505421cdc0ab85a71d3e106402e8a3682af035c39b815d0542090470783c302ae2d1c02e880d083228de15086dd0c1e2e544f9480d81ae09041e18b4700ba109420f8b37054212dc7408627172a27cc142860e8e6f044c8a9803901f506d606b8c7280bb05dc02e8f40834716247f8405d9c8600d402e4105824201c40ae80d7048204140da88550ab21cdc70783c1166e0f0c2d8815302ae118420f842506aa0d4c740862718e6068c5ca8eb3059e01741009153152a27ca39bc0d718e6169c53b883f08331cf40d780351e8106d6090807103ce390c7038a42820b035c0ae841880e304842d980710b5e041406b80fb1016057412085890b0a29940da883b1766279464a82ab11b21cda405c03b210d1cde2c4815d01ae29940da8a5110aa21940d08a36820b057406b80f9211239d410d8105083331cc150410598e60412038c5b302ba048406b824100e203e48a98de92112074473a821b02fa1cdc42a828713e501c6090807102ee05ec51382130e7d01c606b80fb0b6614141208071038601746c8407181ae03ec2d9850f02ba04840da80710b160f0c20c83550e330a946d341b583ce289c6528bb3078101c62d9850f01ae090407d84e502ba04840af81b5042602c40a0811300e20afc56641b590aa217c0da880b101a0a241758718836b219c14382eb0e32218a038c15d01ae090403881b4952b203c3074a6581ae090410d821301f205ec6398a7700b928de16b90fa942f3e3c3f548d9979e19923ffcb95159915568488486836b446c15241218242057450b82e501ae31cc2aa8241107a37a407d805d036a083c0e385b28c1f236414387fe836b0b9406b80fb04120b9406b824101f602c40a0811313c104860da828501ae09040ae8555142e0b9463981a714ee01748a982a10c1e048451b89e1855a2b32090c035034e05041568f2d13c1017606b80fb0162)) (q (ReplayFast.packedGroup 6 0x243e78986b71d3d1f763e887cf0fba1eba480c7fb18b21ff240cc441052a047c7d7480585d22caa3eeccb30f8d1ed64698581116501ae3da806700d620623dac7dd00da1ed23ebc89900da1fe2387c7d7100910ce23985c508661c3a060c525018109be248890084db09b41374907898608342b84901893615c247ec901120e243c1e389148b7f18e42df8b1c900323f440049b1810e3cdc226803706e925fe4d8897ea34700d40c7405180a20dd28d0c4470ba2188a4d8c0eb1361467e295863b18a9448e01a9122a3270d8c1944f618a1e0a7c0ea448f897e123a02ac0f500a9394e26b8e5280ab01540ac8f60a0fb464c49c44dd89ba41f2891ce872245439e00190e6a33b079c0f2519b8122466607c8df29f7b0cb458646c380764564795436586ca1b0c7de4df98c6a37e2381c04d0e05465e01a8f2ca32b079c05c506d8202454a5c5c18b0312124c6df439b87362e2a503c44d20da2fa45034ba1a1862e8240ac96112ee0a2c40a46d7899e12bc27686d7004d194e31b8b7b0ca5464e07689b0a3231ff4034889ca31f21f443f83c711014636405908901f5462e2e88bb892bf11f44af51898f521892841c11f2105461e67a815a937b12442cc49ad89a212f428d49a9935a26f412289a8a30b179c20f8b30a307188c2fb82a0921301a4484434386b20d0a8c0c17b06f91b160ff8bb287df1b141f7517f914a15e4455517d90b20f2442d517b8a4a16c2137c26f08553a1607783911d0945e61b08391095a3a126a5c4c11a9545de44f80cd10551a3634680a4a2eb17ac383517385d622aa8b8c7b90fca01a4420516f99c235528b6c7cb112e01a43fb5169886a441a576c047177631e4834494b8612433c35b490ba2d21fca481c0311e6d23fe4a58aec90270f941ee87c08af715e42bd480191fe240c1ee890a8f631ec4409806b100132f64268cbd109d45ae4548cbd114d45a63fc87fd197a1fea8b3c0c5019a1f128b2c82b10520c944174f93906620d427388288af7233c2bd88b6986b22ac192889c923711d467d491188ea40d2477c8ef10c222942a288cc91df23bc4738541115123be29f88ee91d723ac48d8c35122123c64638f93114523ae8b288f10a7a23aa8a4c495094215aa4e2c9c5229227527a2c11301fe3d12040c0310101459629f8545121d458e23e8e02a2c30ad4723515b8c622f928a8c44b024e057c64b512d99c2045286bc49521ad343e1778d0f1f8d20762e6881d103d3cc670c8e170246427a46dcad7062a2b9a3eccb81003a0df4798427b85620adc13d47d391b61f4c03687d891b701a403388daa0f30df483c511585ba3682882c0fd1c2d44062fd8231192543ee67080709fb718047ed4f2b8f560ce25a2c1291e55235e17482eb11ad27365a289cc9bef06146fb50dd9c462b3286ac4c1081d43065498245145542d6170855d165d42b606380d7048142a66bd821aa10b001484250a58ab616b2688d0ad1a212efe4e88d2a87f310cc2e283f888af115c5df8e9e9f3b3e741875085870a3592383c7070c1941e66dc82cca0cf11dc3604f1f89ce2b8269dc2eb13351c2e69d870a9c23129c78f4547950e3842057c0af0a8d369e31d8da692ef0c1c4bb506181ea35b2125c2d304951e7e21e879e9b5f19046d7472f840a1cba6ceccd11b39220e03888829abb161c2c1858b018e12aa5e7cd5d0b06161c84080c7179d237e71988de9a3f17d468f45178c3a145a81ec4c721a9408625f90dc9007043c4014fcb828e0e147c24f9199be4012717c6011f2133367018e2f042931f611c8a9298d7176c59740778bae01da607c5f3204217446078d24987b0df436684aa97a739f42eb831d00ef111c63e847f187a165c03b863b18d5294e1438a528d0739f418e85970bae11fc22385f3199a357431a86831f96188c333852517a60ab48548fed0955408622385d90a02188a5e1c11f050e2f0a806c58b1a4937ae1638deb0599402e23e90611b0e44127d2c2e91f49401e8498b2292a30bac4a84c978286325a801c5c10c453fc62c58d5a992f17dc64b4f8f89be3d46380847d1a0b0df46824335866a103a792c5f7088e3c9413d4ed99b363b62641cbf10612106c2098c829d730a1c1758eb89e833f0c5b54ed98b2e3fb4199c5970bae11fc0a1863b1db2199c33182e116d201dc1994f2585020a741514ed982864302769c479201530de22f8c369d8f0ba484b4ec1855e0ad413d4ea78bea17c47914e9f85d60c2a74cc29d1a9d325e64b8c729d1f016c13e4e4f885e23cc37586bf05d60c347279096983f120460f4d279b0e0eac1d6832f1a4d34ae23c8d2a80b710ac26f805a9cbf18c48984e3382f205dc0e943f98daa0fe2709c2eb1415383e2bc82eb0c624422700c57905d644226f0c2e11bc137ee28885b29b0f15947474ce99b0e33a26fbc4910a0a3c6a4b9c21d12e537d61f886470b9a3c926f4c4791985377e59182349b9f0c045994dbb9a7a0c042148c709b5f0c040a182d0810700c404180ba9b4f3b647594da58426202c10b4d8f84263dbc10b4d878b16031a5a1cb431f3d35c673b847b0baa198a2c9c49d0b2518f631e8d5a9ad334b40b245938942164a67dc53d1ea133062ac8df4952b191c56788e68d27162c06b8e0e81e30a44033830f0d2603c2532c2ef1529105631d847b0602312c53284148c27) (ReplayFast.packedGroup 6 0x11ec3608ce10ca11a2e14382ed1295194644c87f9114e22f408a810f064a28346ba8f8b1a810fee453816307f510c619284310b9a1b541fa43fb91a211d4469877b0eee22243fc8aed02be20d213cc3fb05be0fec1fc809505a6058c3e187d121b21f3c3d784750bd62eec13c8b1087f70254169874707f611ec3608ce10ca222ac4608f0d0ff919462f5865110fe220c6e287ea8ca317ac14486510d160bb45f88f0508b2047c7c185c90fe51a2e4148c75105d19464158f030fdd0fee16987470ca233842f0868b07f6171c3ee43fb87f624623a3c3f902be1f442f580950f861c4e3d78dc50da733843e3468b911a245444146519006222a1fccce1012a24045ef83f90e8e0b4c03888d3114e1fe431885cd03021b4c38986510a8a1a2a480c74707f20b7c46843f98e8e0b7c3a3807107f2178446a85c50fbb04543fe8fd714210fe63a380710bd61f74169847107f2240431885c516a90fe63ee84710bd61d1c169890107f2058408787e2920337143fd47dd8e8e0b7c04a88ab012a228416987ef22b622a23d9c8ef0f651d1e3a388890e8e1fac3a3809510fe3c343e2cce111051ece2b78f568e8f1d1c3fc8ce1117a1ecc16987dc8f6702544538c9f222e22623a3c09505a61d1c323890118b222ac7868ce111811d1e04a82d305121ecc17087470ffa0c3c6708e250d751ece3fd88a91e1a338445f4747851203a404a82d3017a239c18786bb0db61d1c0518995054a059417e8d3a8e8f338456488a0824b1d1c46640959662112c09287f9024a02540af816319c20b4c3f187eb0fe61ecc3fe81251fb11ece14482ed169a2b22348cfd90ff9049604a8b31089633841698125117a2cc4225815f02c6222441a8c8311a6131662e8876824b02546708b31085a10840af816319961314441882710fa043c2e4828f023e3efc09244c5898a317404482e7104a3f9443844c5898a3e6c78188c0898b0a54169882f098a20e21fdc3fb110620bc460875f0ec63eba1fdc4730b8a0fec4138f7910710f4e1478aea812b11e464280948697383c43c4095999602545988ce10842058416f83d306961fe4038883511a222643e6811f086701a46a343d3862602221a5c34b012a338403882df230a15d416983d30ff610cc3fe43d385be0f4a219c631165634721e9c071062e04542f08d0686970d2c3d787f119960f4c3f6434b86961f3421980948d170b744314433999622640348b3102c20b7c221883511a201c408f8d4686970d2c21986910f661f2a219cccb112e1f041ec8890869702546658b3102c20c4c21084430866022403882df08821a2c3db87cf0f8a1f4408f84730b8a0d2c0ca468b80e20b7c16983d3116a456c45b443380e20b7c0b0889b105211cc2e283fb823e44ba04acccb012a0fec219918507022cc46708165083e108459c815902a2312c67c8bbe8867332c219816519c22cc4216842107f6332c1698d3d0d161f2c3e087b387a21f12345c68b0d230f4c1f588b08d17226444e8289112613162e4917487f7025423c8ccb1662156c22183fb070228c21fdcccb0866332c1fd87cd11320f4c45943fb85a602540b28b31088610b4210855b08f2332c40b8ee71a7a18ec1c28c250b8213141fd87fd0bd60a2438343fb822a0a5434587d10f821f1c2f5810f07f60d8c494468b852a45d451b889c898b1a444de443390fa1efc1e98880812b02545988e3702c9025604a888d012a338444182d30fd6456c4454095999610cc26291851662338420f81651672036c04a815913a2041469580c1057a1a2a262cccb08663384262889d116e0f4446744c5898a0b4c3d987dda36622f23d9c7dd123232cc45d83eb11251316466889b07d61f3a219c2d31662107c3d981651672036c04a81050c5e29f41c08d1719c2360423c8ccb08661e0c46987d111823ffc7fc85c5232213144ab443385a62cc420f87b302ca2ce406d8095020a18bc53e8d1719c2332c17284330abe33046954a7d91a2235453e87fa946f0f4c45b47b39996338423c8a36886704544bb82ab08661ecc4a44d179662107c6708479199628dc1c08b39009634fc6a28d16946f0b942af8a37146126f61d68d2f07560e0c1b88345137a16a25efc4731e6d200e5ef87fa8f1311042f588030b921e2248cc9190fe54706788882ea37f0b844734f7f91aa0a1c7bf51bd9c1e20e25aacb550c9910ce2198df4a3770a5c44051b3a36623428dcc737075546de80d88109d873b0c46851b5851e1ff28d9c7f922b6234a8d7d1af10fd46c63d685e1022a27fa761cd070ff537d646887f9021e37d25a2cec3168915562aa9034a35f155482151ad82be209a8d5c3cb11012f065e0901ea35304543fb8d0711753c061878f010d711d1e4658f9910651d0e41287470e863eba8d3c7730ede1fdc8d2cfaf10651d5e08f847505d233ec22c814a8ea722ac3ab875310563ebe1768faea08714f44884faf95da114c5e14f7f85da0c2435b8b5d2086433c80f88b50aea030c59b900111360f744544e2598621b6c71288c09e17233c78188329c4b17240878e24968f08cc1684915911618c448a870d168e209a6edcf0b1bb5320e1768287021e311e5e1845919051bfe31885eb0dfe311a7bcc7e3196620ba79bc47511412f7e14a88d517be20da077c0ef12b12f7e08f8f7e96572f7c48ac4731ef1))) (q (q (ReplayFast.packedGroup 6 0xcd413f49598b12161446c495181ee05ba4a5c6f521511a7e05a869e8c0f267c4ca86071345251e1478c528f130a3c3c446d7835a1b5a40ac1a7102924661b18e8491fb13f48c4481d87e220720a0c24102811c8639091b69003200447e4915889a4152481c5f1234103ce0798902920317c48c548ef80a6329a409c05312b920461d18d4a8fbb014c60b449b8936402a3d9c127192d011e16b80468f5314c475847a783ce391a00ac0151f951b3684f8f248c8b191436643339b360cca3a8c05315591d1e3d48d768d3f361c10d4697885e10ec3f9443185da10c220cc2ed08311a0e2358ec68cc7014c4394659a2aa28aa281c70d18b61c52219c053119110c618584198d6e1a7c5ae8c0508a611445ec43fba1be1fba1cac9eb156a0fcc560439382fa05ec6d7438b88de2d0a19ac44700b5088e2238622839305240b44157888a0cd2092c22314dd02563678dec8127172489740698922374a029c06902c60254034812508f6055c0af80530c82356c0498c5d0d0642fc17385f3089635c41708d53072a198a0abc0530126049423d86c11642317415281571112406c443887d19c2139c08a8a1713f9055e092847b0d82024c0298b2118ba0a941a5887510d63c7c43b409380a6147c092847b091610846258641012a336c0ab8587190e33845f786c118ba0e4c17082b1055a3244233838b000a005404986590cc61b648c7834b03910496169809500a601a40928c5d02be21e4434886d104a21d43ab87e8824b31740af8ce1024a112c85f8c8d05ce0e562e08869104a1fa434b8870824b045462e82a5024a20446fa88bc824b31741ca88791f322092034c05300d204941fd82dd17ae218a1fdc0690726014c62e87bd024a025402983f918ba0b4c434886d10f2209443b8475217e0b9c1fd8875183a33ea1fdc51f079a21ba1fccc5d1a5a21da092c0530c8204945c2806905ba214a092c06900a631741c981250f790e4e32391be824b014c62e809505a60e4c7d683f910d2181414481251e0221e21fccc5d0c0a148415284770bc20f948d443958c0a0a9480d8a1723610e4e172805318ba025428f8fad0726209443482e9079a3c4445a439380a6147c3208d3d0602050c6e785f90f4e3574281839480d3014c3208393170a0fe4034809503ce02f43de8053012a079c07287b287f3014c62e87bd00a60e4c28f8c5d00d2028c0b080e3012a079c05e882522ce25621c9c05318ba21a402981e7012a0c1c172847b0a42059213ccab707222622034c0951f5a014e034827900a60e4c46a87dd1072058c3fe87d1023e43ec3fe8d4707f621ea034c41900d20fe4029809502c61f043e183dd0f951066034805302c61ebc13c805300d21f740b187b7023e112c16f87cf21f6377414587bd221a1ee2034cce100a601a404a87ef07f21fb448082d3086201c2034c0e907f21064409806888331064480805305be03a41fc87dd012a20cc8b6811f1a8e01c438582dd0ade23bc4a044199202014c18b83f904f2245408f8ce100e210cc074844b0ea21d3c6a384190e8d245603483f90fba0f7c414406992020fe43ee8053012a223c4158069023e351c87d490187f2014c16f8095115219461ef889a87f319441fc80531007058c3d746518ca20fe440183e50fed194632883f980a60b4c1fc86c108ee456c03843f980a60b7c1fc880302c623341f287ce87f3014c04a82d305be22a4360847707f201c2401c05304f20c5c6ce47dd82c2014a3e2cd75172e18923a9cc731bbd1d0e5cb8f8b0b65014e13c8c8700a50d2e14387e880a7014c1a588d5111a057c67086d58ffa20e4369d08311810d2e1a5827900a60b4c44586d3110e46b404a91ae8da7057c67087eb104e220c08f8869221e20fc1458ddc86970b4c369834b0fd21d0c43c434b85a6025436986d50ea60d2c3fb832b0fc50d2e1a591a70eae46f23a9c27908960b942fb82d3012a1b4c36a848b19c211a43e287530fda1fec21887f28ea71d4c8ad875f0ec62bb441747c584f217dc22580950a1a140c2d986230b6217946da854d13851d4e45f883705da1a5c07885c1197e226a36ac8a90ea61fba369c15f00a50fee3fe919100ce43244284393990e09e2029c279190e014c3f580530ffa0fec1c9847500a6338416987f31d3e1ae45f385cd177510c623a8430872b0f7c1e688908727014c3fd40f1887e1b52029c3fb01e21f441f288cf02ca03c41fd887b02861e143e88279024e31cc17e805307be2272078c2d301e2222c8ad87c481e303c40b2434b919a3dfc41b40f187f609e416986d301e20d2c43a40f185a631cc061839501e21f3c3e587b9208631e482b40f181e20e4a1cac5f708960a74649862b0c4e0ae42848d9308ee45421c9c3e5109503c614880f1061e1ae45f383e507260e5481a88cc8da70b4c3ee87cf22b61b4a3eec27905a61f74670887922b621c23eec143089626440938c7305fa443c029808712a21d1e033917080a717dc7f0844b0d82143422e86231f1a014c65b90fd05a208c46c543fb8ca20fec23d8279089602543e18c9f111e01a43a38e7d0bae1c2c70c86f512ae251c123892c8e8f228408a810f13e10fee04a83fb19c222821fdc3fb0ca302543f743fb85a6025445483f9a2b622aa13cc2d3012a0fe413c87cd0ca20fea36ac471021e0c9466991068ca3) (ReplayFast.packedGroup 6 0xa9c23f809913790a9e153807081e703cc670800105ba04b417880f308f6205c2b1818f05360dbe08a85e304620b1c1008ad081e704b417882dd000242bc0c78e27053618ec17d81671c3631cc09382cd0596078c2dc826504c203cc23f89bd218a026689480990a2e138a079c5b9147e178c5bd85631c9a03cc10d418f825a0a6c17880010c76039417d82dd186e30b433282cd059611ec23f820104c201c40c7884d054f1f944288c671091063e3328115035642840d8412d85ba0bec000812d1e8615746f082a70016363c0f18da7031e1e5446c42a79e5a28320c7c0010c7604b486282dd1e8615746f0847f031e0c5462f418f972a28fc0038a0c825b04b417d883c825b000431d82fb05ba04b474e83d302860bcc15382cd059641ac08a81550a76063c0038235172a125424e85bb0cca08041038e4d06de01120c7c2fb025a0f4c17982a7000218ec16e81430596055429d8b591d660b346be8e9d0176063c2de85630402393431086191b9243da2dec6651e5a086a0c7ce9d018e401c87e823500ae12542dd818f21f22e8229dc08716ea44f42268cb7000e4382096c0010c76039417d82dd05062b641e9814305e605846388b23054e0b340968eb30596108c08e8cf520d608d45ca8071022a2df45e486650782080429d805f006e21cc5078cc521a10f4e000867f190e059a0cbc579118500060cb81610001065e000816305f616f4388829b032e1f9442887b91042213c6ca884c832f065c2de829b00021c44141867100ce1abc41b883507a643ea357c11f0d5e235464488d08d5f0a0c7cb90fa8ce31f343e887b718121f3a0cbc5bd05361c4414187af0ff21fec3f187fd1eee0bbc39181971b8516f600082830fd233840388de71bba21e229dcf5d03550f5e4ab895507e624a20d5c945035628aa113cccb0abe11e450f41bd997a21420cecc4f011104b600985bc81b7067c0ce849d001e08d2000c00101b6274c17d8ba90fea232446388c50bd621cc63989e50b8e1bf45638c051aee2dbc40640db81b60a6c00083d710f20a6c17d883d05361fa416e812d02ba1ef2096c43b1f3e1b9461886af0dc23014318828300ce04b4556813504ae106c0de8671044e31121ebc0db13a60a6c43d40db80020bec16e853b05e6389c0a182a702ba31cc06d88d10f021fec3e78fe907ae0fb403888b5119a39ac1f188a881b70a0c5dd843b1f3e1b9461886db13ca21343e683d700ce04b455688b3128a095c06d8b7714552eee23787f908722f1c71d453b8002274c17d82dd11aa11bc42888d30ffa05742e387d100ce34cc5568ac7128a095c8cb8a2a800300044e9853b17530a6c439400193a60bec141800105362e8e41e8699904a21e443d846f05de1fa481586891bce377439188e100be01b40388be310de21ac43a850d1c5100064e982fb00021f94428884d21322082000c9d300420bec16e8283174600040d9c83510720cf43f1400188de06cc000909b13421fe4465904b17e506ce23787fd11a640a43448bf30b8e1a647eb805f0dca227436d84451b06182c46784e5036616cc2d88be916a6296229dc283182e2312010c8d111aa2eec41b400188de18c484d87f90ef61ddc453843b20522fcc344905905de3114010810b00c214ec2a18c390bde17b409e800097472e8c462828311a21f3441a8ba90ff12e8e1418ba3182f1fd441888c7119230262208f2e97470a0c5d188390fc620dc19ec5eb06792e8e5d188d5177742643fd4ba388de3e9c3708c051eee1ff45d187d080e701e40398129003a08bc1404b4d80e223144688fb70ff1003600b800d000a004c5a649d398ba274a5d4c46f1747019c34449d397ae19fe15382fb86ba33841ae8299053e0a0c17d847f01ca18ec8628ba9215e170443988771bca04ce21c860d0e0a3064243846d22fe04ca17dc299053e21dc14c887317760a6417d8de510f21fa419ecfb916210bee179829906ba0b743208d891eda07840f1867f08fa0bec0ae8de3084217e47768e45162e061419e8ba3081d0bee32082fa8cff1904179814306ba0a7c233815d1bc619fc2908dbb0772274a5ddc299053e21dc5dd829910e6302407282990fd2426443d4bbb85320a7c5dd8877104a2f6643987e9023e21e4634887a97770bd45dd8bd918130a644124bd985320d7414188730fd221e443a902907ce04244358bb7177f0f8443642fb82ba0bea5ddc2dd1c4e2fbc6608daa975323ec1ae4ba388fa317c70a8b9503c2001c05d8a0d097e2d1219ecba3067a00f45a24ba3817628342608b4481bb037456c4b8584623d625aacf1d0b72237a5a6ce2721451a2621d811f0d122fca5a2c2110436078c2b4412f8876047c0978bf296870e9c6de83a896570d346918b44964317041c54aed888e3cc2564c32d184224542e88d2694fb10ec1c54a378dbe28041278a0894630a6c1788023221a3a6488d8f3d097e364a3b2cc090a1a1d92506cc41043527f618b8aac8d9317d466342fb85f6378c33f858b200e3bb436449d3a00e17e4214842108fa274c70b8d391a32044c5d48e2101c2380c70683ae93a710842fc8ba2938700ec05d425984b2274a4decd9b08fe2c7463584aa933f353c2878f1b098e06445388003034a3b522dec1e10b791b266d786c91b112576223890122063d4219ac12705ee111c14d85f7221a)) (q (ReplayFast.packedGroup 6 0x32c21c857f0bd60b8c000883d18a213a43088d851ae515fe06586e90196039443d4543816a11f456443fb961a103a065c2dd03fe0574065418190860f8442540cb819607fc0b1860903022f5c46388c90c62228c23a88310fea230c478800104b201c443984470bee0bc40cb82ef0b961c34324903b0b822b6c56e8be10c51032e0c0860917ae032c41b87fb11aa22a4466904b1e2d032e0ff81630c122f5c0c080010d3e0bc41fd87650e16236c318843b1f3e1b9461886e1180a2d74237811f05de0a5c5f18c0d209219cc80f876f0ee62294458813d027615fc2be85ed0196416467b8aad0a86225c6cb8bf88e171c2c46dc83311b30f84415470b88763e7c3708c0505de2f8c385884a8ecb22ac1f088ce8d3f23bc43d4671906e236c3fd41818d3e07fc05a8f5302c61824338876d1192230c3fa88c7106218c408f818100e211f43808be305de0a5c39188af179a0e0480f8cab018604e48178f84830306042e586ce8ce31a7c0ff86710c121d9446c883711b7235481688cc91b3138c412846f11b621ea3b2c7e30ffa1fdc3fd88e10fe20f9c67b87ec8d3f2f5c30446999eba1cf2338c60917ae19c423e81ff228602d47a9816300021a641788b8515da170476b821b0d3e14e449488d9025a212446487f50eca20c246cc8370ff623543b2884e825b11bc46c86310c921c5460c8f9f087604b2494c32d12291a664398699107919c60ff81630c122f5c038867111e621243fa88c710621734145810f18c919c603886e10ce220dc46a85cb119919c637184f10dc2301447e86311252310c338492983021f8a47ec1810ff923be412846f0fd2236e5f9904b10e91a663f4828b0d312366467882d87ce2272304c60909c621da304c51703fe000418c82e702c6182446a8837118e30a43fd460983fe000418c82e702c6171c30484e317b1182641988390c1220c2406cf45082103262fa8aee818b0314064882c8d933384477461988fe3dca0ffc1ff0d92321c30c47c580ce3f7a364c1ff0002368c36447898c7238723b2c2ef0e170a2c54b46e98002368a364c6c90c32058441246c990ee07fc07286e9159e21d43f487bd10f617ac36446e98292059a364cb2708b22992313c447221909662e6810f159507fe271887909c607fa11bc4fd208107fe30c86c90002096422588fd0f1207fc2878cd11bee38d43ec8ebf0e1634e40d281d883ff186467082590002186402986c911fa203422587891e42058406e81ff0c4e1f1408a807106320b9c2e68765224e08dc46d8f4d1401189e78d8509168907fe47e90b70dd226947198185030607fc5c0837d01760b3c0099127046a17c4313480d8c32334436447d994ee18aa3c4c6190d92096400088fd0a2628e478d86250be2061483385e48d93186467086c88ecb3bcc57986fd849a2842374d0b718551b2603880010d911abe1be8b810d5e0072364c1150bc221dc68387e88d5f0b2c11990788d2b21ec33fc8771f4e1b943f486db13c919c60c087f68c43389c0c281830fb1186629d81668b7b0fa41f6889684b3138c12c453b80020bcc630451785ea0004630425984b220f2271c0012229096616e8258889f1f3c22787d089c317d42268c3284b300046d08258889f1f243d7833d0f9910d67cf83ed08761fda1fecfa70dc21b9460286db1a3a15e44f287f685f70a347c0425985f60ff40b0800110f61d143a488790f7a20943f4863104b2019c5938de5128a21dc3b2808687fb059c1e9c0011b59098e3e487cd0872098a17dc0011e4109b63fc828d1775098e3e787c90f961f347cf90d91789096643d88750c621ef46f38825219a30520cdc849109e3424428418f8bd617147dd8cf2826710ec22088c48133111c23f85d71cfa165c3748a4d013104c6171864700e244d4223847f0bae39f42cb86e90133199470b8fed00822c742b38d7b01fa1b22039c3e307da2292006c46308be0ea410683a680030a0c17d8131053602640008163001a008c072884d04b21704131884910a217ac099400d85ba0bec00080e50132008c12c813102ba0bc414d82630b82063c2e0800d118a20c43fa88c91186360c2e586fc801b11fc14183fb001a3cb47b386a70a3a113c21a806d0fae323c44b400d9c4e31dc23f88171ebe174c58e863b001a0a0c03983d3089e10d402f8e4d04c213840cd826d05960ffc1fe80451701113e41a8c8f106510d621d811f0d1204d42368695114a172c45543d381f2081c89f8e4c80e7389c72980730a39063e038818f17fa0fea131d0af000104c604c8001050619fc0b1906b00e205743f488731bce04c44794259862a0b74000863b001a389c77580990046039417d816318ee30b4332847f18be3854100825905361e8c7af826304c22c741e982a7854e21321e9c29b02c601cc2278e2f100101ce03981aa826310d43728c31021e04c212cc2dd000230b404c847f022a199470a820100e211a40ae82830fd2379c0878d3704b228221b7c8351196172c469418f8fea232446281970f1104b63fb83e70fd903ce020894a81330004096829b031e026423d88170ac6338417882dd06dd0266079812d05e20b7400090af031e18ec14d81671c360b2c2dc80990aba431423f85e316f616ca04cc12d000218ec16e82f10596098413285b9059a078c17d829b109a049c6398e2701ca) (ReplayFast.packedGroup 6 0xbdc0c382f91cb223b409a91b511a504d6318846f05b640ec80485450269055e66f864705a6048c79e822f1e3a055c23e81b30a8a20ac4558f77114d06ce81a864b0b8e234a097c2f103fe0a647e9807300c2191c000848502ce3d546cc81d30c8e06cc810812f066b0ad429581371e7a15c468c90d485f7337c1d585b30a0a364216eccdf229a14141d88b1905b9061e1638e15045e061a17cccdf08fa0eac1d3914f0076118440642f78002337c1788d67000a001c09b82c71c2a061a0e9c6591bf603d42d982410b5e1e542828bb306fa074c61390f505ee108c88585df0cf10bde207840b0bbe117c11882d083a702cc39b8b81045e0b420d9c1d3227223e415d82b504ee06640d941d39eaa3f4c07c80f50166076c0e982411702135c0d9427188fa02cc7d141b39fa611f42ab854b0faa0df40d9426d821a23e20ffc2710e2201840ff826d05162a82171c1f314dd0b76205840f08be12e478c42c5858a3294233412f91f2309c33c410d856a286a085c4390b8e04ba05fce751756289a039c0bf000201cc430815d07da1eea039c7110262191c05f848502ba0184227812702160a6417b910b18e6050c000810d08423cf4760822f057204ec47c809919be01cc0ab413b817a42545ee410d8c8e02fc242815d00c2113c17b810b05323f4c000819b04f606bc039c47d00e5042e05f8b9b017e31cc0ae80610002042c18b813b088a043209dc79f1486399c04b80bd1ada34a40dd410b8c8e02fc242815d00c2113c16e84450216021c09d87c504d90b7617b8fd300021e7c0cd827b98e605740008659017a458c83040bfa28a018400080bf10c21cfc3a0886310461f9c7d385c7051e40a408f86e5021231a436d88671f0e33742ff883b10ae2cac5db917c817f02fc138c2db13f902fe38880be830f3c740ab40bf8c8e01848a28271017e10b47cf86e105e23cf4117842322163f6c2108b651fa600041b7831918ee3b0413d818707fa1d920c3c47d0e6e341447c81871e5509c60308271088a1c4428e846f03fe09b41458ae11cca3e4c3eb868884db09b43fe427185e23f4c8a280610c8e00043cf819b0e2207fc131c65901f232520ffc85110421f94809884c836708c462a82d082af38c465740bf85e2000405f812399be06bc22e845f0246103c68c87ab1636040463141239e763c7436c8dbf05a102fe388800105e20a647e9819b145a3d5432c80f901ea076c0e984d70246309c76681b30a160df40ff840f0f46385c0ab83691afe116c05f8091077e165429b41ff9e762d5463783771a4610047f541b383a6076c26b8f4907f5048e7e9847d0e6e257c7de84090246442c2ef41af99be25920cdc56f08fa28b48a488f71c423f0c70c8e1709560df40a2852b05a104f615a84dd04ed04ee44c83e7119504d62e388a682630b6c556410d8c8e121408585bd04c5042e42583e71081026678e8e2103f1018603083350bee0a6c0308bb90b82111c88687111b620bc4032846f06320b4c1c586310ffa20e4428889d051601b43444065887610dc3f6406180020be403088610fee233c21d82db0c622c84086406180ca0bdc000806101322bb423e83e110b10266000806505f201844338631024e111c17b829b0bee09fc7e989910ba2026429e8859088e050c7c7406180ca04342e08fab02ba018204cc06502ba11bc2e0864900c31c5460c846f00c1019617c8001021a170404c80cb02161fdc03288ce825f18c41c5410b88de14fc16d8fab02161c5484e87fc821b111c5e5410b88de1552065c7e710c240b44334099904620e43f1806585b618c453e4063851629ca030c43517e61eba000c0010262138c43940018002138c04c81ff004621e2000c001013201840318d4f18c2170417380cb0a72019423786310a061922065d11b01310196271800105ba3c8443d406385ba0f4c0008f21036600040ff8099004604c42378061021618c408682f11fa6032c47082ef1a1230343bb877b0ff22d3444c88b3027a04ec21d8bf3188a1b8482c85ef0bda4124097877d027239ac031857d00ca4054453412f887611bc0978689049a09541c540cb80020bc47e982dd013207fc6728f710a2201f47b2831d16ca032c0ed410d8cfe042e16e800103fe02647908023026211bc03088d30ffa46d43c1878517b2171c5f9868905e21b9402f86db1622182c2f484e516ca076c0ec80cb830606140cc86af00261882030c4e305c614ec271883d019607fc04c802300c2145c5d140cb85161fa2030c13100c207fc04c8023118e2124462828d01961c44464810b1b860bbc29d88308217231422087f4819721cc030c0cb03fe0264011851705ba0f4c030884d03362084177885080c307fc04c802305ba0f4c010846f134204d43fc88350eee1dec45388d308760a2c8148bf30d120bbc3188c0d188a0434085806120b204f42f785ed202d04d67d386e518621b6c37184f1087211bc00082fb051a171c47e87fd1a6234cc275860d0c1601c409a8109113a17a4272805f088a06bc7a7827100b5032e0ff80990046145c16e83d30d2a008204cc0cb0002368c04c82e390e604c60b181fe8133032c17184e90262026408a800105c628dc0878da30fd113a606586e910ee21d427483e710d513a606581ff000213a403e8e330afe01c45408b1f177d15fe7f487e889d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1db400d80110016005c77780e50e9a23cc37586bf0e7602e4807877c86d3125c24f80c70a3e02e464f85150efa38f455e433583ca0bcc89d42658f42295a06fc0010cb201da05cc0b904ca128c24f8a8717ae164205cc26501720cd41b48c8701bd0da605c80c7066a0c7c66a8168866b099419a876d0eea0f843ac433584ca112c39a8c7684cb02e45f78a87048242b42ba80c3066a058c643874d0e661cec3c2878105da18c41324335866a1d343b6833d80421d2219ac733067a1db405c90ad066a1cea19ecbef0f090cd6176902b1d7a1c8c33a832f8aea2a1a17cc361129d0bde375828705ae1be205cc0b902de451c0b240dd83ee28aa05cc2f90946000400b81e5092e03742b580b881bb2f5c17c80dd0946000400b81e50642125c05c8ee70ad902e6000800b002e02e417b42f994ae128c000801703ca002c05c82f305ee128c000801703ca2f5c005849f092e064417c829f0a1e267c8648d5085f3002c24f801100fe068449d8011093e0684005807f150e36a43c58e4d0e550bde00080770016125c0c881f885bb261410bc21700ed0a9e5568a6f03e22b0a13dc38316d20e9a135c5eb18ad099675b901e836b0b5c56b407790a6099442a807705d6446203bc26500ee217c4738855054e219c3188ce10fce44c442e407784f6218c42a807710ca0be443381b510b60b743188ebb1f3d06d617c886710aa09ec431826b10a61f9c17b81b510450bde03b886505ba3e7c37586bf0dca30c417b42f990aa09ec431807705ca09ac3a0873f0c820be442d8ff110c20f841f3885910ae0e046b58b3b0cda344c64582cd05fe214a17cc07710ca1d0439f83cf07aa215c430844d0a1a44946b08c0f0506217416b8c0a80ef1cfc17c886100ee4204608917c80ef1d0439f82f910c201dc42e832f10b645f41e7855b1806215a197c8f30dc2219c135832f1046035c6398852865f2fec59e857501862cdc800885707b6216217cc26b0e821cfc1ea83e107ce0be442d885910ae208c2408381089a35ac82f866d20e215d442e8c8b065e2fec7fd886684f7121442a827b054e0cd40e48822866b219c7f188650c7609ac17c814310c21f9c14a830905a6214c63982fd01ae03d4166917d194a313213dc8550c8e0b94684886704f63c4441142f984d60f541f083e710b6216461f885685ef45a4529906910ba04242cb886485bb10ec3f3426585ba099442f426b84d60b7616e8ce10d8d0b7647382d70ea109ee39f827a854f3174429428da04a09f6592814c84f72d7c429426b90be05bc132c02110a5098e14a8ca883ff0b5c46641d38efe1de47888738836709ac13282c6833705ec6dc4189859a097c68541879c722b120abc2031b3d04be30080cb84fe0ab413e406780ce2ae42cf8aba80cf168c2d08abe80c72234177882680c307bc4ea83f314cd008638880210532018a010c06105e2008416f80011caa390c5978b8b1c29018600080cb00ce0574010802300c1032e031829b00ce008416f84851cce290c07c80cb022a0a9c56882610355032e23f8dbd17fd018e6d1802080c3032c411402180ce018c030815d025e008409ad10d088e28c2097c06700c20574338406380c20004432812f00c6213c09a90e90312390c61d803b062e26142d58aad09ba25bc09ec1fb158504d60308063025e000443283171486399c098c0911c0d018e097806100022194178831900c639547218c3b16e216ac312813d109e2be4145828d103d04be0308001025e0a6c42781311876234464788cc82630184033800110ca0bc418b8a431cce03e407a8091035609842b98beb078223341ea88b4825f0184033800110ca0bc40988319109e04bc09a8e4316e21e7c21084231d822be414587fa826b0bc418c8fd30002098c64a819b01f210842118ec111f104c6000897500c7018400088650ff6018c427412f80e204542f08ec280cf0bc403382df025e3d0c6cc82df0002327405e8e670f760f8c42c412f82620a640974131800204c43dd83ed10c104c6033800105be327400080670c760b7c17884851c360b340b38c731732399c8738cbb0356212c1f687b8825f368c033c2f100c212143e7812f00ce386c0b38d9905320bc40938fdb220201843fd87810efe00040988e4715420f8c14788a911a23d448938d4e826301843fd82990f021dfc00088651c8e28ac55083e3045e0ad4128828f115223e44f888d11ea23902033c0610f9e0004432884f02fe1fec0338a2b21d22512097c0610f9e0fb446640739442285410e8a1280c301cc000806100e21f9c4718dfe80e71c44030807111e61b8c2788be711fa173416d900880c3018438880730002218c433833d0fcd048e36180bc80e701cc030864700020bc40978c730262337c09a829902460b740c38d1305ee16b2091c07305320004178871100c211bc32382d3024610b41d88f9f03861b8c5f381b30a7216ca09ac00119be31cc178879f0312062c7218c3b000612440d083b1062e16ac6898186826304d4098413b812e32942998466826b04bc639814302ba0bc4388806100020c5c880813504f6196479e82b9027504d616986471c4204d419a80bd11f104d623786470a7238840d98c210e2a0194819412f85e201cc388806108de191c000848503fe0a640978cdf02ce33940328f9f0dc21b8c6028be702ae) (q (ReplayFast.packedGroup 6 0x14c0228c95013e109c0ad80d700ae0d5c65a81811091027e005842b2186055404f412d8c56336421485f702b6067c1ba80f716fe21cc096884e881709b408982e504162b3415b8409080610062008f468813044c13682e5041619e2201c11304da0b941058679159a06a625f905c8227044c08a412f834e1a62089c113088e04bc13682e50416240c31585f7162e0aca089c12f04da0b9410581a91e663ce450d8b171542286c1178113102a00cc0ed83fd92c225dc46e439383b606820d4c26d05ca082c0d48e21081506a613682e5041606a42dc82b28353127413682e50416159423e838d025e079c00c87a314360adc0cf83930f1e10245708adf06c206a21c9c00b093a3e12158c5d1022904be09782b10b7209b4172820b056728ac63e8aa0856304bc799849d04da0b941058a1b0b760e4c8798f7a835328ec3cc8ade825f09b4172820b025e2c5c1fe8a1b001609b417280191b0e082c1028e21207e1d1c27081a914b60acc158909500a6212442283cf10810ff6005812f162e12dc13682e5040a006476d837d08060b440a183fc881310242238720880704bc58b826d05ca082c1588a1b1c4240fc30d84051e810c760298168825f002c13682e50032014c18e8d8709ae04bc0938168863b09b402984b705ca082c18e8483207e286c15b8b6a863b002c25b85690a5209b400c8edb06fa0b941058205041e0c7450d822f22a6325450d822f22a60adc1f882e503ce119c201843508222b7c8c98948886b2864527896d149224b404584b3123110461298b071346255c54184b501162462205ca2b1542094c563431d801612dc2b4852900323b6c1be8053063a42f41fec05304da05a212ac25513b10fce46482ef1061067e0d3819f0e7909ee13d8993048e262a13dc23904a62632136c00b000245241978077003209b425f8e211a9240fc22385250a4e14ac23e849b11f20e8c701907b074603fc13d426d865e0fcc1368a1b056e0ae45c9426d87e60004136807687e700048a4832f19be408c1f983fb836201c21f9c47d2282388420843d38072044c0808a1a84ab09544df4393977204521c5c00b22063c8a1b7c36f14c208ec4ea436f973e07cc11d897a86d32be4546823b06690cf601088c48677000403b81f322c229ba19acb9f13b50cbe8958053000201dc16f8ac311d6008443a85410a7e23d2190c00100ee19646138acd056a0c7e515825113890c76202848285ff00040fc807683d7392c7678a2a83cb07ac51d41d38016006485d40b98aba01da00cc1e50e963fb405c801905d61e0a00cc019063e0bfc169817702fa0c7420983210c6228bc0e98bf0864302e43c1431d88de0b4c0bb817d090e1bac35f88e9061102e605c83930e7102e6174817d02ee006418f82ff05a60c7405c8782863b10645f6830903a7170414189c88173052418f82ff05a60c74190801902ee05f40e9900d0eb62b34066828301720c2217fc31d0032389c3bf832f0f060bfc3a2432f85ae389c173817b02ee140c23790350a72084a190c019063e0b5c0bd817d0ee20c8439c8daf1c1e1e0a190c46f05d23e941958ec7061604e422c8783085e02e448d86410ec203343aa90950eb50c7e3bf831d84d6006424281e502d109ae0bd817d028618ec16882fd0e8900663b4817702fa002400c811300a62b42132c33b0e5109060bd81771ea6375c03b42138426289c03b41e583ca0b7c12081e504ca0c440bb817904d6275c3c3426b85e20992120c26505e205dc0f28265062205e40ea800100ee129424c831d0a1e15ac120426582ee05e4132826b063e3d8418ec797095212642ef831d0f250c7e000807702f605dc0bc878702fe01ca135c26b03c90c762e38ac684d7014c010876884cb000403b84a9094a05ec0bb8019001212640be856b1c9609047e9829b0bbe29b41248113138909063cb88750a7e2b0a0f2c00100ee05ec0bb8a4281cb273c03b40c7892238aa05cc6b70d7a2d7460c90ab029d006e0108874802f002c332848f08f6112c2694011871a028c2a2856f017a265a005c26b0022006c670800b0046072400590ad0e75002e005801b002233846cd82df02d5002e00b84a300160794008801b08fe2902005c00b002e006c76480bb0172157416e40b98016005c00d8ec90176277403b401b8172039400d816e81731e0419780b90482030c5438575063e031c190863f215a09943c2873b1a3a0bb43918bcd203e1cca05cc497063a128c2b482650172129c3ba87810eb2171c29e85df161d0cbe00d874c863b004485c832f063a006c3b682650e66110406384a3063e125c37785750f023e7c3708c051a3a1e147fa856b016a05ba18ec01108fa031c18e8b2c865f44e4008401b8002004405c831d0016006c1978c9b08fa39a2197c011063a0c8489b80010016128c24b85710322037a072cce10023004405c80e5094e125c2ee8ac684d7128c24f8a871c921642132c0b90ef9039600880b90f490046132826b01ca002c00d801700221e14777873b0eda0cf43a6832f17f5099613580e50172099439987850efa3c0c39d422594de2b141128ab084d709ac000801709460b7c31d833484d709ac899876c84d70394005801b002e00443c28eef01721df421c874d11e61b9436d826a81cb03941b483211dce0c043ac8ce90eda0f843ba40e586d2) (ReplayFast.packedGroup 6 0x157c261819108c2117401d84cd80860ea2256c4ad06c213342774249931e258c12489a28c1b27c45498249158d18261378b508c033f0c2b844f389e632b2204d11b0541002e23e8e79070219b473d837d0812002c7da45f5888e3d02208c5f10bea10dc208866a8037106400d80108833079c44341ff8bd610e47d841e7919e0bac46781e703fe182443a860110661064186460183ce1f2c46782fd18e6035c45885950b022aba0f3c60903ce233c175860d11961804186460d9fc60c32300c6b70d7a301460c860122422332304c2870fed079e4618ce11186182430688cd0fee22ec0298115021e184416a8a08811f079c047479f83ce2e0a1c5c1e721ad01de1c580768277079c09d42c583ce0b122ddc5bb00ed066e0cd807685f7079c17d45438a8601da0d7c1e7035d02fe0f380be81e703cc03b459f8b3e01da006c00d00ed089e11380768f333f9c03b4797941a01da000c00100ed1e4e4a5807684df079c137408183ce02023c7d11f00ed15b62b680768f13079c737412383ce048a3c3c1e721cd1e160f3919e8f0737e403b478183ce23aa3bfc1e722911df60f38b188eeb079c728477383ce34a23b8c1e71f211dbe85a80768edb333403b45378a6e01da294c52900ed04de0f381368ed33b4c03b47659b4a01da3b0cd8f00ed1d6e66080768eb3079c7f546ed83ce1bb2024c1e7009104660f381188eab079c766475183ce3aaa378c1e70de11d360f3905a8e93079c8ae474783ce40123a2c1e7229d1d060f38ce28e7f079c62a473b83ce29c239cceff00ed1cde0f389ee8e6b079c8ac473383ce306a395c1e71a91086610c807689c7138c03b443d83ce10f2394c1e718751c560f38f348e2327d403b470f83ce40f2386c1e720411c2e0f38ba48e0b079c72a46ef83ce3642374c81700ed1b660f3908c8d8f079c65246c3960a01da19cc1e706711abe0f386d88d3f204c03b469b9eea01da34cc1e71acd1a560f38f628933126403b4497892e01da344c1e7174d1a060f38ea08cff079c754467383ce344a2b9c1e70ae519c60f38d6c8ca7079c721464983ce381a323c1e7103518fe6ec80768c7b079c613463983ce2eca310c1e716c1186e0f38b628a67079c2994411882201da2a9c55300ed15462a880768c33079c58d420b841601da106c20d00ed060e0c180768323079c0c8420f841e01da104c20900ed0b8617080768407080c03b4207840e01da05bc0b700ed081610280768403080403b41fd83fa01da0f1c1e300ed062e0f3818a831b079c0c6454d8a9a01da2afc55f00ed15be0f3856e8ae3079c2b8421b843601da10ac21500ed15962b280768ac7158c03b4185830a01da2acc55900ed084610880768ad7079c2b542e583ce0b92056c0ad00ed02c6058807683c3078403b45678ace01da308d0af00ed18260ff80111186182446688870fee22ec4529117193e225a304c6090c1b233c31888bb22621fda2d0c1271f190b6e2d0807683ff0b6c46187cb0fee18243b78773119e183446681ff02be4692307c2d91bb51836225805308f6057c3608b311066225c45280f1190222ea304c011110d0b6e3e580111186057c46587f71e16221a05ac0b500ed0046461816102c6233c3048833119a18c43e5800100ee014c16d8011114a1fdc08f8be51176183466888ca8c1b1fdc22089e50bd60a3c5d6870522da1a6a304c60922ae21d2304c00100ee0e54425817f1455023e6948e3f08fa023a2dfc00100ee103c2df460191e60f8c1f488bb114a417c44b45df800201dc16f80a10bbb0e5473345cb923e07bc498406b80d61c3a128c251157116fe038827184e23bd21cac00105be3272030cdd100c23bd2138c39503f6261a030c061130d09460f88a688263107c21384251d1d02f6000832f004602f206fc317000201dc06f8271143a094409845bd9a723972138c00100ee037c13843218a62102a098c3211475037e19780df000204c2138c1f9184e2712005c00b04e116ee00586188b43002c3c4419b8016066a2a1c00b0a85167e00586ae833b002c0ce457f801625622bec00b12b915b600585be8ad3002c329455d801646022aac00b2185151600591868a83002c31e453f8016341200ac00b002914ee0058c3c8a6f002c75345298016361a28cc00b1ea1145e00587368a2b002c617450b8016335a275c00b0f5113a60058daa89c7002c79144e18016328226ec00b1a3d134e0058d2081a3002c06844b380162f42255c00b2021129e0059064894b002c7ff44a380163e1224fc00b1ff1126e00588de8933002c7af4075801601d224bc00b1d4504a60058128891f002c6ab444f80162e0221bc00b0c7110d60058c4e86fb002c1be441180162c72205c00b09550076005801c8813002c23e8fc888072a9c51281f71571100655c8aa703f6260a1abc00b2371067e0008e6700ed060616d82d51115044e3078285101d03261ac851880af100c064844700ad0326204811304da0b9410590dc80af002c20484bf080600642e880570a4a03242554057822609b4172820b13c2015a096c69d0801015e3408403022609b4172820b159a0adc15c80570d3a450202bc26d081212fc08982e50416081410785391db615a4294840b00ae027e029816e80af014c56682b70b8205a40968cff013e03dc02b409f964631cc5ca40578032))) (q (q (ReplayFast.packedGroup 6 0x2db42d840db8002014c0b480db0442071c01380410ab202e410585390032014c00084e9032e08c463984e3033225440eb41978cc60b4c43c846f0fd214bc80e40db838e009c1058001032e036c150873d1079065e00080410abe009c0cb81c70416014c639809f01ae03dc0db8e4d04c232520dbc84310920f244224197803201042ac822109d2071c1058001048e083c0cb8063036d065e0cb828510720bac54b420f808202e400c8559044213a40e380270b36082c10780530d7208f40cb8837106220e41758edd00b508f600080410032156411084e9111a000402080b90032156411084e90abe14e402982d300c6222c442887f0a0624420dbca45152e06dc51042258dae123202dca4700b62bea110c2ad004d071e01382ad038d0816150850f0549071e10280410b4e08920e2c967047a25aa0d6c3910591068621a907480ef0bf41404027804e082c5154027804e082c032404f838a0a8a013c04f04ca068402080b9095e083c2af862d004e1aac35a80770bc20fc40b88329156d05c61b08ab680ef1814020859b003213b426582b109c5016e52f86d71335009e0b880271301013e02082650342082c0d68a59034e02e4000805b034e1394744804f017200640198e9b093a35dc743807680b7071c15140598172006429b8696809f006402c804f03b6088426f805b0b6a138a110c00f00060ffc08b41c78c3e0ffc2f041a184422af402080b90416135c15980650c3a071c4e3907319fe17841a881a084432af402085a7040a0882246c4af162a1aac35a84ed091a133c1b089708beb22843e383e3079a244a15cc2eb10f5015e075891e8083015c020826584161a3a096c65d04c9015e1568053000205bc36c80570bea197425f8ccf03520adc384815b057234b430e80f701ae04b400d837907a117d6020820b0be91b66029800102d11ae613080da8beb28ac4f8825d158d0106020820500a6000418e8b9b05fa31cc112911d02dd091e4108197107d01965158ac7048e2a4a020c0570032000408a82a50542111c032865d0ace158c2a88e7d0a2a01046a1862280cb015c08a8001054a111c2fa805300ca050c0b445f5822a370458b8e1908fa3cca032c00100ae0454152805300ca05a40b78d2d040a083c07d801b00a6056406b82d108ba118429383d1123a17d2032c00100a605bc02b800105420a9429c805305a601f40b48d2d00c9015e17080568d2f16d471046918b7241ea347d0c113e11a0e1be82d08c8b17fc140426584ca28cc3228ad28c9b2c04523825d1415191612e89f88ba30f841ea889e8867174461044318d6e1ae45ae8c0517ce2fdc7574197832e10c416986970d0610c432287f28863014c439814900a60b4c62e88d708661fd445c82871dc2311a0cbc2e90d1e065c218864d00a610c43fa464d8c9a014c4628c5d1fb9193600c805317a6317446382d3050e0c2435c8be71786116422980530c9a1d9c3b5804711911a3e2188662832f10c4029887300a610c43fa8c5d00a60b4c46481970d1510c6218864585d21912218c69105a610c2322c2d30876047c1438db6875f43c41d746138db23db21a5c34b10d114a6322873e827f130c3cf40a7827e006c0af80a7119214a41c08c23105914a600d83d5116d029e09f801b02be057405388850f42057c442801b0702308c1f7c3e710f9029e053813f02ba05dc1f7801b0c261b8435b82eb08de0f9c80e87ed1f3e38ec81c86970a861fe21f7c15f110a0bac55882fd10e5029e0af815d014e231c46a888b07de11a423e8e4f117d0fbe053813f11aa006c2bc83ef016a2b144e886ee87df029c09f801b02ee0fbc46a857915890fbe2ca89d116fa335466183530f3e14a2053c15f014e1ce409f83a7803616542bd8ac4814f04fc371848101d20e3487883a70c761e945378989156e07cc014808b1dce2b0c05383830d2a1a64395868f13e22b1c71883ee874f0e9c16a8aac874f05741d388848f4b1d146e38c24874f12040ae813f0c2243c43d286ef1b8e124424984bd165a163c1d347a58036307c3d0c3d511011b8e30884810d8e43c45a1451787560ea426183830ad50f4628b88af07a2225228bc3e707aa22421d3c067003504fe09f83a70abe02d407d84cd074e145a35ec515208913360e785b2874f1af42ad83a721e20eaa1d3d0f10d7a156c09f84cd090236cc1d383830e8a3f340c88491097a166485246bd82ba04fc35e8c7310f11af609f8c7305ca21a4335c2d915590196439806510f23e7c237852f8dc62f9c81a887a8a5b0b6443c44cd807600d407d413f819e13342af8137027e120433544cd827e11f426684810a5a03d41d582dd0c421ac43398f7c8a5b057417244cd827e11f438886b11bf6145a09fc13f099a145e3568710899b04fc26680070a2e063425e85b28a2f130c0c6855e899b04fc06780d302ee007428b80430e220d5e32983aa827f033c0698177099a04fc00e804306ad04fe0bb84cd027e16b427c84bd0a5a0e0c205846308c2033c069800703220564297413f899a1e54266813f05f6061406b81770b320564274452f8b3e07f45a3452d8f3213be87883a6827f033c069852f0a5a04fa266c0d309de033c2af854b233a156c35e813f073a133235ec0cf0abe152c8ce855b0cd70e94266c15d05ca277209fc13f02ee007428b84cc89df) (ReplayFast.packedGroup 6 0xbc446a40958a3e01d40de805b03260d341a4813b02620cd42f58ce101ce15d47b4871d0e3e13c404a8837105620bc6f68828812b33841878094866b147c03a81bd00b604ec46881310653229c23a88350ef61ddc3fc80478c620b5c023843120d10c3e08f84410839015e02b8920826301d4183847907021e640b2405b81ce15d4642845b03260d346708cd10c0a0d5409d8075060e147c2cd8131221e143c88d8305078a08046de805a826304c441c87fd0da62352098c131106e1fec45f889b01e222a2098c3070c622ac43cd8305057e0a0c09842f190723e64469427f8306086a0c9c3bf08b6064c245422985ae1a2a107c20f1069064e2218449077e116c64283c3167201d428f81bd1562071c0c941bd85d20bac41c419385ce064a04ac7fd0fc61fec3fc87ed0fe61fbc867809483271d0c55b857522ca0c3435b90cf186a23020adc1bd108d04ee65180e7083e1d3454a407580ea01de651841f00ee0efc23086c70d3d01de23d815102762a5203ac15f0a3e01d46688ce10326056c0ac807705e22ac4175827e82b7064c03a8c8508b6117c6708cd102be147c1e08b35077e15d4213815b05ce08a4178c7af0fa2397c3e34229845209fe3fe88ab118246441fb889c845318c433a87250d7e0b5c74f419380ea321422d8ce119a2057c3e787fb117e22a40c98b35222e226a0c9ccd11152057c3e7865100ef321422d8ce119a235ac286834d1b6a3c1c339875b136101d6178830f038e147c469815f0ff21f3443b8c73012e030c17e812705d60c1c0ee817b061a1adc3598c05045233c40c985e9083609fc03b8bdb055608bc44c851100e90c3e178851f02be0c3c3d7826384c61f42187c2f10a3e0c3c1448ca910f50c3e28f81270652110c0e38ca90ffa11042e382d70e0e0c3c2f4841b0d7632dc618919117690ca619481c71952251c3fe43299182098c3f942f18a3e014c46888d50bd60bac3fd829508820c345a786b70b8230140a1887921fe0bf431782cb045e387c2e488be8417082c3f142b1a2d622aa12ec0ed134e26e412e89aa81df03b407742659282099449542738702155c24f426583ee24e20f3c0531cea02fc869803d196106ee29584b70ae1039e1e183c1083e2cfa06dc5670755009601284ac8133191c357870521e200d404c816d0196036c82380e70c0a069c4f582650716166c287838d0375039e323870521e202640b680cb01b6449c82380e70476079c30281a7151a2a24132838b0b36143c1c683651515079e06580db224e1abc01a893481b7032c0b690f10c8e4504172832f02da43c43238ec508be0ac4223809901ce0a0c3578035000a1d14382850f03b2443430d80db06d106ee4f4892506ca279a06dc283038615cc2d580db10e9032e04c80e705061d14323865d0376032c363836881970b7c0b685cf0bae197c32e80990e8a1c1432384c702ee186c15a80cb18ba0cd40e181990816285c3ae85b300ce079a0ddc65f0cae197404c80e70e8a191c0dd82b708cd06ee14183690576119a0b6c09901ce0a0c3a286af0c8e05b478e85e11e760b94139870d03760c841788f3c864321dc164c28f0fd109ce1418005233a0da20b6c09901ce0a0c3a286470cba05b41b482c905be1c820b6c65f0cae197407382830d5e1c140298647098e05dc2dc861b056e0ab451f87370d4e108c1d884671fb6070c205853f070e16cc400409981ce1d143828647098e05dc29c816d06de02642dc861b055a09cc0e1819908160c84172865f01121d742d5806708310c860b684c70a72039c323874506de186c878870500a60b7c0108f1d20ba4504313878085931abc00282b505060abc79e919d0e6e3812151c5ab03e721d462e801a813314e407382830e8a191c1b785b90c360ab41d880cb01321cdc51f40cb8c8e131c35780e70506186c382803503b243c430a850f0196049c0f9905d22820cbc17241f385be0c720b6c2b501ce0a0c3d340e782da0b940738ac30e8a26240f98a6f0546195c32f86c708cd05b618b8aa081cf197415182b10e1e0e2c2db90f102da31b426386470d221abc01a800500061d1409b82d100a60c4c07382fd054a1e9a0b6c2a30cba0ac438785b7071631b4250849d098e191c878869104ca1abc01a800500061d1438280530a1e0b242d885991a5a039e0b680e701f50b2618b87a68563191c87882650cba1c14029845d05ca0c4c158870d0e5e120c16886270c350ac632390f104ca117432e86af000a1c1423e91270bc20b4428785730b61099632e82650ade1dfc8a0903e854743c43a2845f08c60a8c32e870f07520e2a151c2a305761d1418b8af88547050c18e428189a20c82132c65d1e761caa123c1cb21d508f64948433214e146210bc497042d0886110864b0b463e72110c6f90e2d083e337820b906e098c41c408f811e434a0e3c289050e1fe20e2c81507f906de36383ac832f0aec294412584f60712081c0270032045468c8d39056a0404202876d0039036e06d8a9b151a08ec4f540db81b6040c11d89ed0b3a27a2081ca990b3a2a7206dca8f0b3a2a2a020c1251375009e029800102d2010405c854d004e036c2dc80190ab2088471184e3035201640e3855f0416006422385b900a61d4c0cb8b950026001c081855509be0d4c84980f71c9a075c0db4197888e00642d081270d7a)) (q (ReplayFast.packedGroup 6 0x86a00ac45d13bd00260048cd1005a1f340168025002a002401c87bf128e43ea01cc02d00121b243e7402d804a1b240b1888b007200b400a807702c6009404a888303ce02dc665887c816f047c2e28473029211040318195031e3bf41ad8fc0812b00b403b8015023e058c31880250e96002c8dd407782c600948d6403999a200940b18888805b00240f387d1004a079c0b1888c804b079c66886c9004a01dc09840258072057c01c80150d9233440f3802511a218c401682d90ef211e40298095023e0bb414b87db029622cc2ba81390016332c252900104e61ac407a8e74804b1b2466881e7002a009403bc15f007300b400a800903ce334436487cd0f9e1f4414a82d918f500b60f3800919a21b2401680150f9a098c3e7402d83ce3344364815f026200540f38cd10d92057c04a811f0abe11e405a8cc3005a23442bb88b2805b079c00a8cd10d92057c012cf03012900560f38cd10d9200543f580250ff61fe43fe815f1eb6082a012c0090f5d00564018009844e03a403b80390d92038c0b0805319a203646658293028600542ab8c73001200946708344804b014c6eb847907521d1c23082cf147e08ac6e8401599a2038c0b080d9199631cc0d680e90f0e020438c8cd101c605840f380d9199631cc0d6803908f2155c0748009232a005427c81430f1209cc40880811b7a069c1c6859b0e8e38fc05b8025124a24f44a1893f005a12b2012c1a7071a03b44db89b5004a26ca05bcb53016e03b44dd40b7924224c410f892e8073014c00480e908f209f427780be801303a423c8053000a02dc004827d0466064c1d6400980a603a466886c901c6332c05b827501b20a4c0a18009000a11e42ab813701de00e401d803d073a3afc2518d1504ba07a60f4892a81df03bc2e54275800a02046978035026e375a0d6c0e90552021c0dc8274816f014c2af80b703590a4e074897f010241f213ec3850d8e08ca13ac9af01da24da06cc0d9044f2cc40f38443044d02de05b827e84d308bc15240d980a603a407180d90ce205440ac8ce108f2332c6b2846117d60b1416640d981c6054406c80e920ed08ce16e8741042508ae29687ac81b3338407180d901d211e41158009046600f42524233870211e40298cc3075204dc19886b11bad08ae1c084790ce2332c6b240e381d211e40718381199608cc0008b3119c2107c59c8f09045508ce0748164845719c46b2422985de160413e8676841f0b7434a8dd681c703a406280e31375079e0f38b3108422ebc69e816483cf058c7e2805308f21b0467081e70cd61b247ca41e78e221ac436141bb98ba20f20d6c1ad19a21b2400081ba83bb213c16b883e83770aac0298ce1022a26720d6c6ad035a157c1d5880b0b6506b6356877506ad056e3e987b080ef11e43638b4300ee02440ad4193812211e43638b4302b700f48ca40778d8e11e41d6813716621124221908480eb016403b8161005e056c6688193069a1efc03a887e8327016403b815b190a116c225817b0e920efc0aa842b09ba14dc28085b282b701640b08ce1005e04542f087ad142e284209dc97d01d626ba02cc05902ca0e040008b31083e1d2202cc16500b2014c00086c70e92107c1aa8ca313960f0429890d30b6615c402dc4c31ccd0166029816500021b1c8698ce10e92107c1aa834d1946272c5cb805b078215cc0028e3f00b21abc2df407587be21f202dc51f0f16039a02cc1bb03cd015e0778056805f01d402c802f060e059202cc19300b6025c23c83810ed204dc661402f82b601640ee8ce1172e03a40c9851f00b605ec07b813b005e321427a845b08be06b4100878b09c60ef42138115008a03441198106835b05ec09d8b97032601d428f85af0aea0e3c45588a90fde08a4415413b80a602e434f85690b5d00be5cb819300ea147c1d981bd005e08041c7813b114e0a24158402f956e166c5158945131200bc25a83630359056e02d80970c910166670805881e7113c24f405980b6025c02c8673026e16a202cc059040216ca02cc059032601d402d809702f603cc029821b0c7e0c1c28f80f702b6321429b85b108ba117c31183bb085644b40d4804502523a920adc0f70c7e06f4061820f0506076c0ad829305221fe2107c90b061a2f0404a415b909a1f9414a815a81e7016c28f8075037a12242d883b91bfa2ac202cc1dd0326016c02986f501e6016410d84431f1503ce37a809700a604dc73a405983ba1bd402d81930a3e01d40de805302f603cc3c9863f043600dc2ac8f8b08ee2e74642820f076e118c230830700a60164711842b17d63a9413a826903ae25dc4f9420f8ab2127c09c820f11a20ca4469420f84163c4446a889b06be1fea0eec05b01aa064c04b8075060e05ec6a6919d01ee3534224851f00a63c1c37984bb095613dc0ee804304361e2c86541dd8b3e3844182419380b601d418380f502c904ee45f91c111790256107883880b7016c09d80950d8e01d418383c10c72147c0de85730136060459a805312fe2a8c3e782c31bfa03ec082847706823ecc552409583ba01d409d805b0d8e0f0459a83bf083e109431c80950a3e06f42ba863105b2442204ac51f037a15d4029883911aa0b6404a88d319a2338419f88c1186a2a9204ac51f06161adc359822b0fa21ff440c805f01f5016e09d80750a3e06f402d80950263) (ReplayFast.packedGroup 6 0xb7c1218313062e0cbc169801900b6130c0cf84e921b6042c43d4023804601cc00088f902ce0c4c0398023024a04d4000838b038638842b7826f02ba006426181910d2a43c41be84e9156205fc71883fa82ff001c22f82d1046a0084184413580020b7c2ef80b7041e130c09a8aad03de05fc12689d48387008c00081c305be09720e1c02300e600042b78281062e23e40cfc6530132353a0c7c8a301461f220bfc1ef14c504960398167062e265402d8001024a059c0c88007062e067c0bf80991a9e0b7c1c5902300a601cc0c7860703860cf411a41c384aa1bdc11d898c831f016c000812502ce0644003819f05be0e2c81180730386063c11a895a831f059c18b800100b6026409282df0ae243c4811831300a60ec413b840f056e120c5b4416782ce000209ac315031e0a6409a8007172a0b1a0cfc0010ca6016a0bfc001065e059e011817e824b130c02dc02300e623e4000402380e600042958167033e008c2b884c300b60c5c15a812504f625a202dc05b0001008e16f802305e60c640398001052e0d742ee429791f6067e2958001097e15c432a872f00460bcc0ae81610632067c1ca818f0532001c70d904e833f1cbc0cf41678a5600040b38571098601cc185852b0002059c2b884bf098601cc11641678046000416f82f30bbe395c23f87848047059c0114243852e22a20b3c2c5013639b2011c1670a56090c00089f7004615c2121c4c300e60004121830b862e399a121c4bf09860004116c10d1ccd040636e81010485067e039819e831f064400041358002385409a869882ff01cc4ee4135816e00047188043007e018403840bd88ea231a039cdc71b7a00045218dc7004e18f418b8073056a1cbc4e44073862e009c31e8dc70cf20cbc01380bd071618f40c78f3b097e149c2928bf5102241ec22f807306260b42039c027017a0e2c869863d097e0cbc3aa818f1e7614945fa881120f6117c81f84470b820c5c6e3822d046a04d42fb862b00e605fc6e38a73004d05fe293805306160c441688235053205fa185c053153e2a147118b950a1e05fa039c28300a618f43aa80730cf22b345ca817f80422122039c6f102fe0c4c74b80728613014c1f942f18d8e09f41d742ed8e0601fa0c6c4c3007e0632162c00100a6399c000816321a50a5e05187ce85272ccc5858572826f014c23d8eca81370024000805302c6434c04d8293026e399a149c16300120004869809b0526014c7338001060e014c14b88831aaa0d741ca843d04e20ac629584c30ae10a5e3b880008527002402980b705ba130c09b829308ee1b045ce4293816e000418388831aaa0d7421e8060826f0004382877106b9026e1498053063205840b1800900020a5c02c809d0a5604dc04d8f2105860ac42b88609096e16c2158c47b08cd0a5e0b180090002434c02989dc8527058c004800121a6014c0b082dd00b216bc3ca85311e421662146c52b02f90a06000825d84ba290a13ec137000a41ba13ac4bf07461a4209ecaad027a2622139cce1089600245a0850d069a2fa438d8c491aaa29ac01242639dda34f2115c2ef045509761538dc713b908ce52186ef13b908ae78986e11c76114c2288d108073199c01c8664844f02448ce421b8012434a08dc32d1842046c60985d30706102a03bcce100ed085e67080948423254463940d981b222420c4c63b0311018e0de80628417422c05b41f98eea00020f3c2470e7506b607a8b12832b05ec140419383f208520c7c70b004d05f68ce8000829705f42dc840a81e318d45de8bcf0966356c2f9868681df158c2b640e38af6006a04ac09500ee011c0048c8701c603bc4548e5f114103be004804700ee038c04a8c8701de226c72f889281df0f7c023409580ee011c004809501c71fbc1ef87ec812b01dc0238009012a17ac220829501c6228417585c9169d038e023807707be3c3444940b793ba084204ac8a707be226203bc077016e025431888ad22621fc205bc0530012011c04a830701d205941758f3f05fa0f344364095993e011c00488a900ee0f3445a4077808e03a418381650d82116c59a802f08be117402981590599011e0238077190e1f3c3188ce10f8e44c43d7404780ee011c6438ce1117e0c1c0af88370ff600244548095005e112c245866f00a6385400a830504be3674078889a808f057c6708631008e1f8c898882e808f18c418380770896057c245845b012a19b473d802f0cde06f40048053008e1fbc398860f1c2a00541828231045e138c10b404780ee057c670844b091611a433781bd21061d8c3af8046812b19bc0af81bd190e33840048095016e038c31880ed113e224445683250e862ada076c0cd0b020a32071c8a9116a0f1c44d40b7812a19bc0af81bd0896321c670800900a614346ce8283016e038c3fd88b5117e03342c0814d0d4630c48b440e3860e18c416c8ae7061238248018430816f143460185b10a9a166426d8edf140d02560af8c8719c21f8c4178e5f106d01de03b80b70129036619288ac816f3384004815f0fc620ac41a882f0bd6371204ac0090f861f342f5871280ef01dc78185eb05da19bc0048ce10fde1fcc0e38c751216327c3f6407785da002445387770ef633843fc88bd08e201dc44c8c9f008e234203bc7f919c222f400480f1114d00e631b84e0805b10dc33440259cea)))) (q (q (q (ReplayFast.packedGroup 6 0x464005c0270286006423e800b139a1e3a09bc125003201fc44383e110fe08f41f7412580a6221203fc07f022a27c208cc3db10fd01fe50b831d022a014c0b7807f021e3f5c45c8871050e0b4c175902715422ac4848825f014e1a3a03fc0530fea1fcc47986eb0d7e1ff450b82d31d3d005e029829d00fe2dec00b407f853a01fa040cee702c9000e643800280c3025436a405b91aa025444540038006014c733801100c20fc4001800900a602dc1098347071640fc02d40618006002400c805300c20e2c13780810982102c29580b719c20d1a040c00900c20e2c0018053010202dc02d8ce1207d016e09280091dc60464029823f0dba08d412f805a824b00243aa40818012018400a852b0ae212fc7718883012a2302030c00300a600b601282130023024432440038896000c0088729005900462878a790896143c3b880810c4643c4004801900a61df40c886ef0a2a001c00890e3024a14ac03087c71142028c1244125824a0b72040c7710012014c39686af098e1d142b88005233a0b72008c00900a60042016c70523061892008c1e701f6004416e86730b5d004626186530ae2143c8bd400399c200440008053022a000c016823280e3178422587d8805b00440008191000a1bbc878807100a600b40048021010204dc0b1402d802200040c586ef02c2058c23d82f10059058e008800103220014396817c82c300440008191000a1bbc878807100a60206000828d04e100b623d835d0022000400c805300421994016818f089608da016c05308f600b2001c00100a6399c001800100a62022001c00302c6000402980bf004a084c00290d308f22ffc035c72d2339000e08a816102c600040298081017e00940fb8665000600c401e90d308f232c47468c850fbe01ac125907c81030044010800908f200040298a43000214ac616856a805714ac2b540118002089c3b881150056121404d801103f2014c11384c70986199425e800121e21dc4249849102c601c415990d31962332c2c7808105310ace00082270ee201c402984c7098643c41384299940a1f7c1eb881d0b9a172448441f980a6089c26384c3000243c43b884950926006428581f900e210f41384227844e008426084790002014c52186c71685089e249800100a60a641138a26853300040298e7484b72b9412d8a00852f371c87685b282eb1a340ba40a993362bf457b8a7f0052022c0ba839701510a4e3308b68851f155c2744281850225341b38af485030d8c17c427f8ba6176c205427b83f6247a132c115184216f20fbcac1145207dc55542558cc60b4c434887908de1fa415c9026815b03d405680b10a89093621d84390ff1046e222811b065a13dc829420f84aa286c1268027041d095625c87090565093633c84b9004e2b34384865f0dd1088e181822284872364418423b838e222414787ea815700a425883970155088e0938644841f0ad45c7819283d734648ce41d3816209fa08bc03f1552088c08b41af808e1f420cbc2e5041e06bc0e98317159a07ac15e832f022a11f40cb420f835e074c1728317056a28740c98b8f063d04360d782e5062e04341728317035e074c5368a1d04a628aa0f7c23b152106be0d7898903a60b9418b833b158506be1728313065e43c404c81d300321dd437784910926125425e850b03de083c112847d035e2cb421080890b1e019a112c0710b9a172446841af88fa06ba107c01b122e2f5423e8421035d07be04c8ac683a70b940e1c31704d9069631d8197855e0ad40cb401788f6112c0298237002e173c16d418f9c0a178c4fb8dcc82ff221c8d5887e82cf440c205415d966619f4292843481db0bbc076411d8b6626b42d7407f8bee112c3154051806a021c03f844900a103c621a867a81b335bc168406b999600240008053016600c41328ce106ba14740358e65080500ae5ea85ff0bf2000402982f51e4e00ac298919d0526004c3ce402b80a60bd43208bd50bfe17e46f5401597ae35a467081631a5a0574225848b08ba356c2c680d908b619b4234802b1662321c32785c10be6014c62e81a502ce0a0c30e82a119ee0cfc0bf91270f22005472c80fb077610ac08e887501e234dc45f8883114220bc16b875682ff0094109919b03ad059e64380d91e2a417408a80531e9d0576320802b190e03646ad8593018e1792089c6cb076903c61c787ee81b31b9c6ac801900a603640e684fd0a12150407885310a4a084a078c0191ab2036428484d30dce07343ee802b0896014c24786d116620afc327821281b303646ac802b0be6112c3208d5b16e62f5c62e8493092a074a06cc5f30056356428384fb0032129c269854109d6144c22587dd1996193c029821302ba0b72015cbd71a5a059462e8d2d1a4a160c225801901e2059c004851f0b3617cc30280530916338408a817f002a044c0d3911b0a1e413473b85711b7a08040c789a901f6013c535807d0056036452e8a3d044a2ba206cd17722ca033406c418f81ee4142089cc5d1a5a0a840898d6113e6463475a908682ff112c6468d250b06161c00c80f1029606a42048f1482cf059c2258c5d003203c443c416797ae317416b886882bb3dbc4058d58826b0c1c8a541258a6216aa085c829113a2fec44a4073a1120dd202dce151909008e1f083ed0f85008600081250046059c029818f0042) (ReplayFast.packedGroup 6 0x46008807e804f18e42d64021801604f200fc11f012500761f283e31185006e30f82aa80170084000800b0152006c00f8209004e00c4074801d00de08ec5718949008229ea005c02905fa006c010800100161c84550400b804200a4000800a8037008401480010036013c152800b8602002a027c01b00520564029401b8042007c013800101520a9415581cd0035007e0148021000201740278109005200840008031003208ec55082a50556007c347825f056e02b2027c02900420004027805d9a5a002a00dc5b30035014e6398028803700a45cd8031003a00840138001055608240c18aa90036019c2ca80d701f501060208994809f00840008031003a08ec55082ab034e27c44a2811507e2007c10480b5171e0194515862d23262ada00fc01d006200844a2806f14de009c0748193131206fc0e6808b003e296455e80a50d0a05ca020c08b003e05d2014c6d9004300840298169009e0104014802105ca18ec01880190286346408a8333216208ec02e82a518e6035c70580d280bb01bc57c899514f61a540f2404f8042013c15682b7008200a4172863b006201bc00c808f11f22ac41498cf902da130c002800702ba27dc705805d00c5023e02080d2809f010401082e501a619743064041809e01043a2860d00420104014803b0dda1bbc24a8755055a08d43a98c5d00c62ac2020c0410141013e014863c808300a40108b7900420b9432e8dc7006201bc09682ad0c9a03d4020402980420b9431d8029009e371c047812d056e2e4a047c029009e00841728031016618ec07f8b92809f00a401082e50c7630943a280a0805302ac018802105ca43c460f801d0032034c065816d0ac2153c34a860d055a067407d80a71d69008616f8029065e008406f829701a500a602780991b8e027c2ab854b011e0c5c01481670229023e04f80990aae013c0188dc7016601bc18983170052023c5c780ff01b1027e0e180998142013c3a28b7105f60432027c0d300de23e40b6809921e21a54027403180de00c404f800111f205b4069809921e21a54010804fa1de0fea019c4d90c0500c604f80010e6a2e34869831705be00a43a28123026e08945634029814219e456683a504e9007600e804f0052262200ec033005201bc00c8001003a2654018896d05fe094c11c8021134629d432e82b71c4606a42be826c80630074000803502d900760008031003a1d140f38ac701f21d048698d1906720b7c112401d803a0284000401d80660074047c3d30cf1007601080010066006425f865d04da152c00e80f9011e1dcc2328fa10afa38fa019c31700650286037807f824229ba019c04f006600a405080fd00fe1e4412482ad01520aaa03fc029006601fc07e80a1055a266c0378979054209844b940ab80de02aa07ec06f020500ce037803301fa028415581038002091c47c40fd862e013e07c809e806701bc027803300020a7c87588f904ca18f2019c04f0066040c5c68d39022a002c07e84470be6188c215836d02c1040e014804f01420a842fb906d1df225b48449123001e045a050c06f039602aa027c04f053e0282055c8f90155028600580a906020c72027c791006601bc00c804f00020c4414d88f91b8218f405080ff022a16f448a87010d05013e30f86170f2200cc03782a1009e0bb418e80f911f2040c111800a8143101c08a401d803a2b340b38e22805300a4050806f11f200a4050806f0157009c10a4029814200d4844816d004e055c79686ad02fa022c0c580e90156148c01440ab81d2022c5849179160500a65638ab701561734014418b814200d40b68001013d05f60378a6e82af01bc53780a1038200d40b68a59043e26ec10e8157156105b634c80d282af0004029815901ee05aa097c1cb234504860f68a2a81a701bc56182e3131101be0ab82e102ae07f415a868f02ae000406982af01521784013820300a6101c202816d02de01bc1528c7301ae0eac090406f82ae000406982af015205b469c8d77056a07f4029820f00de08441c9827680df055c1578001015207f410780d30bc20ffc20383f1004e080c390812f14763bdc0378ade82db055c36c40298052077c37d80a482c7140430e905d1d1d01ae002806a82af034c0b1815705c9058e32f81a482af055c6de815702fa05b418b82d3056a062c0c7809902c6089450881ef1e51063e18b816d056a2b320c5c15704da0ad40cf8acc82cf00640b3416d862e055c010852b0032062c136816d0aae04540b3c901088e059a0c5c15702fb198432e8c2c82db05b40ab8695062e1784116416d82ae008423e82bd0a561cfa0b1c15700420264877906e82af0c5c069809902ae006416f82b5055e0aec5668115032e240420284470bb2440c29d415781a605b432c80d305be3cec0ab416183a2021209bc00116e243b48af40d381a607f409b861903d504de15a860c824b1204178411982d2029c0b740d3856a0192067c531033902a685f800a80ff263c4b6824512c50076566905d0cf1002e005811900fe0c7400c805306660b94013812502de05640aa80e901ea033c06982550d9a0ad41178193003a010c1c791730151049618e801900fe0ccc6398254801701fc18e801900a611f476c82e5004e027c2a180b50016330c1e8801a8233014c0b7807f063a0064092833305ca009c09b8c0310fa)) (q (ReplayFast.packedGroup 6 0xecc3bb877911a60bac1e488a7037206b48599031121a17bc2f688d10c5e18cc43b855b023631fc0a182fd117a17047028069041e1b7c2798599022228fc525831a83731de4237846b11a2046c45e41ad8e463064462824d090d01de46283cf014501960ce8835035a01dc0328185842e234a03bc19d00ee234c0c28876835b057c46583d90f99044e06680ed1f8e343c22a86a5082e044a03ccb4119c201e407b8f8880f311241a6807906ee010c01e8331066e116c23d8d6b1cfe00920cec0011111061603286c108ba32620c0c38102df35ac051415b8c7604f2096c73d02f9043600080150ff204340e38c5d054a338445e8115021e04b2086c01505ae0b540ef88d080cb019420a815b021a21ca0adccb900cb01947ca412598ba0266000886880cb3174092810d02de02641fc8289002a019204ccd3d000217fc00a809902b60aa40dc8087126d026600083010322024410481850bfe17f400a8099054a3c6a04cc3010322024410481851b9e10a463885fd002a02ac0a18641013214147168f7b161a04140128ee3035a06c4441416f9a7a17fc43941259a5a36ec09283010322082404880f50ab21d6c08e8024824b0c040c88b331b76024406b80c6821b04340518c5d07ce21d2086c10d060206946e7858b200e098a086c0a3079e0c043498b9b10dd042e5cd887682030b5c81340a381463f3a072c2f7203902ce18685c30f35028e05180b301ca057c0f3822481cb00043f680b302ca028c08680e9008e225c0e48899190e089200bc01702f902ce051810d0cde22540dd81811132225c2bc80b30216224c1f0888f05aa08942eb80e481670004086818102de21ac63980d70165028e086819d0146225c080889505d6115c700841308a2425a080c10d033a028c44b81010f82057c1958828820304340ce80e903ce08a2051c10d024a2a54023800901d2223c86980a302010676435810d033a22540fe8897008e08ac17580de8457043417e8229921e20a20fec10d1c1e226a0cec10d033a226a0f3c10d03ce085c44b41e78c761fb423d81c91132112c3d9886a8393372c08641bb8fda372c0dd88968303049444d81bb113222540c08225113a0676175846f204e1fb2092c1bb112a1d3c44c819d17a6223c8488893085e1d3c0c0889d07920bac44881250172079c2d741bb8c0a06ec0a48fd1039106ee0fe886b105232e40dd889a83fb225444e82eb13c507260e48899112a2274414822b0f8107260fe822900020724414422981ae31cc43541fd912a226444881bb113606741e4888e83bb033411441bb837622547e88edd113906ee67087ed128e224a0c5c00102dd05f6000817d03160724410418b907a00040c581bb10a205f44248c7302de035c07a88450792210c08c80b7004a1c540fe85671096213c0ee8e0e8317000441f417d846a062c42180090472213411b885102fa332c7328abc846f1f940008239109a062c4218009046d08e60c58cd1108508de4258dcb107d062e11a847b0d8221041c68ce1108e062c8894235800220fc0dd8851042e0004425883f109e214416b8e0e83d30004445410d800221f204fc09f021905ce0b9836703d1077600081dc84670004225818101d2057c6518ce1045e285a0e0c1bf0382188a097d089025e1f62117c04700c3018446a422d80021efc16b87ce844f0004074816e844b000443e82d7113505ae000816a8447096c12786fc82d300040b44181800234b400a8168824b0b5484b40cf80020602065c0ad16ce4002059c3d1112e22c41e788c280d7017406c806b08fa0bc2035c0d9024a01ac35740919b9e0c0406780aa8003088c0658223000202cc048919d09261bba059c0b31b8e088e00080dd8152028406e8ac283a719fc010415d8c820572005c00b03a507a600581e8843f002c7ea421d801641f210cc00b046500e60058038842b002c139404980160122109c00b11fd083e0058df08417002c20842098016184a101c00b0d3507f600586c283f3002c20041f7801609020c4c00b031106ce00581b283df002c2dd40bf801602fa0f6c00b0b3d07ae005879683cf002c2bf41e580162f220efc00b0f05070e00589dc8383002c3b241bf80161d820dac00b1e9d06be005820a8353002c10c41a780160b720d2c00b1b11067e005907e804b002c012419d801630020cbc00b1fe506460058e26831f002c759418b80163daa0bec00b146905d60058e6082e7002c731416d8016385205bc00b016d059e0058c5e82c3002c333415780162a9209ec00b0cd104de0058af0826b002c109412d801627ea091c00b0599048600582ca822f002c56a410d80162952084c00b059d040e00582c68203002c4cc40ff80162b5a07ec00b1381037e0058ae68197002c00080cb0d320014146825c81b3002c12e40d384f62502065c00b027a0002059c00b054e0002056c381205d013e02786108157002c7b640a98016248a053cab706c6251204dc09b00ce06bc3df40a5801604f436282a68143002c556409f8016396c55340998016078c0458d8881272694676408f826a1f22045c4b9029501fe665918519a227445ad406f85620024403406798ba1ef2032c00b060e0a940da405d8016399a029c00b0c8e399c00586471011013e0058a428083002c13481008063002c153402d80161992014c00b0059) (ReplayFast.packedGroup 6 0x18a03fc001171101c60008a1680df00043f040618002059202dc00105490166000888080ab00044424049800221fa022c001055501060008826807f0004182400b8016006e00185b28017321400486c10016006c1c4803f013601040e789c300ad010625e851b135a13541e1403f8016006c1c3846308c2002436084bd190a05dc28f815f0346146c0e780fb1cb200ce030840a803733f41df400b8d8212f464281770006002400989ad1a1a006c06a80f5034e19cc00580f28037004c0048589097a0004686817702ca05442514013800616ba002c00100ca147c02d8883128e03b2001c0130b4e039c00d815919c2147c0018005017218ec23d8ca30e2a107c1de846300c2065a002c0010026169c00d851f01ce05640018ce10bc20c143d18005003212dc01984f90432138a019c0010a3e000c67085e105560714032805b0b8e2a7a002c0010032169c25b852b000a0afc100840b143613e415540038002006c00985a701ce056428f830519c23214643845b08ba117c1de818f084e17dc22584f50a1e000c0b187a309c5006e00c912d003600cc00985a708b60ef41aa8e7b08f6117c00490cb19c23e2c07384b7033e05b42b88dbd0222025c02281ec8067004c2d3845b077a0d5423d90cb01ce338407b803f1a36073c0e880330cf100fe00985a701ce03dc86580868067143c0e881cf16ae2b3200dc0130b4e432c07384b70916107c680801b009603dc04383731a3613e40e7867902962b3200dc0010026169c245841f077a118c2308d01190a00248658ce11f16039c25b8191024604846de80bf02222d5c020801b02be01d200dc165011e0342009c0130b6200cc00d845b007e01447418ced1d26099c0ed403f803611ec22f845d0026016401985b10b12149400484c30222241c205851f00c2057c04d815900ad006e000801300b200cc17385b10a4a3c1c051800919c23e2c109851f0916107c216803f092a0124088806f02ca0c14321805504621e8c0308f4b0272118c0a2828300360efc068818305aa285c3f58b29104d01be0248033002600240af81590136015c869820c80ab00042d8848b083e016428f864300de05940308463028a0efc06880551d16070c0c1406f8c86147c004815f02b2054c04d806f00ad012600980091e0e33847c585b10916107c02c803f006601440388dbd05820b0c77480fb009101c628f8009016e01541df846108c601be0308c7302be024a02cc17902ee014201fc5890a4a0162019c5b10b12149400480131e0e33847c58033007e122c20f819100b3138c205874d098601fa01fc47b08be117401985b10b12063c0b684e300de02a2019c0131e0e16c42928495007e00cc0b681671b7a0164088823101f6358c028403388be117428f807116da0554244842b0be217ec019812080e3117c22d8d02807f16c4245841f084600fc0388e0d077d01c62548495001234340a8849e807f0004245841f190a12a424a800900263c1c6708f8b01460a042d885890a3e05940de888306fa01c42318145077e034407a80af016e040c51f803f036102be24a85250222023e896804480e33ba40918dbd01f501860008109024608c418240519c9a075c0be40138026023c2ac80f90435004e0308013009301d405b4013802615640048ce11b6a29ac05c806102ee16c42c484e3000200d4670809b00a234fc0e5813b00e21e8c1a540138012004c05780350b6214940248570815f004c00485b10a4a043405b4013898602a2002c52b233a1c5400280130a8d018603084c301521562030c15f19c214e428f810b006a0124057809500c204c2057c5b10aea02ba024c049017102be670851f015e112c097411180120804086c0bf0ae1042e0008ce10012017c29c851f01ee039c0fb80b70aea149401780bf0ae202bc29b844b0c560a0c02d80ed15d6220a076c0010fd502fe05c847b0f0902be44180650002029444585eb0b8a11cc3188ee51a690296000888c811f03e467080091b6a42da013c001011e1efa008c0270042004405285ae804f009c1d1854b21e2119422f873f11f1009e01390f10151009e878865907420e8c1cd80bf015e009c310810a804f0e8c07684c90976009c09a410b8a6604d2076c3a3073616cc27c855d006102fe87883a3007a02fa03fc17300f30de4051407783860084403805c80d3116c230813c80c30054225848b08b601846a68b352196085428680f7140d018610b801519c2230400488ab0ffa028c030815f222e1f42030c217002a33842258ca300c101960ce8065116601a403b851f030901de03b87cd119601a403c8ccb07d6028a03cc8cb00ee1f341f288a680ef067446587f900d20194459815f106a0ba403b844900fe01e4360407f96763ff407a80c301ee15d46f4901f1e0e14e435284e50b4901de0ce88cb01da234c03288b300d2057c41a8def050601dc0be80a319c20f744538381166201fc8c2841f13a20efc69580f701820762076c8cb014603b41ee88a681db0674086806880ef06743fc80a3087e047c17482910fae3c3a034c077106a01a40c54077918a0674174824d0ff2047c0e38eac80d3019445980d718e621da032c065076613143da88d301da1164089406580ca20d41d987b50aea373a032c065118a01a41ea88ca80d320d4085819d106a019403b8359118a))) (q (q (ReplayFast.packedGroup 6 0x28a036c34f014501ae22680a280b70b64050405788c2118c04e812280a70014308404f8b2a04da026c513014500f623d8005040607ca01dc15f002d00e631786310126001434f4037800a2a52016c02d03e500d605280590bd6077200ec005008613247388d55006e175c6a0801d155205dc10586f5003200d201bc043003a35542648e710dea05dc02d8037036606240a3844f02520d4201bc00504021ba200ec01d09921bd46aa8177000a1ab427f81ee803b1bd42648d5502ee00140f780431ce2111400e80190d5a07640cc8321154100d6002844502ee2e4470c80ee8067015c017c0fb002d007600285d7041618a200cc037043e00bc07c801d00320092017c02f08fe006400e80051406021c8638cc91f52304c007804d1a72064c70b85970ba6066c7c68032805f006400e8037000a07ac23f8019006e01f46778d40803343941b58037000a158c7388a6b0aa2007400c802f0c5a175c13f803500760c8401c403b888a1684030807d011e00e607f8a3b04ae280201acce1000a154400c827f0bae1114022805b00fa16840b5402f806a0064002802f088a103400c80050ac6154402d91050d7900d62228e19143500be24c8b87211e04a200ecd55005e00d400280b919c2007201ac005005e080410686f5006e01f40d7402f8dea00bc03e86ac805f35547398ce10b660072002c00502b601b401790d3073a0202017c005009e00bc25b803503ee00f42a4806b09f2102c01c85b900a600ec0e681b480d7013c01a80cf01b900f601a81c3007600d402780051cda01ac31d8160806b013c01a8811014603e4053403b8152013a01ac04f005e00ec27d84ff09ee14d401a86888077013c6e3803b006a013a01dc08b007600f2045c04f005e12dc21b817701b900f60028758805f013c03680f9011620441d18347007a13043c6834f0ea21114002802f0eb1022e03680f906f2028c045836106ce24f2045c3790116028a046c157011a2602036c06d009d022e49f8363156500ee01d80dc80db00143c281c2809f00140ad403180b20f5402a402380920f8c02a401d802e0074451802311490016002847f090203746aa80310176013c05181f906c2026c0ab404f8902037423f8d55000a00c4036804f08b611ec07b8b35009616cc0f9406d81420de405180d31cb201b41284031800a11fc24080dd1aaa1a0404580a30062034e050809b06c6034a04dc98103f62ad2045c0dd009e001423f84811aaa11ec22d808b19ca07cc0258d6b166a19cc04d408b81ba00140e9404f800a12048698020800b11fc24080dd08f6116c32d804f002e434c04580a3002e35540e18e6d000a16c46b58511031a06c42fa4005838619cc002408b87d20f7c451404f81ba196c240808b038639b4016806501b2013c34081cb1ba9036632980dc819f36340e140bb8902036472c80dc815f11bc080409b81ea069a049c87901260bf462e88d5222207a2049c83703d21fec14381e9029205a403080e9013607cc6f780928137011c049cc5d11a902360fa8a22810703741588020805b0234042802d2236020c0df408d810a00b406e87450041022e6e380a8805b00b4042c0b901ba371c13e81c2810700b42e785d50f2a066a03dc3e507b2227a03ac4d509a20f0a039c1d5025901b61b3836112a607c44994067819e0282027c0fb0e2a070a025c5d111460f2c45740359b7a013a019c05b0ffd00c606e8e59006100be22e8527086e1802013c34d0145005e05780670fa21ef4175801700c20bf406f4017845a00bc3de80670fa20b543938027002e1edc013809b1bde07ca00bc289050a005c032402f8f7a019c3e8802719c20bf43e387af022a043c70940299b96019200dc4490145004e3ee85c1061a1aec36d860b09ce002e36080a2800f0f740b74005931203ac4dd400380060014003800b013603e4012400b81d2001c00280030012002c5018df30049002e00580a301d2001c0028003001201ec01481ea80170d640748007000a000c00490b70049001e01980a300263384003802f0a3e002401a841f08961d340328883152a006c27280a503d22f7c2e285eb001500d600380350916117c03a80030b66001c0098005004a18e42c28355084e16240bd8497225a3fbc0838093011619e201ac0050006009401a848b08b6357a01ac075000d00ce6708005000600241a684490de63bc401e8024801735e41928048800f00140018134800b0014019800300ea069a002c033001611dc23d8003000e446c0d3802f0009001e005845b0cda057c01a8073014600cc0bb800302fa069c2d985af023a03ec01784bd032a0eec22584dd0856421c7688233000e03b4095806d05161e8c30e8926806b002c22d804b077e0d5401a404b809600d601a80730006133404240738012002c23b8d55069a112403986f28067002400584771aaa116c0198b35120a1bca019c03301f200240198003099a020a019c08d01ea02340048e590016116c1e0858502be39ec22f845d02ee000c28f80330b6502360048e590076434c05d808d01cd00ce25e803281cf002c22d83bf084a109c20f809b043a11dc23d80031c7e16cc073850f0381039e25e8e81039a1784111400180020462040c00101010346000823a817f00040bf40af80021efa04bc0010421024e0008204811f00040e240638002) (ReplayFast.packedGroup 6 0xefc2ba845b10f600d404980430b820bac0ff4035980e3e9a016c02d006a1fa201bc00110d900d600f8035079200b401b8c7301ae1fc201bc01f090a05a201ac0010fde00b6000801f090a00b4049901d02d21b846968c05006a22ac175863110da243401b4035803e12140b48d2d006a00e401bc01f090a05a4696802d012631cc06b8037116d00e6016809310f600de17580ae806b0f2400fc035007200ec01b801f002a3384029401f807201946708039008e00ec01b801e808f00d401c8037012600ec023806718ba0b2467087e9000221b40008bdf10e2047c001805f1bda1b3c81b886e80bf1714220811f000621bc0669019100a1a84351805f09e21b6c1fa860b0646139403c40679072317441240578002020c0e1402183c600840d3403982d221cc01c8d2d119200b404986310fea00d463980d7115e0b5c75c403981fe019401c8873000218ec3fa8143114631cc17e80d700ae3c3485888b88073000446480350fea019409988a3012602f437f403580ce010401c805500ca04940018034807301540008003002a012403180a500b200e42c0837f019a053435286a90d961c9483183b480cf00ec02a401f8002024c5ef8053110603b400f80408003019c23c800b01ea0fac0004067844e000202ec00b02d1008e01181f2807300e40f94053845e07ca028c8e503e5013e2cd80be808f011c0f94045812a07ca021c0dd03e500fe04281f2806f00dc0f940318b36126a015c59b176100862a681f2802f162c0f940118b361642006c5af03e5002616b80a0800b0b5c04c40018116019c0008005001211e402784c1001a165406980c10f16032c00e80e700a10036002808b001211e402784c100762cc4670918500a6029c1b8803080130024006816880130004002808b00420074008400580ce022c00083ab0012154c00b80050b2a164404680ac800b019c002800d00c62ac200bc00500ce022c000847900760ea403183810b2a038c57f40058116019c0008005016e005c23c8dfd07020e9a00bc005001200460b4800100ce022c00685950352035c056400d8002019c02280d72001001604583ab001215940008067002e001402e878b02d201b40e780c9158a13542f380e2800b022c000800d075600ac5288067000a024c01d803f0212097c5988ce1089628fc08a80428013022c1d580010122005a000c0670116005c004806b002201cc000808080e7022c0358011075602a40e1868100e5019e04581f700ce01ac00883ab010e0a3a033c08b00ce01dc320814304121a7403f4077811629440fb83ab00ee02dc2958017011e159421a867d010f0c04033407781160eac0158076801b117c06d800c80ef02ac033c087011601dc03f856500ce037a03bc087011601da048c1c3011f14ac01580cf01760202043c00902d101ce38a802e80d7157c03f406780ce05a202ec01d00b9019e045807700fe15942a981f7002e019c05b801d001a2944082806b01e1019e00b808b08f201dc03f80671bfa0e641c0806b810e0172033c08b03ee01fc2b285530341001600280b900fd013e0d381b700fd00c675a802e802f022c033807f00d60e7c00580310c8200c4045806700fe005c2b2855303ee03c2018c067002e0604045807f0abe07cc05c809301c600c4027406b802e019c045807f0aca154c0fb8a5101e201aa036c159005d01ae00b818100ce022c03f855f008b038c562401780ce022c03f855f00d611e400d80170752118c1c08ceb010e03ca00bc06b0036019c045807f0abe007407c808f064e16540438b49002a01b403980170089023e045806700fe0e6404d806b003611e42b281f701ee009c06a80e70146113c26884a280d7019c045807f0abe01ac07b808d81ae05a2035c0670116021c035801700f2007474a80f880d7022c033808703e605f4046801d07560c9c0358c8f00c902360458067010e07cc01280b701722d24049809f00630b5c0184087818e164c2688195064e021c1d5405b800a016c049408b80ce02d203fc07f0755021e00e819280bb05c455e40218042036402e4081811a0d840ba406b80d6021a03fc01d004901c604581f280a716c407d403385d2209200ec0330039010e03285c701a227fc08b82d700e100ce2648043014e2cc48b7401d803a13240bb81690122000200ec6ad044e007402184c902ee35541a18081002e014c04785b30b62028c036820d0a9a009c019859900fe13a2029c09303e6028416b805507c2012200ec053003903ee0c381f28047012401183cd01f502ee26080ba814f006c22180a68007000c0f9406d80da028a015c4c30056080207fcc5d10e503ee001805881f304d41d180b6810f021c079409d813a006405140f7870203a207ac00903e503ce036809c81df009c1e1404d809a01ac01380a281d3009c1df40e181d2038203ec0e902d501860748060802f01f400b40b5816a005a075c0f5002d035606a801681af035c00b40b18162005a073c0f7002d020e002808281b7036c28b4077800a01da06fc19102b900ae002802a817b11b405e40db800a036a06ec0050edd0366002813e81a700143cf40cf800a1cca05dc0050ad5019e0028066817300142b340a786b20d12051c37b014502761ba80a281370cc4051408f8a22028a03ec07d0145022e27b80a2810f13ec0514081888a)) (q (ReplayFast.packedGroup 5 0x1a402d800f000e08341c48045016203bc0be81ab192a05e47fb8140800f0014049802f0026001a007c00b01d2116c02e400b801e035c0058048801f05240b4800b800a024c004c47b001600060108000800f09e400040058012000e00c80ed0002000c00f805480070004337801d0042011c01d80270082047c0018c87002a01942f58007070e003c1e180750009003e020866f0186018c0a78b250061001e0008021003a001c07484d101d600ac3c581a68007338400080930c62009412c8882800300440068023001e006c0008003006e049c18180170096035c70680e88037000c01f843b050e00a2007c033007e000e01180030002003c01a80648007006c0018092806b006c6438092806700dc0118043007a013a014c02905d602ca00dc0370036010c0088c5d00020b5c01a401b8022003401d803f01ca008a00cc1250149005e0108017007d005600d8018800711ec00a8c5d00ca00e41648033000500660138018809f3174000c00111550066000809c8027000400c40038026000a003c0070005012e00180010095012600180010485011e0018001009d0116000919880870004415403f8002228a01ed02d000500e60008520806b0cac001403199ce000a016c031000500ae0158002805315e400140258a7a000a011c0010fdd00861ee8002803f0f84001401d87ca000a00bc3e7000500460008048801f372c001400d8002000c1f683eb07ca0124451801b0fde003c00a8ca300ca024c14a800c801f000c00083e50fde012445580290002000c1f583e507da228c45587ef00c2012403d8027190e024c318886d0bee049c5a591311141003600182d70b8e0882002c0110007000400180230019000e00682270002000c0068005001e22ac1e688b6801f33840224005800a00346dd81a501560c046e782090112078400b80e1001e3bb2002c00500fa0032002c03d18ba024c0068003018a3a4400280fc801b007c242801d01d600346398168801b003404c401d803a00bc00f800d00020124242816901ae0f2402c401d81ce003400f848502d231cc04c400d803e007400683db006d0076000800d003e12140b48c7301ae0f6c1e7889e801b000400f8035001a007462e83c911550076000886d003e0f2401a400d806a007c00683c9006d003633780350766007c2428169005a31cc04b80eb00ae008401c8025001a00742cc807100f100e6032803f1dba024a01ac001003e12140b4802d00ca10e401a8c7301ae227c3f8846d090e1b843728c050db6317445b85eb05d633c477d8f69012613942ba803f054500d6437801f090a05a401680650592035c013805101de) (ReplayFast.packedGroup 2 0x180090002012a001c005012500060068001000a003c049826b0006001400580e90712003c003804500220134049806900b6083405881e5070e0504009806f0b7200b2009c0050006002c0748007012601a402d820708c61184084401180060014049800b01d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27161 : (runProg 6 (evenMask 217) (s27161,get4 s27161 0) p27161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h24 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have u40 := (R (R (R (R (R Z7677 u24 24) u64 64) u88 88) u104 104) u128 128)
  have good : Claims4 f s27161 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4942 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R (R Z7256 u64 64) u128 128),Z1128,Z1128⟩,Z2198,(R u107 Z3045 107)⟩,⟨⟨(R Z189 u76 76),(R (R Z5150 u14 14) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1412,(R (R Z7629 u64 64) u128 128),Z1412,Z1412⟩,(R u109 Z2363 109),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u65 Z440 65),Z5792,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1614 93),(R (R Z7817 u64 64) u128 128),(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2665,Z3860⟩,⟨⟨Z906,(R (R Z6975 u24 24) u88 88),Z906,Z906⟩,(R u109 Z1918 109),(R u23 Z2807 23),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5057 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1161 23),(R (R Z7426 u24 24) u88 88),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u107 Z2229 107),Z3098⟩,⟨⟨Z247,(R (R Z5166 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,(R u113 Z2515 113),Z3462⟩,⟨⟨(R u107 Z551 107),(R (R Z6736 u24 24) u88 88),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u113 (R u65 Z1723 65) 113),(R u49 Z2682 49),Z3884⟩,⟨⟨(R Z985 u87 87),(R (R Z7033 u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,Z1987,(R u40 Z2846 40),Z4620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5079 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1313 26),Z7459,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u43 Z2252 43),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z299 u78 78),(R (R Z5182 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1506 93),(R (R Z7683 u24 24) u88 88),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2554 113),Z3620⟩,⟨⟨(R u109 Z659 109),(R (R Z6825 u24 24) u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1779,Z2750,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨Z1018,(R (R Z7144 u64 64) u128 128),Z1018,Z1018⟩,(R (R Z2046 u104 104) u111 111),Z2946,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨Z149,(R (R Z5098 u14 14) u78 78),Z149,Z149⟩,⟨Z1388,(R (R Z7567 u24 24) u88 88),Z1388,Z1388⟩,(R u109 Z2325 109),Z3204⟩,⟨⟨(R Z349 u87 87),Z5387,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1554 93),(R (R Z7762 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u113 Z2617 113),Z3758⟩,⟨⟨(R u80 Z813 80),Z6915,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u40 Z1849 40),Z2777,(R (R Z4166 u14 14) u78 78)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7228 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u40 Z2063 40),(R Z2995 u90 90),Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4961 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1138,(R (R Z7264 u64 64) u128 128),Z1138,Z1138⟩,(R Z2202 u105 105),(R Z3073 u64 64)⟩,⟨⟨(R Z193 u76 76),(R (R Z5154 u14 14) u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1426 26),(R (R Z7636 u24 24) u88 88),(R u26 Z1426 26),(R u26 Z1426 26)⟩,(R u80 Z2474 80),Z3339⟩,⟨⟨Z459,Z5814,Z459,Z459⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7845 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2669,Z3866⟩,⟨⟨(R Z930 u90 90),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R Z930 u90 90),(R Z930 u90 90)⟩,(R u109 Z1931 109),Z2819,(R Z4268 u27 27)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5064 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u23 Z1169 23) u24 24),(R (R Z7432 u24 24) u88 88),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,(R u107 Z2240 107),Z3102⟩,⟨⟨Z270,(R (R Z5170 u14 14) u78 78),Z270,Z270⟩,⟨(R Z1464 u76 76),(R (R Z7656 u24 24) u88 88),(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u113 Z2519 113),Z3467⟩,⟨⟨(R u107 Z558 107),(R (R Z6763 u64 64) u128 128),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1755,(R u113 Z2713 113),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z991,Z7044,Z991,Z991⟩,(R Z1991 u104 104),(R (R Z2887 u104 104) u128 128),Z4708⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5083 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1317 26),(R (R Z7473 u64 64) u128 128),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u107 Z2273 107),(R Z3179 u64 64)⟩,⟨⟨(R u23 Z310 23),(R (R Z5186 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u93 Z1514 93),Z7688,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2558 113),Z3641⟩,⟨⟨Z724,(R (R Z6847 u64 64) u128 128),Z724,Z724⟩,Z1784,Z2762,(R (R (R Z4144 u14 14) u27 27) u78 78)⟩,⟨⟨Z1025,Z7192,Z1025,Z1025⟩,(R u40 Z2051 40),(R u26 Z2962 26),(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5128 u14 14) u27 27) u78 78),Z159,Z159⟩,⟨Z1392,(R (R Z7573 u24 24) u88 88),Z1392,Z1392⟩,Z2329,(R Z3208 u128 128)⟩,⟨⟨Z353,Z5481,Z353,Z353⟩,⟨(R u23 Z1580 23),Z7777,(R u23 Z1580 23),(R u23 Z1580 23)⟩,Z2646,Z3763⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z6936,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,Z1866,Z2781,(R (R Z4170 u14 14) u78 78)⟩,⟨⟨Z1100,(R (R Z7233 u24 24) u88 88),Z1100,Z1100⟩,(R u40 Z2067 40),Z2999,(R (R (R (R Z4909 u14 14) u27 27) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4999 u27 27) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),(R (R Z7292 u64 64) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z2206 u105 105),(R Z3077 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z5158 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1430,(R (R Z7641 u24 24) u88 88),Z1430,Z1430⟩,(R u113 Z2506 113),Z3378⟩,⟨⟨(R u26 Z479 26),Z5830,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1652,(R (R Z7852 u64 64) u128 128),Z1652,Z1652⟩,Z2673,Z3875⟩,⟨⟨(R Z934 u90 90),Z6997,(R Z934 u90 90),(R Z934 u90 90)⟩,(R u40 Z1956 40),(R Z2835 u87 87),(R Z4500 u27 27)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5068 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),Z7442,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u43 Z2244 43),(R u45 Z3108 45)⟩,⟨⟨Z285,(R (R Z5174 u14 14) u78 78),Z285,Z285⟩,⟨(R u93 Z1495 93),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2528 49),Z3517⟩,⟨⟨(R Z588 u16 16),(R (R Z6806 u24 24) u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1770,(R u113 Z2720 113),(R (R (R Z4050 u14 14) u76 76) u78 78)⟩,⟨⟨Z998,(R (R Z7109 u24 24) u88 88),Z998,Z998⟩,(R Z1995 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5087 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1321 26),(R (R Z7489 u24 24) u88 88),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u45 Z2300 45),Z3183⟩,⟨⟨Z330,(R (R Z5190 u14 14) u78 78),Z330,Z330⟩,⟨(R u93 Z1518 93),(R (R Z7704 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2602 113),Z3708⟩,⟨⟨(R u80 Z752 80),(R (R Z6862 u64 64) u128 128),(R u80 Z752 80),(R u80 Z752 80)⟩,(R u107 Z1819 107),Z2769,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z1035,Z7200,Z1035,Z1035⟩,(R u40 Z2055 40),Z2975,(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5132 u14 14) u27 27) u78 78),Z173,Z173⟩,⟨Z1400,Z7578,Z1400,Z1400⟩,(R u45 Z2334 45),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5499,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1599 93),(R (R Z7795 u64 64) u128 128),(R u93 Z1599 93),(R u93 Z1599 93)⟩,Z2653,Z3799⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6952,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1879,Z2785,(R (R Z4174 u14 14) u78 78)⟩,⟨⟨Z1104,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z1104,Z1104⟩,Z2155,(R u107 Z3028 107),(R (R (R Z4914 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5026 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1146,(R (R Z7422 u64 64) u128 128),Z1146,Z1146⟩,(R u43 Z2223 43),Z3087⟩,⟨⟨(R u65 Z233 65),(R (R Z5162 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1444,(R (R Z7647 u24 24) u88 88),Z1444,Z1444⟩,(R u113 Z2510 113),Z3434⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5858,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R (R Z1673 u88 88) u128 128),Z2677,Z3880⟩,⟨⟨Z971,(R (R Z7008 u64 64) u128 128),Z971,Z971⟩,Z1975,(R Z2839 u87 87),(R Z4508 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5072 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1309 26),Z7451,(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u43 Z2248 43),(R u109 Z3139 109)⟩,⟨⟨(R Z294 u78 78),(R (R Z5178 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1499 93),(R (R Z7678 u24 24) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2550 113),Z3615⟩,⟨⟨Z618,(R (R Z6820 u24 24) u88 88),Z618,Z618⟩,Z1774,Z2734,(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z1005,(R (R Z7116 u24 24) u88 88),Z1005,Z1005⟩,Z2038,(R u113 Z2928 113),(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5094 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1325 26),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R u45 Z2311 45),Z3193⟩,⟨⟨Z341,(R Z5353 u27 27),Z341,Z341⟩,⟨Z1534,Z7743,Z1534,Z1534⟩,(R u113 Z2612 113),Z3716⟩,⟨⟨(R u80 Z758 80),(R (R Z6889 u24 24) u88 88),(R u80 Z758 80),(R u80 Z758 80)⟩,Z1837,Z2773,(R (R Z4160 u14 14) u78 78)⟩,⟨⟨(R Z1040 u88 88),Z7217,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u40 Z2059 40),Z2986,Z4859⟩⟩,⟨⟨⟨Z180,(R (R (R Z5136 u14 14) u27 27) u78 78),Z180,Z180⟩,⟨Z1408,Z7595,Z1408,Z1408⟩,(R u109 Z2357 109),(R Z3237 u47 47)⟩,⟨⟨(R u80 Z390 80),Z5777,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1605,Z7810,Z1605,Z1605⟩,Z2661,Z3830⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6970 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1886 u104 104),(R u23 Z2796 23),(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z1114,(R (R Z7247 u64 64) u128 128),Z1114,Z1114⟩,(R Z2178 u41 41),(R u107 Z3037 107),(R (R (R Z4918 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4946 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,Z7258,Z1129,Z1129⟩,Z2199,Z3047⟩,⟨⟨Z190,(R (R Z5151 u14 14) u78 78),Z190,Z190⟩,⟨Z1413,(R (R Z7632 u64 64) u128 128),Z1413,Z1413⟩,(R Z2381 u78 78),(R Z3263 u111 111)⟩,⟨⟨(R u65 Z446 65),Z5797,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1617,(R (R Z7829 u64 64) u128 128),Z1617,Z1617⟩,Z2666,Z3861⟩,⟨⟨Z921,(R (R Z6977 u24 24) u88 88),Z921,Z921⟩,(R u109 Z1924 109),Z2815,(R (R Z4186 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5058 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1162 23),(R (R Z7427 u24 24) u88 88),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u107 Z2230 107),(R Z3099 u128 128)⟩,⟨⟨Z263,(R (R Z5167 u14 14) u78 78),Z263,Z263⟩,⟨(R Z1461 u90 90),(R (R Z7652 u24 24) u88 88),(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u113 Z2516 113),Z3463⟩,⟨⟨(R u107 Z554 107),Z6749,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1731,(R u49 Z2688 49),Z3885⟩,⟨⟨Z986,(R (R Z7036 u64 64) u128 128),Z986,Z986⟩,Z1988,(R u40 Z2852 40),Z4648⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5080 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1314 26),(R (R Z7460 u64 64) u128 128),(R u26 Z1314 26),(R u26 Z1314 26)⟩,(R u107 Z2269 107),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z300,(R (R Z5183 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1507 93),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2555 113),Z3633⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6826 u24 24) u88 88),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1780,Z2751,(R (R (R Z4141 u14 14) u27 27) u78 78)⟩,⟨⟨Z1019,(R (R Z7169 u64 64) u128 128),Z1019,Z1019⟩,(R (R Z2047 u104 104) u111 111),(R u26 Z2953 26),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨Z150,(R (R Z5099 u14 14) u78 78),Z150,Z150⟩,⟨Z1389,(R (R Z7568 u24 24) u88 88),Z1389,Z1389⟩,(R u109 Z2326 109),(R Z3205 u128 128)⟩,⟨⟨(R Z350 u87 87),Z5473,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1560,(R (R Z7765 u64 64) u128 128),Z1560,Z1560⟩,Z2626,Z3759⟩,⟨⟨(R u80 Z823 80),(R (R Z6916 u64 64) u128 128),(R u80 Z823 80),(R u80 Z823 80)⟩,(R u40 Z1850 40),Z2778,(R (R Z4167 u14 14) u78 78)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7229 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u40 Z2064 40),(R Z2996 u90 90),(R (R (R Z4904 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4963 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1139,(R (R Z7271 u64 64) u128 128),Z1139,Z1139⟩,(R Z2203 u105 105),(R Z3074 u64 64)⟩,⟨⟨(R u1 Z200 1),(R (R Z5155 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1427 26),(R (R Z7638 u24 24) u88 88),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3357⟩,⟨⟨(R u26 Z462 26),Z5818,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z7847 u64 64) u128 128),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,Z2670,Z3868⟩,⟨⟨(R Z931 u90 90),Z6982,(R Z931 u90 90),(R Z931 u90 90)⟩,Z1939,Z2821,Z4280⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5065 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z3103 u128 128)⟩,⟨⟨(R Z272 u14 14),(R (R Z5171 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z7658 u24 24) u88 88),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,(R u113 Z2521 113),Z3496⟩,⟨⟨(R Z559 u76 76),(R (R Z6781 u24 24) u88 88),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1756,(R u113 Z2714 113),Z3988⟩,⟨⟨Z992,(R (R Z7070 u24 24) u88 88),Z992,Z992⟩,(R Z1992 u104 104),(R (R Z2888 u88 88) u128 128),Z4720⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5084 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1318 26),Z7483,(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u107 Z2274 107),(R Z3180 u64 64)⟩,⟨⟨(R u23 Z317 23),(R (R Z5187 u14 14) u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u93 Z1515 93),Z7695,(R u93 Z1515 93),(R u93 Z1515 93)⟩,Z2575,Z3684⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z6855 u64 64) u128 128),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R u43 Z1789 43),Z2763,(R (R Z4150 u14 14) u78 78)⟩,⟨⟨Z1029,Z7193,Z1029,Z1029⟩,(R u40 Z2052 40),(R u26 Z2964 26),(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5129 u14 14) u27 27) u78 78),Z160,Z160⟩,⟨Z1393,(R (R Z7574 u24 24) u88 88),Z1393,Z1393⟩,(R u45 Z2330 45),Z3209⟩,⟨⟨(R u40 Z357 40),Z5483,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u23 Z1581 23),(R (R Z7781 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,Z2648,Z3764⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z6944,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,Z1867,Z2782,(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z1101,(R (R Z7234 u24 24) u88 88),Z1101,Z1101⟩,(R u40 Z2068 40),(R u43 Z3005 43),(R (R (R Z4911 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5012 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R (R Z7399 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u43 Z2213 43),(R Z3078 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z5159 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1431,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z1431,Z1431⟩,(R u113 Z2507 113),Z3397⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z5838,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,(R u80 Z1654 80),Z2674,Z3876⟩,⟨⟨Z936,Z6999,Z936,Z936⟩,(R u40 Z1958 40),(R Z2836 u87 87),(R Z4502 u27 27)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5069 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1299 93),(R (R Z7443 u64 64) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u43 Z2245 43),(R u45 Z3119 45)⟩,⟨⟨Z286,(R (R Z5175 u14 14) u78 78),Z286,Z286⟩,⟨(R u93 Z1496 93),(R (R Z7668 u24 24) u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2530 49),Z3536⟩,⟨⟨Z589,Z6811,Z589,Z589⟩,Z1771,(R u113 Z2725 113),(R (R (R Z4052 u14 14) u76 76) u78 78)⟩,⟨⟨Z999,(R (R Z7111 u24 24) u88 88),Z999,Z999⟩,Z1996,(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5090 u14 14) u27 27) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1322 26),(R (R Z7502 u24 24) u88 88),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u45 Z2301 45),(R Z3184 u64 64)⟩,⟨⟨Z331,(R (R Z5191 u14 14) u78 78),Z331,Z331⟩,⟨Z1519,(R (R Z7732 u64 64) u128 128),Z1519,Z1519⟩,(R u113 Z2603 113),Z3710⟩,⟨⟨(R u80 Z753 80),Z6865,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u107 Z1827 107),Z2770,(R (R Z4157 u14 14) u78 78)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7201 u64 64) u128 128),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u40 Z2056 40),Z2978,Z4789⟩⟩,⟨⟨⟨Z174,(R (R (R Z5133 u14 14) u27 27) u78 78),Z174,Z174⟩,⟨Z1401,Z7586,Z1401,Z1401⟩,(R u45 Z2335 45),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z380,(R Z5669 u27 27),Z380,Z380⟩,⟨(R u93 Z1601 93),(R (R Z7796 u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2654,Z3800⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6958 u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1883,Z2786,(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z1105,Z7238,Z1105,Z1105⟩,Z2175,(R u107 Z3031 107),(R (R (R Z4915 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5042 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R (R Z7423 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2224 43),Z3092⟩,⟨⟨(R u65 Z237 65),(R (R Z5163 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1446,(R (R Z7648 u24 24) u88 88),Z1446,Z1446⟩,(R u113 Z2511 113),Z3437⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z5864,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,(R u49 (R u1 Z1688 1) 49),Z2678,Z3881⟩,⟨⟨Z982,(R (R Z7015 u64 64) u128 128),Z982,Z982⟩,Z1976,Z2840,Z4560⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5073 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z1310 26),(R (R Z7452 u64 64) u128 128),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u43 Z2249 43),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z295 u78 78),(R (R Z5179 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1500 93),(R (R Z7679 u24 24) u88 88),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u113 Z2551 113),Z3616⟩,⟨⟨(R u45 Z631 45),(R (R Z6821 u24 24) u88 88),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1775,Z2742,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z1009,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z1009,Z1009⟩,Z2041,(R u113 Z2934 113),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5095 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1326 26),(R (R Z7530 u64 64) u128 128),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u109 Z2315 109),Z3201⟩,⟨⟨Z344,Z5373,Z344,Z344⟩,⟨(R u26 Z1537 26),Z7744,(R u26 Z1537 26),(R u26 Z1537 26)⟩,(R u113 Z2613 113),Z3719⟩,⟨⟨(R Z776 u111 111),(R (R Z6905 u24 24) u88 88),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1840,Z2774,(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R Z1041 u88 88),Z7223,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u40 Z2060 40),Z2989,Z4870⟩⟩,⟨⟨⟨Z183,(R (R (R Z5137 u14 14) u27 27) u78 78),Z183,Z183⟩,⟨Z1409,(R (R Z7596 u64 64) u128 128),Z1409,Z1409⟩,(R u109 Z2358 109),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5786,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1608,(R (R Z7811 u64 64) u128 128),Z1608,Z1608⟩,Z2662,Z3854⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6971 u24 24) u88 88),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1888 u104 104),(R u23 Z2797 23),(R (R Z4179 u14 14) u78 78)⟩,⟨⟨Z1115,Z7248,Z1115,Z1115⟩,(R Z2179 u41 41),(R u107 Z3041 107),(R (R (R Z4919 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4949 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1130,Z7260,Z1130,Z1130⟩,Z2200,Z3052⟩,⟨⟨(R Z191 u76 76),(R (R Z5152 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1424 26),(R (R Z7633 u24 24) u88 88),(R u26 Z1424 26),(R u26 Z1424 26)⟩,Z2435,Z3322⟩,⟨⟨(R u65 Z449 65),Z5798,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1623 u87 87),(R (R Z7831 u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,Z2667,Z3863⟩,⟨⟨Z922,(R (R Z6978 u24 24) u88 88),Z922,Z922⟩,(R u109 Z1925 109),Z2816,(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5061 u14 14) u27 27) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1163 23),(R (R Z7429 u24 24) u88 88),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u107 Z2238 107),(R Z3100 u128 128)⟩,⟨⟨(R Z268 u14 14),(R (R Z5168 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R Z7653 u24 24) u88 88),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,(R u113 Z2517 113),Z3464⟩,⟨⟨(R u107 Z556 107),(R (R Z6752 u24 24) u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1742,(R u113 Z2708 113),Z3886⟩,⟨⟨(R Z988 u87 87),Z7038,(R Z988 u87 87),(R Z988 u87 87)⟩,Z1989,(R (R Z2862 u24 24) u64 64),Z4684⟩⟩,⟨⟨⟨Z87,(R (R Z5081 u14 14) u78 78),Z87,Z87⟩,⟨(R u26 Z1315 26),Z7463,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u107 Z2270 107),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u23 Z308 23),(R (R Z5184 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u93 Z1509 93),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,(R u113 Z2556 113),Z3635⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1781,Z2754,(R (R (R Z4142 u14 14) u27 27) u78 78)⟩,⟨⟨Z1023,(R (R Z7190 u24 24) u88 88),Z1023,Z1023⟩,(R Z2048 u111 111),Z2958,(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨Z156,(R (R Z5100 u14 14) u78 78),Z156,Z156⟩,⟨Z1390,(R (R Z7569 u24 24) u88 88),Z1390,Z1390⟩,(R u109 Z2327 109),(R Z3206 u128 128)⟩,⟨⟨(R Z351 u87 87),Z5474,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z7768 u64 64) u128 128),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,Z2628,Z3760⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z6934 u24 24) u88 88),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,Z1853,Z2779,(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R Z1091 u87 87),(R (R Z7230 u24 24) u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u40 Z2065 40),(R Z2997 u90 90),(R (R (R Z4905 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4965 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R (R Z7277 u64 64) u128 128),Z1140,Z1140⟩,(R Z2204 u105 105),(R Z3075 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z5156 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1428 26),(R (R Z7639 u24 24) u88 88),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u49 Z2490 49),Z3372⟩,⟨⟨(R u26 Z473 26),Z5819,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7848 u64 64) u128 128),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,Z2671,Z3873⟩,⟨⟨Z932,Z6990,Z932,Z932⟩,Z1943,Z2830,(R Z4476 u27 27)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5066 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z7434,Z1254,Z1254⟩,Z2242,(R Z3104 u128 128)⟩,⟨⟨Z276,(R (R Z5172 u14 14) u78 78),Z276,Z276⟩,⟨(R u93 Z1493 93),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2525 49),Z3501⟩,⟨⟨(R Z586 u16 16),(R (R Z6792 u64 64) u128 128),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1768,(R u113 Z2718 113),Z4016⟩,⟨⟨Z993,Z7073,Z993,Z993⟩,(R Z1993 u104 104),(R (R Z2889 u88 88) u104 104),Z4724⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5085 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1319 26),(R (R Z7485 u64 64) u128 128),(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u107 Z2276 107),(R Z3181 u64 64)⟩,⟨⟨(R u23 Z320 23),(R (R Z5188 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u93 Z1516 93),(R (R Z7696 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u49 Z2576 49),Z3690⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6856,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R u107 Z1815 107),Z2764,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z1030,Z7195,Z1030,Z1030⟩,(R u40 Z2053 40),(R u26 Z2965 26),(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5130 u14 14) u27 27) u78 78),Z161,Z161⟩,⟨Z1394,(R (R Z7576 u24 24) u88 88),Z1394,Z1394⟩,(R u45 Z2331 45),(R Z3210 u128 128)⟩,⟨⟨(R u40 Z360 40),Z5489,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1582,(R (R Z7790 u64 64) u128 128),Z1582,Z1582⟩,Z2650,Z3773⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z6945 u64 64) u128 128),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,Z1873,Z2783,(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z1102,(R (R Z7235 u24 24) u88 88),Z1102,Z1102⟩,(R u40 Z2069 40),(R u43 Z3011 43),(R (R (R Z4912 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5018 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),(R (R Z7411 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2214 43),Z3080⟩,⟨⟨(R u65 Z231 65),(R (R Z5160 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1432,(R (R Z7643 u24 24) u88 88),Z1432,Z1432⟩,(R u113 Z2508 113),Z3432⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z5843,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,(R u80 Z1657 80),Z2675,Z3878⟩,⟨⟨(R Z960 u27 27),(R (R Z7000 u64 64) u128 128),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u40 Z1959 40),(R Z2837 u87 87),(R Z4504 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5070 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1304 u90 90),Z7444,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2246 43),(R u109 Z3134 109)⟩,⟨⟨Z289,(R (R Z5176 u14 14) u78 78),Z289,Z289⟩,⟨(R u93 Z1497 93),(R (R Z7669 u24 24) u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2532 49),Z3613⟩,⟨⟨(R Z590 u16 16),(R (R Z6818 u24 24) u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1772,(R u113 Z2726 113),(R Z4060 u76 76)⟩,⟨⟨Z1003,(R (R Z7113 u24 24) u88 88),Z1003,Z1003⟩,(R Z2022 u47 47),(R u113 Z2921 113),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5092 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1323 26),(R (R Z7503 u24 24) u88 88),(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u45 Z2309 45),Z3189⟩,⟨⟨Z333,(R (R Z5192 u14 14) u78 78),Z333,Z333⟩,⟨(R u26 Z1530 26),Z7739,(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u113 Z2604 113),Z3713⟩,⟨⟨(R u80 Z755 80),(R (R Z6868 u64 64) u128 128),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u107 Z1828 107),Z2771,(R (R Z4158 u14 14) u78 78)⟩,⟨⟨(R Z1037 u88 88),(R (R Z7215 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u40 Z2057 40),Z2983,Z4793⟩⟩,⟨⟨⟨Z177,(R (R (R Z5134 u14 14) u27 27) u78 78),Z177,Z177⟩,⟨Z1403,(R (R Z7587 u64 64) u128 128),Z1403,Z1403⟩,(R u45 Z2337 45),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u80 Z381 80),(R Z5685 u27 27),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1602 93),Z7798,(R u93 Z1602 93),(R u93 Z1602 93)⟩,Z2659,Z3816⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6959 u24 24) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1884 u104 104),Z2787,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨Z1112,Z7239,Z1112,Z1112⟩,(R Z2176 u41 41),(R u107 Z3033 107),(R (R (R Z4916 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5045 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1159 23),(R (R Z7424 u24 24) u88 88),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3093⟩,⟨⟨(R u65 Z239 65),(R (R Z5164 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1448,(R (R Z7649 u24 24) u88 88),Z1448,Z1448⟩,(R u113 Z2512 113),Z3439⟩,⟨⟨Z512,Z5869,Z512,Z512⟩,(R u113 (R u65 Z1714 65) 113),Z2679,Z3882⟩,⟨⟨(R Z983 u87 87),(R (R Z7021 u64 64) u128 128),(R Z983 u87 87),(R Z983 u87 87)⟩,Z1979,Z2841,Z4592⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5076 u14 14) u27 27) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z1311 26),Z7454,(R u26 Z1311 26),(R u26 Z1311 26)⟩,(R u43 Z2250 43),(R u109 Z3143 109)⟩,⟨⟨(R Z297 u78 78),(R (R Z5180 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1501 93),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u113 Z2552 113),Z3618⟩,⟨⟨(R u45 Z633 45),(R (R Z6822 u24 24) u88 88),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1777,Z2748,(R (R Z4128 u14 14) u78 78)⟩,⟨⟨(R Z1010 u24 24),Z7119,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R (R Z2043 u104 104) u111 111),(R u113 Z2937 113),(R (R (R Z4756 u14 14) u27 27) u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z5096 u14 14) u78 78),Z139,Z139⟩,⟨(R u26 Z1327 26),Z7532,(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u109 Z2316 109),Z3202⟩,⟨⟨(R Z347 u87 87),Z5379,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1547 93),Z7745,(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u113 Z2614 113),Z3722⟩,⟨⟨(R u80 Z811 80),Z6906,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1841,Z2775,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z1042,Z7225,Z1042,Z1042⟩,(R u40 Z2061 40),Z2993,Z4873⟩⟩,⟨⟨⟨Z186,(R (R Z5148 u14 14) u78 78),Z186,Z186⟩,⟨Z1410,(R (R Z7604 u64 64) u128 128),Z1410,Z1410⟩,(R u109 Z2360 109),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u65 Z434 65),Z5789,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1610 93),(R (R Z7814 u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2663,Z3858⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6972 u24 24) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1889 u104 104),(R u23 Z2802 23),(R (R Z4180 u14 14) u78 78)⟩,⟨⟨Z1126,Z7252,Z1126,Z1126⟩,Z2195,(R u107 Z3042 107),(R (R (R Z4920 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4960 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1131,Z7263,Z1131,Z1131⟩,Z2201,Z3067⟩,⟨⟨(R Z192 u76 76),(R (R Z5153 u14 14) u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u26 Z1425 26),(R (R Z7634 u24 24) u88 88),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3325⟩,⟨⟨(R Z455 u105 105),Z5807,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1625,(R (R Z7832 u64 64) u128 128),Z1625,Z1625⟩,Z2668,Z3864⟩,⟨⟨Z925,(R (R Z6980 u24 24) u88 88),Z925,Z925⟩,(R u109 Z1930 109),Z2818,(R Z4266 u27 27)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5063 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1166 23),(R (R Z7430 u24 24) u88 88),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u107 Z2239 107),(R Z3101 u128 128)⟩,⟨⟨(R Z269 u14 14),(R (R Z5169 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R Z7655 u24 24) u88 88),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,(R u113 Z2518 113),Z3465⟩,⟨⟨(R u107 Z557 107),Z6754,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1754,(R u113 Z2712 113),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z989,(R (R Z7041 u24 24) u88 88),Z989,Z989⟩,(R Z1990 u104 104),Z2867,Z4688⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5082 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1316 26),(R (R Z7467 u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u107 Z2271 107),Z3158⟩,⟨⟨Z309,(R (R Z5185 u14 14) u78 78),Z309,Z309⟩,⟨(R u93 Z1513 93),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2557 113),Z3639⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6838 u64 64) u128 128),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1782,Z2759,(R (R (R Z4143 u14 14) u27 27) u78 78)⟩,⟨⟨Z1024,Z7191,Z1024,Z1024⟩,(R u40 Z2050 40),(R u26 Z2959 26),(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z5101 u14 14) u78 78),Z158,Z158⟩,⟨Z1391,(R (R Z7571 u24 24) u88 88),Z1391,Z1391⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R Z3207 u128 128)⟩,⟨⟨(R Z352 u87 87),Z5476,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1572,(R (R Z7775 u64 64) u128 128),Z1572,Z1572⟩,Z2645,Z3762⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z6935,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,(R u40 Z1856 40),Z2780,(R (R Z4169 u14 14) u78 78)⟩,⟨⟨Z1095,(R (R Z7231 u24 24) u88 88),Z1095,Z1095⟩,(R u40 Z2066 40),(R Z2998 u90 90),(R (R (R Z4906 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4992 u27 27) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R (R Z7291 u64 64) u128 128),Z1141,Z1141⟩,(R Z2205 u105 105),Z3076⟩,⟨⟨(R u65 Z225 65),(R (R Z5157 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1429 26),(R (R Z7640 u24 24) u88 88),(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u49 Z2505 49),Z3375⟩,⟨⟨(R u26 Z475 26),Z5828,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z7851 u64 64) u128 128),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,Z2672,Z3874⟩,⟨⟨(R Z933 u90 90),(R (R Z6991 u64 64) u128 128),(R Z933 u90 90),(R Z933 u90 90)⟩,(R u40 Z1955 40),Z2834,(R Z4496 u27 27)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5067 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z7435,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u43 Z2243 43),Z3105⟩,⟨⟨Z277,(R (R Z5173 u14 14) u78 78),Z277,Z277⟩,⟨(R u93 Z1494 93),(R (R Z7664 u24 24) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2526 49),Z3510⟩,⟨⟨(R Z587 u16 16),(R (R Z6794 u24 24) u88 88),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1769,(R u113 Z2719 113),Z4020⟩,⟨⟨Z997,(R (R Z7108 u24 24) u88 88),Z997,Z997⟩,Z1994,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z4733 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5086 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1320 26),(R (R Z7488 u64 64) u128 128),(R u26 Z1320 26),(R u26 Z1320 26)⟩,(R Z2294 u76 76),(R Z3182 u64 64)⟩,⟨⟨Z328,(R (R Z5189 u14 14) u78 78),Z328,Z328⟩,⟨(R u93 Z1517 93),Z7703,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u49 Z2579 49),Z3707⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z6858,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R u107 Z1818 107),Z2768,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z1031,Z7197,Z1031,Z1031⟩,(R u40 Z2054 40),Z2973,(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5131 u14 14) u27 27) u78 78),Z164,Z164⟩,⟨Z1395,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z1395,Z1395⟩,(R u45 Z2332 45),Z3211⟩,⟨⟨(R u40 Z366 40),Z5494,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u23 Z1592 23),(R (R Z7793 u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2651,Z3794⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z6947 u24 24) u88 88),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,Z1877,Z2784,(R (R Z4173 u14 14) u78 78)⟩,⟨⟨Z1103,(R (R Z7236 u24 24) u88 88),Z1103,Z1103⟩,(R u40 Z2072 40),(R u43 Z3016 43),(R (R (R Z4913 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5023 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),Z7413,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2222 43),Z3082⟩,⟨⟨(R u65 Z232 65),(R (R Z5161 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1433,(R (R Z7644 u24 24) u88 88),Z1433,Z1433⟩,(R u113 Z2509 113),Z3433⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5857,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u80 Z1663 80),Z2676,Z3879⟩,⟨⟨Z970,Z7005,Z970,Z970⟩,Z1962,(R Z2838 u87 87),(R Z4506 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5071 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1308 26),Z7449,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u43 Z2247 43),(R u109 Z3137 109)⟩,⟨⟨Z292,(R (R Z5177 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1498 93),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2549 113),Z3614⟩,⟨⟨(R Z591 u16 16),(R (R Z6819 u24 24) u88 88),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1773,Z2731,(R Z4062 u76 76)⟩,⟨⟨Z1004,(R (R Z7115 u24 24) u88 88),Z1004,Z1004⟩,Z2035,(R u113 Z2924 113),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5093 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1324 26),(R (R Z7507 u24 24) u88 88),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 Z2310 45),Z3191⟩,⟨⟨Z335,Z5306,Z335,Z335⟩,⟨(R u26 Z1532 26),(R (R Z7740 u64 64) u128 128),(R u26 Z1532 26),(R u26 Z1532 26)⟩,(R u113 Z2605 113),Z3715⟩,⟨⟨(R u80 Z756 80),(R (R Z6883 u64 64) u128 128),(R u80 Z756 80),(R u80 Z756 80)⟩,Z1833,Z2772,(R (R Z4159 u14 14) u78 78)⟩,⟨⟨(R Z1038 u88 88),Z7216,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u40 Z2058 40),Z2984,Z4796⟩⟩,⟨⟨⟨Z179,(R (R (R Z5135 u14 14) u27 27) u78 78),Z179,Z179⟩,⟨Z1407,Z7593,Z1407,Z1407⟩,(R u109 Z2356 109),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u80 Z384 80),Z5776,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1604,(R (R Z7802 u64 64) u128 128),Z1604,Z1604⟩,Z2660,Z3829⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6961,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1885 u104 104),Z2795,(R (R Z4177 u14 14) u78 78)⟩,⟨⟨Z1113,Z7246,Z1113,Z1113⟩,(R Z2177 u41 41),(R u107 Z3035 107),(R (R (R Z4917 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5054 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1160 23),(R (R Z7425 u24 24) u88 88),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u107 Z2228 107),Z3094⟩,⟨⟨Z244,(R (R Z5165 u14 14) u78 78),Z244,Z244⟩,⟨Z1457,(R (R Z7650 u24 24) u88 88),Z1457,Z1457⟩,(R u113 Z2513 113),Z3460⟩,⟨⟨(R u43 Z519 43),(R (R Z6719 u24 24) u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u113 (R u65 Z1720 65) 113),Z2680,Z3883⟩,⟨⟨(R Z984 u87 87),(R (R Z7030 u64 64) u128 128),(R Z984 u87 87),(R Z984 u87 87)⟩,Z1986,(R u40 Z2843 40),Z4616⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5078 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z1312 26),Z7456,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u43 Z2251 43),(R u109 Z3145 109)⟩,⟨⟨(R Z298 u78 78),(R (R Z5181 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1503 93),(R (R Z7682 u24 24) u88 88),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2553 113),Z3619⟩,⟨⟨(R u109 Z657 109),(R (R Z6824 u24 24) u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1778,Z2749,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z1017,(R (R Z7136 u64 64) u128 128),Z1017,Z1017⟩,(R (R Z2044 u104 104) u111 111),(R Z2942 u105 105),(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5097 u14 14) u78 78),Z141,Z141⟩,⟨Z1387,(R (R Z7545 u64 64) u128 128),Z1387,Z1387⟩,(R u109 Z2317 109),Z3203⟩,⟨⟨Z348,Z5384,Z348,Z348⟩,⟨(R u93 Z1549 93),(R (R Z7753 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u113 Z2616 113),Z3756⟩,⟨⟨(R u80 Z812 80),Z6907,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1847,Z2776,(R (R Z4165 u14 14) u78 78)⟩,⟨⟨(R Z1067 u29 29),(R (R Z7227 u24 24) u88 88),(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R u40 Z2062 40),(R Z2994 u90 90),Z4891⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5149 u14 14) u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1411,(R (R Z7611 u64 64) u128 128),Z1411,Z1411⟩,(R u109 Z2361 109),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u65 Z437 65),Z5791,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1611 93),(R (R Z7816 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,Z2664,Z3859⟩,⟨⟨(R u26 Z894 26),(R (R Z6973 u24 24) u88 88),(R u26 Z894 26),(R u26 Z894 26)⟩,(R u45 Z1892 45),(R u23 Z2805 23),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨Z1127,Z7255,Z1127,Z1127⟩,Z2197,(R u107 Z3044 107),(R (R Z4940 u27 27) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27161 ok27161)
