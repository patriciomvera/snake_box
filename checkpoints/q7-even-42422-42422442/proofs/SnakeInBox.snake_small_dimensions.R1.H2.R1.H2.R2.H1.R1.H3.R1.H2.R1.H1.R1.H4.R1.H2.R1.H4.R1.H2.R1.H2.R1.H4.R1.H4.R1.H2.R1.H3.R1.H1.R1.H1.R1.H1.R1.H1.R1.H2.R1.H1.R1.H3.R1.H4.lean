import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 6715371534432717832222) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 1144052852273938516) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 801730897383931940) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739467) (lf 878300893987373086) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 9372062969021915398174) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 14161330214) (lf 1777753) (lf 1777753)) (node (lf 17114783987) (lf 1540152) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080563219) (lf 918841539252813888) (lf 2080563219) (lf 2080563219)) (node (lf 105565935550622) (lf 139650862661696) (lf 105565935550622) (lf 105565935550622)) (node (lf 1013431976714764448) (lf 91268592222216) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227907)) (node (node (lf 1368227) (lf 12080021532) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 9371810780636921724982) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 130851414065166) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3408183))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 15906250917) (lf 139648580960286) (lf 15906250917) (lf 15906250917)) (node (lf 6510223437) (lf 1098994316951322636) (lf 6510223437) (lf 6510223437)) (node (lf 1071986469257216176) (lf 134151425392676) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1155085) (lf 878301994170105896) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 819747496795750440) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 116012436029496) (lf 680011) (lf 680011)) (node (lf 136905708437720) (lf 15839232108) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14563942549) (lf 109962102210632) (lf 14563942549) (lf 14563942549)) (node (lf 106115557105825) (lf 16643981396) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925351) (lf 846754804666581004) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 1368103) (lf 98961684070428) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 1144014369366638646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016073) (lf 855765297222058004) (lf 16712016073) (lf 16712016073)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 167130062790696) (lf 9150404802561591132190) (lf 167130062790696) (lf 167130062790696)) (node (lf 1990867) (lf 950357387842568212) (lf 1990867) (lf 1990867)) (node (lf 68727597867109) (lf 129753513033766) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 113260302033030) (lf 13826023502) (lf 113260302033030) (lf 113260302033030)) (node (lf 66524816023607) (lf 9371864816135868874792) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056347) (lf 14966833214) (lf 2056347) (lf 2056347)) (node (lf 1144052860663513322) (lf 134156257230956) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 86871821664394) (lf 138551552344148) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115941660810297348) (lf 9371765743541136310324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 855760899175546892) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 57727112241189) (lf 105558753935388) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 8265069192104676802624) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 11409817642) (lf 15906726059) (lf 15906726059)) (lf 3457357))) (node (node (node (lf 13355786375) (lf 109962102112284) (lf 13355786375) (lf 13355786375)) (node (lf 1089971177395601554) (lf 9298059819944828796958) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103367511432038938879508502) (lf 950357388916310052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1135043461982863540) (lf 104465416306736) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3422724115) (lf 1144013272338382900) (lf 3422724115) (lf 3422724115)) (node (lf 138551351550132) (lf 138550545711156) (lf 138551351550132) (lf 138551351550132)) (node (lf 794719) (lf 6493884492663606050824) (lf 794719) (lf 794719)) (lf 2089087)) (node (node (lf 105014166282383) (lf 86867055984668) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512007) (lf 927840484922605620) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 90169483231246) (lf 7047274567) (lf 7047274567)) (lf 3260715)) (node (node (lf 89464347790445215167578120) (lf 113255335444508) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 130306960629957) (lf 9150512912042392404040) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 936856485370658884) (lf 15906726093) (lf 15906726093)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879669925) (lf 756691604454309918) (lf 11879669925) (lf 11879669925)) (node (lf 8781650092566125297806) (lf 950340894362599432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040960233) (lf 855774093315080228) (lf 16040960233) (lf 16040960233))) (node (node (lf 5033287691) (lf 900827138461597726) (lf 5033287691) (lf 5033287691)) (node (lf 134702859460773) (lf 112161460944936) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288969) (lf 116010422566962) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 13959299128) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 1008911880586788928) (lf 1237139) (lf 1237139)) (node (lf 1144019871287656606) (lf 139651399532616) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 876645) (lf 855758700152291336) (lf 876645) (lf 876645)) (lf 3318163)) (node (node (lf 10773132748219717271556) (lf 13690830876) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595147913) (lf 9371846809433940754486) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757367775272) (lf 6567779561946705330196) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3211577))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 12684927117) (lf 7527082316872943042590) (lf 12684927117) (lf 12684927117)) (node (lf 14027448525) (lf 122606285078542) (lf 14027448525) (lf 14027448525)) (node (lf 7852679219) (lf 96768163708966) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474035109892) (lf 1008898681950502947) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105015642742935) (lf 9371765736944066543656) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 134154579509304) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 107764890763326) (lf 2056315) (lf 2056315))) (node (node (lf 972865490509791368) (lf 927853686511222860) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869299194305052832) (lf 138553498501216) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925315) (lf 792721504743063564) (lf 1925315) (lf 1925315)) (lf 3326229)) (node (node (lf 88859811120682653817520134) (lf 1144013269854748700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181295691) (lf 9298276005921082507318) (lf 7181295691) (lf 7181295691)) (node (lf 9150634525732254580904) (lf 12617678868) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 12953460905) (lf 7527136360068471586846) (lf 12953460905) (lf 12953460905)) (node (lf 102762089264516544363790356) (lf 1044951121959649300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 12617859114) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3288457225) (lf 16644595832) (lf 3288457225) (lf 3288457225)) (node (lf 66524279119913) (lf 1134999473396285480) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321741) (lf 1044951125986181200) (lf 6510321741) (lf 6510321741)) (lf 1711436586065756252)) (node (node (lf 1279072873654468620) (lf 1144037463741677664) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 918844288368394372) (lf 8265006135112823734324) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580645) (lf 7674701295563557027852) (lf 16443580645) (lf 16443580645)) (lf 3260709)) (node (node (lf 31338833174537) (lf 1144019866924613660) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 1008911876090396736) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 855781796473192498) (lf 16846250155) (lf 16846250155)) (lf 3440975))) (node (node (node (lf 13356032135) (lf 113260637044764) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 9371864810638310735902) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023641) (lf 1044951123033391140) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 129754184122416) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 878307492667850806) (lf 12013756563) (lf 12013756563)) (node (lf 8523358271) (lf 12214501430) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 6493893499862860808200) (lf 1843423) (lf 1843423)) (lf 14093884494345342271550)) (node (node (lf 8191210140627843072142) (lf 1144001175226662940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 1116991671688134708) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 846773496498749454) (lf 16040927463) (lf 16040927463)) (lf 3211569)) (node (node (lf 97318121824393) (lf 1144027563506122780) (lf 97318121824393) (lf 97318121824393)) (node (lf 8117504253868195217548) (lf 1144024264971288648) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 15839002732) (lf 16980484301) (lf 16980484301)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 12684976293) (lf 98966650126366) (lf 12684976293) (lf 12684976293)) (node (lf 44535523156041) (lf 950373879711924232) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927409) (lf 1044938478649671716) (lf 16040927409) (lf 16040927409))) (node (node (lf 10403029131) (lf 1008895937332641822) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319574692) (lf 138549740404776) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711950553) (lf 1062965522482430002) (lf 16711950553) (lf 16711950553)) (node (lf 66528305946681) (lf 12752224318) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10671546515) (lf 1116998268757762112) (lf 10671546515) (lf 10671546515)) (node (lf 1441187619047669808) (lf 138552156323916) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 936852085713534984) (lf 942183) (lf 942183)) (lf 3178765)) (node (node (lf 12148088997) (lf 16643981340) (lf 12148088997) (lf 12148088997)) (node (lf 128107668906181) (lf 9298077847537477845046) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257833) (lf 90169885884436) (lf 15638257833) (lf 15638257833)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 846773498378748044) (lf 9150395795362336374814) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 123709085556937) (lf 116011094360078) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846348531) (lf 1044926379994841126) (lf 16846348531) (lf 16846348531))) (node (node (lf 1171471) (lf 12080930868) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 8265006128515753967656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056413) (lf 127557510332520) (lf 2056413) (lf 2056413)) (node (lf 8523833459) (lf 114362363281476) (lf 8523833459) (lf 8523833459))) (node (node (lf 118757994430600) (lf 1117004870861127756) (lf 118757994430600) (lf 118757994430600)) (node (lf 581699) (lf 139654889193596) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1098966279404814348) (lf 1876069) (lf 1876069)) (lf 3473693)) (node (node (lf 1035927981128999074) (lf 100061195714588) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15772262603) (lf 9150485886046581620800) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 129752305074196) (lf 7315742795) (lf 7315742795)) (lf 3424585))) (node (node (node (lf 1006706695) (lf 92369915805724) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 9150449838557864919070) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 14161182740) (lf 974937) (lf 974937)) (node (lf 136905641320629) (lf 103365904629808) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5435924489) (lf 17047249022) (lf 5435924489) (lf 5435924489)) (node (lf 4228276267) (lf 9371954888128416448552) (lf 4228276267) (lf 4228276267)) (node (lf 8389369941) (lf 1071986467847127148) (lf 8389369941) (lf 8389369941)) (lf 139104664527037)) (node (node (lf 10551960965571011592206) (lf 756691601501437980) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 7527172400960118521908) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 127552744914956) (lf 15906676933) (lf 15906676933)) (lf 3211559)) (node (node (lf 26940786647049) (lf 1117002666804314140) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082829) (lf 9150593972437638709312) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441399517284) (lf 104464342564920) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391829))) (node (node (node (lf 11342520455) (lf 123158389325852) (lf 11342520455) (lf 11342520455)) (node (lf 31339638464533) (lf 1008893184392724510) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 14161313828) (lf 1728663) (lf 1728663)) (node (lf 7986896951) (lf 11945836594) (lf 7986896951) (lf 7986896951))) (node (node (lf 46731190509573) (lf 107214598209590) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309023) (lf 139650191573046) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 87970057486344) (lf 1843297) (lf 1843297)) (lf 140204310388927)) (node (node (lf 123708011454623) (lf 864783491727163420) (lf 123708011454623) (lf 123708011454623)) (node (lf 57730333745221) (lf 9372062981116543303732) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 9529917454) (lf 16577847527) (lf 16577847527)) (lf 3195187)) (node (node (lf 128104984289445) (lf 1117015860944044060) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898083468) (lf 9372081008709192351820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 747687701855387684) (lf 15906676941) (lf 15906676941)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 15906349227) (lf 10603888670) (lf 15906349227) (lf 15906349227)) (node (lf 5436465225) (lf 87970326142988) (lf 5436465225) (lf 5436465225)) (node (lf 15906513073) (lf 107763145932836) (lf 15906513073) (lf 15906513073))) (node (node (lf 11476787339) (lf 1134996726899245086) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 8264952085320225423400) (lf 1499191) (lf 1499191)) (node (lf 2040025) (lf 14966734898) (lf 2040025) (lf 2040025)) (node (lf 136905775554793) (lf 1044949475376562256) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 1144019869408149568) (lf 12282159239) (lf 12282159239)) (node (lf 175926222979120) (lf 136353267253326) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892581) (lf 114358336749576) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 12148056197) (lf 864790088797028380) (lf 12148056197) (lf 12148056197)) (node (lf 128107132035209) (lf 9298086854736732602422) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 801722101290909716) (lf 15638241481) (lf 15638241481)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877562298508) (lf 7379517371482252951582) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1008921229322191048) (lf 14161133582) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 104464745218086) (lf 2007157) (lf 2007157))) (node (node (lf 86871016292486) (lf 12886237248) (lf 86871016292486) (lf 86871016292486)) (node (lf 35737953558581) (lf 8265042157312772997160) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1728700) (lf 2056403) (lf 2056403)) (node (lf 16980599027) (lf 127557308317776) (lf 16980599027) (lf 16980599027))) (node (node (lf 253979) (lf 1144026463994478659) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 819754093865517108) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 93467883945996) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 1384489) (lf 1144014369366392860) (lf 1384489) (lf 1384489)) (node (lf 15772246155) (lf 9150503900445091135552) (lf 15772246155) (lf 15772246155)) (node (lf 7181262891) (lf 11007164452) (lf 7181262891) (lf 7181262891)) (lf 3244363))) (node (node (node (lf 2617434119) (lf 100066497314844) (lf 2617434119) (lf 2617434119)) (node (lf 819754100241744018) (lf 7600959365160463040542) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 679959) (lf 12617777235) (lf 679959) (lf 679959)) (node (lf 136905641205941) (lf 936852088397889584) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1225023082331226124) (lf 98966985932852) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12953559221) (lf 113261777895476) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 15973638254) (lf 8389369885) (lf 8389369885)) (lf 1139548161054572732)) (node (node (lf 86441664369572064459407374) (lf 864777994168942620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302181895) (lf 8265060178308352278580) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 103364831592462) (lf 15369543845) (lf 15369543845)) (lf 3375401)) (node (node (lf 57727112224777) (lf 1008918473160097820) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 9372062987713613070400) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484331) (lf 134153036365940) (lf 16980484331) (lf 16980484331)) (lf 3539285))) (node (node (node (lf 13490004101) (lf 878294296917508126) (lf 13490004101) (lf 13490004101)) (node (lf 11363716797751741530132) (lf 9150593953745941037086) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023623) (lf 116011094556710) (lf 2023623) (lf 2023623)) (node (lf 16712130803) (lf 134152364916786) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925139) (lf 1135014320695902262) (lf 12147925139) (lf 12147925139)) (node (lf 106115691372703) (lf 12885590080) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 8560027915313891016712) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148553160883421374)) (node (node (lf 319523) (lf 1008898681950502940) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 864791189650931766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 104463134605326) (lf 15503777959) (lf 15503777959)) (lf 3375413)) (node (node (lf 1044931881915957412) (lf 1144050653250650140) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100948774286038799349235726) (lf 1135030259721961556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1648386740300103782) (lf 93469494558756) (lf 1648386740300103782) (lf 1648386740300103782)) (lf 3539297))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 1342130965958639626) (lf 7084306415907579953182) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 131405532684431) (lf 9372063005305799114848) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 9002812838871671652388) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 819744752982736926) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 98967321215016) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 14161362986) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 1062953972912341048) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563207) (lf 927847087293972544) (lf 2080563207) (lf 2080563207)) (node (lf 139650863194294) (lf 123158724870216) (lf 139650863194294) (lf 139650863194294)) (node (lf 1013431976714698912) (lf 846773496096096264) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3252619)) (node (node (lf 1400995) (lf 12214255644) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 7600959378354602573878) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004648) (lf 134149948997646) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3424567))) (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 12685025421) (lf 6715425577628246376478) (lf 12685025421) (lf 12685025421)) (node (lf 6510223433) (lf 9395920908) (lf 6510223433) (lf 6510223433)) (node (lf 130857723101360) (lf 792724797640802342) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1946263563) (lf 878307491728326696) (lf 1946263563) (lf 1946263563)) (node (lf 34638307680279) (lf 8264961092519480180776) (lf 34638307680279) (lf 34638307680279)) (node (lf 679963) (lf 127557509644344) (lf 679963) (lf 679963)) (node (lf 1121531563521933528) (lf 15973449838) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563844233) (lf 109964249694280) (lf 14563844233) (lf 14563844233)) (node (lf 869299194305052832) (lf 16912449620) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990887) (lf 7674485122781442850828) (lf 1990887) (lf 1990887)) (lf 3227925)) (node (node (lf 10846928731713944436742) (lf 1008905279020367900) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1663051) (lf 9150593966940080570422) (lf 1663051) (lf 1663051)) (node (lf 16712016041) (lf 1098959680723943444) (lf 16712016041) (lf 16712016041)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 12953460905) (lf 9297978755151535980574) (lf 12953460905) (lf 12953460905)) (node (lf 1728659) (lf 116008409301012) (lf 1728659) (lf 1728659)) (node (lf 68727597867093) (lf 97867943788586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1006739465) (lf 1335380) (lf 1006739465) (lf 1006739465)) (node (lf 66524279136297) (lf 927833887852838952) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956932425629850) (lf 950373883738456132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072701)) (node (node (lf 1279038238836817932) (lf 139651063988308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115943859833552900) (lf 7527136372163099492404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 9395699724) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 31339370061863) (lf 1008911876090232860) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 9150512907644345892928) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 103365905481776) (lf 16846282987) (lf 16846282987)) (lf 3490125))) (node (node (node (lf 11208351879) (lf 109964249595932) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 9371846796239801221150) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 116009483042852) (lf 1777875) (lf 1777875)) (node (lf 1117027414004498612) (lf 107763951239216) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10134659219) (lf 1144021519816441908) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 846753704886501384) (lf 778319) (lf 778319)) (lf 14093884496544902529118)) (node (node (lf 8191075032088930599054) (lf 1008893184392282140) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503843527) (lf 9150512901047276126260) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 7010510423617259749390) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 97318121824421) (lf 1008919572671741980) (lf 97318121824421) (lf 97318121824421)) (node (lf 121509793800333) (lf 9371873840927309676616) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 13154648132) (lf 16980484325) (lf 16980484325)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 12685025451) (lf 8264898036627138740254) (lf 12685025451) (lf 12685025451)) (node (lf 8781650092566125265038) (lf 950357387037261832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960209) (lf 1044925280483213348) (lf 16040960209) (lf 16040960209))) (node (node (lf 2885902347) (lf 918841536971112478) (lf 2885902347) (lf 2885902347)) (node (lf 134702859460757) (lf 11274977320) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967257) (lf 116011094655026) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957968363702) (lf 15570108472) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302679) (lf 1008913531800387648) (lf 1302679) (lf 1302679)) (node (lf 139650796011678) (lf 13690896460) (lf 139650796011678) (lf 139650796011678)) (node (lf 942181) (lf 1044909887320424456) (lf 942181) (lf 942181)) (lf 3326211)) (node (node (lf 10773348927599102173218) (lf 13825064988) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 119311039013061) (lf 7600977392753112088630) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196222757233557544) (lf 738671706507608084) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 15906349221) (lf 7600869293167915466782) (lf 15906349221) (lf 15906349221)) (node (lf 123709085573321) (lf 950349690858405902) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577896691) (lf 801731996895559718) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758472331) (lf 1008898681950724136) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322663) (lf 7527136365566029725736) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1728568) (lf 1827037) (lf 1827037)) (node (lf 8523849851) (lf 114361960628286) (lf 8523849851) (lf 8523849851))) (node (node (lf 118757994446996) (lf 112163272949836) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115624206496) (lf 139653010145376) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925283) (lf 87970325921804) (lf 1925283) (lf 1925283)) (lf 3375389)) (node (node (lf 100616656707719) (lf 864791188308672540) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302214667) (lf 7527172407557188288576) (lf 5302214667) (lf 5302214667)) (node (lf 1925227) (lf 104463537258516) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 7600923336363444011038) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1062965520469164052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 134151828045866) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435940873) (lf 16912769148) (lf 5435940873) (lf 5435940873)) (node (lf 66524816023593) (lf 1144006672785244200) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 1098994321514725456) (lf 8389402717) (lf 8389402717)) (lf 1711436586065690716)) (node (node (lf 10478164980977407000588) (lf 1135043458626453624) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 9150449850652492824628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 104463000387596) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 57728185999399) (lf 918844280247222300) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 1116998268757901376) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1098976176351641650) (lf 15772246187) (lf 15772246187)) (lf 3457359))) (node (node (node (lf 1122313) (lf 10939432988) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 9150512888952648220702) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 1062965521542905892) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 103366038847538) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 900827140072210486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211743) (lf 123157516910646) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827023) (lf 846754804398145544) (lf 1827023) (lf 1827023)) (lf 115457101795695841518534718)) (node (node (lf 8191210140077751713934) (lf 11274616860) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 1144013269855010868) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 7674638246268285353998) (lf 16577798375) (lf 16577798375)) (lf 3244337)) (node (node (lf 128104984289447) (lf 123151745450012) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707800064226900869260) (lf 9371954905720602493000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2072813) (lf 15973220462) (lf 2072813) (lf 2072813)) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 11476967565) (lf 100066161770526) (lf 11476967565) (lf 11476967565)) (node (lf 53331750412365) (lf 1062965519663857672) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040730801) (lf 1098981674178215972) (lf 16040730801) (lf 16040730801))) (node (node (lf 11476770955) (lf 1008913529518686238) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574676) (lf 139649252048936) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843417) (lf 1071972721737187378) (lf 1843417) (lf 1843417)) (node (lf 13872496543863466164312) (lf 936856487249707076) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 12282159251) (lf 12282159251)) (node (lf 175926223028280) (lf 139651667968076) (lf 175926223028280) (lf 175926223028280)) (node (lf 942187) (lf 1044938476770623496) (lf 942187) (lf 942187)) (lf 3195149)) (node (node (lf 11342749829) (lf 16912449564) (lf 11342749829) (lf 11342749829)) (node (lf 128106595131529) (lf 9371864823832450269238) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 93468420816916) (lf 136904835915977) (lf 136904835915977)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965000868) (lf 9297969747952281223198) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14027432137) (lf 950363984509779982) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 11140530214) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301854223) (lf 13087703092) (lf 5301854223) (lf 5301854223)) (node (lf 1107986125593821334) (lf 9150449844055423057960) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810587) (lf 130856045215854) (lf 1810587) (lf 1810587)) (node (lf 8523833451) (lf 127556503011396) (lf 8523833451) (lf 8523833451))) (node (node (lf 1269787) (lf 1135019267223158860) (lf 1269787) (lf 1269787)) (node (lf 614467) (lf 7084369478396991160372) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 10738565132) (lf 7315726437) (lf 7315726437)) (lf 3490077)) (node (node (lf 1035920284480454790) (lf 1008906378532012060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 9298059838636526469184) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 134150351650836) (lf 7315742763) (lf 7315742763)) (lf 3457353))) (node (node (node (lf 2617319431) (lf 107213658325020) (lf 2617319431) (lf 2617319431)) (node (lf 100617462112403) (lf 9298023791147809767454) (lf 100617462112403) (lf 100617462112403)) (node (lf 729111) (lf 116009618112550) (lf 729111) (lf 729111)) (node (lf 139104664576181) (lf 855780690384846896) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5436219405) (lf 819754099167117364) (lf 5436219405) (lf 5436219405)) (node (lf 1414197357364789274) (lf 100067638165556) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 6241820701) (lf 1099008065611399276) (lf 6241820701) (lf 6241820701)) (lf 139104664395965)) (node (node (lf 10551960982613777399830) (lf 10603446300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 8265042163909842763828) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901)) (lf 3227943)) (node (node (lf 57727649128485) (lf 1135017065582231580) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871749) (lf 9298167925027583557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639370194860933196) (lf 1310776) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3424597))) (node (node (node (lf 13490004103) (lf 136352529055772) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864357) (lf 1116979577060229150) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827015) (lf 14966620196) (lf 1827015) (lf 1827015)) (node (lf 8523800679) (lf 855787295239290930) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 1008906383028650038) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341879) (lf 109964048269376) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 10738532360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555360443678942)) (node (node (lf 15101075617) (lf 918826688060915740) (lf 15101075617) (lf 15101075617)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 936852086116188174) (lf 16040911047) (lf 16040911047)) (lf 3227955)) (node (node (lf 128104447385737) (lf 1135030259721961500) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 1135020364117213262) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 846768000416923684) (lf 16980484301) (lf 16980484301)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 15906201741) (lf 123155906297886) (lf 15906201741) (lf 15906201741)) (node (lf 6510223439) (lf 122606285062156) (lf 6510223439) (lf 6510223439)) (node (lf 15638077617) (lf 114360215797796) (lf 15638077617) (lf 15638077617))) (node (node (lf 11476885643) (lf 1135014319085289502) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 9371756729744811786280) (lf 31339772796967) (lf 31339772796967)) (node (lf 761931) (lf 14161510456) (lf 761931) (lf 761931)) (node (lf 136905641238745) (lf 1062963873886077008) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805764245) (lf 1144021520621748288) (lf 10805764245) (lf 10805764245)) (node (lf 106115691421873) (lf 138552290541646) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925349) (lf 127552476479496) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 15369412773) (lf 900818886352863260) (lf 15369412773) (lf 15369412773)) (node (lf 8560262142083443769540) (lf 9371873831031705026614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241449) (lf 9002812830075578630164) (lf 15638241449) (lf 15638241449)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877964951692) (lf 7527091324072197799966) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 696403) (lf 950349691261059092) (lf 696403) (lf 696403)) (node (lf 68727597867123) (lf 107763280150566) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 927828394254614662) (lf 13087801408) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772813353) (lf 918826688598081576) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728667) (lf 1540191) (lf 1728667) (lf 1728667)) (node (lf 16980599019) (lf 129756331606096) (lf 16980599019) (lf 16980599019))) (node (node (lf 221195) (lf 1144026468625399884) (lf 221195) (lf 221195)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 846773496364531724) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 26940786663461) (lf 900825483422728220) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 9298077853035035983936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 103365234393126) (lf 16040960235) (lf 16040960235)) (lf 3293515))) (node (node (node (lf 4765048839) (lf 107214597963804) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177462849698) (lf 900806792530427934) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 778263) (lf 130856044986478) (lf 778263) (lf 778263)) (node (lf 139104664461493) (lf 1044938479454978096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1225023082331226120) (lf 107214463991860) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 139101174472885) (lf 12080283700) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101305037) (lf 16376291444) (lf 15101305037) (lf 15101305037)) (lf 1139548160517701820)) (node (node (lf 88521357615255) (lf 900806791724777500) (lf 88521357615255) (lf 88521357615255)) (node (lf 6912794631) (lf 9150503893848021368884) (lf 6912794631) (lf 6912794631)) (node (lf 9003074085041038983332) (lf 855771899660582926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162411)) (node (node (lf 31339370061833) (lf 1117004865827602460) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724033677) (lf 9372081002112122585152) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 1540256) (lf 15906726093) (lf 15906726093)) (lf 3359063))) (node (node (node (lf 13490266249) (lf 10940039198) (lf 13490266249) (lf 13490266249)) (node (lf 103915996995749) (lf 9298167906335885885470) (lf 103915996995749) (lf 103915996995749)) (node (lf 1630359) (lf 950363986120392742) (lf 1630359) (lf 1630359)) (node (lf 17114800375) (lf 104466221613112) (lf 17114800375) (lf 17114800375))) (node (node (lf 12147925125) (lf 1144021519950659638) (lf 12147925125) (lf 12147925125)) (node (lf 140200686117047) (lf 123158187999296) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709622460577) (lf 90169080578056) (lf 123709622460577) (lf 123709622460577)) (lf 9408965512754617893054)) (node (node (lf 352291) (lf 1116985074618007580) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 8265006136212335362102) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 7674728318260832927758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506485)) (node (node (lf 1044928033423917192) (lf 1144052852273938460) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 1144037459110920276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648378493627318350) (lf 792723698129174564) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 15771984011) (lf 7379454321087469649950) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125297862) (lf 9372081019704308629600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 97867541135396) (lf 17114718415) (lf 17114718415))) (node (node (lf 5033271307) (lf 878301993499017246) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 100066832859176) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 950357389721616432) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 12751192120) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 105564055699520) (lf 3691241495) (lf 3691241495)) (node (lf 1144019871287656606) (lf 136352864600136) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976446263456) (lf 96766150443016) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3285391)) (node (node (lf 1466531) (lf 12885426204) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 8265042165009354391606) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 103364831641620) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506487))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 15906349233) (lf 7084360459103108497438) (lf 15906349233) (lf 15906349233)) (node (lf 114912858317001) (lf 9396019212) (lf 114912858317001) (lf 114912858317001)) (node (lf 130857454665904) (lf 846773498109362214) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1946263557) (lf 918841537642201128) (lf 1946263557) (lf 1946263557)) (node (lf 93696104730989123407855638) (lf 9150404808059149271080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 614427) (lf 129756532932664) (lf 614427) (lf 614427)) (node (lf 136905708339416) (lf 16376103028) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14563942537) (lf 1135017070347386952) (lf 14563942537) (lf 14563942537)) (node (lf 106115624304816) (lf 17046683732) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 10847144912192706764834) (lf 1116991671687872540) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5302231115) (lf 9298167919530025418806) (lf 5302231115) (lf 5302231115)) (node (lf 15638012073) (lf 9932570644) (lf 15638012073) (lf 15638012073)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 1450153) (lf 9371765731446508404766) (lf 1450153) (lf 1450153)) (node (lf 64327135043605) (lf 116011094409236) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 855777391849963562) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3288457229) (lf 1597524) (lf 3288457229) (lf 3288457229)) (node (lf 35737953542185) (lf 1008898681950863400) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 1098994320709419076) (lf 1810525) (lf 1810525)) (lf 68727732084845)) (node (node (lf 10478164980977407000588) (lf 1117015865977405536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 7600923348458071916596) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 936852085981970444) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 26940786663433) (lf 1116998268757737500) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 9298086860234290741312) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 11812470832) (lf 16040943819) (lf 16040943819)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 112161125400604) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579237) (lf 9150503881753393463326) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827033) (lf 116011094540324) (lf 1827033) (lf 1827033)) (node (lf 1135041812513980596) (lf 114361021104176) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403094675) (lf 864791188308672547) (lf 10403094675) (lf 10403094675)) (node (lf 4362592311) (lf 105565330604086) (lf 4362592311) (lf 4362592311)) (node (lf 1040479) (lf 76974940848136) (lf 1040479) (lf 1040479)) (lf 14093884496544902398014)) (node (node (lf 8191210140627843104918) (lf 1116979577059786780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165191) (lf 9298086853637220974644) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 91268994875406) (lf 7449927719) (lf 7449927719)) (lf 3326251)) (node (node (lf 92919941079177) (lf 1117005965339246620) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 1117002666804412488) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 13959954512) (lf 15906676941) (lf 15906676941)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1138821) (lf 1138821)) (node (lf 11879669901) (lf 9297915704756752678942) (lf 11879669901) (lf 11879669901)) (node (lf 8781650092016033906830) (lf 116007603994632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960177) (lf 1098968476816965668) (lf 16040960177) (lf 16040960177))) (node (node (lf 5033517067) (lf 89620801552414) (lf 5033517067) (lf 5033517067)) (node (lf 134702322458773) (lf 123156577386536) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901705) (lf 950367285460631602) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 15838576696) (lf 2039929) (lf 2039929))) (node (node (lf 1237127) (lf 1116998268757737507) (lf 1237127) (lf 1237127)) (node (lf 1581121) (lf 123158993305676) (lf 1581121) (lf 1581121)) (node (lf 827459) (lf 9127264264) (lf 827459) (lf 827459)) (lf 3350935)) (node (node (lf 10773348921001831055364) (lf 688156) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 918834385179476022) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016103) (lf 846766899831537684) (lf 16712016103) (lf 16712016103)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 15906152589) (lf 810734799982854174) (lf 15906152589) (lf 15906152589)) (node (lf 14027448521) (lf 950350790370050062) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 103365233541158) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758472325) (lf 1008913530189774888) (lf 13758472325) (lf 13758472325)) (node (lf 855784546461073558) (lf 7600923341861002149928) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810643) (lf 1826872) (lf 1810643) (lf 1810643)) (node (lf 8389615723) (lf 127556100358206) (lf 8389615723) (lf 8389615723))) (node (node (lf 118757323341960) (lf 1008918479804039244) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115489988768) (lf 138555109113976) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990851) (lf 882793497290637324) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 127005875314855) (lf 918834384642424860) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 7600959383852160712768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 107762072190996) (lf 7449976939) (lf 7449976939)) (lf 3375433))) (node (node (node (lf 13221798021) (lf 89620801110044) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 864777995511398430) (lf 3691421747) (lf 3691421747)) (node (lf 729171) (lf 1071972719723921428) (lf 729171) (lf 729171)) (node (lf 112434528969722038816768052) (lf 7010564485504485965872) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5436219407) (lf 16913031292) (lf 5436219407) (lf 5436219407)) (node (lf 11511056563710617616424) (lf 9150593959243499175976) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321693) (lf 14161674320) (lf 6510321693) (lf 6510321693)) (lf 14020088513050675347548)) (node (node (lf 1279072873654419468) (lf 1144050657881211000) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1026930679425286276) (lf 9298023803242437673012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 107761535320076) (lf 15638241445) (lf 15638241445)) (lf 3326245)) (node (node (lf 57727112241161) (lf 109956800512028) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 1135012667535818816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 11946688562) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539279))) (node (node (node (lf 4899282953) (lf 13086916636) (lf 4899282953) (lf 4899282953)) (node (lf 64324987412517) (lf 9298086841542593069086) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 1071972720797663268) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 855781789896474674) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 918841538581725238) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 136351656640566) (lf 69823350956087) (lf 69823350956087)) (node (lf 2089183) (lf 78074452492296) (lf 2089183) (lf 2089183)) (lf 140204578889967)) (node (node (lf 12953329823) (lf 810740295393411100) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874309) (lf 9150593965840568942644) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 96766553096206) (lf 15638257863) (lf 15638257863)) (lf 3326257)) (node (node (lf 128104447402121) (lf 136347495596060) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 9372081006510169096264) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 16375873652) (lf 1941709) (lf 1941709)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 15906201765) (lf 105563719991326) (lf 15906201765) (lf 15906201765)) (node (lf 5436465229) (lf 14161084424) (lf 5436465229) (lf 5436465229)) (node (lf 15906709713) (lf 12617809956) (lf 15906709713) (lf 15906709713))) (node (node (lf 13624254603) (lf 1116982328389730334) (lf 13624254603) (lf 13624254603)) (node (lf 1098977826827436180) (lf 6715425583125804515368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885001) (lf 1098994319501459506) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 1044942878306795588) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671546503) (lf 1135012670153392192) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 13825114190) (lf 175926223028272) (lf 175926223028272)) (node (lf 876611) (lf 12617580552) (lf 876611) (lf 876611)) (lf 3244301)) (node (node (lf 15369314469) (lf 17046683676) (lf 15369314469) (lf 15369314469)) (node (lf 128107668971721) (lf 927841584434233398) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915945) (lf 7010555462912068419604) (lf 136904835915945) (lf 136904835915945)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280492531852) (lf 9371756724247253647390) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15101206733) (lf 1071972719321268238) (lf 15101206733) (lf 15101206733)) (node (lf 16846315699) (lf 1044938478783889446) (lf 16846315699) (lf 16846315699))) (node (node (lf 113810124955787) (lf 12215148598) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107989974220062870) (lf 9298023796645367906344) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 134154580099188) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 129755526299716) (lf 1040507) (lf 1040507))) (node (node (lf 2080612379) (lf 1135019269370642508) (lf 2080612379) (lf 2080612379)) (node (lf 1614019) (lf 7527091336166825705524) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 90169349013516) (lf 7852597349) (lf 7852597349)) (lf 3522845)) (node (node (lf 8486322021408760414342) (lf 1116992771199516700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772278987) (lf 9371846814931498893376) (lf 15772278987) (lf 15772278987)) (node (lf 7449960523) (lf 103365100175396) (lf 7449960523) (lf 7449960523)) (lf 3539273))) (node (node (node (lf 2617368583) (lf 1335324) (lf 2617368583) (lf 2617368583)) (node (lf 133602945179827) (lf 9371810767442782191646) (lf 133602945179827) (lf 133602945179827)) (node (lf 680007) (lf 122607358967856) (lf 680007) (lf 680007)) (node (lf 139104933028069) (lf 1044931877552980016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5436219401) (lf 864790095440904244) (lf 5436219401) (lf 5436219401)) (node (lf 1414197357364723738) (lf 105565196386356) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 8389369933) (lf 15839420524) (lf 8389369933) (lf 8389369933)) (lf 1139548161054703836)) (node (node (lf 10551960982613777399822) (lf 810734797835190300) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912811079) (lf 9371846808334429126708) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 134149814779916) (lf 16443547845) (lf 16443547845)) (lf 3260711)) (node (node (lf 31338833158153) (lf 1144024264971190300) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713566560397) (lf 9371954901322555981888) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590604) (lf 104466222415934) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3473749))) (node (node (node (lf 110512261111943) (lf 138551552344092) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325255864341) (lf 1134993975838146590) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023647) (lf 950357389050527782) (lf 2023647) (lf 2023647)) (node (lf 8523800631) (lf 12617924658) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836931262867980292) (lf 1008913531129298998) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8523341855) (lf 112163071557696) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 6125057697579801018376) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443547838)) (node (node (lf 123158188531870) (lf 927833887449874460) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729796874249) (lf 7527136373262611120182) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 12617629710) (lf 16040911015) (lf 16040911015)) (lf 3277107)) (node (node (lf 128104984289417) (lf 1144037459110920220) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028331806735) (lf 1144027563506171982) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 12685025445) (lf 136350046027806) (lf 12685025445) (lf 12685025445)) (node (lf 53331750395977) (lf 950357387305697292) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723298000) (lf 127554355527716) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 13624500363) (lf 1144003926154002462) (lf 13624500363) (lf 13624500363)) (node (lf 34638441930791) (lf 7084369471799921393704) (lf 34638441930791) (lf 34638441930791)) (node (lf 1007709) (lf 116011227922488) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933528) (lf 13960183888) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805764233) (lf 918844288233209928) (lf 10805764233) (lf 10805764233)) (node (lf 106115691421857) (lf 139651802185806) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990885) (lf 720654015100207116) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 15369281669) (lf 918833285130780700) (lf 15369281669) (lf 15369281669)) (node (lf 7969930299079227113608) (lf 1116992771199762486) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899593) (lf 97866467393556) (lf 136904835899593) (lf 136904835899593)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 819741999237611550) (lf 1450033) (lf 1450033)) (node (lf 680003) (lf 950350790772703252) (lf 680003) (lf 680003)) (node (lf 66528306159701) (lf 114360350015526) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113259295359110) (lf 13423370312) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279136309) (lf 9150503887250951602216) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056395) (lf 1827004) (lf 2056395) (lf 2056395)) (node (lf 17114816755) (lf 129757942218856) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579283) (lf 123158389325908) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 9150404814656219037748) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 7674638245168773726220) (lf 7315693637) (lf 7315693637)) (lf 3473695)) (node (node (lf 31338833174565) (lf 918839882200645660) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 9371864829330008408128) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 11141382182) (lf 16846266603) (lf 16846266603)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 105564055535644) (lf 9597689991) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 8265042151815214858270) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 581655) (lf 1826976) (lf 581655) (lf 581655)) (node (lf 1135043461982863588) (lf 12617908272) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1225023082331209736) (lf 1008913530995081268) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 16980123837) (lf 123157382692916) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 5239505895649074839560) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 88521357615247) (lf 918821190502694940) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893181639) (lf 9298077846437966217268) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 936836692953399310) (lf 1892455) (lf 1892455)) (lf 3195179)) (node (node (lf 57728186064937) (lf 1135019264605519900) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510062301325) (lf 9150503904843137646664) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941739) (lf 1044939577892864062) (lf 1941739) (lf 1941739)) (lf 3424599))) (node (node (node (lf 900812293645844612) (lf 13087522846) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915996995733) (lf 9371954882630858309662) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023575) (lf 1062965521677123622) (lf 2023575) (lf 2023575)) (node (lf 16712130791) (lf 127555966140472) (lf 16712130791) (lf 16712130791))) (node (node (lf 98966046916740) (lf 900825489529700416) (lf 98966046916740) (lf 98966046916740)) (node (lf 140200686117023) (lf 136352327729216) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764496) (lf 747672308692598792) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162371)) (node (node (lf 417827) (lf 1134999473395925020) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 9150449851752004452406) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 114358739402766) (lf 1908841) (lf 1908841)) (lf 3522869)) (node (node (lf 1044931881915957384) (lf 92369580261406) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644900102929432590) (lf 1135043453861691476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 8560081973902582349860) (lf 17114718443) (lf 17114718443)) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3228009) (lf 155655) (lf 155655)) (node (lf 128654337392778) (lf 7527028273677414498334) (lf 128654337392778) (lf 128654337392778)) (node (lf 8191291231262545068174) (lf 9372081032898448162936) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 103365099323428) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2885804043) (lf 878307491057238046) (lf 2885804043) (lf 2885804043)) (node (lf 103915996881045) (lf 105564391079976) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901717) (lf 1062965522348212272) (lf 8120901717) (lf 8120901717)) (node (lf 17114783927) (lf 13153894456) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691175943) (lf 107215269298240) (lf 3691175943) (lf 3691175943)) (node (lf 139650863194270) (lf 138551887888456) (lf 139650863194270) (lf 139650863194270)) (node (lf 843877) (lf 801715504221143048) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 1351717) (lf 13422362652) (lf 1351717) (lf 1351717)) (node (lf 114912455614601) (lf 9298059833138968330294) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751456828358694338600) (lf 10738630676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178809))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15906250893) (lf 7379508364282998194206) (lf 15906250893) (lf 15906250893)) (node (lf 123709085573325) (lf 950340894765252622) (lf 123709085573325) (lf 123709085573325)) (node (lf 129757943038128) (lf 8560081975002093977638) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 5167620109) (lf 107213658685480) (lf 5167620109) (lf 5167620109)) (node (lf 105015642841255) (lf 9297978760649094119464) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007643) (lf 130856044576824) (lf 1007643) (lf 1007643)) (node (lf 136905574121688) (lf 7674728344649111994430) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 87970997764232) (lf 1144024269602144328) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115624304800) (lf 136354475212896) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 10847144904496058220550) (lf 1135006070465789980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 9371954895824997842998) (lf 5167996939) (lf 5167996939)) (node (lf 136904835670185) (lf 1098981673104474132) (lf 136904835670185) (lf 136904835670185)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 1581233) (lf 7379562407478526738462) (lf 1581233) (lf 1581233)) (node (lf 102762974726248130400632900) (lf 950367283447365652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 11408965674) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5435940877) (lf 15033983072) (lf 5435940877) (lf 5435940877)) (node (lf 66524816023605) (lf 1116985074618368040) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321749) (lf 14161576004) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675347548)) (node (node (lf 1279072873654468628) (lf 1135030264486920288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1026932878649893058) (lf 864790090139303988) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906709733) (lf 12617613324) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 57727649128487) (lf 1135012667535654940) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 9371873836529263165504) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 103366039699506) (lf 16040943787) (lf 16040943787)) (lf 3408207))) (node (node (node (lf 11208417415) (lf 112163272884252) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579221) (lf 9298077834343338311710) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777863) (lf 950373881590972452) (lf 1777863) (lf 1777863)) (node (lf 1135043461982748852) (lf 127555160834096) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013707411) (lf 864791194952532022) (lf 12013707411) (lf 12013707411)) (node (lf 4362592287) (lf 112162400469046) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 720654014831771656) (lf 778271) (lf 778271)) (lf 14093884496544365527102)) (node (node (lf 8191210140627843104910) (lf 1134993975837704220) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 1008905279020630068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 93468018163726) (lf 6912794663) (lf 6912794663)) (lf 3178801)) (node (node (lf 128104447402149) (lf 1135020364117164060) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 1135017065582329928) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941733) (lf 15570567272) (lf 1941733) (lf 1941733)) (lf 3473755)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 15906250923) (lf 9371702681051725103134) (lf 15906250923) (lf 15906250923)) (node (lf 1712209) (lf 116011094310920) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 11006312484) (lf 16040927441) (lf 16040927441))) (node (node (lf 9597722763) (lf 107212987596830) (lf 9597722763) (lf 9597722763)) (node (lf 846776247694688404) (lf 136350717116456) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101272265) (lf 1044951123972915250) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077753) (lf 16375513144) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1499287) (lf 1116998271643877440) (lf 1499287) (lf 1499287)) (node (lf 35738356228145) (lf 136353133035596) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 882808890184990728) (lf 876647) (lf 876647)) (lf 3293449)) (node (node (lf 10773348927598900822020) (lf 15033171996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 114912455598217) (lf 9150503894947532996662) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 9002749779680795328532) (lf 15638257865) (lf 15638257865)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 15906349197) (lf 8264952079822667284510) (lf 15906349197) (lf 15906349197)) (node (lf 15101206735) (lf 116008006647822) (lf 15101206735) (lf 15101206735)) (node (lf 16443662515) (lf 855775192826708006) (lf 16443662515) (lf 16443662515))) (node (node (lf 112159649513604) (lf 1144021519011135528) (lf 112159649513604) (lf 112159649513604)) (node (lf 1107989974220161190) (lf 864783493069537320) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810635) (lf 116011631607876) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 134153170223166) (lf 1024123) (lf 1024123))) (node (node (lf 118757994446984) (lf 1117004868713644108) (lf 118757994446984) (lf 118757994446984)) (node (lf 565315) (lf 139654620758136) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 936836692819181580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925)) (node (node (lf 819747502366670982) (lf 927841584031383580) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893214411) (lf 900825484228100160) (lf 13893214411) (lf 13893214411)) (node (lf 8255283307) (lf 114359142055956) (lf 8255283307) (lf 8255283307)) (lf 3408201))) (node (node (node (lf 1105927) (lf 107212987154460) (lf 1105927) (lf 1105927)) (node (lf 7717969971) (lf 8265006123018195828766) (lf 7717969971) (lf 7717969971)) (node (lf 729159) (lf 1098994317488193556) (lf 729159) (lf 729159)) (node (lf 139104933028083) (lf 97868346441776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3288440841) (lf 17046986878) (lf 3288440841) (lf 3288440841)) (node (lf 11511308765289750364200) (lf 9298167911833444024360) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6241820749) (lf 1071984268823871592) (lf 6241820749) (lf 6241820749)) (lf 139105067245757)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 9371810779537410097204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 114358605185036) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 31339370061861) (lf 1008916274136809500) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947084) (lf 1144019866924777536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 12617777208) (lf 1941613) (lf 1941613)) (lf 3375445))) (node (node (node (lf 9740205152082650513412) (lf 123156241842204) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 9371873817837565493278) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 1098994318561935396) (lf 2023635) (lf 2023635)) (node (lf 8523800691) (lf 1098976173398360114) (lf 8523800691) (lf 8523800691))) (node (node (lf 46731190509587) (lf 100066497560630) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956063) (lf 138550679928886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 792721504474628104) (lf 1826975) (lf 1826975)) (lf 140204578824383)) (node (node (lf 15100813471) (lf 819747494782369820) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 9371954894725486215220) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 855761998687174670) (lf 15638257831) (lf 15638257831)) (lf 3162419)) (node (node (lf 97318121808009) (lf 139646433132572) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854107422429315212) (lf 9298276018015710412876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 6494001601647080685604) (lf 16980484325) (lf 16980484325)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (node (lf 12684976269) (lf 112160789856286) (lf 12684976269) (lf 12684976269)) (node (lf 53331750412361) (lf 950340894631034892) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906709681) (lf 104464611000356) (lf 15906709681) (lf 15906709681))) (node (node (lf 10403045515) (lf 1116999920575774750) (lf 10403045515) (lf 10403045515)) (node (lf 1098981675319459988) (lf 7084360464600666636328) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777865) (lf 14161428530) (lf 1777865) (lf 1777865)) (node (lf 13872496543862660726840) (lf 13154877508) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282224791) (lf 1135014321366990912) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047669808) (lf 123159127523406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 104462731952136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293453)) (node (node (lf 125906229469349) (lf 819754091852234780) (lf 125906229469349) (lf 125906229469349)) (node (lf 119311039013001) (lf 9150512902146787754038) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712016101) (lf 96766955749396) (lf 16712016101) (lf 16712016101)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877965000844) (lf 7084369466302363254814) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 15101206729) (lf 1098994317085540366) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 12617826342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113810124955783) (lf 13087719478) (lf 113810124955783) (lf 113810124955783)) (node (lf 9076653868811560468630) (lf 9371810772940340330536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1540179) (lf 1728715) (lf 1728715)) (node (lf 17114833147) (lf 134153572876356) (lf 17114833147) (lf 17114833147))) (node (node (lf 237595) (lf 1144026463994478627) (lf 237595) (lf 237595)) (node (lf 1630403) (lf 7600878312461798129716) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 91268860657676) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 1035927981061849222) (lf 1135007169977434140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893197963) (lf 7600977398250670227520) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 855774099891798052) (lf 7449960491) (lf 7449960491)) (lf 3162443))) (node (node (node (lf 4764852231) (lf 1597468) (lf 4764852231) (lf 4764852231)) (node (lf 133602810945683) (lf 7527172388865490616350) (lf 133602810945683) (lf 133602810945683)) (node (lf 974931) (lf 14161281080) (lf 974931) (lf 974931)) (node (lf 139104933028021) (lf 11811618864) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1225023080049508360) (lf 918841538447507508) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1414197356559417370) (lf 112162266251316) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 6241755165) (lf 1099009165123027054) (lf 6241755165) (lf 6241755165)) (lf 1139548161054703804)) (node (node (lf 10551960982613777367054) (lf 819741997224149020) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912860231) (lf 7600977391653600460852) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 792721504877281294) (lf 16443547813) (lf 16443547813)) (lf 3326247)) (node (node (lf 57728185999397) (lf 927853678659469340) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301381) (lf 9298276011418640646208) (lf 121510062301381) (lf 121510062301381)) (node (lf 1639378441399468108) (lf 127555966599272) (lf 1639378441399468108) (lf 1639378441399468108)) (lf 3490133))) (node (node (node (lf 11342520453) (lf 139651063988252) (lf 11342520453) (lf 11342520453)) (node (lf 64324987297813) (lf 1144001175227105310) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826967) (lf 116009617260582) (lf 1826967) (lf 1826967)) (node (lf 7986798647) (lf 104465550524466) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645083369476) (lf 1135007172595253302) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823216672799) (lf 113262583201856) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348688) (lf 738665109437841416) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148555359906676926)) (node (node (lf 303139) (lf 92364614205468) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877828) (lf 7600923349557583544374) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 9002866869972572291086) (lf 16577781927) (lf 16577781927)) (lf 3309875)) (node (node (lf 792726454291169416) (lf 1135043453861691420) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 61028197556239) (lf 9298276019115222040654) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 91270471270436) (lf 69826438291535) (lf 69826438291535)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3228021) (lf 1335435) (lf 1335435)) (node (lf 11879620749) (lf 138549069316126) (lf 11879620749) (lf 11879620749)) (node (lf 5436448841) (lf 936825693877698572) (lf 5436448841) (lf 5436448841)) (node (lf 130857723297968) (lf 129753378816036) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 7453250302387237781643) (lf 1144021518340046878) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 7527091329569755938856) (lf 31339772698647) (lf 31339772698647)) (node (lf 761883) (lf 116011630624824) (lf 761883) (lf 761883)) (node (lf 136905708437736) (lf 15570796648) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10805747849) (lf 927851487487967304) (lf 10805747849) (lf 10805747849)) (node (lf 106115691323553) (lf 15033172052) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876163) (lf 6493893502061884063756) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 8412526037914533249156) (lf 927840484519739420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262138234951729288) (lf 1135007169977679926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 103364025581588) (lf 136904835899561) (lf 136904835899561)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 4362477609) (lf 8264961087021922041886) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 950356288330924052) (lf 1728707) (lf 1728707)) (node (lf 68727329415253) (lf 127554489745446) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 113260302033034) (lf 13691805772) (lf 113260302033034) (lf 113260302033034)) (node (lf 35737953558569) (lf 9298077839840896450600) (lf 35737953558569) (lf 35737953558569)) (node (lf 1663131) (lf 1071972722542493758) (lf 1663131) (lf 1663131)) (node (lf 17114816747) (lf 130857722298476) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579275) (lf 136352529055828) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 9297978767246163886132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 96766418878476) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 22542605918217) (lf 927847081589604380) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 927847081992372288) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 103365502828586) (lf 15906726091) (lf 15906726091)) (lf 3391821))) (node (node (node (lf 11208302727) (lf 107215269134364) (lf 11208302727) (lf 11208302727)) (node (lf 1089970077883973778) (lf 9150485867354883948574) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974871) (lf 950350791846445092) (lf 974871) (lf 974871)) (node (lf 9298276040563618513076) (lf 7231979457584931782704) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1812111379) (lf 1116991674574110772) (lf 1812111379) (lf 1812111379)) (node (lf 16980091061) (lf 136351522422836) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 720652915320127496) (lf 16980353229) (lf 16980353229)) (lf 1139544861982818492)) (node (node (lf 105014166282395) (lf 927828389891653660) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503794375) (lf 9371864822732938641460) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 10738581518) (lf 7449944167) (lf 7449944167)) (lf 3244331)) (node (node (lf 57728185999369) (lf 1144026463994478620) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323533) (lf 927851480038883400) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484331) (lf 12751994942) (lf 16980484331) (lf 16980484331)) (lf 3539287))) (node (node (node (lf 1138699) (lf 810737553727979550) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 9298275992726942973982) (lf 134702859460787) (lf 134702859460787)) (node (lf 9076798002143725928598) (lf 1071972720931880998) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130743) (lf 134153036005432) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 918839888039215168) (lf 1237015) (lf 1237015)) (node (lf 140200551833759) (lf 138551351017536) (lf 140200551833759) (lf 140200551833759)) (node (lf 8302034753247350751392) (lf 8560036922513145774088) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3187075)) (node (node (lf 1351843) (lf 1144006672784883740) (lf 1351843) (lf 1351843)) (node (lf 114912455614661) (lf 9298023804341949300790) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 129751902421006) (lf 66527500509225) (lf 66527500509225)) (lf 3359031)) (node (node (lf 1044931881915941000) (lf 6641584558137745408030) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912858267791) (lf 1144050653250650196) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 96768029491236) (lf 16040943823) (lf 16040943823)) (lf 3228003))))))
set_option maxRecDepth 524288 in
private def p29337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2a81fc6b70de9406e27382f720353b5633682bd1da940f616d832ca077122c26684f4a073138433686b505e640de3728fe309e940d61728312a067093409850318122009a817c6b90db140b633f86a0a057136c21a84fc9f4f165c29785d90d761b527bec1350d560bd40a38f7d1f4d40a67be883ea04f13bc17c902500ba05a2812c4ef05f23fcc7bd813d004d406e355901b1d91408e244842309e5401612582b08e6f1e5c3ce88410fee1cdc3fa900502a5408607c80268e831e843a0501f9b9e37641398db48f0720a43c1501d8cfa19e4297501b9dc63f5a80ccf8b02a5405e3cb879d10821fdc39b87f502a6127c27a4fd385da3f4c7ed4f899f1220fa40fc821103d40563028404a02713b417e816509821bd27facff50e6d404635f86bd0a5d3f9622086bd0c6d1cfe39f8fe50629403e0828fc4a01b02840a4500b8fee1fd212cc0e704b1402609b8146a00f137436c4f9b8b2e3e6a802c45309e9400e1268e74a003194432c852e9ff719ec276864f0caa1adc7fd4fa388763e8a7ffc5490cc93ff635786c89ff71bcc7fcc5fd0c0214ba7fbc49902553fbe2728fee9feb21043f74fa789ca3e9a7f9c4ef05f23fc608b81649fdf13d43f788411f4f1cdc41f8fa69fdb12647cc4fd189ca3f427d4c4d91f513fae7658fe986263f9e3fa8fe58fee1e727d5c4950b421a923e8cfab0fa13f8e3f78fe1908220fa7efc4df1fbb17a436d4fdb89ca19d417686e49fb303cc7da4fd789ca19d417b86e49f530bbc7d44fd58dca3f4e41f88410f2e0c4a7e8c4cb1f0a3ebc41a8451106e1fc427a4fcf82721abc2738105049a0bc4169878f106e1ce40a94fcd8cea0bb47d74fa589d23e927e5c35d07413f2677f86c89f8f20dc41a4fc589ce0b9c09c81529f8720e43e9844a9f831fc47654fbf86fa3ef63e88fbb906e1eba7dcc6c91dfe3b2a7dbc24d05a53e8624c8fa08fa720a43e94fb589a63ece21d848308963ec67848eca9f5f13943558f850dca3eb641a8fab906e210a7d4c4e50d563e1441a88370e72210c7d3c15308be1b927d2c4911f253e8e22587d310521cbc0a34fa182da3e7e085812a9f3b1b2427a8eff9dfe20d27cdc67b09da163429786bf0bfa1bca7ccc10f02553e5e32786550a5d3e563fb873e8e5b20dc3964f9389ba14027c8c6951f1f1fd43fb882a9f1b0bac76c8f8b86261cdc7c4c8410f2d3e1e087868705613e1635586c89f0704d476c8f81828e3dfe39b8f7d90821caa7bdc13f02c9063601c818c9ef30edc77945798af215dc23f4f778d0e1bd2295c5270a5603a412f4f758a56148402f81b28723152c1c885a89ee72a0c16c8a869e9f15bc7a74f7188fa04b27b5c1851ed53dbe2db8f689edb15bc0f58f4289f7119c23484fa9ed7039c1428f289ed3021c1014f6782c20c027b2c75b0e851ea63f687a89ec71d3c3a14f6187c6130a7afc5b30ba93d762b5852e9eb70d840134f59810602a27abc1850a42149c0db801704c13d5617382e514453cbe3a28f2f04813d4e0c28015003a06dc29182609ea316b42e84f11809603f2353c04b1e211a7e34f84690d4d201e41088069e9f018c0db471390621c4a7a6c75f0b7e3c9237ec6fd00113d2e2e484c29e93207c7a3c821101d15061978541088a0d0a1e9c3e107a6130a3b7c82f0edd3d1625e83ec8dbf1dcc410875e8daf1b5c25886de869f0cd41a747a780d211fa382c0e10f4e1c1439280f68dff16cc0bd86fe9e87018c0d94f2f90621da237fc08307961bfa409c01701f91bfe2e9880b0dfe3cba386c70d10251d3e417874e8ea705fc0268559033d1c0e40585d28b7f1c0c3a94573866e0194201857306cd16f62de85bf09853d061208f3f8e9e20bc3b34f3d82320ad279dc7510ebb20c43ae47758e0a1dd23c3c76f105e1e1a388c75b0e211dc619a804d0ab20d2a393c335009a15641a6470981ee1c24393475b905e1d6a1f8c8310ee10fae1f884af07d53ce62ea8f3781523cd640887178fda1c5a799c7151e6320843d24f2f8eb6080a796c80f0e8f20843a34f2b8a7e00d40c74f298c5e097a3ffc7030ffe145a793c75b105e202a792c17b00aa069a791c8410e6d0306230873b10521f7205fc0bf002a0302790c62f0506198a78fc0530ac6069a78ec09d09853c6e31785490cb93c6604c85c1040d3c5e41388290f3513ee27484fb0de612f420247b3903a1eca78ac4e90922140277ac4eb1de90e461c8838108fd3c4e76e816b027e009a788c3350aaa0d3a787c5c50b86130a786c49702593c2e24b812e9e131fc42c5c8370fa116262c585070b113c1e2698449028a3c163e988290e5d3c0e266814509e63c063968eff906e1fc277ec3a507993bee0b989589df3123c274842b1de612bc27e445b88be116c3724ef789d60d741d78425080d3bd61ae840a9de70d74274842b080d3bc6274843109b613f2777c3af07cd3bb631a825e9dd7171c1034ee9893204ba773c4e702721ad40aa8ee58dca3b8e39f87f7109104c609b82d2824f04c423581269dc316cc2e84edf8abe16dc2fd4edd822204f40b54edb858e0c4a76cc4e7026a3b322f7c5df0bde14ba76bc2b905ca3b5612682a49da711e42348ed180f60e7a767c24d04f13b361758ec89d97138424184c709e93b2608281528123024404a84c29d8f039c12e4ec582ee0632761c043015d) (ReplayFast.packedGroup 6 0x3c1a41bc4e11e0520c609c90b8905f121485a4829898e3eca413c48b2071208615c8ece903b0bd4773481b885a405240cc4e1204506362a2818c902b13647c2480d89c240ea404c5331ea120060bc8f688ffb073478f47f782ee3caa3d0c16f1df505562738154834705e40d144f989c213e2128c17d04a1069e0bc81a6834b05e40d2420382f6080a19fc32f067d0d06197834086870cbc1a1418b82ee062a0c7c177031d0fe627183f8889710ec22544478876111a27bc4e109ed1b9627286e482b3139c0ac415189ce05420abc4e702ad1b9e27286e68dc7139437146eb89ca1baa1fec4e307f90fee27183fa831305dc0c447938f421e4a3bec7a10ef91f7e3fb87de8e671fdc399470190421c02391c8210e451f9641887e48e8b20c43a247fb906220323e0c81d0f811c7640e871c8f6f20a43db47dd9052209a3dec8370f791efe41b87be8f2b21043ee478d90821e32385c7950e151fb63ca881a8fd71e5440447ab8f2a1eaa3ddc7ed0f751c3e3f6870e8f1720643c5472590321c9228bc82f0a2d0eb641783ac8dfb20bc37e47e9905e205228bc7fb0a2d1f9e40085168fcb1ff428b44a98fd612a23f1c7e709511f863f284a88fbf1fa425447dd8fc212a23dec7e3095111863ef84608f6f1f7423043ad8f6e0eb23ddc7bb07591ee63dc83ac8e171ef41d640098e160022380c701001141ae33586b5027241aa0d4c56302f206a288bc10502a7139c0a944f389c213ca88ac01d04bd444e08581648dd313943744ecd89ce3b32860c49921813dee2778f7a84b3061412c4f9389da3e4a2a0c0370a813d3e0c08f4e9edf05ec7b74f4383023d0a78cc1831e313c862ab8f209e5306147944eed830a3bb2775c1831dd5067e0bf819e868f0cd41a3434d866a0d3231bc4410c6d03ae22180ea836b06040da41b7830206da281c4e90a051406274850089ff13a427f44fd89d213f20d9c181036506c60c081b0835f06040d743bb86720eea1a4c33506910d2e19a834a880f13ac203450589d214121b3c33706cd081e0c18206881313ac204440589d61012205c4eb08151036275840c8df713b437d46f389da1bca37bc4ed0ded097e0c2825e84c30614130425d830a097212dc18504b53b1e0c28ec6a223043c774416989de05a20b1c4ef02c50596277816482cf13bc0b346f589da1bd237cc4ed0df143e624790f8a21f0bec82a4f6d83023db2778c48f1de13b762778edca16b107c85a507f8d421a7c83f86791f4d05ae277816a86bf0d7c23f510d82a212941fc510b875e0fb2884c2ff1fe1441e35b8f76a20b13ac1ae847ea20718e435151018afa0df287fc27504ee381a87ec78f0e7143ee1c4847e9f87192c7e150f989d2136c21884fea1ef13a424a84370a093d1e2e987a59e8e1e9287ac4d9201143ae32590eaa1e704d480d47c38fee1f0a7e1c43b09b23f0a878c7d7107540ae274902a9f770d4c77e83791f761efa877c10f02593f0e36480f31f8543b633d86a10d4a19447cd50eb89b2429a27ac4e109e943a6161866d0d29439e3578f9ca1cb136c21383e6a1c7209434950e181da04aa86fc7970629437635d86b90a5d1ec641487b0a0f3195c83c50dba15a0c4286cc7f920121cd63d08734a1af137482047f58596138481d87f50fee1e7486ac23f0631434e145812aa0a3139435a9050907f2104272883f0dc943462748f92a19f0b2c189477390421dca866c5e90dad432e33f90c98cae1a82863c6b509ca0bcc33a86e4a18b133435a813705ea3fbe7f790c388a6114477250c18cfe1a9285fc6b505e640ca85ec6570d3d42ee0538d2ea173122c35a82f51fdd42de161866d0d2d42d62bf806d067a0df27bbc4ef05fe3dda859c65b0da942c63e287ac889310ec22450af814e0522856c72d0f31418e26b90629f47134c7d150ab89321a82854c6a50ada11fa853c0f31f45429633d86a0a14703cc0a350a184de051a383c0090fda1c1a84fc5470a5d3b2627382f71d9142760ef8cfaa13710ec076844aa02b0d7480a509988f604a284bc72d0e351f5e3fb87d68e3f1e8438f509580ca02f23e2c8410f89424e26e909189d205bc2498500a11f19ec7fd8fe58d3a3f947cd508d894e12740a3508b88660faa844c43b090e03cc32384d30895421e2bf848d00da0d4c20c837aa10b1e7c18c508388d611f4350508189be17a436a507f8cfa163434e507d89be1b5283dc4ed0cf61bd283cc6d70d42178c2ec901ca0ef137c36d50758fea1fdc3ce8318a0e710b477a501989ce406241ac695055f0abc41a50719db6415c837cfc70f3141b635a906b85ea3b962728ee4a0d3412c34a4fd589ca3f52833c6451f39419623d84790561418e0538144a0c30ebc261505f897e0fba7c8c48b1d96191c7c8503789c2132c3559036a0bb1cac0a4505b81e6134c3238fa2855f20dc41242ad855a11f415750598e661fdc41d50578d5e19143644ee59dca054a82ac687207f13b481f50538876190c22550518cd60ba47ea504f880202fa7c4cf890629413606283149fe312cc2558ff0a097162c41250498c8e1a52823c66b1f5d3e76270848b09963e723c0c2d30f021e3e41b878ea08b10ec19e84468eff21043bf47db90821f6c23050438d021a14297500f85d63e2e7c5900e9faf129c7eb504189d210dc24784fc8f3f1e843cf47cb903a)) (q (ReplayFast.packedGroup 6 0x10142c8859b08f247c2951c5850fd61d323dfc33d098e3bf43df912ea5431ad492e529f897a0f9a94ec46b08f60e7a8fed1fd222d4a6e3238deca533149c33152978cea40da87ed0fd05a54a5609e811102c94a4e3258828a23b1eac19f50b9827a447276ac1390d5e1e023c2c2f1020a3b5409c87851f2a056241bd089163d0f3e24184d30842029c27988370fe212943df858b079e42e422552918be60fba3bdd08901e61dea947c093251b00ec057528b84664a2611d92878126081a834c48720d14a162f586daa507121c82d5281a1122c92939ced524e645f2896c64b1659045608a912ca4ff029c898527da17e1e3c42190c68f03093417887811da949ee336866b137145c68b8850108d211ac8095171896612c417e917124f30bf437a525189b6494293bc48f086e141293ac33d0c863ada76ac1051da949ce7ca8784a4e319148734ed585e23b5241ac4cb10693b3e3a387148ef71dec76748358c8a20d25b3c6450c862d9a937c5eb047549b62918662a4d70bcc17a8a12a4d317ac119526780960d3a932c49d09e90e567f184f2870b0e541c2847e8adb15b42b5847ea4c7155c331521b8a92486a930c17b0319497e7528e7504da385292ed23709e5496e19e8448a4b343c47c24f8f8d2a3e3c27952578cd619b45d35255867a44c2929c42f0a051dee3eb877aa4a310d4281524f967a190c59f4835906a415a6abc13709b20522673cd1d19ce033c6ab524d891620da8dcc4cd2371488e26692231019492e904839aa493196c36b52478e1a174a922c5d31e4e080a921c5d30496202c16b92418eb6080a91fc5e91ddd48f635582f520763eb4372523b8e5a052291cc67f1f5548de41f87eea46b051c919c7330f2148c67fa92029f831cb47e0522f89be17a41f3522d89a6436686c8eca8efb04dc908427988961f643be8278a45710840538836a453190c34a5227892a16841cd522589a63b2c911c7f10e5a46e2910d03b1f8e1ce285cc639217141b633a906ca43f3f1c364521d8132009a3dcc7ff0f71486e2a386d6a433151c34f4f81826a3e048be52178d563f0a90ac64321cd484e3f8872d21e948463968146a41f12bc27e520d8c5e198a7ebcfd70fdd482e2148408a41301041a752078672130a902c06d01b5480e26384f2a403181420251ff9e461fbc40c51fd9fea3b2a2cfc59f0d3d47ee3258ffca3f319fc85282fb0d4a1bd437c865923ef15a480851f58dea1be485286a50d7e1af48f9c5690a9214ba8f8d0110de547be09c82f50d6a3fba8f6c54f23d716ec29751e98b4e1a928f3c0b301ad47960598150a3c70bec80886f4a3c3074472b47ab8f561d328efc5510695477619e80f31081474637986f50bea0b8c8e883fca3b704fc05a81629d9304d476451d9826a054a8ebc36708fd448e0829122a3ab02cc89f5131899e3bf48988446a097412c34951d38d5e1e528e8c7cd0e8205528e7c05d017947363db8844a3971cac79187c522ff45fc0a851c98a46197a8e3c555068d1e4e16987931079471680584f4a387043403e4d5d816635728e0c2bd0d2946fe087812ea37b0d7420251bb80e2043409451b9826a051a8dbd00b09ed46d6038810d231146ce30286f2a363011c1a451af8932467c8d6c47d025546ae25f83eca353168c85e51a7893241fa8d2c047234715541a651a1816605528cfc499233b168c352519b8b461a7a8ccc34d0aa20fb28cbc063036d46562bf90b69ddf10a477747038a2e1c0a8c9c5b10f29464633d86a4a31f1adc8c6c67b0de5462e233847b02591c2e33a912880131c2c0045189893204b28c3c559069d3e463368f90a30b0a3c78d8296a30711f40975181821604ba8bfc45d07f145f61788139222d45ee33c825aa2f30ff41fd845d094a05428bbc2ff02c93efe19e84cf1f7e11228bac0b3103945ce023834aa2e311f40b25143885a450a8a4c353016645243d8837aa2df045c34382ff056145b625e83eea2d702841f75169879e1f0439851238272448a8b3c7cb0e79459686e84c2a13718e484d516388be1a528b0c4790d49457e020803b07d5457625283cca0d3422432390688c6f1a0c12a8636a2b7129c3724fd79e463f847eb8ec8a2b314bc8abc3b50bfe10128aac8431f8e40ea8a9c5ad0a6616148a8c5d30ff620128a7c6ab0cd61b8a8a6c58b088d452e291865c86fb0df47decfbd088d44960899124a2931cec3e48f68a28f1ad48a2c66b0dc9450e1ae8406a28319ac81b513f86a60fe23f2c5830fca201289ec041069144ee24885049f4f04647d35139892213f289bc6ab0d8d3c267848446a26b3f8c27a51338892162c3f884f4a2631f043ea512f8fe213ca896c111004d44ae33591298d561b92893c06b06f1449612980ea8ccf15541a546618cce147433051238d6a0bc47725121894a0fe288fc4f31e12112a88ec11101d5446e2ba81b6a2331d1c762510d81620fe285cc5cf0dad42d635b86f68fcf1c1c3f350a78d0e1bd281dc4d91ff93cf60d58f3ca0733c8c3f784f8a04f1adc37950258a960d1a811c3b3004d405e33f86a2a02b0d741cd4fb982323ece030847e9f4f044c0134f7d8b1a3e9a7b4c4e322193d4624c90ec9e57134c8534f1f822e4092789c117204d3c1e2658fb89e0713647be4efb89c2405a39bc4e10e6d1c1613487049dcf13bc78948418876) (ReplayFast.packedGroup 6 0x107419e8f0909e54fce02f81b6a533146c94c53f18c8e112a837d06f06294fbe005800d01713f2e247842b1f954fb61d280b302a2459c1fc53eb8c720a5a2c8c5910b3640425a6cb4d0c8a190c5a34b4d969a191c5e653e9832207da9f3c337087e11fa9f2ce871d1a0f2c6a140eb821203aa8d6c46923594f8e0c2818105654f86237844104be0aca84cc46721314f2e17393caa7bf0e841ce854b069d4f7602e803b00f941262439048a7b7210c3c782d2a7b310ec26787bca7af21ac436802690b7216c42c80269f7b3ef41bb51d38272474a9eac297051e18bc13053d39106221401348999132226c01353cf85d24f3a9e8c66b05de3eba9e7c66b099e190c7d753cd85d20b944dc525b899e496a9e5c2e505d2291299dc18126753f5e2668fd68f0304e43c050af89ae42ba7dfc4851f7d3c1e3258f06a5cf0b64973511f898e447a709c2751c251eee19987ba875b0ccc1d64fa9826a3ea29d9c4ed27654f2616d93aea78f1aac7ed52d789b64b5a96fc10b25bd0aa603382a8a78b12448525177822e45da40dc4ed103506360bb818ca5ab124c96a517182e245c29e1c4dd22714f0635a82e922894efe12582d7040208dc13d8234a77b043c97c53bb85823e329dcc4871f8548960799224a7470b4c3c8878f1f2a210c9d152a9881610241b292a88d0b1a1434090111ff21bda9dbcf2309ce1abc7e2813908b21e529dac297051e18bc32e4fc3a1d6129c7e153b3887e0cdc24c867b08fd4ec617888b6a75f195c36b53ad83660aca872c335067243929d5c2d906594ea6248850189b614029d3c67b26114a8636084c29b4719ac9504d8f9b12368c1328d8ea74b130436d439f866a0cdc24b839ea74704e49d0c2f5273f1b9422f8152a73b12147954ed1892e0cd419b85a51da14e6e276843f066e4e36343938ca3430bd48d04929885248ba48fc40f244e48bc4948413083a247a494c929082e2472917c335067248ba9ccc33506724e5e26f9290a72b0ce419b9200a72717ac16f86d6a44f0cd419b9226a59b131c9669202a7231264865538f893210fc19b867f271b043c23f538b82163fda918d23102a54e2608b82b4a70f064412181fe9f0703cc2698f82a70b195c9c1c49921494e0611086d6924f24ec493833d12854dfe0c88290a02b10b480a537d8ad2170c29751f5892219ec8fa4f9389263e4a9bdcfe3218d4de627b8ff502a94dde5598aaf0c862ad29bac8cb119a14ba0fdc1b703f54dce2e6852e8ffb05e43fe5351861a13b4277830726a233029b8d0010d451196274847709de11940ba812aa6df41d4765530d9eca4c329b6c56f03611efe24687bea6bf07b49af470f8e1e1d2a9b5c0ab004d4da61cc807ca6cf15bc0da5365949a0cf45235363816630a237fc53d0dfd4d8636f8250a6bf15bc02f81b4a6bb16cc101535b8aea06c2892c0f922494d662db9240a6af28540598af6a6ab16b42e9535385de0bdc572535189da13bc9a7c2e705d228829a6d1ef13294d2e01e807ca693017c0d9534780be06ba9a2c05f268715bc0d944ab896a12ac94253419dc61baa62ecc5d1979448e33a9122975f12245d7533f899647ba99ec24524dd4cee0d9801b0a5d4ce650a82f516014cde18382b0a66b014c98f53338b664bea998c1e9265f017c996c5750365317616c84e909de05d462e532b810e080a994c5b704054c9e2af8584a64b015498f532395260bd44fe532180aa069a98fc565034d4c7602a8563034d4c562e39314a637026477553198d4a1a842c6900085030a0409652038906480a98bc675090640da98ac5750c0d4c4e27484ef02e94c463f58756a61f15d47a1530d80620622985c4930a014c2624c86a49c2709c4709530780563b12982c53f26024c0e79685d2a547157c29c92a3260300c476252ff871e1dc297ec5070a1e174a97dc083040540e6059841b2072055297cc49302e604aa154c47d0de61bd42ba82a9036d4bde317825ca57300ec95c52f59b0e36e41388dd29b5f36bc70d82711d110d8e30183630809459626f9164a5e70e4c2a580410699479e20a91e6812f039404b8026a55f122495752f1891213e2685c4cd1fd213d267fc0410a960e4c1a54cf999fe382c6fa81c919f133fe68581bd03aa33fa685cd0b037e38c2977c5510aaa1b5a3dfc41d0f7d4bb600780aea5d7181421c8626a5d30a5c0738260a5cf090c19252e584420c92943c5c7250d447e241911ea5c70b4472452e18e3e1fe296fc16d02c94b7616e92db848e0c92918c48324614b6605380dca5af109c27e52d582e6434291dd23b0e714b4e1268e70a5a3010c09652cf826e3caa966cf01029144be396912ea5970b446e04e6f84ca36e2701c07700e2009a700c9a5049a26d26cdcdd104ca36da6ccc01d01f936266cc8d9b1c0609d46c44d9b84e609c46cd4d999cde366413b8e00a32f010c07e414d8aea465a0a1c143093e0532964c56b0d154b1e24584f4a58b0fec961c49b09e54b0626484f2a57f02dc05a8026a57b011c95c52bb8192357a95cc08f015d4ade04980aea56b10e4959c6270802187a8f8c42923e13f5e7eb84f4a56317a431352af899613ca250c73d0f961cec27380b306a61edc25083f88cbf18bc2a7865ea55b17bc36d52ab84b618d431986f4a5530edc01352a7a0861be2952c08f017947c630283af0c4a))) (q (q (ReplayFast.packedGroup 6 0x4b0aa83c41b29e54bc621192f0aa0b0b1418c5503883613dca7987eeaa03168434f4f69883602cc244881906a61fbc96187c51ed120fe41f8796a4cb155c3324efb85de1e5c3ce8efb1fc2402c932845aa9ff1aac15c8fd2a9fb19f435254fb8b261a92a7cc6ab0d9535ae69180cf1ad50c5e15f8316a36f46dc42454f78036008419b80b9080d53d62cb869ea9e71f1479180b32243055c0aa845d22414fc624593f0a09b122c82654eb8b3253aa94ec497253a04b2a78c0c31a2d53be0c88a92a9db132c82b54eb8b1e14ba903c43f240d53a608f81fca9cf106c5d654e5860e0ad2a71c10f266d53862658f84a11717a484554df8bd210cc1f354dd8882198aa6dc0b308363da2900cab50afe01b4843837b178a0d449004fb99f7201f2a6cc0731e19535e2f986dca383191c8e053f1898e4fc2a6aceff0d95534e59c8b9f0c8e2cfaa68c4c7088d533e0598b76a99b0ebc21483eca4170ebc905506189d64182a65c0b322f110961d7842523794b0e39e8f230f961fbc96183f8a993106c26484f30fde3c8c3e294c2a98f127c27954c58d0e0bec37c54c3874a45fe059917ea58b1cf479187cb0fde4b12900c3af08524802a60c3af103552fe1618dd2a97352e4421504ba096112a818c471021a40c2771cee302b1460e2349182a97b0cec0768448a9771adc7ef46858d0a1bd21acc3590fcd52e63c782d4869f15441a754b7858e2b72a51cfd529460c4aa5ac04901f952ce18a879729633f849e051a38096468aa57c9b1067a26b2826c823209a20aaa56c7ed0ead52ae1778312a95347143ce54a7a8f62b72a52c10505d6055a7f3cfe71d9541367f0900b20990ade0c28181056d528e3cc872d2119528616f8ddaa923071499a548f9e463f12a43c6b72101487e35784d1243d520e1a9841106f151de050814aa8931f343a081508fa344ac3e89494a453121c9145195891a4652856c315215a05228ccc3091ba12106053833d1081414e8149008a09b49948a2500f9ba60b0457746dfa3320fa2043c0871651040609c93a2810f520c04386df201e098c1868b1f0c865124080903b106620f4791879f2099403e04390528e1303843844087a906098c8078086a76f16c42e950538dbe263a043c48b290a1fc47e387ef0f1a3c8c2658139010d2e3629c818e8eef37b46f3868f1ba51b7e24986df0c8613447fe883310763c8c3eb8fc5291e414a36fc98d0926520c13186df0c8613641738ffd020220cc79194908dbf124ca4186df0a0a10d49dd842f28ee2e3236fc49304c63e64076948702031cd441e872b0f1a3c8c26c93bb026a021e17386af1ffa4edc7e282d502aa0b4c365863b0b62040404386de8e131c243bb549f89a2190c7fe51a182724682826c13509b205248268154a93b02fc6af549b85ce41ba39fc73f02a5526627d8605085e12bc258840508f21bcaa4bc48b2909521e09a9486a92b1344829549389a23ff2807c2c1201d41be357906f0d91524609a8153028e523e07f90e0a91b109c27f548b81da3e8aa44cf170625521e26c8146a90b132c27a50858fda1d327c7c48b1f1d3b6e3238eda905b421441646df84a21b7c1015483861a0b846ed5481a0b20522a3fcdc519e607446dc51cb81660e948e58148a8fb08fc4b5547b890e191ca3d529ba536269a8b4c0a722d242baa3dc1351e5551e63238ae0a8ef2e7c9f68b94a8eb0cf4a3a545f874a517aa3ac487099e111a6b6cd3f1a0a030c6b6435f8d120d7aa30c0b3074a5182a39c23f151951c62a88346a8df1adca36c3010de9426684c8404a8d7043ca34c07b1e19519e32d86530a5d458e1838eaa9db70b1c09c82e71db6114c80c4edb85ce04e41638edb2032458c3cd5465858e4142a31c48f085613f2a30c15722ce517a77ec4151df94fb605983a509aa139c09c82e70d5e05549f6873908b21ef28b1c7dd22c5517e20a83f8a3ab107c1d291d4a8bb1914a2dc64315b55166247835d08560e727adc3371eb5510e322944281b71c6406d524b88560d74247924b1f95494e3e9844689f71814217925309f613f29f6c4e727d9515e7fc86f2a8ab1a1c37953ed874a02cc20a93ed02a21154a29c7bd0e71514633682c10d29513e1d293d8a76b0a5c2a793b4a89b190c364544b8d6e4a12a24c2e715f5511e022940ca39314648e447938f263ff29fec17f27f95116292852d0d164f9a950c52d0a520ce495054438c862daaa20d349025d50fe047943d80ba02e2a1dc2b5055a1a0c12f5187809a461aa1cc349068e1dc4020854b03fd50de30586f28fc31edc3f05435a5de0d1aa19c049033d50c60c88296a5d34ba4148542f811e02e2a16c0e704bd50ae8918b3a835f06bc0d880670af1027604e8206a85306ac0fb542782fe060c1185053890e414aa12c553033d508e2e08206a57733cc95d8dc4a843091c196541f88d211ac158541d81660fe2a0dc2fb214d506628d85270cb9044e15682b50226097aa0bc1f927e607faa0ac047069d504e34386f8a3a7139c8e9541188264b02a07c5cf046d50362ab819ea8170bd459554098c72092c14954078d6e1b6a944c2330d764a22a02c5550735500e77f8ffc9673190c3228b38a8030bec19253ff8afa19a434953fd830608ca9fdc19904754fe62ee852ea5d74bac30f53f785ea451a8e0c66d23814fd602f807c9e13) (ReplayFast.packedGroup 6 0x3f4aafcc019003e02f2afbc5b3010602a4afac711040551e66949478abe7289c19e8a2cabe3110412f50fd85e2551c09c90fcabdf042c0b155ed8cda0414178848d016604e40acc4a102b157ae6948a30a8f351e45194d299a5229fc3258a729a5319143238a7499df34a40618ceeabd30b9c1728a129e673ccc05454798c8628b29c6c4ed27193ece0868fb2969b2d345eb8bcb0c962d2a1c3c38700c20d9aa2ed45d28f22c8aaf3ca1505e22b92af2c10f02160c02818c109206141263359048a1ef0bbc09a86ab1faa117c80c4fb9a222043c7fb803d0cfe124c2748f15233e43dc2568fb8abc7190c81d90f12929578680d8b28abbf3a0470a81bd1c6d577630895acabb704fc0b155d99d4a1a3c74f50ff86360c7c6ed4d9f9b3e43fc73f551785f61a1ca8b8f86a493107c19e837c8bc7178c92455d78bfe46f2aead3090a924e0aae9c2b91f19574609a90eb2146523e229948f0e55428e26990a2ab9f126433d810b09de05bc98584ad096212cc23f918d0ae6058aae6c16f2b2947a624c91e88f0f0b3c3c39580ab9714fc980552989ba54a2ae4c67f0561571e08782b0ab8b1914747548d89b65232ae1cfed222200f407e55c18a3215bcadfc6650d4556f60f59342aaaf555c0b453a38d6a04e417a93a2ab7703f409655b98d6a0bcc9edc24d27b6431aadbc6af026156d6742831b1cad41e624c9078ab6717ac9d7514189164502a54d4a90629471622891c4ab5f40ec076824b2b5718e414a5529ab5e4f0a251c4e70f921f343db87410945442616f944aa12b08dc1438234897705bc24995ab2a510ffe0b78493022e13a434382ff22ee4424a948f7b097613fc23f83ff2129528e33a82ed294556c603481b2ab5f1adc33d94371ff61b52ad6cf9b0d7a4632ad5d55502c956a60c88201046920d633688348f271abc3c94f75a2223fb408784990cf61adc852918d2182193c32a8f6b0ad214bc15981ed1ee9456e245913527813bee3cb8efb0e6e3f84228915a8db31b6434f86a10ad64372ad3c10d00e63c2a861d0c327421fbaad2c47108c604b22f2c5e50a5d568e05580ad004d3d36120876b0b7e4c92400cf4d1001568633d86f8ab3f15bc7a15373887e110425b84b926e556766c28dd904ea373aacdc54b06994cae2d9932aab330f0c1b7833eab2f0e341a3559589261412ac9cdd505a236faac8c76f2b01563e3f685faab1b17b41f5558b9e5a063aabcc3932af1562600a800d00f9561e6e28d5f018a34caac2c035007236b2ac1c0e101ed560631482508eaf1d5c3b2957f834e0014101557da57a4ae41ce557b898205aaabcc54b0b5155de24784fcaaeb125c7ad802700e60e72ab9c2fd25b955c602e92a4aadf04f40b1556d82e64c2aab5c7c51e4604d4a6151c38256470c09352cb9bbe4b2c6e64d9d9b3a09c41358e709b3b36941328d9caad3038407a55679b0e09ac6e655659c2a36a41358e74aac734541b98e96aac30a14763555f802e007405e5423a84608eaaaec3cb2609556616e86d6aa9f2b7476a8b28a6f304d49bc52e1aa5a036697080d886b30bf4aa786e12ab226041ac955b15be122c26c816d235a03b490984f486b305b4085901286af0d5c1ac555b82da042c33d9012aab32b748b88ae2aaaf1264aaac12f0256017401e80969cc3398471c81c7038a06ec7568d171c2e554e01f95518a9a067aaa7d2dd15c1553622180fcaa9714b4009825f01fa46b415855498c5e096aaa3c139020a0bc40ac554589aa029c8978d56a8670a34a1955438132081aa68c41b29a1550684480f30fb21cd40a1553f801a02f21bdc45308ba0deaa9ec41f1a3138ae12682bb1c554016a24953a907f1fbc3c6900505a51cfe35582ef026a1cfc18a845f107d54ee24584f8aa730be41934eff9d963bfc81d54f58cfa19e42978f9729e954de302918eaa6b10142048365017154ce0e993009bf737ec70581c71be1362e6c5826f1c1954c62bc91d6a00f1adc803552f821605b478553af85be4eba8bfc7c51e4645faa96c4c9084213da6d9cdb31d1e09c4710552b88821992a58c3032a511bee34386fa8947128c0ac5449a9621fba1fdc41b240a1fbca2483fa82af1fbc0ab5529821605bc0b4552786e60cfaa92c499021e44447f6867f218240b47b581f5268a0aca7c4c2ed1f124f1aa91c2eb020a04d439f55218cf6467aa8fc4511f5d20d624588349feb45f47fa9496aa3b1334413551b82da043c78580791e25546626684f4aa2f3bb437a551580ee009aa65c13905ce0552473c8e7298f043c33f93e297372f8c91c8b9a8b3b3feca4345938b3a164c80850c382721ad486184f8a58b0bd41738bc682af055c0aa8453298d48163e28f232995126e11f920487fb1cf496287cb089e0ff21fdc4f709f2126c1fd54d1899613da8bcc0b31e461f14a7982e30df217d48bc525b8836459ea7987ef22cd3d5e24194d08b97121492d409d8b9602727a9c2a71ea63d5c10344a1883212821bec48506f9477624291dca3c71a1c8f14fbb88223eea961c489084602cc961551387621732a01c4cb28065212a88c62f0cc9543e26594d4aa1b02fc6be516188ce45829d0c1391fc23c8c35a93a0aa1702cc58c51678166106ca8184f9093e126c227815522ce50721fdc45307f5512624f84f687f702cca2483faaa130bac57652c386a6)) (q (ReplayFast.packedGroup 6 0x4eca48fc8c1082e103c48f92271249507621b922688ab138c3de84552839115e174845b08ae1ef2b3ac491205559ce4a4894323fa23eab38c0b3060a35e2b37c6690cfe23ec17486e4accb004c012802100364f5a90fc24d05ca39b2706c435245d363e21a84db0bda0f9a412d2290c86487c412426b9b12363c133826b1c19554e0f99552ac1b19fc277811727cd569e0768fecaa7f1214875552f897212d423f4f2d8b5a14fc2e88f2d260d4e9625993a4a7f3179c9fc54bf89ba13f2a1ec7ed0ec94f6e192832d262f0584a1e52f9818a35d293dc2d91bb5423681980f321191ee62458487163d0d561a983550f7149761d2879524231cac8574cdf818a337a8aac98713120cf44c650ff81fa42c6005953ea0430174ac480bc816b02d41fcc17124ee042cae6956d25f2124c21784b3025e058c01e805d2abe4d2c07e824927550f361a9833d074a520c85883f885b71f041e640b582da0b6c17c82fd05c602d45758b2b21fe2c9c4c78b1f0ef62b7477b903d16513bde895864322a902d608582f905fa0b8c90893171322265442a8857131a122c93d86b5098e497420d84230842262c4c389891dee569c24b952f016a04ac01e9020a62f0b8c9ed8b2f262e091c81e53db899a4b1c5788b25242a2cc481e8249297e2a4a98bcb2d15da4c5c59052c78d6a4b1a908c2e327b64844a80c2dd284153b615e8e80a423484486388431f8e54044c8899329da2602a80d0c71092402cb328ae1292e2b7a9edcaf1132a2cbc571877b16494b1e8a28fe3258d4846577914115d90b6eb378ddb24220b6c16e8992a4230b6c17c82fd05c6132c357938b24220a2c4ca89830d3e263433a85a1090658344c3521185f20b6c4c182fd05b64e2c17189950932042c09786af218e210c7e394e10c721a7c8cd85a1269601740b1898102664f6a16dc2db27152c1e3968d5685b70b8c17e82f92ce20b6c16e8b3085b70b8c17e82f92ce203b409b84cd0d6a48443f8814710321cac3c682d32ce60b6c1459501160d59ceb39824d05ba2bbab39c2dd15c1484609b84cd242159c635780ed21ea1cac396878d1fc21fc416c912915e240cc5715129a90a1144894566fa1fe4eac17e8b2b0d6a43fc17c8aeb05c62b740858ff7065a03b44c790330f221cccb3782dd165159be87a898eacdb168c30f566b839e38a2b34d3090d3e19e4332566789be4182b32c1372cc71ad49ed4e55837a395231bc6530c6d40a68579029278159869d0872b2011597e16d9538acbb19fc6e4519d8cfe46728b5c5cf22d5596eb27952caa0b08fca82565989ea114c7e24dc98922467238cc4150e31366e6cd8dc8acaf03b4af1565585d252ca7b1cf63260d05660598158ac1704d4b059062a413124421b85a11f561a7c23c9208aca719d408287b6a8270bfca095605814e4952a29c13928a6551aa98c4db2ad934760538d1ca29310648a4523b830205fc0fc523589ae029c09a923b1d9948261cd96050aaa48223d3c7a72a613ef6242833d08220d4c7de50bf826e48d485f511f81e6447ab28c67f08fd593e78090aeac9b04d4b25cec92c9358e439c564788ea11bc78784c30c3a0ed41d88ed308715916159956183da4d1291fc4df247d51060878f6b05654b0e3179560a3db043ca20415781664b0ca8381568b1b19f42c686a49daf19f433c8ed69da711f4769807b0d4e3c3276bc62723da18923bfc77f1dad590e29186892c83097c158477b8c8e0af43bd563f8f9a1d04a655527805a549ab1ec5fd0b99478e17d94130c02478a718c67b092a164c3524e239c62074c711563b82a21fbc22984f2a3ef19ecad091f70de956b633d95ad261158e639690ae9f770cf47dd563789da4d6c0d784b92319012e02583488aef06c49ad85770df149e67ca917c82cf05a40b3847d098249e2903c021004a05049035635885a46f2b19d0bf026e1e4439990a2ac6301b4b17c4cf249158b626b91ca89f713ec302962b89624632b14c2692b01589ea9a80bea623101c30345898d1e0dd40ef85889e4b158c2c293111e49580614d81a4ab270a6413040558ac60154b0051df8082477a772d5931b8d1166403875e862f08fc18b445788b2115c772442b891e10ac90791bc88b7210c39c86b508b63f12890c7c70e72448241fc137107d1eae3d5818cac4b018c05e562385ba4a12b10c6870569437e17793a121bd0566082867505ee0562847c499211d3f9633d8fe4ac3f106c802556b858240d231bc6b90c6d479e0c882948e33029cab5871923cd587600a80aeac37169cb024efd89ae029c77e5059a0b22052b0ccf2323b1585e0a396158e561cb47f087f10dca114427a4de1826a0bbc0a4872b1e463f848ec845f225134be1b4833d083e34bc8d88de0ac271054a615611824e46b41cc93089f7f1a7c855857d1f7d4956246864324a9583e03b812cac1b108c92e5075901a0b2c83a40d981b213daa49c6af0876190c3ef883b2925472e09a80a7082a472ab05d56b0e5558263308e8eac0f152c34e5605892a0e82b01c3db257912ee08584baa867155ca1942ad830a060415655278a6e549aabfc5650b6e55fab00c1a72622160aaffd5ad0c391e1e1348786abfb13443219046aa2319fc24c90c10d421524a884f0b80f63c2a8c1c10901f23fda48dd3b312353efe8d6918301da01ac7df55fb8582) (ReplayFast.packedGroup 6 0x22fc46080db118e105c42b8137099a122427c87f10e5a052405093991192233490a88c48e7b04dc85742af8c8648a4157903a88ab1b247e390e2873f13b426e86b72126481a142c3350672363a135c2ff1eee045cabd41578d6e13b426f92068283120c78440ff84d63624134826d1b15036e0a080db016a113206dc4550e7a036c46080ff050a036c07f815708aa1cf4460917d0e82212c863950312910a16449889f083606d207fc455050a18a439e814111824e9c9d980ff0b42091c19282e310fa231c20d8f692462248a142c14101b60b6416e887d11663f3c466415785e20bcc44f41418282230422a80db02ae221c085891b1216106c39e81b5a36e431a0abc90b08360bc48b340db893211540a088c10042006c06d88e9271e583444380bb02ea4d8a06dc45501b6055c0da867f233d06d617188c100260094010801b11ea106c423415781b611544608013004a008400d81b511ea106ca908ed1089a23ec47593d305ea055a0dac52d004a043c9c7867f0562317412f40db8932004c296802500360e7c22680db021e19fc91c902d056201f412f82850259036e292801b114206d406d444d8042006c0b6810b017a05a206dc45511ea230400980250042006c05d93d3276202cc20d8d6f1ac6541c0e481c301b50e7e22a88c100260094010801b05c6217c47a841b073e11f40858fab27a6055c475439f90be115447a82e31182004c012802100364ecc47d86b5073e01f4913843311da1f8c26483a50836138c09c80b32242532422687bc873f106c24c8013004a008400d812f02da4f4c0ab88eb0b420e7a42fc4990026149400d810f0cfe48e4816807d036651040964847a2ce1f8e05a93d28f97126433f8fed23da5104816473da11a21c4269893c8c5304e409b884e88ab050446086290026008422a8887021605bc42f891b026e1ad439e8c1912011cf622a8887095305bc928445589d24e3c47484e3029e04e405995470e82115448b84dd10be481c48386a90876134c25483a52cea240222ac4e9271e23a405995470e7a1f2c39c81390d5e59d448083a5082a135422a462989d24e3c460802100364b540b9956d0966136c22b862911da24d444582f1017602cc6ac8d5b1f9e0c6c9d588d68c5323040b995952ada12cc22b862908760e9420784db098a4b542718013004a008400d80af0176211c4278899026e1abc05384a90fc61cd43e0814b1dfa03b419e96111111211e423887510f302cc68e484782720e9427186af27b21f1c39c8139298518a6ab684c500260094010801b27ae472c44744578042006c08580bd02c5050622b81410c5213a4423887905ce0c34460802100364e3c47c84dd240e02ec35b967088af0504314884710f204e446084e3020a23741d28e0d1d9a41b422b87389c1b58b443a48dd91ba59d449a48dd820a13a409c84dd240e41b435b8e0d1275115e27484dd240e1aa435b93d912850506314884710f2230446e84e9271e0b9c00980250042006c0a0885b09b2115c9d980ff23b21ce47e393c51a5b18e481d44578d5e1b0c274813909c610fc95088fb09b6115c1d288ec91bb18a4423887911824fb408286af0d8604e4274938f2cea5074433891d0166479420c8d2d0e7a24ec38e952109362292314c629108e21e443888dd235223d246ec52d004a0a648be91232ba63e3413087391292237415f872d1f8e4e144568947032243d481d80ed2b55211e31488c10a5a00942779677271e0984423894911ea1ad4438927d11ba56cc4a384d9278e3f347e988430c720afc39688ad21ea03b48f3491f8c963f32423c4ef271e59dc0858013004a008400d816f1f4a247c43b887510b659d4a0e8f1522764f1c43388630966103c42383a506a6058c3e5910c923f59dc0b78fa511b613bc9c7891f026e3e94009802118324944696c8ed126a13647e68fd30c720afc8cd88a49833138c1de83a509ae42bc05380af0e5630643ca491f866a004c0109675283a24ec0578927014e34b246dc6b50d5e253a453c7310f823bf243cc6291182224cb3a941d1116222442784d7014e04dc0a487310f823bf419e888e8c532304453862911b6226c4478ecb0fde3f841868013004a008400d891f113e1ad417486e5218e19a49e9919f271e4e4443c8cad058a220248fc499087e0cdc33d938d28dd236e48f8fef276603fc7e28f230fde236a48fc2e71182229c314891f21853fbe09c82e709e246a4b3946298d1a1abc265901923f60b9c09c8fef0c5204148d488faa3f7406400980250042006ca68889f0fde3f8486393d323534d449c750198cf6132ca6887f11f8e3ff47a4c639215518a626586af05ce04e480c8fc50e723c8c3c78fc70fde0b4c16a86cb1ffa3b2c27b862904d216cc29d84130c9a3d242e948a7acee230445384cb0d5e13bc296802509324e3c085826127ce53443f787f10ff23f843968fc70f3e59bc36490c70c72250c8fd88e310ee132c804903501da0afc14a8191115d229e27788a7129e4e3c47c90c71092402c46dc8db211b1334263966491b7230420d84f6914f1264277810b27ce19a49c788a711f623c435a82e9246e3b2a453c013004a008400d908d27ae250c35a927d1fa6236c15f91a9114d42361728ecb0fde1fc43fc878d1fc21cb43cf90c710ee40d484682bf11c646a445756778216)))) (q (q (q (ReplayFast.packedGroup 6 0xce445748eda72a036a475d0e501b5237649480da91b7121c82548d788e24f82460c487238122ce26f94de915f53dc06d48ad89ba4a12452c0390685226e44d88a515b9226e44d82fb15a6556c508810502720b8cab684db13022b5cb2491d8914b226c17d8ad32ab6284409c82e323fa2b6a44dc67b2baa4e9c45988b123ed2266910917c912f19f42b793088ccb146429186649117374c6e281db11164d7c679488b9b8a374c0e18dbc90f3108497048758a8a44740c64873860602d4185486d8a7e3b12074c27f01d23ca2433ce0b039a37c2431c86710c637ec0e181cb1bf9219e4338e23039e075c71348679be237bc0ee8df490c706ec0e08e5490bf34340df8e0e90b714fc983484f822e50ea14ec29d108f090479f81a48e4313349bc46c58d8a1fc439687ef0f1a04dc8048d57215e00bc05188470b660b5cac180e12b221c82423c5d31016203c3ad87230406560c16b4831893205b48c0414589a6029407881448fcb06448c247e3892652fa3bbc13502a91cf6268891e8c530bdc33a93411d91115e3fc871f01ad113619e88bc882714dc3f243fda6920ad20abc4cd026a106c05983fd240a58ea06dc0db02ae23221e4c64302e637b21cfc4d9066a0ce43968fc7029245ac36542858c724e4a0abc39f118e0f2414288c10826215c0ab82e30836122c26684f30fde113496e845705e245e434388f9242a23c2226c15705c6113496e845682af106c2458629099a13cc3f794f31116115c0ab8da3113d18a6314848b2072213a22bc89b242a223a226c4cd082f20c44684413882602d41424413889a0a121e4c39f11820f2409c841309165322209d62d10e10f2620983c9092e004c01083bd015e0e7c06d852d0a3e105c4388893014e115c32e8947127a190c698441788260f2424b8013004223041d2828501b6138c012801b091650443f8872d0e7a213c2778777082e04cc9ec93d6882f105c3dfc2fd25bd1dde35a86af10ee55cc43a441391820e7c142816d0c52213c449848b2c9e50421e4c3bd073e0a144608021003610e4209816d0c5202ec1e4884f1112224c05387bf111d0f260098021077a02bc1d28335082a02cc8bf8d231af61fbc1e480a710c620644384413877a0e7c21c88c10042006c209814f01761dda209c413077a0e7c21c87e3109e22240538d2e8fc70a14010801b021602f405a816888270ef41cf8439082623023bbc4151ab9104e0098021077a02bc49e886d082642ea22bc28501b613bc0859573288a0be4226439f850a2304009802102e64b549289277015e0e7c22b886d128204dc3578c18882f3fcc20b4457850a55b425981732b2a4b54460840f01b6008400d845701761ddc43c885f10c51dde42788892c0a226a1cfc28525aa219c48e892b126a04dc246864329160a1449588670a5a036c28f92d50cba05cc2498013004a4ef413088ed0ef6235c14a8127238607cc3bb4285908e0e7c45d88c10fc60a1442d880d0ff21e7cab5887311e1216e4368013004a008400d885b05ca3b4442987f59fce0c5a142c7e3092e0cd40098025066e008400d828510e2216c21b90d70cda0e6c43a93d70afa134445742858fc60cd409b87f509a60a1447a82c105ca3b44456823f06221e6439690af029224b40508896850b1f8c3fa84d3092e0cd40098025066e008400d843721ae0e6c2be88a5050a410425895cd28da19a4457893523962262457c4870d5e190c22a47f5927a10dc47895cd2776223a3f1c43f066e125c768938d0fea2294438887721ae0a1443a87e310cd229676887f5026e22bc9e088430e5a04dc82882cb115a42bc14288a4915f3b443fa84e31292435c142894f1626236c4a147f591ba13348ad87f5115d2376b0f887691430b948564873898e04dc406915b242a1fc43968149014220343fc879f2ad610fc19b80a710e623ac45088dd1625228619a833911424a42475c43f066e253c46ec4972719228626f88cc90e70cd419c88f9272e23b2423c39f01b62304423894510e604dc49f833508364b3405080a71262225e219958c908f036c46088bb073e21cc09b80130042435c142894b1262225c35788a0907b136487a8735107a3ff220bc10b28890e7e45d80db1182105c423839f10ad225e498894b27da225a46dc4cf074a524a42fc87510e60cd4296851f10da197493a47e380260094010801b279e4f5a3e0c2e92bf90e7e42f801300420a1405788db073e135c1d2813709c6029c857872b0e621f8c3e08941067a3bf246dc285117d217e0098021050a02bc09b885f11b6237449d86b505d24f04a3290512966210c46b82cb047a1e3c45295a905a923761428137215e1cac3988fe10f824f044938efc91b7004c01081371262253426b91cb0d6a225c450c16f1831217e14281370b9e217c20788a112620e9426b916891430a1445f83a50026008414280af09c617ac26b81371142253c05390af0fc61caa450c1372051221eb1c884290bf173c14281370bd6236c42f8013004202bc443893090bf236c0098021015e04dc42f888789ae0e942718419215e029c3958c1f0f29217e5898935278213647d694f8908f105c4608863026e138c0098021050a247405783a509ae42bc05391cb0e5622243f1909312491f8e3578c230f29105e45e88c1118e105c42b848928221fc4396873c882f) (ReplayFast.packedGroup 6 0x31c21f8c1810106110421f8ca718da333c382856f0e861d6c10185ab0b6614bc2a38cd084a300bc0d5808304c60b4413d8cd90a6a4ca43af8747100e063c1288c6285a314d46598c9b2652116412841ab810608041318c9319164ca43af8747100e32243828c61051232541688c8f0abe14d40d542d1830215bc2a6894084a3157c0d5c1dd0d1e160a0ccc543031d061e62881990062020c0bd826301c2061c0d593290ebe1d8c3a387730312063c0dc81d30376142c28682510e0e0a640278c7726ce328a14ac1bb18ed06ae0c382d1193a061c65380c51936315c1f88c2e830f03840cc8031030e0b44125808302f6098c220843f08de118c382828f052a1d0c3a7875b0ede4ca40d5818126ba080c2d585150a261bf4128804f0532446c668854f0da21974297856f0d490fc618e8161095a118c28f81748357092c23784710566020c101850f128a31ec62980c50a2230b20cccc710496080411e80a1088210fc0bf819907e206ac1498cb30aae15d429785bb046d06ae06281aa8ea307949a441ab851232ac0cc83f105a2020c0d58751189a335c0708755053258a43ba876126ba08ac6684751a61e07940678c1483570a24168824b0106309c61a8c33186e03842ba8751053258a43ba87610eba4d7410181ab0b561e8a3aec47108c64d2409647558eaa1d44659814d18611d56619814d197d1d4661c814d18b6144618e8f6687e332ac0cc82631902070c14d83f10a221d543ba9581000e03840d18c4b0ea21d7499947558eaa1d844a2850f25f514461f88201047a02841318511051208da288c29b189e334c07093330ebe1dcc2df82510a2225121f8c29b02fe092c1318441087e154c4a4894b0b7614bc2ae89450ea20fc43ae92fb0a2609440708c450512313a4a5ccb30512335a4a4c63904560a4a0ccccab01064ca43af85bf033232040e1829b128f15940d24945838658022bdc19b0bea05fc100846d08de15ec65c894184564dca0ccc08326521d8c2fa8191033606644a0856f197208ac2fa8943847a187a4a0c17f010608040bd8441087e14bc9b985e104560d3c6228caf005e03841978707009e06ca49ec5b72652157c3b287ed0bf11e8e220843f030215d40d9852f032e0a542a78c6a8e0b00c40e78188850f0a1c11e87a3019e304c1e580a10066320c0418237212a09ec6048c0b088a1c123d1c2870456033c6074287997207cc19d80a1096e12b410e828704f608ac1f787a3127a32246488c4118ea32141e5844503862aea49ec46f08e21e8c15980a1095a0cec25b83ef03e624f42228c43187e312c1e58c3d03860a6c54f493d8066320c041893d0e0a1bfc625493d83e611bc23883cb190e32943d182b318fa070c14d8aa08f4707cc9a247058a821e8c382875b26ba329249dc44108de118c2ab828911db1a9433148eb888652d2468c5390382158c2c248cd8ad2110421f854723d5231e0f49344918b010caa648bf8aca4c94a5685fa8e27200c402874f0e2606a400080a8917b107c74940218036008405c48af890a411243ec4af0809215e42b8d4d1d620f1c75a485790ae3aec1e28d5290af0f0c1e58d4e8e1f0c04a2a83068d8f367c7098d8d04e6369a296cbb3067a2f32294c9f70c9627b2292c7e302e901be01581890e1e01ba28fd04f09f913e62db93351e76080a275c6831eb911361b68874882f543c27c4395868e471cb03433581b60cd421688bd082e233421488bf072a232436388c70916103c26584f30fe2162c45b88c4882f105c06d8335085222fc0098339066e008442b80af014e11344688605216a10340b08d32889b0cd436388c7072a232422688bb081e4012226c0db066a105c21488bf0026008442b80af014e05b46994417872a232436388c701b60cd421488bf09920ce419b8021003621f405c840d0c0a105a1cac0db06720cdc010801b072a2344302840d2cee02e21cac6c7118e036c19a842d117a12242078429117e13ac96043358d8e231c19a83951192489c21188bc872b0cd436388c70a5214b4292851f11d64dd49178421117d0cd647688d10d8e231c45788bb0a5214b4292851f072a4dd491788bf09920cd4464848b289213ca19ac52d0a3e14a4292839526ea48bc45f8335244e23142268eb0872b23b446886c7118e22bc45d80db066e0ce420285f50d560e544649227117a4abc3f78fe105d21b9a1cac4cb09160e548a748eb8d8e231c47688d101b60ce419b84050bea122c8a788492016546442b48af91da234406d8337067210142fa86c7118e23ac45e92271192122c4578421117e237446694851fc6453a457c8af1bc923ae36388c7115e108c6f248af82da22ba363c6c72cea22fc06d842f118a489c47546c781b61b1c462842f245e22fc86b88eb917a0cf419a8845883e3ac2363c0db29322344464866b066e0ce421784050bea147c46686ab229e210c422858b1f8e1f74462864309a21b1c2e788eb090e1a4c45f857d116e492c45e48b78c8651d2275c7ef1fc2036c275938f218e22da498c08f08025892496c2ef1df524aeaf495e692531084aa24875807221d2493c099262d24962678fbc923f1afcb1e416785fa059a48ec10f2c41167646e859c923714f4acc490b8cf6575241ac2bd1069241e29f8f5e920313240a048d78886235a452c545114923ee1da95d6915f)) (q (ReplayFast.packedGroup 6 0x1dcc28f46ed8d7a1adca88825a8dbf090c195451f8512261221fc6df2059055e35b89930982055c3df876e82af1adc0ab828915fe1adc258956d1651055e35b8a1f02ae1bf421f86ed2b421adc28f95190fe21cb409a87608ddb1adc35482e305f61bb43ae877511ee23e4ad647758d52100a3aec13521462ff43c08b9e8ddb04d43958f23222e2bba21fc6b705121bf49128bcc88070bc421f903282af055c9d3856912161af435f86b726e9055e37e875d02ae100a2c9c91d2a2e3e1c19580e72662049a0abc6b716521bbc26092df0d6e055c0798b2282af1adc2fa81570b261bb48dc8a748ddb1adc2fa81570b26147c96791b91a51164e39787d30b264fc43028bf68b2718145f9451f8916120c5fe4157899a106c0ab8a7f026e122c897814688071d7437786fd05121adc2608bd3026e147c529810b02d61df435b8917122a1bb425c84ed093211fc2b984030b262f1434e8bcd083618e488f451f8dfa0a2435b875d17a60b8437786bd029e1dd43d185138a3e144a3d1c6b7026e1df65eb848b20b62f323aec6ed0dde1bf414486bd0d6e12c43b982e121224c2c52987750a3e14545e680f30eb91dd612d8b7f049a0bc47394773896255b23b7c2890d6e2bfa3b0d0a316451d7633082e1169a369a3aac00f00f91c2626688188dfb1adc57042898d6e0a2437e8ae08b6b04dc26584e10e5a1e3c7e387bd215e0b5436486cb0b6a0234101853b248e1d9237ec2890dfa1c24258909115ba132c35e825b13020cd456988b105ca1c1456f84991fca548431c8a830e4708fc837470985121bf47aa830d06021adc18682e11d211c16160848b1a151bf638286fd05122b7a382c6fd05121adc18682e10cc2516c75240e181c200bc38495808dfb1bf417187048e0f0c3c7404705861a130425c84ed0932531c9c7810f0a264e3428f816b2b4238c42b946fd8d6e0c341708e910dde151a144c5c105111b7e2a486a48bc3099c6d445c18d7a19ec35b93831ffe4c222c3c24d154515ee87a92332b6d154e850903a8a8f13b4a63938f2b5914d6322883c85130a2435b830d05c2198429a8ea48a83198475245358c961914590451f8d0e043c15b84ed271e47d40ba4515821e50b415845138d7a3fb4a168f8682cb042c0b781648a230124aa8428985121adc18682e1143e0b9c28886b7066a232c28995ad1659144e1638e808a231bbc748450f8efa1e62144c6bf05120bfc260811702d6550c34382b70d6e0c3417086bd0a220ad415881ad1dda50b4012852f0a1e144c8c4875103d208ca289c661032a1b1a288c6870d7a1adc25c84ed056a0ac403181b31dda50b428c8579001e067c24c91c90d8d143e2a9854f0d8d1436162823f1ca1142e9718e7485131adc28582b90d7a096c18682e10511142e35b8aee887f49e43c843f1888657c2144c24d1cd506ae35a82e906263f548e2879c833314fcac585d2831305840ba418788de11c415840079972098c0c383f1033210fc0c4874d0e1a0a240038c83043206ac4a144598a96565a0d5ccd919aa14fc2d681ab0ba6331c1de83c70a96565c666443f98e20fc60038c83042232e20c3c1870376070c63181870386001c2868c82830f061c64041ab8b5a0f2c2e9418783720a240038c8308b2142c0d5959f0ade0fc40c381cf03a23034652843f018a30d221fd2f304c614fc3fb85ad0e9a1c342e983cb193d061e0dc959f030d0fc60c18441087e0fc20d5c50b0356073c0e98ca2835706ac634450b8a161d440038c830a1e0844607450f800e320c0ed850d8422326a1c6c4b7095a461c393838d07d9142e0038c83042215bc6588007190608440ee8c9a88b311642b78c4903ba310a22cc4590ea230240ed8c4288b306e461d81d31892567c0628c2687e3170484f42d1838e4c7214ac00d040d0a260038c832636031461c42878aea06cc13dc0151dd5061e0628c2a81ef110421f91f2800f32e40c380f7000e028413d8201047a182c11a425183222a3a0c3c0f704c632e413d818718e232ac38287430eb64ccc66a4199806200bc61d418781ee32e413f827b030a001c0508263096e110421f846f095a118c2dd88cd0d46314401780d31992319c6508ccb0332074c5c6868f0e961d343d487eb019e30441288cc30aa2061c020852f0dbe15741b4858684a3150422280a713d9061e2368463030d06ae0ee8c62833314e429a8c6e830f0d3ca388041074103de0c38c96800f061c0418263033206ac128827b0512324c6208c7519123254994802f03861d7c27c85bf0e46302c98f800701ee111464692f30af509460c38c8b035606641418083040231e46598cb51936070c16884f91962303c14392f3195d06ae0cc818704c606ac0418c9318ea318499481bb261906ae04182630882110c1288c6d18c6317c99481c30aca1d7c2df81aa84a300c412887430e0a0a540c4425181061104221874f0eb64ca46538c7f039e4bec28781abab2606920ccc1870106098c0cc8c4518823134621827b26520fc461d4199830e06ac041826303320944285827f19ae32a422c8c6e8a17020c6598c9b18ca116699483f19eca1c12128c28304f632d20ccc187035606041008441087e09440cc827b196215bc2a6828726e614bc65785e1230d06660c38251005e020c13183f126521d7c3a384590332318a22cc2630e0a) (ReplayFast.packedGroup 6 0x76474f4c4d9f2e1b5a624cc3d10c5310ea24880c988318ac345426d84da39c470282731cf1232e15385128bc3178473a426d9196383c1368e8e813f12bc259809e987b310461e935f1886395c0dd8e32988706f4b354c419c1e37fc0ed81c319f64d7c6fb4c3f987a383c6ff81db19f530f661e8d0d039e341261ec1d523c10cde19b8339080a036a61dc4cf115d30de31185690c4d30d6a058a1a9867138ca274c31a636188a617c4bd06c64372616c011004603f2615c4990b1a3e5ca7a90aa984f005c00580fc983f02d41954c198136058a60ac0b50111304e13a8d429823039c8cb45139b3a144c6c84c0f8e5a4032606c4990c7240b2605d3a10e5530260068d9897e70fc45f94bf79b662fdc13982751b212fde6d282771c1d2fce07484c297a7011cacd4b8d847a03540648d6a967314648a54ac78b720b641934ac581da5022089d27b02252aee0768f029507017405f80bd027e4b7a455c5792691145600e92ec8227044c18d824315062a8428a901f1ed622aa28ac5151543373c6e3826504d2099c6ec8db52866361254fc4c109663f7253cd4332aa61a7a455cdcf1b6a09c46c2455389be535a28ac5152b3a3ca400787908a2b0124a16851d033d044e121823d064e087416e851511561f6c54181132646154a089c113214d154eada8e170aa609cc1388eaf1ed636aa455c327061a3dcc5478a91150a0af432296088a2b090c28a8dde915304dc3c947e780ae2a423edd295022e05a442796431e85145619385152a4a2a1228ac2f305e22a4c4fe851520f51c0e0ab941a8b7319ec0ab86f48ac30434a6c44558a761c0a044c16d0216555c889405793fa2a1453c8a9f12f22b3445488ab158a19b426c82f102721abc08284e70876121c32195e3207611543c980f101de20cc41d824f1e461e348e987db0fae551c16a85b90112015c2b084470a6e1f9a54fca8514f20bc409c91fd1fea2b1a53cca8514f22a7c09a8aa120362b42550c13522fa406c79187ef1d962b2a54fd3830c72226253cc97905e204e48fe89768e53174c3868728929f101420385f501623b8c375494d84b6552431990aa9297557c87f49499c06049a4a2c7f30fba1fc42c584891eae0dcc34946ad8d5a464c36549438cfe42aa4a0c5f3275d115e22b9202923b02d496f490b825a049c08581748f871fc4a964733814e1ccc3e1915d215d23e618a87970f3a23a67f0900b2251237e3d382b291a714f43c087a50ba9233615c921e919709941348e208b0f161c54c470585ca1c1245ac647105122c62378f0f2039224e217913a90b305bc9c5483781e6428c40ccf050b951fde24c90c88f470174200877c8f230a0ca0647818a7a00cc19f477d813202f23bac53903b23b123b9c083037e13e23b0c4df07d91bf657d86bf94362b7458f8aeb1f06263a354c67f060517061b788748b271b6c26f80ae8b234ae468a4553ab6a046670b82651ced044e35e8687022653142ba81b3002e0464b204529826e1364a40903a8a17142c748451582a60c84105815305fa1af494a825f2595100e35e86bf1ff24a9a144c72b08a658620abc153098212f43df81570d0e0bec08782b7004214a20abc591051213040a987bf0a2a055c2018553106a287426087bf0d7a12f49d3802110f63e6a2a9c40309821efc35e8883110a164c2a9440389821efc25e86a90806419c0108aed0d52100c35e93a7116a3e6a2c8c28902a613043df81570b82009444095170b2117060ab815309821efc144889b0b821adc2948591146251e4873459191361bf47fa8ade8a53054c25c84ed0d0e0bec08794c52a2e478c294891d1f0e1804302801701ce16440d9824928d61e9c0ca812503fd1bf659e8b3921cd170601188df10fe545c7fa88d285130a240a984b12ada14542e080f3163d170625881532ada13043df85150d7a170444988910b2612c4ab684c10f7e04dc53c928314e117060ab8fcf02a612c4ab6851502ae04dc26c85c1028e1cbc3e98837164d1bb609b92828b8312c4ab684c10f7e1af425e93a700423e6ca6388f28aa749c452045139c1e099c70242898512054a206ca791f9e2e8a144c4b12ada2b720a9c1530b82103428a8157026e0a2437e88e70dda2dec3b08b7882a7170420686b705c214540ab828902a60a240ab840d0b8212c484882e30a26154c47388e923e91dbe39590a28aa712c48488fcf1429054e09b86bd0aa61ce40a987910f1a1ccc41990f5215e1dcc3b7829904b639d23b7c4b121221264473876f0ddb13b437641538962424409b86a909da40cc47381530ddb4e3c3764153946e054c22990eb16f11dce137903a8edf28dc5ba877725ae533a2a9c13709b21aa4396878f1f8e154c09846ed8dda56b43778f868ec3120c875475d835a0ad237ec5c10d7a0a6412d86b705c2400a2e0c28915a915061348dd2881b1adc1708289169a1502010c33701b60084302840c8b273e6c9d345298b26531228fd4d509e514564c0875d0dfa147c0ab8fcf0b8214a417d85148a5326d493889b28a2b1a1c08782b11dda009400b86b702ae1d747e785c10d7a1454330891d0ec21bf435f86f90aea14bc2948195036516462c881b28a5314a44f886451b6514a693885291b651d860c0891d10b11d76260851f0f7e1bf40ab86bd0d6e25544b1927112ca4e0c7ff93a68dfb))) (q (q (ReplayFast.packedGroup 6 0x24fe3f889238e5a204a450c1371141204e09b8148864f05cc19340d981b226323e1c6830561181e592964d15d113de01e881300f911a62d18191282d0ca695b823282cf043409740d981b2327c23440d9826e11a43038b0b09ee03647d080ed20c61cb43e140d989ee036423481670c0e2c2c085816d014e54b419487f1160e300227bc46907f22c7a06cc46901b213da044d38f011103663038b0b08d20be4085816d02d202c426b832b047a029c21080d889ef05b417c8ff126162c7a234c46925aa04dc3038b0b09ae248c53884212c9e13da491c46912464b5464d8b1e924711a43038b0b09ae443c491842109ee1fbc791917d15d1248e49184698c0e2c2c539893f0dc2181c5858469014e355c395872d27421fc4a968a7088d311a45fc493f8c0e2c2c49f8a7382e656542178a3d94322526b168b14927f24fc53b8c9b17f524fe58f86071616029ca9687ef0fe23c8c3968d5718d628f2491d2d5163d24869c2889a91e3002cb0e48ef814e14a243cc0a710f1237e05983530832474246cc429247e4bbc617439f986e188c34283af073d181ea98860691870a4c11b80ed28ed222e17a93f72742448c421872b10661e3c070482785f20c92342c62707ce2f4c1f6440388061a1240fc2f9055a316a364ce5d0d8b0c7c748445f88be2072303c3bd0c0e2c7a28fc4cb0d5e147a303c24f13191676087881e84c345dc2608f76849f093c14c88df16160984883859d099a222c59086c516450986303824f053209846498137099a2c94174961502922c8c64a88f901a613da130cb0b11be0984127810b09de1334364881f98da237426f8499298e19fc615858d233e42ac35d83b11fbe2fcc394c2b3111e005c0d9464d8606377a127c8df15d2093c303870518c62c8408593b315b6230c7a8460784c22be229dc2d505a616cc3949582849f2c2c13088d915d2093c46c8c9315d2181c5928137099a3f6c0da9615109605243cf8c60849f324c3038137099a2f345e7927d218e210c3c78fc72b6e0b547c286cb049e16cc29d85d3101e207c413864c91b32ba457c870511ba318c4779487190e55245b488d9211d23be5748af918c6133456d95b30d91237e1308af90e422862445cb2124e22c8a2cec687021e13b424c94c7271e43042ce95ad214a3eac87685970c0a54ac39bd51111bd1b1640686af21ce1fc43208fc70d8a1b2a390c137099a0b9c39b83151116052406980c50e41222e395872d1e461fc4b2c48359bb2517459047bfa18a2f3a364cb251642456c57c460785e60b945e744699802431453a439f8762181a130cb0b073e11a40b3c10b02da0bf43df816720264a5426086870d02098437b931b259511a6635846919121b2409b8b21101a1fbc3f8888b1e461e343968639147a355c87a86af18c91b2641a86c9101a1fbc4458f2322fa534a364cb9d17fa3f3c5b4446989e2126433d9383274e556c2f295211f5618e4b1b8a7308d21b244458709124624847a8488b8fde1fc47918fc7207628f2364d3a70cf6055c2dc918d23660c7458a860f08363a72234d5211b7a374c23491830ca209846e6829b11de23c47cd446982ae1f9c8c6861111150e7e5858c9d026e1334650810b02da1b2435a832905f23fcc7f882ad097e2e7c4a48469101a1fc43968fc716460e7c87a8d570d9603b405085cf024e0fbc0208f1288d32e7c17c82ad021605b40b48ff3026e24fc5fe951b2aaa2f942348481283e108c38482b5082e1fbc03185cf0f1a3c7c12380ad277d25260b68ff305f20ab408581691ef64a5409b84cd2876552cb219555090213d43f8872d028e03b4093894926912e7e0b68ff309820be4156810b02d24a5446e965f21025554794941e8d9332842668bff101a1fbc3f8878d048e2e7c6498c011f3a1b24a214b9f848e05b481e8b9e86530ca457486b5099a209c1798bfd2c2a4a5c87a848121c10ca62668ca3173a4b1c171832899471334413927d24f62da2650cc9b1431327e0b69500993b326c50c816d1f4220c401e927b01fa04f448e4c9ba18a2c9264bd2f30c4d179624c94c7273617925cfc5e909be091cb1182dd0d761ae4866926325152b1686e8fde8f9743042d184990b1a1f2a41fc7ef1fc21ad417486e50cd220fa364c2d90d9128f65cf917d14e91b267e3872d0d5e43d43648ac5026e28f416b4c958fde1fc43c6872d1f8e0382649c6b50d5e3002647c2ff08063dda636c67f09be23746364c6b8d0e0bec37a8c6b02ad319607680a1048e17b416c8c6498db432c31b865708d64f8c6364a3d840228f2644c4df05ba17cca034c8785be52ea194c24705ba0ca2642c1752b4d32060ab918c98ff130437a45e585f612648fc85b88bb7176c2f24c7d815a4fea63ac07703ed223e24c858d233e31d2446c88d111e3d4263dc43300f6586a63cc4df18ef195c83f4c7583664d2400595ba94e7230c2ce4a3d8e5a3f1c0a486cb0142503a41aca75147a29cc41a8a2c98df3b5c34f4c6d9efa1a7a635c2d925b531a61ed823a98cf0bd409c966298cb4efc1494c6385720b94685903508a611443bf879698c3034c18a4c5f8b4e064403d81fe98b705bc24991bf1e2600f49de40e1826e56dc26c903b21ea355c85080e098af438487a4c53838233f23efc7df1076415a452c49302de042c09447ab8f562292627cd151c2a) (ReplayFast.packedGroup 6 0x3b4053800703f242e4a348b0d11221e9a3bfcaeb278e3e2442194730e5a1dfa2dac2e90b6a1b9a3bfc2e9218e1dfc4214b1580362c54598801b09a62cac24194850fe23f1c6068ffc994312642d186a30c7241ba64fc23f18fd327611f909718fd324e25684b707dd2c5600d8c9d1662120c00d94850ff21e7c64994850fe23f1c39687ef0f1a06e457894ef1629327600d8b2a99374fe411a48cf919e325619a80269123042c24c85a311224afc1d7842906c6482c20385ff08f24dc2649caf115260afc86a4469848a11a263fc41f00da4b6263ac64b014e41640a148199032050a583c6ab160d3196b3a920898c7436c80441078e021ffc083835b0f6d11ae23e846b22063f32630c0f321b1316e33f95c680df2c64159405180a201ba62bc24b266d30de91a8b5e985f0cf474b4c2d85be3a42080c6b50201306616f937e981f57cc514478785d21e1a5cbc8430e5a315a5c7c48509411e1e7d490f70f0e3c0a59bd09b051d2c6623f85792b612c1e15f8fd294ff19fc35a82e9061a0406080824b29c529ee53d90c522462e9253dca7b14864dec7654a6b9866210a3c3c10101de1e1a497c4d30c96547c90b48c9a4b2112a060c67509ca3b2408280c08a4b03cc15c94a284a3225c9a4401b80360944464849302ae1494a4c902b14d61374a5f9093081e24bc09a8f8321461cac53f868720aa50dc17186d50c720a2253fd50929e62e5a535c52514d6006cae88b2c94d7006c4648a6b21262872535c52501e6006c1288a6b003614941288661061a0b84464816f225a3762535d5eb107a29fa464c52501e6134c86c8b368a4b094400d8ade84a3094446483ff14d61a1c7c9830d0a4a043c9f18493273618dc35b86f309ba515c30590b294d7006c12888c907fe29aca4c8c0f165a2c3c9f68b1894d72324520c4932055143e28783149193232400d8137164e2ffc58748c994821adc128863709be043c34393e30036134c59b8ecb0fe21cb439088130142232450e85f305be13ec17f94130dba15d4158865b0a5e0a0c2e382389483006c12883bd09a610ec09b8b2709c2120c39084f50fde1fc43c6872d1f8e204c0518b2d143a1abc7fe86ad0d960bfc32492431f0d221630290728bbf3c8ca6542518036094444286b71f2605bc2ef8a41157a2e3cb169499172d24be2698a652932435c09b80a7215e29ac52f8731074a0cf416d45df84a222147c9816f00361adc27684dd240e0c346438b07246a24bc2ef4b078d6e13b426e9207112a177a55ec2df1fbd177e16f90070db6196c2ef904328dd221600d8aed04a2124c00d8b07110a2af2583c2510036134c085816f110a04dc58388a1014e028c60c925117dd306618a87991f8e1e5c3c686af20de0b5436586490b664912583c493003623dc9288f0b161e04ac58280ed108312144204abd957a548ca4c902b181d2af6249801b047e52648158c0f026a3b6439c872d0f1e3f1c8578bef160e2af2607c4d3087629fc5358a65026e1abc271925c94e71cb43c78a728b2717ac16f8191048a164a600c13717fd164e934926f2516024c2c98521001606dc63a4bff8842029c9664251966e006c26982510d6e4e4c31c882901da17ac44282df090652a411e88f7032249a493793d50126003c2c9425184a2006c5964b3780362c9a547c5190b36505a128c01b110a134c593848309ea3fac3f787f10f1a1cb47e38aed057e094458a47078e0e3a4247bc23f151d224607d960e884f109c885430f9b8a0c3c6ef4889a826045c17f868709f615d47a18c7f02d522161728aec89f71a1c17f9388867318e4929872e803703dc00d41538076562405740f7861a0e1419c8153231a17f427d867b09da03dca364547966a58b459b433989f6036cb3a867b1ea24c2400f801102fe060c19c85470c222ff239bceeb2636306213dc3d107ba130a00dc01b04f503de7d593092156036c24c810f298e30ac07b873684f719ec7d5830d02a6463430085fd0c0a16e4a90849909da579413d8019002230b403e812c84f74c2430886091f5642ac06d8499185603dc170847f0df209ec1b347f5802e04248eb46f98466511c11b401b8d0a006c9c2867b215618e40a780211ea21fd408286f8910705d48e147f591e63bfc47b46f9861a19ec98486850036053c0108f51030605fc2698547026a182430882e723b21ce460782348d0b13b4a63938f1ea1006ea9093850cf63eac342805700361be47a8401b861a006c0098885111205d403e806d057e33c237cc89111060b943fa46858932163433d8fab26125484b3b8f510032007c008817f03061a141b38605231a1be403e84bd230205849058409015e185430d82348d0b59dc7a8818302fe004400f810b0cf63eac984849909da11fca9784ad096e463430486110c1e1a145fec0af04690ce630a86092c5644e2010c33900412fee7e49484851304d485182891e55151e33d86f90a8e0c021c2c4990cf613b408595cf2b9a4244256847f070a4582539cfc714e52e162428b8497f30afc15c8a98904303cc325883c8eff1e3c7e38b068ef3093441082790ef2114c228877e97cb12cc0b14bd3945e2e7e09a84d3028e523c7d1405780ae28325cec0f325252da62489190962b0b945394b07832229ca56dd0910966059205bd1db016e009a539d5b72b5e43d2538c3bd2571)) (q (ReplayFast.packedGroup 6 0x4f400480070036134c05291ef014a0bbc18681a1051218e44a186fc83430c3435f89430c7232145e940a5861a02944a18639034232147da41a1814a250c31c867f1f560c340d081e1021e315c0ed41e189a6282c4ff81370d6a0ba40799616834319fc24c85a329c61a8c317942d034102969e580a503c23fac16282bf144507865179633147d076e2698a2f14ba03cc162848504f1066624c858d021e19fc39440a5814a280429289fe814b0c348cf919b0c7205d48d680ed1f6a28bc0528a3f0572466209ec009000e006c0cc95b303c204f408789430c722e7c07691892cba126433f810f061a163418383fc827b006c003800903320c34ad981e1026a59d490484d3060a08940ed813d061e1a7c31c8316861f0bbc2cb83472c9a2e1c11f841f067a397c30d8ea683b70bbc7d4873f21ee18e40ed81c30d3e345c9af8e38844b006c0038009033256cc0f081352cea08941878aa72c962afa187c1352b6612642c696752412134c2d18dc9233619e431c86590d6a0c3c18bd64d170e42bc78288ae861f2e4449989350c5214bc2fa82450bba187a112c0090036001c0cc95b3044a0786b3a920903c259744a190c10c7215f41878a0d14ce58c4530430f89a6205441d87d7061e0ba4391430f940e22bc50241e1acea134c18683052796078474282bf147604dc11f80a721590786b3a920909a607845068a6714c204dc8cd90af090a0cf419c41e1acea04dc0f08a01140e221c9e341e19b92466c33486391f5d066600480070036066453f801b000e0664004830d060e043c50d883f1d950666004800703320784004873f047e0024112c6ab21e61e1a0ccc007001206640f0d5b314f50666003801b27960024361819900ae08fc58388f9147d0666186800700360c149e581751ba20024131849909a606e42d181911bba36dc29c818b0e921e2c16793c708d62e5a09ed67516210026003801b001204f40cc9675241259744a190c10c7215f409b81e105ce0a245aa8a9b2c622d7a0f0ca3514d220dc5314199827a19fc1868199026a3eac4a186390b3a120c6428fa2834305d47f64199827a19fc51a8a7d026e03cc2418f491f4504f60cc96752412253409e8413026a161a0ccc94d27960c3418281751ba23754187821d1b362b8a09ec30d060a28d44668a44801356cc00d800709322c54b3a92090b1a04f4112810f1286430431c857d173e03b4096806b00122fb4b178bf0801359d490484990b1a04f4112965d021e250c31c90c10afa2e7c076812d2b1201ac07780f126a24e3ca63867f26320a6409a84e709a610ec357800903324fb45cd842f076a17fca9a419989a610ec19e88af06fa1f3c3ec87950e6a0efc0a440098d5e0b9c2d5813509ce24e449b8ac10332355c395878d0f2a002404682d4833308fc49b89390d5e16ac31c813504c60c3405180090eb220cc366819903c20684a72400989ce3c8c3ca8fc52996040c0598008844b4f2cb3a920908d2089476c8f230f2e48d418b8ac0827b59d49048a6914c604dc05390af027a1cc4507871d193d16765b7939d17d5161e5c98b89106e2d02209cf83186d089609a8aa917262e2464e90ae8283407498c413dacea29a49048a63067a121420f84990b1a227c44e85a32336458431c9001226229bc2179156814b0bb41778a3e800f006c003909302161264277858d2b6604f4052859d0cfe250c8608fab233e18e4327857d028220a4076812d2692235c1598fb30eaa097a0a0c4d305d251cc0a080f3259e318c24282c5157105f6053881882832a645a98b5900da4922052c01b000e04f4ad984990b1a424c269830d129a0c0c0a081b1014a120c76587ef0ff23f843cf885911223a1473b80f304d23ed2052c2e928e6208473d8e531ba239b47178223044a087410585871a823a0c7048e45014a029c0df85b31a12066408f80f31b41050600d8007061a0c0cad9894d027a424c0dc85a3233e466c33486390efe05047658e771d5a1fbc3f8817d1fc2162c37286e91eae1acc358855f065e104a0a0d19f233623848498639028258cc5c292ce91c311e42d18c7b1da505068498adc827b56cc84984ef027a16744a186391656120c9678c0116bd04f6ad9909309a60c344a68303165604f42da8ae301e6050463188cd058a2aa20a0c2e515e104f6241919b0c724b3c8cd86550c7212642c690930216134c5b788e311c204dc24190dd1f460504076813f027a04b48da951491230ba4448823f295122468638a9490b30bb45699505150920865fc8aa3058a2cea3bfc2ed15d63f6456945b5847e2a4a0a0d19b0c72467c33c85a30932163447188e1185617bcb2384df1da62d7c0a08b54800f001c2da810b02de424425981632b9a10bc93b894b114a46bc81045b5821605bc84884b302c649dc24c8859230201749a5919b0516376a003c01b000e1dfc410848308762e74a4287ef0fe23f842da8ae290433b2c3f881370e5a428c570477f96521dfc174892f15b91dfe4108b6e800f134c58a800709063b2c3f787f10f1a1cb43bf81370d6a0ba44098bff05aa52a40508b11040208f411f85ed046a0644548477f9d961fc43f78fe1087616d635585b4800f2c5459482e909de134c3bf867f298e4e3c0039473181a41ba003c1370216126427785a319421a8c11e86390f2620f429481910496) (q (ReplayFast.packedGroup 6 0x1e4c52c43fd88b6124c052902b297e10bc3ef90d707fa029486b87c105be50d416f8c2f142d1f7e003813720522c2a1fec7c10dda04dc1fe47c1a12602923c9c1370d6a29ac9e047899d6246c46a74781a27a012c452445b8f02116a1feca2b181e0ff45144781814a424c26e86ed221228422efcc2d0149116e052909314410556003866b08b50296003815509a602942ef866b0f12116e3c0845a8f131c140524155814a05542ef4781903a1cb406288128e7f121c32188c88bbf124c2ef80a5000e2c8c50f84d302de1e047cc80ed0e7d1e06249816f0a022c44053810b000e0294370830d15de52c4160812f257234aa2efc0a50bbe043c00387c1000e124c50c816f172e4f022efc6ab000e57ec3e08ae8814b177c0528b3129322c6c249902b2c5a2c422efc0a50f02001c32184d3293e526c2948833018a177a052c793014a287c00383ff02de403a052c781092602940038643205623bc50b40a5800e190c05287888bb7176c1f3479396621e0400380a50c8628843c4c493021605bc6f68ddb21a619823c3c82d0d291e063c08b25092640ac585949912911e065208b0b014e28643bfc493021605bc8488d330966058c95c91808ddb1bb436684930efe137481584fd161610bc4a4477f8dda1b343bf815582aa2c8a3bfc6ed0d9a124c0a7877f293240ac51e8b0a8eff1bb43668b248eeb2f9484847598d5e1f7a376ca41000e1bb43ac909314311d6600382c704c60294186866105c21d643238e7e8eb30c3413182e1000e2c2c05387590aa614a453a4759814a098c330816f10691cfe82993c08e7b1054b054731a98e3dd2394c5650bf51c8e2a995ea866f0cdc954471d8a664d5221fc67f087d1c6e83a80068e0b595400346fd8e0a001a375c02b0ee91b9e1e58780805b00b448d46e58a7254ca366d47b000d1afe06c89c08d67203400340a58d1a0292326c6010bfa181406d852e8b57463c2fe86012a6e036c7cb4155800e0bbc89585ab026a1cfc4248f95018a0552012c0252a950d5619983548c53148cae0460781324f6a2fbc3372bfd16ae26c8de088ef11dc818459d837239822cbc2e91655116e17a845a8b0f104492a45538d1a51e2292c55f22a5143e27490f9291a1e9a286cce719de032466f44bba0a2001a235c68908f21a0c8ac4469818a33b2228c2c1058e2b4a227c16f1f3d109e93e8ba2836b108c0da43fd914e42ba18bc3a5062d001e052800716410e1e2ee9043286d0e160ab8f76814b001c05283872cea12441fe919d1286482431c8385084e3ea409a9675161642bcb1687310e3a113c9e1842f1586327c5ef444f9592327c5f3442787fa59d49048491233a2c2c05384d71412296c11f8c7f12461c6a1c2d67507fa4824248919d16160e1409a90af0e621c7421394991479109e5658c9f17d10e16860894309d24e3ca638491233a0c3453b838514123fecaee8a2d05c214321fed67516160ff4370860714310ff6b3a8b0b143248d4b168ba129322e521e6c4d911510efe16f8c190aa6061486e4387814a001c58f8a19026a0ce21c2c88d14ed0ce6b2d824e862f104489f40a5814a0c341c2816f1f72224c18194b101b657e425d430faabe3b72167c639107a099c3c94131814e2282052c007026202920becfe92a5904c612780a7099a24fca9640a5800e2c7a00dcbe509fd002624284110799001e09880a5000e006c0be8b2d00120b7c47b81910511002686f800882fb002400d82ef026a098c27284d308761aac8798de121ee3ea439f80a7018a192411f8777059e1ce43c48fc70f7a1fec9db94f88037001c50e800905d20294249801b09a6042c0b7830f1f3203b428780a50926001c47b85011e162c3c0be8b04861f05bc186864c851317ac4568245251104c6004800702622b7a09ec5f3084d029609e80a502631ad417480f309a64024395878d02621cb43cc8fe10dca0c4c2288269259d04f6003813d0036134c6018c6116e109e621688fb06c6519a0f0cb37052104f613180a5801204f414c80a51d961fc439687ef1fc21e3426981370d6a0ba440982d505a6402437286e7010616dc10180ef0cde4d820d0c0a124dd06662fb86e2827b02940048ecb0fde3f8400390c715d902960038b268013001c00d8b2e800f001c004813d014a59d40d0813505de06647c18289214624bc31c872b12863c8c3e287770162078486b93c3085e09e441b9613170509e68d08b8a83c304d4851872b0f8a3c8c7c18b912c2620dc5cc8ef9170d06660d0967509d212640cc93c3085e078433f810f1286163431c8b9f01da04b41c3847f0886223c46b41e1a1ae151c09a84d30cea3b6408287390e5a052405381db96a22e3c5ab4199834259d426981db033207820edd67509a6076a112c3a3085e253a0f0cb3f166a029c6f041db826a3b6439c87410e5a212c0a493c7014e2d720d0d67509ca134c21d81a101e6076c86b93c3085e07844a18639026e1ad41749009259e1cac2278451090a1f147f0879514ae2964a2f83f70dd5078686b81372c6628ec41b8a3883b706840cc967503b603ccb3a873d14ce029c40c920914c1076e0798a4318ea28ea0d0d675110221fc51480a70342435c9e184dd144e303c207842f090a28ac8988639234d06862698a330342288c0ccd65d2a2206620d0cfcd160e18e48cd89fe814b) (ReplayFast.packedGroup 6 0x68687888b6827b58b45df4101aaaa05a2012c253027a040401283fd021e1264a638b2b0cfe04d40a78c35059e0b7406c843f197232f49c790a921ba3f7c0d093a124222d62167cb29059e2aec7f642cf859e2b721fec253027a040401283fd2856068406c43fd96de2e9c12683fd180a0b744a68e7487fb2e9c7e78b6e854b04d4af08aea84a70404593813d004a0404a5380d8834304d4129413d82020682099c26f04ea0a92080c02502664b540a780e107fa04f433f82f5020104f6070849309ba04d4003842716962d1c33593a109a645d43958149168a42bc050813d1685109e8158c0b08b90ff6070800707fa448c59943fd826a001c93e8b7904a74e843b74151a5ee1782099c0250a1e04cc1fe81730926094c9d4813502a2109c59f964b16b9109e87988930a8d0ff601283fd277a03b406c84d32cc10ff606c8135084e14d494183fc884f04d421390f3167a493c335923c8a6b448c59f413395c6009428781510265094e087867f237e5444b2290c082a354c422e872b1e4605cc6e98ddb01b204d4129894d1b9a09a41328f2b1b72114c10e822902a202c4ac34133804a143c012813501b203cc0999283107a301a287c3f901c204c409a8007084e2be222ec13508b912eeb168bc288bb42bc8518b0a884f192c82c90a287fb49f45d44165800e2be2098c00715fd0096012816502620ff416e8a1b197a32e424c816d1f420224418832d0486044c0d78a792bbd04c6012816507fa286c0b6813105f20b7419182430fb504c6213925701b22b740988aea884f300c2138b6c87fb00940d08165a5aa001c8498a148267192c3238c06804b04cc01281a102ca286a167c67f021e0b3cae48e85049615ec13a83cc859f04dc26c831d21560b3c740416582da0be436f87da81130be415684ef011100960b283f9004a28421fcc00715a905960b28025143e094c50e93bd01da14d2129c1730f9500960b9810f05f2009440f4165800e28540038aff07f203840b2825287f305bc170810f092613a433f91111fda570c01e8c090886039c159806f0c52143c0f48751015e508c1184253800e2bf20b2c16f02ca0b8c7f89090826704cc5758b2b24fa2b720d0c00715f504ce09983f902e60c2c0cbc2470655059632281548267001c0998a3714aa49f451241338606001c0b2813316022b94adc8ad482ab13648234131857a41a2070c007160102960038a14810f1a243ae402f8cda0b0434b400782aa021c35987ef1fc2001c9e0802f032e02941718a210d0e286490a903f143d02960988197010e1acc3f8872d099a402407680070dfa1fbc7f093c10ff21e7c7e3878d091600bc0528d0b062a0b2c11e833510f627f45108a1f01c251ac6439438832f021c37e802f142504c609881558e42021a098c02f142200bc04386b30fe2162c00390891431038635b94550bfa180431b94670c9a17bc0cb859b0ab50296003949f01c1021e0988155005e02941868175294202941868175010d055609880a515ba1b3458f4131814a00bc50d4087814a021c003402f805e04c46218006826300bc0528007026212ec1658155151a2c7c16f819109a64f043828843047a1cb40d041ad81f2094c85c4155800e12ec1658131014a2a34594819105d244ac53988428263001c05294b7097500be017813102aa04dcb2d845d220e055400386b307fa04dcb2d845d0fe23f1c0d68a91293e2a2a22ec6fd15ce11746438aee88bb1acc3f880070dfa3f1ca4f8ae887fb08fc38d41ad85fe042c34382b5035a3cf47c38255056e064412294131eee1814260845d02d505560ab8f77000e1acc37e87f10b162b4c8448ae8826300bc0aa81310d661fc439684cd05be0ff411e85b5032206860d0881287fb04c40aa82df0d661fc439684cd0e36204ca778a9301424cf20aac6b30fe23f1c0038b31026e527c19c41318d661fc42c5800725022b8a017c02f026200bc1fe815508270bfc7c38255055a13ec08594131eee1804302864d0982066c0b5931b261e018c122841288bb4c6c209c0db254a326a1fec02f070a0294003859716de301426c9070826302948838b2a805f05540038131058200ba098c0a515d500be1fe80a5005e321c88486b7098a164c5869473026100be003866d07fa098c0528b29206a04dc17287970f321e343968fc7215e04dc00384d90d5e209401743fd814a001c1fe82c705822cea1fec0a515d6029456e80070cda41a40528b1e82ab0294595402fa1ea355c81d86cb005e190429d40a582aa02920edc4d309ae2c2a0aac3fd029e0c340ed82ef0dc20c1c2ef40a58826076c052815508b710bc3f1415587fa1bb40aa845a8827104c052415589a605543824413886a1f8a0edc1db082602943f18687014a137486b9499086a442405286b707fa04d4376845d0e5f58b456c445d96ae237c5a8445b96c258b4585441383b60ff409a80a5000e0c3486b87e3081e10bc21a8b13215e58b4395872f17ea2f8c9628f230f62121c19e884123b203b422e8493224e43ba0edc0a50826137488483fd014a1f8c37681db085e10d42a341db87fa48d41fe81051db2001c33680a50fc61bb486b842f086a076c585441388260c341fe814f060a0b9c2ef441387fa02943768b4116d61f8c21a841287fb124c22d87c1014a001c86b902b297e10bc3ef83fd14ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39742a3872106d205dc37692ff1d2e00b41168d4700661c1c74f8537065e103c72e85c9042a0d02390c02d0dda08b46a382151c92020c3838e9f0b9213c43058ea326521d943f687d31dbd1c1e376802d045a208430a802c8dfb1c543a388148ddb39742a38e151cba05dc01685c91116351c376836907323a7c29c88388ddb38542e48177005a222c6a38e5d09e2477c74b88150e8a185430587691d3e3a8c06281d31aea2014337ce491bb6249c383824082ef34543378e9d02ee03446a3417782ee089c016466f82ee199e30c802c82ef345472e863d02ee08b401641779a2a39740bb863d819e351a0bbce5d1a2a00b40bb83690a8e385472e86151d3e20dc37541779cba00b42a386150f323a7a016c02d1d42351c337863d005a351c75086ed0c363a7c0bb8e1503de00fc97f8e97079625cc3338369107d199e03e805f0c7738dc198c1cb1d0105de2e4863d0dda186c74f802d1a8e3a840bb83690ede0e3c41f8e9682ef186c74f840f0c263a8c38d855f0b5a05dc299806b2b964a8c982955d0e861d342448e970e1a1fac96080410cce20242c187f31d4a1ec431d83790662145a376cd150dda3a7c37e81df1d011bf6390863c8ddb186c31e466f8e563a7231ece5d0a8e18f468a8e5d005a351c750823b25fe3a5c37388128c7b00b43ed409580c61df2016c02d1d421724106821f1c92385416692b900761bf40578153012a162474e863d0cde3a7c0e085df102d19be74e85c919fe0e2474b84070786106c4eb463d884225ca2c4c88711010b3610f8e15041a392468a85891d3a19bc42d87430eb60b349958d74859b087c70a885b0e9a1fac29f92bd0c7a3a5a016c02d0076397475085c909e202bc04982330dda1f8c2a3402d9cba34540168045053302bc04782cc805b34547508e5d1c2a074442d874d0fd61d2c3d48233012602bc02180471b523a5c0168e9d05323a8c3078e9f2ac623440648e37126235d2166c0c91ae90a6668a81d110b61d343f587490f161c943a1874f0a7e52440648e371aea0a6474f9563264d0a660e8802b1e9e0a647408271059a55a43838f531ce9205e29c8e9d1aea3a8c1fa85b71dbe205c403871b0abe22fc2c28e3706d207a4ac4488da4c21d0c3a7875b2afe3dbc71b8d7503da4f72445ce151cba13c410d8e49106a201630a8e9f0a72074c4458369071e4c9c74b88050e8a4982445c6151d3e074c21c91df07e63a5c76f908524c120de29c81d1106d1e6670a85391a2a39740e8860b1d461e6474b9563264e20143a2818c910f186c38d8e9e91030834724853f0b66186c74f888106d20e3c74b8613031a3a8c3a687eb264d220630d8e9f0076083472486131d46157c12293dd00fa35d402f88011c6d1f8e0dc82131c921f8c74f885983ba3a023f1c5b3073221fc21c93dd00be183c1f98d751c6e3a8c995943d0e511bb627886cd0c4e3a747508cff03e63a5c1e18a888d9b3a8497f8e970a7a084c72486cd06d20e6442c8e9f1aea4cac792875f1c6e201c2c2855d0ea11b361098e491cba3a8421c83f30fc635d4376932b1d3e187c3af86030b7e1d4436646ed83e621fc307805f0dda3a8a43fc03b26d121ee1e1887490b33a8474f8533042639242d9884b1c6e24c430f484b8ac616143f587568cdf38543888d148c7b186c3098e9f1d460dcc99345899c2a345431e8e970e22345442d874d0fd650542a585551d3e3a942c48e808c7b385468a836f07861c4443a4581884202a2264c0c31ae90d06724817b010620b4264860b1d4616dc2af9329127a1d7c4038f310ffe4c9c2c083410cde077431e8f8e904339746a380d31d391b9e1b4876f0a7a1b9c3d480d3105a03144088e9d010635d44108e48907f1b9c3d488110e3a184c75148398dca074c41bc74d0fd64c9c41ac60b1d4520b60198f33067d20861cc87a31d3e1c74751481f9e8635d240cc0c31eda35d240ace15031a073c74048139cba1724278843925f21f8e01f805d256607cc03e47df83ca4cba3edcd47019e39723e9c3f308711f06041820f1c911e662a891728f270f1c1e28ea123be3a5a3bac6171d3d1dbe1e383cb1d3a1d761c78e968e570f1c4c44721848a25aa38dc1d71d011c460ea8e808e0b070474f46fd9d4239242d981b903ea07bc0f48e9f047238dc95c8563100235d2376ce370b5a22fa2b3c3690871016e2b3805b034d1b361688e368b931724366898e8dc34f344e482f313551b7e4c282e513051b360b78dda8d932614359c2e913291a26ab18e9e8c83042c3ba45c98c82254c4c786890b911a5e86f89e88a8f151c74e46418d2e376c4c789530d66190472e46b3847a1b2417a89948c83151c74e842f0c81151e06980cd01aa151a320c64112a51a5e4c7868992a65264320c0bf1aea18de059898a8c5325744ad833d12c117be4ef833d13a9177e9988e368a5714ac26145c9860e3a4417389848b6b02cc4df459ba5aa263a2cbc9c50c861afa2c8ca61067a29d22adcb1305ea0ba452445479aea16446a3453b813a3d2a29ace811c2a577c0ea93311a2914a638893288a1f172436044a7800e135c26c8bba88bb4d94524414b89a652543ec87d30e6a20e40a584a7289910fe0038d570a5210fc39586432742294221fc0071796222c52644278926113a1fec0070a522f6a167c007014e2922129d2c31b51) (ReplayFast.packedGroup 6 0x158c1048e490b6620042e98d75101e0174403807d06d21612014c0a91c6e000c002802d1d4200e474f80011a8e00a401883bd041239247ac87150b7e1ff2054c02d0006001475080391d3e00046a3803103c64c3c264405386d21c9a018c0391d3e00140018e150062313c0e085de806300b400180051d4200e474f80011a8e00c41de95cb0e961c5c02980a91c9201fc775418b9a2a4cc431d40018002087c70a4001841a39242d983bd034e34549988e3703824cc471b8563041a39242d985330ba6202c407874f0e8e201c436818b0b060004a7681a8834f14cc1de93030dd500e60028611000500160018005044200e2040c0531d9e4c0201cc0391c29013e0618d46807300147518003005a0ef4113820f1a8e39243e085b72bea014a002cea31d4216b4001802d077a001474f855f0e3a202c3ad87e90072013c68a82091c923dbc99485fb1aea020c1f9805d254a351a027c0391d4600b41de871d10221c5c001802d077a0824724821f1a8e020c01480a880733a8c01683bd0e3a204438b880f0e8e202c3ad874f000638543758d15007239247b78d7500a6351c0278e37038255fa029c0311eb1013e0f4805d254a10949ee40398b5a3854001802d077a08346a3871b260900167508ea3000600b41de8005043e351c01c8d150412392404193290ec61c5c054803325e63a5a01cc003043e351c01683bd0052082402740059d423a8c001802d077a38540028d150056351c0188039009f57dc72440399c2a00b40018ea31d42001468a802b1a8e00c41de88c7007235d404080a90e2a1d1caef95ca807307d402e877d084a01f430d915e805707d470a853f0b5a0ef41068e49005638dc2b280391aea577c40040398a7e4f741b483931d2e4d5401c87a5067d00ae7b68d751ede3c9c9aa40059c2a14fc75180051a8e013c71b88190005001629f8ea300060014724802b1c6e013e02981bf0aca3d8c0d3402b9eda35d47b7875f0e8e1c4442d4005841a000e1508e151cba00ac74f81d3000a3a74001802d077a086a015c0030c12001474e8e5d0006013c01542a1800a3a740018e5d009f08b4027402b800a3a740018e5d005a0ef470a802b1d3e074c10dc0d31a8e0f942268e96805738540028e9d1cba00ac10ac0cd1ae900ae0028e9d1cba3a8c001802b005a0ef410a8e370376034c6a383e504363a5c724887506d2223210ac2a10055001600188350006001401683df1a8e0f6474b8033077a0bb410a8e4885db020c29480a8800b000c01683d91d2e397437e80051d46000c01683df1a8e0f6474b8033005639741de80c5015235d404187a31c910016001802d07be38546a383d91d2e00cc0158e5d077a001474f81d30dca1d2c3a287170ed203140548d75010619ba002c003005a0f7c70a8d4707b23a5c019802b1cba0ef440a87430e961d3c38b80c5015235d400282a11c6e06ec98f42a183da567a027c0d31a8d000e00182a10c4d000e75082a11d3e14cc72e8003005600b41de80591a8e013c75187df1c6e071c2b181a31c9205e63d192f8809f3a84016802b00060a8402c8d4702f2397474f83bd0b5a157c38e880b0e9e1d6c3f482ed1c6e071c168957f0e52069c6ba8e4907e6013c3be42ed807e017c0f2807c82f300ac72e86e70eb901667508e9f077a0f6c02c85331cba0ef43ef8e37038e158c0d182131c91016674b8ea11d3e397465b8cbb1d460d0c71b81c702f2157c2d6832f0a66149438e837106d6202c407870d0e9e1fa428b88070eda251c0d385f90ce21ac42c1824105da01648e69144868700fc7508e5d00be079403e836910b214921a0c05d00f90a86015800303e639749a28e3700b600ac00181f312d5016e0e18e808007000c02d8626853f39240d1c5b301eb491c3ab408b82c250fa001cea11cba016c74e802d1c2a14fc1de808b1c6e06ec06f8ea3019a35d498d8e490b66174c405880f0eb61d1c9ae800310d9037e0dd853f26aa202c407874f0e8e4c7c000886c80b7016c11d408baac200aa02dcea11cba385429f802b005a0ef465b8cbb07b63a5c01c805b1d3e074c43687ab0e921d34392870d0fd64bf42eb85d30b061b0c26885af0b621a34321944d1d4a20cc41d86610f2a1f5c131949501be03d202dce1500723a8472e853f196e32ec0468e37037621b443a87ab0e861d34242874f0eb61c349aa8ea3250e39249ae805b000a022c740408d80be07b443f402b8056345472e8177005a0f7c31e402b9a2a397431e8e5d1a2a05dc750802d07b63a5c29e802b1a2a0ef41098e490b66023474f8f472a4d0236015802d1cba34540e8860f1d45022e2d9853d0e861d2c3a6874f0eb61ea438681a326ba0d0c2ea82a1053e022c04684d10d5e1f820e8c3db1d2e14f41de93551016203c3a7875b1e625244a938e371d3e15bc0f382131c924cac40f402b9a2a3974016802b0c7a397470a81d1077a0f7c1f28e9d0b823a5a015cd151cba18f472e8d15005605de06a8e9c8057345401683bd1cba3a8470a853f00560744436874d0e1a1d2c3d483db1d2e549c74f860f0ba616b4751402d805a0d0411085371d3a151c1b48e15005a05dc1a082271a8e00c43e085c90b021c543a383c51d2e33fc74f85390e364c021e2c545078a20b22a3c02d02ee0d041138d4723be1e4c74b89cb06da1dd229bc6670683)) (q (ReplayFast.packedGroup 6 0x7b468a8f2f10b5023602a802d000208ec72e82870c3e188cacf808d00b306fc6ba4055848a091c0018007150e385402a8000805b000401680590312078c0f2805b9cba34541968325068235d402d863c80b302d472e81891c92000c0038ea1000208dc02c82370c3e188c2b7808d1a2a3d0c1a08d74831308cc05ac2470059015674081d503ae0622016c001005a01540f181e703ca397468a8341046e35d430f893102ed01560168245046500b67248003000e3a84000802d00aa397411b80b500b34c3c6ba932b0eb61d9c12080c9019a345474e860f00b21f8a05ac02d00aa02d411b41899d3e4d1468a40b59d46011472e8ea10002187c311808d1a2a074414c405580020154998930f1aea345430980cb1d3901560168e491d023a8c75085b30006000410f8d47016a1a342648d1500aa3a7c299855f03be160c053915080ab3db430d8054816b000c0038e81197a32e400081891d3e187405a8d1503be2a1a0c4cea30006001c2b78f6d0c3615342d48d751d3a3bd41fa8af6805b3a8472485b30002385411c8233031215d499881b31a2a14d401641899c923a8470a8233047214fc2d980010312174c1de818c805b00b41de88f0831b3a8400088f1268618742c482cc83133a8c405880f0eb61d1c7b78d751eda3a7c30e844d0dd6345202dc06302c250ba002c00500b6340a0bcc1e7073200fc9fa405580aa14a206fcc27236902d602f803f00fa4d249a3810f072e15e2000c0010372000c71b800701be05e472e80b50312351c0c68e9f053e35d430382d0831b39746a38003000e06e40628d75013208ec0f98d1501523bac75141899c6e062410981f883133a8472e81b9031a35d410a86071a2902d60bc8e5d0006001c7508001037239242d980b51a8e4bec3ad8767048102d60bc8e491cba000c0038e371d4200040dc80b51d3e158c2998331053e068c68a8a711ae902d60bc82331c6e397406f8003000e00040dc81f31a2a0c941a080a9016a35d4751904f02ed037e71b80010372037c74f856302f239741a58d47018a35d47408003000e376c0c4829d1d210d2e06f8179000206e41a585370786189a29bc0df02f207e4000434b81be05e40fe800086633974001800706610d060648e5c81bf00040bc8e5d01be351c11d81f305a3033c68a40df82f2000471b80df03e634540dc82151cb9037e7508e371cba06346ba81b91c2a08cc10a8d1525720ef498d80df1d45085600180070b8106360dc818d1c2a07cc0dfc0c91a29063600180070a7e09043b587690e8e16fc3fd9307031a4c8468a8e9725fa0ef467f4179848a0002045c6f32a26410a02dc34b1cb1015602a8d45018635ca02ac0d101963482000c0011c6e3974750808b0d1a016c74f86270c3e158c29981c700aa160c6ba88030e9e1d6c0bc82d10f460f0c72493331a8d05e63fe8d1480b7397400180070b42016c0bc8d150682183c74e81bf046e033498d8d74837f3a7472e93dd042905e602d85c0811739740458e9f0c4e187c0e381bf05a20f0c6a38179046d0f0e02c86cc85a339740e38003000e08cc3d18d75053f3d0416841bf81163a7c31385631cba071c0df8d150c7a397474f81c71d4214cc2b18627053e0da42c282130fd614dc724429f9cba3a7c0e38ea10a66158c0648d75256a084c1de829e837f345475085331cba3854375874d047603243f58d750b0a580cab1408b9cba000c00385ad0b8234541a0860f1d3a03346ba860f1d3a15a4abc8e970b920bb4aa9803f02fe000c0df832d064a181c0458236837f0e243078e9d1d4215a4abc8e97078632f465c80071562228c555841b037e0fac0558ddb155a4ddcaba8175023a181475281ad0c564b222e4cea11c2a08ec43d836927b90d0672e8003000e188c75183991e9a35d41a093dd007e08ea2e0c0a91d46183c0bb45ad80b639722b2c03f28190cc67a087fc83171a6434d90fb0315000600082470006001c54340018002351c75095df1c6e15941988e9e8acb000c0038e370c36184474e8ea30412091c2b285ad1c92020c1018afb0eca106cac745b18b021b6a2d7c4b11e891606258916c807312cc8d5402b821605aa000c20d043e00ac30886131d4238dc7248e151d3e3a742d985630382000401c88011d2e4af46ba454787aa3d820dfcac51fbe137c28e92ef097a176a015c24700063a8471b8e151d46001c5438afb037e070468a8e9f0c3600ac74e842115e9151657d8539800e263a29bc5b30ead145e2ac804d048a067a1f9c3f30a2e39f40de8e108a53344467180c719d5149603192a486eb149474a83751a1d14961b6836f1a25145e1f981cb0382381a264c75109321632226d3dd085a55c21f9ce351be6075c71643e58d72486c9be43db84f602ba1e2d1e9085a036c80e43718ac6160a1b5c6310d150d2e0658d68852b503414a86f8823b049408e847e868751f44c2432f8cca1a7a176c5690a9a16a2150d31b0b8e02749884005800a34440668cea843707e42ba941683d318dc4a941a982de19020d3cd451d360f2c749418b80fa12647d940a99e82524201cc36d10f500b629f930310b500a61b4834a800b03540648d7280070014014860d000500a6002800300723a7c0168029031500c62e98f351eb100b6018802d0006001475080391d3e14cc1de80291a2a4cc40f7803f1c6e) (ReplayFast.packedGroup 6 0x9145478387046902a6054813305b22562099c04b22e22612054c16f03c50256025949901b613ec7bb941304d606042ba8063012a3d0c35e92a50322091464d404b82662654099804b0152089406c913b081e0ff40b88a411126056413b86ab12a60a6416d8fb91f7e18e461d87cf0f1a1f148ea89af133e0bdc09c8fb685b72904054804b02e20ff4112913b081e03640ac8299067a3c542628fbf0c720a2c09391ad00d64c242be837c85330ff44c34277912610ec7d284e513a6259c4f384851f720d4c8ea89b72ca61f220acc893139625744eb8fb9090a02cc1a989ad0cea041417b81590946129489f422582e6012a0bcc6af02f1079e3ea84a505b504ce2788133004905e609b879482e3012c05481711e2a12cc48e413385b2012a070cf05215d03060038b452c5a2892025c04b072e012c070804b09e20094054804b0266079c5208c6502f2030411281352c96001c5b980a72c5a0cf420f8b77085e1e22112ca4118ca05e406084a7000e28dc0038c650532107c520845d0e66212486340c188761394253800717562eec5ba8a49090a1aac33a8ec9020a04d417b80c10e7212841a887bd044a2eda0f3c30315b505e6003829d161659345bc41338152124433f86a50d4209fc145810f21de0acc0f68250809702a41a093c303a210bc02589c913d2424c20a8968809702a41a093c3085e036c86b8fa509ba0744248804b10ba1e844dd89bf18ee475435f89990f8e1f24227858b0f0626ac61d85cb0cea0bdc0828132809702a41a081d1212611a49e1842f21ae13742488a4113160c441a9804b12c20bbc059845f28c1012e19e81e700d601b422782e9060a3aa402591c7230e05e46d58eaf1c2e09dc4b641e7801202cc4aa82e903cd0c4606d885518ed079e242833d03ce0024a4180c50f5e1ed42c5879f1876172c13a831088d3435c4c34415882a02cc632849a889f43044a1857d0c7224921a0c98503a202a45208341085e113c4f78c6513aa17bc20f8eb1238e461c812913d2336386c75c8d1903b225fa227c34103a20f0c054842f18ca113c1778987083e458a227c0a90922290423443c3885e57321a0c1d113261354054834113d210541d283c312d202cc2278437093727548ea87cd0e821c7ca52849b137259744bf444f93d2157c4b443c381522904ae681a9086e02c44ea83c3227e27bc4d487c70bde1214325914c868307444c9844f015212444a993ed068208fc8918975233a26ba234c95b0c52107c1748eb11d56012c89e90ef0609113e05495cd086e0f0c0d4810b02de252c7fb442788d233921fecc6501510f2630d869e878706a4213818900ba0a2c8cd934a83a329044c441a1800e2bd2054c4f1034202a44c841a183420092054c0a925aa068433080d9079207421a5c0a7081e121c93b842f069658b4aa08b6486971c8c2c8913114d9074605483c3015205cc06c92d505b2198494d41a185b202a60548afd031a02a652081a101522ef44e481d121262954b16845b178d07465e78bdb0c8627245208bbd014e0ff44e440a9815206840e8834a887f2c2c5a1947b14910d2e24990d109ba19ac52084f1004a26f435f89990f42191c40e93a10b6a1f3ca318c3b1375074616f80a9948206840e880a9014e2bfc21f8a410efd02a65dd8b0b0d6a3bdc054855a83a326f44e386bf099e1ad42cb8f85015220cc4ac8fe127ed068622781d10342001c849896913de0b7c76d89a883432904589800713aa27bc0d089fa83a3001c0e8834b28ca0b7c4d0434b88b6124c868866b000e0b7c1a5853522ea267a227c007089e26522afc0b32a19113e86b81d19482074416893cf02ed0746003849313ba2c2c0e886430e7e4f44076844f12b9153e33f8537821e0aca1bdc68721de45e403587ad06f6452229ac2c705de5224824452993ee001c5eb44f993ce001c5e244c994a6001c4b3444d8272237a1fac4910d490f0e27882d900490e5e27882df0049074626881d0859b2ef48638b7483430684a4f40eb81f203aa054c0a910761f5c166949486eb1b248a3434b800e05bc4b4946512a90d0600386968663001c4c042d1800e2632166c0ed084d0a7e47f800710c90a76526800712c10a66523800712b50a1e35a94b8842b001c359420f800e26220c4c16f0311079e2678fba83c7001c4a941d189aa2c2a0e1c0071329034e06680d319b906fe0688d1e831b001c4c84189892646020bbc007132502a6268944c80b7001c4c1404f800e25aa001c007130d000602d80031a2a0004054820f1c92013c9878f6d04423a8c74f8e150b6e089c3758d470e861f0492040a98486016a027c04f00b7016c001cd15000238dc001860d0c2e3a8c0c48e9e800738dc68a8003000e39740e2817701523a8a0bbcd151cba000430581768313083c7248189044e351a0c4c1cd00021f0427c404f9a2a35d40008227009d02361ba808c82f3467c23e9188816b05e4437408d9d3234441b98e9280b3023402c80b482f3001c4844111822255ba046c08d1a4102d66b480c71cb1023669d80cd1a89016606980c51ae501560e181c71cf900b62a792188003000401680550412397402c81e51a2a084c31e4059800200b4143800100aa00b41048e5d0c3e188cacf817900b1015602a802d0476024c7758ea100aa397404681b91c2a000c00380010c3e))) (q (q (ReplayFast.packedGroup 6 0x4c0e8414992d2001c52a40138292004c0e1801305b2052458040b38906132c27987f30fde10ec35784e12806147c324863f08aa19dc05941498296052400384cb02e1052e0a482e905b2132c0d588f91fa208f431c814b0332120c24480071362273415f8c5f12ed066617488f9000e40dc94b866902b208fc2d1896e8297126400390170b460d0a0a4c2d90292004c13082d90292004c0a589ab0dc24a5c24186be8297052c35f414985b209f409b8339026e1abc26584e10876120c765921528061fbc3f88911121a18fc3248fe102f21cb47e38929029253e435685d308aa028c405867303320eb213ec13705b209ac19c82779d961fbc7f090c715c9021624c81370996138419c818108763b2ca01813d0fde1fc43f9863f0c9203b42228fe102f21cb47e387b1025a431c0a494f90d5a01ac4728b73010a0f04211835506f109ae09b814b067109864e286c9228106c60d88c48845f1abc24181430c862872112c83311d220ea10cc4cb23de254a0aaca4f000e258a04ac09502a9078e259905e83a300242a241a1862a06263cb892d1e463f8424f849d273d052e241814a82e3456c4c8414b8296250a052c139014904f6909948481c319642cf401381c219ec09e830d001205c424c9521002642ac7d5828b110505c6070867b02e20622070c13d000e03844c8413d85b2002409e84992a4219ec8558fab0516062444180138022004c7a841898cf63eaca908499021659dc0968f510032004403e418189062eba0b8c28b2155056624c86a3029718e4a01414389962fea09ec0e115f904ce004853881c304cc00480e10a7104ce00482d915f6038609980e102ed04ce16c8aff01c3525c3f88fc701c2527c16840e185b2485457c40c1866610f40bc40b38f1a1e541d481070ebe080c16b82d505460d5c3db40a985fe0adc64740a585e247f406c409f9d96036204ac64301b1012e8be8aec801300240258a412932025404f917105ba02940b980d924ee02a450e80b3018204d4053962d23ba2f82060d62d16c502ce09a8b5b17de54fc5ee40a9813e002406c804b012a526452080a9026a02cc941872e816704d49418ad68153027c00480d91482012ca4c809522e205cc93b9595081e121c16e8553015202cc07980a5014e052c1a540b39456303c93f40a9813e002406c804b012a055ca0d9171148228a43bd8a3a814b027c04a804b092219ec2dc80b31901027e004804b012a52640b8809f015206240609499000e02940d085b905c64d5c09a90a31efe1dda04fc09502e2012c0049499148203840c4809e81c302540b8804b0012290404f80c101e642243ec873528f60b3c0a1409f800e10fa04ac2d900965264004800714820b7c04a8b6902b215f42d0829f122a23f4481890506a60cf42088485026e1abc61987af06ed0256004800715fa00240259499012a02a409e804b0012025400382df0152060409a9499013e58b45d680e1116d027e0258009012a001c16f80a90302190c249814f293210dc82084b126ae02fc04f946d12560c0423c86811aee19742cc9404812b2904004800705be129c0259499015202542648a4b059e0a7409b83a509c610ec0bc905c812b573404a843702650306a4c80c08343001c25d4189853a04f6003813c83035264b1684f882b3012ca4c80db092243b2054ca4103420022030c51924d90026025815900c20b740048157283645c4a4c80a9092219ec2dc918d01670c7489d860f0d4902a64fb8965136a3804357950b21f90186520804b001205640c0909302ae435c0548061031207444e880b3138a58fc8ea41d189ba17ac36a918d278616ac309801f002205fc0c18bfc8313526406d88652a52276a0c0c00905c105660ac82dd14820024025815922e2055ca0d8181293206240e881e30c6e1e120f1d17112a507464aa89a7133e139c31b84d50d5e0e94a29843b01b106260ab9171293202fca0d868d136e255c4cb86450c6e19846c14181933a27744ae8ed513590566025800902b20b820b8d09305c1056684990d7293205640c0817112a649cc4c1418192be267c93989ae82e3266c4aa95ed132d05660ab86871316254c22689868153526406d89e510d254a2030d49901b62134a9489648013012ca4c80090152053c31b949c80130b7c025949901b602a40e881710c6e01842488b6921da168c430886b10d22144036800880c30b64054804b293218dc0a780bf02e201842078993130a0604087804b0d0e124c05481d109d2056461c8d710f4e0acc13f827d1b06190c347869113c20dec4e640618152053c249804b293218dc05f817109fa01840c0c301125635e2030c4b1095a124c025949909d21a1c0879455271a1e9c30083670566018413e918a82e3012ca4c80a9029e02fc0b9809f060224ac31b8d7882b34fb44f2409fa08212cc25884ad086e123c025949901b613a4343810f28aa4e3489293e30bfa03ec7ad815902e2027c11782230c4d05c610582190c4d05669f185a529d6095403740fb821e03ec03c812c81530b7c0ac804b015244ec5b4867b1e2a12c430786f282b302a40e8804b1482526493b815912c2259c4b2895f12b618a424388b70b0e1f3c3ea87c50f660c5c061948282b3012c13092770267012ca4c80db148257340d49091031257e402e84b125721df405e95890322) (ReplayFast.packedGroup 6 0x49a06bcecb0fde3c8c8be8387249e3bfc59f40b3804e0e1c51840b180f64e1a043c027144102160138a1c80ff03640138387142101ae47091e880a347a4470919a804f009c2458249099a001c028818502fe241440680870fe223542c581e080a30ff4013848b010a0da4124800704c601fc035880d0fe61fe43ee871f0bd602c405986b722124e4c1708593095e18e4329881b0c9a036c813866920861a54349891f0afa187c11e820d0412035c053835310f234d40ef805081af2dd48748aaa81670efc01340b18492009c035807f0332001ca5d82be80d701fc013848b010a125c09b82490216133400381ad01f6441c40687f10ff21cb42c5871f01662bd4053842120c603b4877856100d6035c05888bb087e3b9a059c4cd077a10cc46e824f016600542b094bd2ae902ce46e85eb26d610cc46e90230ec101fe013813704920ce490a8130804f021424b8249099a001c013890f120a1684473848302e2464448c40278492009c09b83c0804f02141248007004e070c57e4027804e021409b824902161334270800700fe10544868911179614a45be843b1d96596c0a387ef0fe22ee407780f10e5a3f1ca608d570d5a2f0c051841b016501fe12484cd000e01fc5e58bd907522df203fc249000e01fc5bf81ab17b501fe04285a1026e092426684e1000e1abcb2d8147067203b407780f10876120c765940302b21fbc3f887f30c72192431f86690f1a03043968fc70526355c36586ad0496028c2e982d704ee203c0bd81071701009e0428249000e009c91c8b4b070e2f2a013c085000e13bc1248411035a03ec013807f062a2bf203fc00704922bfa013c137099a1384357965b028e0ce4076843b09063b2c2b094030fde1fc401386390c921e347e3807f05261b2c3569242810f20343f8858b026e422419c408587fa09242668007010a06140bf88fd09121c243f8858b03c22412042c24902ca021c0038249099a060427a87f30f6204dc042922b01da2bcc480882f0c720c145434085800e09240428af4810f02141248007026e042c043841517962ffc5dc4087810a09240038181026e133404384f50fde3f84b2d82cc810f04dc19c80070492060426684f50fe21fcc3d8858b010a2bf41248007030204dc08584992722021c494922b0a5a2ecc0768f570842462431c806b2202405a043d3910492001c1358bba810b09240038181033204dc26683bd049e13d43f987dd010a52ec04381790d1a48545d98b7f0846465455a85ed032209141d2823b0142493407682d5282d05e6043819929760ef412480070bda05e430284290bee2bf20bcc137099a13d43f8872d000e09240a28fc70fde10ec27080db087a3d445be890d122214a45e1813d02f21ab407783ab0165021e0cc94bb099a13d43f987b1077a092408580070336485448b8bb30846480417f837b03320644122808706f20d020cdd16f0496042c17f837b09f61a1426684f50fe23f1c3f7878d087604dc12484e1000e24344888bb10a52108c3578417028618fc0bc86ad05160b5c2e78455074606440cd82010aba247c99d408584920ccc04281b5077f092400382bf960254745724085800e09241998499057e2c0412480070302133427a87ef1fc2042c04243338492001c0c084cd09ea1fc42c583bd049e113490a83bf075e10a409885e9247e1d8419d8727234a0ccc22443bf8492001c21e84cd1176485427a87ef1fc204dc085813116021ad48a282e30bd21fcc3d887ef1fc210ec0cc84e10d6a19ac3ca86e315e62bdc1fb9087150e0644122808704760de405083bf08ae18e44a2444d8492001c57e8c6d04d62bfa222c19918f910fe17192c7160110f621194e6882b4ecc7a841b5899a001c5d88bd9036a2df2208d38f12250ff609b82490783001c0a3833901e62b52194c3290475051e26681471f820ce2042d0c7010a2dfa05bc03f016d0cbe7378dcc849305b41238c1e82d3092419740b782d202dc541432f865e168c8cf919b282e19e493243ad9ba6373414d8dbc8753120c0b8428d83320a349c043a58a462ce41934097866a025a0e8c16d03a10e5e17c8169252a07441959643109e090c7a1438781e648b21bec6030bfe3132054c1170d0e0de4054437b84aa1f0a1bcc1990a36066c2f3928a86ef4d6c9b6861e86cf5764740435785fa0c921aac2c31d010d2e31c834a86a7108496c42618d5e4514421872d0f1e3f1c130434b84960a4a1a0c52f20221bec2e385bb04650cce076829682f313640bc432f8b2a0cba168c2d11fbd0c9e0cc92e8862f06649ea4315833241e2188c19900490c160cc943085ef002419342ef80125082170c1990bc50b7e00488ac85270664149429783320a5a148c19905210a3e0cc828e85b7066417042d98332231216ac1990fc907860cc81e08513002414442d191ba2362167c4430fe90afe46e8c7884ff09fc5f942b788ea22c2151c1992769004e0099184853b002474842998796234a145c199027a500c07693ea84fb06642f99289157909863558199026e56dc7c294f905aa092c31c85cf0402230a0e8c1992a7103ee24b80fa83430bbc0d041c38b4242f20ccc2df0025062617781888027066400982d915fd06ae266817109062f320ccc0070026264a0b8d135218d004e16c80128203042c080911282972dec00389b28027)) (q (ReplayFast.packedGroup 6 0x28e135825d003e02940da86c50932028c9d39637187a05fc01090ed0359097612e827782da007a130c0ed11b50976123826b014a09845938c35004a2ca412e8b2a84c331ac130426b80960292130c0a500962c9c1aa8aea814b007c0b980a4837b06f467d40a5803e05b40528953131e4cfc4c940a5814a2652060c87713f626e48be82f11e46496c3f789e925e2525c4ea80c104a1029663580a4849f387474581d51a35029600f81730149051605f82c303d235c2052c01f02da05144db8967014a27ca0a2c01f02da091c00883250042051424c8f512c6e06b20a2c991028a263c0f0d4970fde3c8c0acd17d1305044e0258b2a81b70c44191401f803e036c089826103c202240ac8fed01da093c0258acf14163c0c568424f92f225f44bf933f12a1078606d801f03c206643f38fa12ab603b4127804b15462b3c5688a9909b242fa127c7e710a2214c60a41e1849e036e00f87cb01b5065e0258b2881b7065c6ed804b0622376c0cc801f0932429456393a701b60c6c61e4197832e007ca1081990932091c2c6832b03620c2c7d08a791061065e00f84992c6e42944c183ad03c20a0c4a6401f803e065c9de80ed04d60bdc17c82fb13222cb45978f03143909ae00f8197277a03b417b82f905f6036413b9657143e124c135427785ee0bec9de899305c603b43e8899484d704dc598866b27ee210c396917520c62c6ca468b1084a327c44fb8965267e27e20cbc251003e043c1cb801f032e09ac0258b2905f60b8c06c8ef7165509ae4c9898f05f6254c05bc4cb2699015e02b89f51346025617a82c91d09015e265927123de26a200fc2ef003e025402b8113183d025600f826b009609dc5d28a3f174602dc17182fd012a2e9a05bc10b11e623d494a810109020364af18fc301da2cec09380b7062d09de135804b164e09ac161866d009603641578b2884d7007c123832b10e6051617e8952803f007c0a2426180120cb212ec4d904c105160a282519322012c5934145848e051402593ab2a9e2baa0a2c14f27560512127c113065908be6b88d65037a35820f0cdbd1b7206f46e941c39ef24a320ddc46708f604ba0dacaeb05e2286a0d6ce5d000238dc0dd81c71c2a554c74f41aba01654ea0cdc04b15190606013802482f7258c4d9912313e905c616e85eb002216acaac401f8012376a008c01f002205fc0c19427015e17b41194145828a260a0b2c2f505e6255a0a3c993130249c44c84145932626044a98ed5132104f64b189f31366268c76a89f0820f12fc25983e9045a0f9a07dc04b004903c624793de81af3bc421a85ed09b60e7a059c3d918d1028e50d82a51655021e566802712f5021612e925e80ff3dac79480ef0259012e02580d901ae01fc042807f0096036424184cd09ea1fc42c580a3221e4b7405982e32112041a042c483099a13d43f8858b0fde021484493a115c5021624184cd09ea1fbc9d0838716e101fe03f804b810a012c06c8483099a13d43f987dd0fe2162c05180272726194c31c82470bd60b8407892dd0616193481393ff0c3d021606c8483099a13d4051910f010a021c09e8135099a120c3f8858b01e2066419a8b13272617aca6483cf0c724e9458e80ed1202449458480fb0ac209e41db88ce827b028c2f481991fbe12f406c8483099a13d43f8858b0dae18e47ab833b116603c41688085221e012c3f987b116122c74843824729de09f2043c0850146443c04340858096036424184cd09ea1fbc7f080a3228e0b8c96e404b81b2120c26684f50fde3c8c06b8145010a012c06b8027026e04f405182e101b2120c44a8a8114ca4e4c2f58247245618e432980ed1202193452f90270c3e188c24b847d073204b20a2c0d90146035c8878b2f010b120c26684f50fde4e84042413d814604dc26680d9090613d43f8872d0bd206647ef84bd09be162c36b86391eae0cec80683ee8167028c96e82e3221e036406b80b3026e47f41c38b3c820f04d48fe8ad28207126491c867f1286043c8ce812d04a20acc79480ef802e1d5206bc0d9070e028c49080d701460364013810301de120c41486391286051a077c1990cae4e443fb80ef061619e40a2410381ae028c01380ed01de431457140efa7220c2c07740d78146248406b80a3004e133409e830b01b2120c27a88290fde18e47f090ab020e19e40818199028b0c9c1468324827b009c06b80a301b2120c26680ed020f0c2c27a87ef1fc203bc081ca35218e288a077c1990cae4f24972829681af028c01393911421028e06c83870145030621681068147028c57081650146036424184cd09ea1fbc79190c51dfe45f431c80c101ae4e0c5a040c181b2059490a90c501462b8c2f28ade8147028c0b880d90906133427a87ef1e4645f4862819915de2cc41239400814703640b88483099a13d43f8872d026a05147e387ef0f8a1e34791843b09c23bfc09e86af018224a48e98d570c72192431f80ed01de1ab4051829304960b5c0bd82030ebe1d8c38087ff0f76040c1ad94da82f33dac4a14171804e287c0b2c16501b2009c1174165899a036424184f50fe23f1c0b28d2d270505960b284cd01b2120c27a87f11f8e34b44a1416581b2120c26684f50fde3f840138a2124d61c2c509415985f62b1a0a3cae31fae2b4a083cfab0b4231ba078c18502fe078206dd4330aca) (ReplayFast.packedGroup 6 0x2a2080c33502010bbe19a83e481170cd40454141866a0502172c33508d50b8619a8c4c85bb0cd461542d7866a407215bc335056d0b4e19a8402859b0cd427542bf866a4fe2157c33528cd045619a8114854b0cd4aee429b866a11da14ac3350e610a4e19a8fa685230cd48b2428d866a3d42145c33521b90a1e19a90ec85070cd48004279866a3e5a13bc335208509ae19a8ee684c30cd4297424f849e09840eb81d91a19098684e8e0e84a30aec1648b7c8493000416d42479d8e09b210cc1750432374a121c24312e20aec4d54243858a0ae44b7422b9bfe395c1328e4e843305d419741ed995a31cc1328c9881f7374c07d8db88393126435141bd87e214aa035c06b10be07240de41e18cf61aa20edc1db000e21520edc0011171074630c8238836b12c494f41b1866a060c90e41ab87f22602016c3350dae00b426e84910db1066e24c8f712611065e1d885bd07cd05a6172824d02d20c4a0c4c48b05ca55ac12681698f2e1e743c6900b02d213d20bdcfe9290905ce0c494aa82e3559c6dc416d85ea0a1c8a34169893e127416941678d563c1a0b2c1cb06e105665a482c91561051e08f8dda828b280c0038950809f013c5434143804e151209ed115040d044e2458786820b0b14163897a82070b1c4c840fb84e637b2060c6ff1d0d012eaa4902f04b5000602580c10cfe000424c9391021e250c91c919f0206163403f8c272759036625c84b50ada4372060c2470182036400040c18002012c06092dd063e05c206dc10925ed036616e80da8097000496a804a812b4374956404b849203ec0258b27000202548878b2f218a2872025c0fb00020b740258105048e004450d82dd0bd61b5c31c82470cd64e84835917510461f3c2298b170d260b4406c857d161a30ec313842d160504160008095221e044c07dc001012a443c4c8898f00020b7424582470bd64b7436b82e30c722654335904d0d2615f430f86270bea103c04f86e881b721cc192409f8356212204ac095013e03040b680da813f025400092d515d6027c04a800125aa448c595409f812a000496a8aeb09ce041404f8135012a03040b6800125aa06d488b87410e72162c39d87dd25ba0c7c64482dd01b2076c2f5944b2ab212b431c8b27087613b4336848708c21a4c223844b06a215f419d80ed25d6187c94e86f10239027e04a859b0001025602580c1012a012c0ac8f230fde027a070c66b0cda2bc206dc00125aa286a060d501000102de94c8206816335b421380c9019e3492035ce331a0207546fb400180d600040cb899280af148c2ca867d2b7d007e29d82068003007c00082430012015a044c59529f901ae004801f0486015e0b9832c804301c40b340018042012c02b8001003e02242f28c3501f6064407080ed0161000600f80010182007c00081910042012c0da80b701da0382000c0010042012c02b801f00d6066c012406b80960bf401240018042012c02b801f04860004035804b03620092035c01f00ae0084025806b06162bac50d8fcf113501ae121819b01b5000601293a7065a3a04000894d03da047c0f98e751c6e144c14d8b3a80af008402b801f03224b9c17180e101da01aa070c57b107a092c31c829080d70a3c0358296816f06d40c880b1860a0a3c035c63904960f3202bc02101f61c0c01080fb0042012c02b80d906b203cc03595e3174501ae3bd8b2680af008402580d900ae2cec5178b6d16ce226202bd3b90819008600f8243004201ac0cc819100ae168c8cd80e1270e07e4328805f01b202c4860911a8163466c31c82430b4607e4008861f0c4a173c2f685dd081e0f140588871112e4fe2058c4d124061fc42c58fc71eae44dc2f74057931e007c035802100ae02c40e882188163090c0cc80b7104e25a202bc021003e01ac060817b0042007c03580c1099602c402b40c1848605b49d540b184a2059496340578042007c03589b900ae27e2035c06b028e022400f8169028d01ae010801f0162168c03590c1045501ae00f80b10b464304058801f233618e412185a32476008403580c10d5653840a1822509120bd44ad40c1818225a2058c98f004202dc0a24021803e090c635813d033200441ab9521004202c40f089cf1366258c4f895ed02b2278c39c91f10b16276445b80d883c3132c13081e100ae255a130c96513a247fc0ac40b18b4a02c202bc66d00ad04f600f813d05fa066c0a3413d98d6007ca90813d028a07844da8fcf1349097614b80e7052108ae4d9896313ea319c4d14147828e263a0cdd2e70b71015e06c84d10322090c06c83a50c86505c2be826105a9007e00f81730456015c0cd422b80ae25aa0d8c199063a16e2051c2952515015e00f80a3063a066402b85b901f6025400f80a300120c740cc80570b7203ec190814f0932163412e81b102fe08ac1bb859d131e49ac060425d8932043c62d8943247201fa0a2c96312ce2554938896480af007c051805700120514025816d1435051600f8057012b05b44a94057803e028c18e8199028a03ec0a781990012094402b89fb012a269a0a2c01f014600240cc8321063a053c63581570dee09742fa860500960fec4c88145135d09762bb81b50b3906b61a5903a8147007c0b982770145029633e849529f5028e12e80a504d6028c2f280d909a62ca44a1863914362cac9d088331ff9)))) (q (q (q (ReplayFast.packedGroup 6 0x24aa033c06900ce59440d7428faaca0a3c0d543018c5a198a176cd511a6a070469b42eb8cfe0fd2042c2a1010a06aa162c00713ce27a4a7f89ae828312640a0425184a20b1416382b9154909461288ab3057a2a72172c175049b093455842bb95662adc0b68a02855b072c0ef8cf48533554c352426f80121374a0340f781ee09bcae7949900024d5c05f80091ae909be33d8faa83fb171c30f407584de01d4172875280eb09bc8c3846d08c601d40f881ef08660e8203ac29904de461c0bf8cb9045205c403a838d03f901d625b8443095a0e3c03a82f307d90a6613781e5009a5694172954c84df0b9415682992aa60aec1088c83127623ac1b4826e85770a64aa9844108de118c15d855711d90aee14c803f057601eca1242bb897212b436e88eb0002118c14c955308de1a7417584430882097c15d429991d60c22137c17100020c44220844305b6097c36182ed060209bc2d98298861311c4786426f982e30841378c1c8603312c669826f19210bb66628c4704de323215dc2bb06610bae5a68cda85cb066465c42bb988a32d41378c8a855b08a465c42a1852e0974073925f03550a5e14b86c7035507460e88230853b186c30a823a852714842938094852317ac122966c8507146c1484243855a0a4a0bbc2c70485052631a850e81af0614317826081ab071c42540d385721de2066c28b0db5032e3018eef220a41841a282e506d50276122819100e250a2032c3c3003710bc00d84db034d006e00d800115f2000400d809d00ca319457e40658002006c57a809d0002019400d842f2932060c065814913922f645da8135014e44e48ee84af169e0d8c8b0869f22ae0a0a065c0010036285404e800100ca006c217949915fa261457980a7083e0cf4860830926a63a9c8d88d48813b000422d801b15fe000400d9499160228543358643247a2612032c001085e01943088295034e0264257962680cb10bc0048065013a02649f783290c12035204ec42f05420194004809d08ce11ec194800d04764a34968409d885e182414a406580ca1534109801b085e52642788183013a033401f95530196034c77c82ec81a73bd40778336819b084c21780b8819710bc0c18491052a171c0a0409d8b4a07cc0c88025013902e60658d1901a6033204ec9bd1376032ca9e4065885e019200dc09d085e006c032c099017201948ab954281ab0a74b13409d800e526404e8994819b0334674409d82ee526400d934f01aa027415d835d000e261c4c889932256210c2c580d7131a22dc4c440d5885e035204ec2bb06ba006c186842f29320834122809d042a0c1c2048eeb2b120baa15dc42f0543101c14ec4af034f124c27e4177885e5264a5f829508ce180c150401b885e006ca5f846722ae550c20384bd05bd006e003830d2932006c449817702c21b2414e4177885e006c06ad139095e59d42488ef3080e11e41ca80071312261c8aa88448037001c2179499001205dc249816f021612a400d84ff23b612bc259911305c6063439b8f192c6a0aec3c081a701aa2c4c4ea85ef1179069e0038b0b139a107c0d340d5a1c21f42065c0cb01a90bae7558d1701a2352a15dc42f0926140427f92b91d8612bc84c429588161024233920e849b009c4b840d381a62e3468c4243800e0ae44da41c5938a009c5e840d3971a034a0cdc2c7057a05565bd80271355046e1e3935526b2202a08cc6c30491036e0008afc8177000416d8655033202ecaa480210c720c4406d821d286615940cf819b00164d9c180892b0232393472982671b29046608c83110236090c68481c51c5d046e1888009023603cc12684d3090605547c0814a849b4b3c188411b86222ba415d824d1c56071468340db833202ecaa480da82330c44099811b000e3f6455740db80020c044958e8502320c4205dc02100020b6c327824b218219fc0cc8fed285a309c9a1853680af50cc2b2812c8043092c188829502123fdc07382e7052a092c0848ff701ca3c2c00e84990042091406d8171033208a42ab82eb01760c2c93280570c560b3c60d8c55018a30a2185c1db0da6467c15b861e85d705c40ed824905ba17fc30f429584961264010824501b606640ed82eb03fe01dc14a42eb84961264010819903b6064c14acc95181246ba06dc24b052a06640bc869b1fee3e6406d42958496066418882950622066409395530a250a5614a82e7865e374a14ac1932aa603f40718ee8849700240dfc00102e906865fb8310830f06044c241738c6a1b020b8c0010bd60b6a0a7c5130621033606680c719c1032e065830a81ab35ac06a81be819300240ba80c88267254402d897082370024505805b156103260b8831080b70c4402d800713223b6c4c6405b8192016c18682db029e00240ba82948193001c4ca830d029e0c1c02d813305ce0c440b981a12746092c1339065030e507c6ef8cc11b56046c08f847f1a2e19a4064881c820b001c082405b80b60bac18882b91f150c460008310835700040d54311833206aa13bc2770de90c2e5c68d6b018634f217ec53d1ebd0a4629083b105210bee0f9862685f3009c57d42f79f623d5a17ac4990392405c8bd417982f209620d6cf0327424e8c076883303590ad6aed8c9482db04e40b642938cfe0a4c15a40d9866a036204ac33501290bce19a95a285e30cd41be40a9866a) (ReplayFast.packedGroup 6 0x340a7821104160054431805a802b00340a78211041607e2006c1010a3214740a78249028e4c6c35b819903b60aa47758015001a445460481b7265a024434380c9056104060a781472636171c0cc81db02563bac00a800d1812040499680910192446a080c145042205440808199028e3bac60485c70256053c1c280c900b505460a782110416218a0a2c249028e3bac35b84ed004208440b8820b03321b4ca6e809a80b700840008311028a04cc02d813515664a0c55740c98422082c00081f9054e03220a7c0210422010a0a3c021042205c410580430c3d04fe0b8820b0c3d04ae0cc81db02ae09da080c311033209b412c8bf681ff15046f640d389e203dc012405780ae0084040c0570622001c18680d305920202069c3110012001c18682c902b222d45574057800e3a0402b81ab01a603fc75282751b52144474f83671566077c0a38d1481ff50cc79085e081a7015c74081ab1c2a09c40698da880af06ac740805701fe3a94855826904ea19e473a8ec71b5103fe07f8e15281a50cc007815081ff099413882531ce9015e24c8e811286043c02b8e1504ca09c473a81791b51034e70a8cb9197a3a0400380d3004a0404343810f01fe3a941398a971692577c2498b18820309445998a9705862d2a07fce81197232f408786871ed601bc73a849304ca05645b640d3800e009c6ed811f1a2a075455992231405025600482eb24360252066c1fd046d022604482788177002426e80cc80ff068414b404986223dac97a4021804202ea01ec23507b6189a010c1990042012401e810b09320004069867f218218bca1683f1025601fa069c1992a9100ae11a861f1dd64c6c09f802a810303cc557403d807a040424c858d009218e401081990012000405d890b0102309c07681b30a9e03fc03580d2820301240ed85ab049102ee05d8048807b012401083110332159400080bb0a26042c27780490332008424c81db023e00f4aa681010316078435240ff86220024003802702aa2f54b198bc8809300844a1849903320c44855869f210619e40248511048d01261888199025a554c12d80fe80431264188804900421a7c841812d03e62fda010c249009205ac01084ef02e201dc03d91b503ce12640cc81db0da609e436786550c9e07c485c8c95027e0ee410285cd029e0adc14c41f18932066412d825f04fe19fc1da82ce82d7012410c9188809305ac024824882d707dc1888199128642ac34f867903e2091a024c199184e05ac07280fd009200f48cf81e70cfe1a640fd416b8b4605aa10cc10b004105ae36984990d9e079c0cc81db04f24304352919108fa11bc23a84c3076a00040108303129605aa0fbc1e7233e09240fb919b0d3207fc024821883ef09248cf8679033219fc76381e7062201dc0fb821988ea11bc0cc81db0d321b4c13c86d101fa0394787861e83ef1a7c0f9826c83db25f40138ace83d7446440741d799f2075c156418980b6001c188896928ca259208bc375139104560cc80090d7e2f240c0831e820b001c1888009063626c40c489ea816f0c4400486bf13863e444d54091a2360bfc08b826a81031264085805680870024188800106560cb47b58219016e0cac04082d9062209241968f6b03da1b4c3678091044615240cc8663232e148c31580e5008607dc946812300f6599c16740438656020416c8249065a1b4c1888f6b03da1b3c0cc80b70122465c07285490cc618ac0ed8043022a041409095ef232e039476196671295041676196670b4a1e9a05bc19903b60cac04082d9062209241968f6b03da1b4c367809100860454111800900020cd4613934306560cb47b585490c7203b400081990cc618ac1598c3d01a50206040832b065a066460480b681030cb42a4832b02e2066411a80810ade07ac2d495bd2692186c24b801706c23c441ce408180120664188800104920cac1968f6b066a1b0c0b8833101020ccc08282c9038902067078e8d1c8e350c29f80830b660c8474386a723460e4c1de806b01010cd60038181004e07148b7814b03364b4a198c17103720cac19680010662383c7468e471a8614fc04083bd0d4e4f92198cf6b0a9206641888177022e0acc197c62b0cc50cb6124832b02e200041888199001209b4073942d0a3a149c31a907d24ce309c6048c1101fa00f4198832d0302081c11a95bd00d60cbc122833386220024082824c86630cac188826d033250b431a8259000200247bb832c82732bec0138984826f04dc09c8958865f3a3c7078e471a864f942a18080865b05d407d432b86222fdc192c14f0a920664906432386461d4a0b6c9c9138a05b44ac430d938a0c345e5409b8122026a095cf0d02560e24989811c8137026c11a42f9800e002417c417782ee271415e89aa8647169c3934321806614f41e58f38863f0c4409b831f149a3b2c78090a2863f0c4491287be863b29448628bd882330464294430d800e0c4400481c5061a294218dc9ed000e2f2a18bc181062b0934043946512fd0c4e0048979049a3fac4bb42c5858a26fa04dc09b1e390c369128bd081a70c44004830b12de25c44bb84c701a50c2e558800712f1029608780a483cf126404440a5a182126405285950ade01fc2a740a7814e135c42085cb067a079a184cfdf0be6160204ac4dd09220024044802d0c9e0252034c2e30df6)) (q (ReplayFast.packedGroup 6 0x61a00ac03b001a00240cc81750056060401081c5003a00546a18d0d01a2027c08b403b83320034004817500560604010801d002a00f401d936e807b27bc828831a805700ac00e821d002a02c4006800902ea05840cc800d001205d41c292ab0056007410e8021002a0c4419a81771cae00ee6a180cf1a1900ae006800902ea0be400e802b047a0034004817503320e14010831102ee00ec4e189f102960c643cd87dd118227aa01dc00d001205d40cc838500420074015823d062205dc004803b016e071201dd36f020900c66e98ded04ea361a006c249003a34cc00a8cf3001a030c6af400d8d860054679801d1a66003410e80cf1b8900360b88de9002a33cc0068dc1003a34cc0158db9006237ac00a8cf3003a34cc30980d11bc900c63b98dbd1eda379c0ec8f2c803b00540068229003a092411181710d8637046798db928fe37a442d853f0e9a1c34770401d803a000400480150062242a00ec001001205d40cc803b070a00741118021002a0c44961804304560cd40ff83428077088c000800902ea008400a8311033206040218c3f03fe0c52018c031015a02ac00e8171044600049898021001a0c440cc84630cc2144c02186cf01d200f2018c01d0622066428a8031006f3ca428940318a2a06648cb401d8332007428a9197034100761118001001205d4010801d002a0c440048043187e07fc04081ed2b8a021a00ec3110332420435c81a1285a09b200ac0150062047c00e803b0622066407e803381ce0b9a018c03100021192018c311003a2fdc0b88015044600340198e471956383c72b8e8d0b660924367803103a6016c745403382e2007418880331c3e09c46d84033800200cc16d801d1b2200541118c71001a37e41888bf70a2603a40b8803b0d861b4c367827f013602bc1de827b07aa36bc70c80370a7a0bf44078f31067e0db470e805b80420c92019c01d06222fdc00a8223001a09c46cb8d9318a2073c2d982490d9e00c629f8311003a144c5fb8171002a088c01d86c30da609fc04d80af077a0f542ea958503d500761148015803a003418881991846309469c8d430066087401f95531a7e35440b88d53009234dc0f2940d1aaa00c400a40498a6616cc0ee856302561d5c0d1935d0e1a1fac1d3813b0ba2059426a8758806700746a183111a6a09c46938031823e34ca015c00d006100760158311003a144c08f82e6803b016c05080330332012412584ef0042049412486d30d9e3ca413f801d010603bc0489299211640541dd409180b6066412495490092049412584ef02160fc4794808301de0d7c36986cf04fe05c40198555071e035c2e2861c8107003405081710056091411a408180020c4419982c90231012602d802b0091016e015831117ee047c07d4033805602840068171046a184400680a102e200ac11a81f50066017402d8041072601f202dc00d014205c401582350c3605c4050885707d6015e000820f15e900ce00680a102e200ac11a861b0066015c0068d671ac235f46c080830a7e046a02bc00d014205c401582350c360c440638de5023e36ba019c1711afe031c75d403182e208d2015c199010200fca0695530d3e030401985b30062020c01f81990102067c298875301420874000805b005500ce050821d007e00c408f8199010250340b883111d8202446d840318182066401f817101021d4c0cf853100ae37a46f185b300660f2c01840578102028410e80010332015c01540c1801a066401f8081281a392c10e80a10622370408f8d93012309d40154081814208740068311005602046e0811f1b2609d41338e4b1c8600847904081843a028401581e5037205c40cc95530182399c7148e690ac616cc0408533012203d2060c0c102e2020c10e80a1005606e40cc9553062200240648ebd018a158c6bf812b04064ca42848ebf02020ef406a8857080210e41b4858510061fac3a7876d022904ae3af875b0b7e1d9c08ac1a505720902080c56302020904423876b057a201c0b24101800e0b1c15c871302c903560b881992aa608741de92ff0c4d0326060821d014200ac0f281b90332554c188808126661d7c3b2875b0b7e1c343b3824105720694283809125f903060b88083043a028401581e50332554c71f8e410a6616cc0409245012316cc1de83c70ee24bfc1b48eb91c7a035473240818332554c18881b903ca1bfc7318eb31c7614cc999875f0eb6201c3b38165058e090202dc03f03325034040811f00b600cc1e58f370ba5016e1888eb704ea36b2015c00d0332395c7238171046a3a34aa98e8b00561d4c060402b9d1a14cc2d981b903ca38cc2b180d503460da41de877127c900561888c131a4d0036015800d002a0084108820b0086218c997813e8057003400a8211041630fa006c0210422010c0068211042e082c09f931b03f215d49f980b0801b0084006810b042205c410b820b0622010c0fc813f03fe1cdc08f88cb0055003602d8091001a00840008199004a0c7402d8091001a000409b831125060452048c00d00420004100816c80b700340108188802b003401080010402005415d8007026500560008009004200341888199062d00360108211041600240a7800d002a07e443180870002066400a838504220034105814f028e042c39b81f90012218c17280070dbe0c440cd8312802b) (ReplayFast.packedGroup 6 0x114002842f0012023e05c8c31026d011606b84af085e023c20383650089023e02e8045807e0044004842f00fa07cc0f786268023001452080d7230e12bc004842f06ba123c8a196350736184400840059482035c8c384af000a450c95c9458800b10bc52080050012054c10f82fa800b2904022842f015e087c04780048003000405b401980020062034c00100d104c60008130834b000416240b5800202d20d0c001053d066e00086de83330004495418d80021c3a0c5c001169906160008b7482f700045df417580022f020a5c001060d051e0008af48233000450a405980022c02008d31b026d002606b800900b21824217801080b30024304842f09ba016408c811f023b07cc08e807e823310bc0048609052a290495c84af080a0d94215861700fa00fcae6801b023104762d181f31e3605d206bc42f034d00462158003148251c40c54009885e29040088fcb000651c400440598a0a140c233887c802301642f3822d002101662ee85e700b210bc249959509fa047c257807f02ea0d8c06b40598bce2904217924b293213a40bf82210c4a180c15f84412b2a01642b9811d0cf21a0c6208074802310bc520924b0bd6177411386250c0656540a98011023e086c0d0826102ea0bac12a865e827f0914127804e81df1bbc16940cd8a2606aa05dc00115ed01d60a380da80d701d4393403780d617acad980cd007606ac2b28037247204fc0a540378bd600ecad98565006d01ae00080cd093217ac01d86552b66076c2c6804f0176242ca198c27036601aa01bd5b301de13dc2f5803b2b6600dc0d5414baa92144a09fd2c3023e04fa066c1db0bd6168c16e82450199041625784bd020901ee03d8002824706440274027910a009a06dc18d01b5016e1d791bd0005009e013802f82de00aa013c0010006061402d804f0272066c246857f004e00bc0a540278002009c09c80070336000c246805b009e0b2c0c28123136e02dc0bd41238272066c02d804f000615fc24690b71056402c978405b8002016c1718185004e000ca908123091a04e42a28007130606644c941a3832207fa02dc001030a02dc02d41a183fe047c03f418588260e12091c001031a0712017c02f1e2e55aa013c6b705be04940918187004e06120cdc18d000e21540c7402d8cae076c016400380060004579401d8b46064400e4199858205ea0c7c28d0145013e000804e8273000409c4085864e0212067c06d0041030e04f80cf0185062e08a802106de010a051c18b093219ec64085fd23221a842d186090145062e0ed84990cf60a943524189821203e40964187800215120c2d1550229060e0008984811b05fc0c18016801300240464181801216c20bcc00903a1033600480cc82ef00249fe417580120a3a042c009010905c6004830882db00241f9416b80120a72002c00900090596004829282c7002454f4159801241da0aac0090d1100460048010805b0024016404b8012012a051c00901450546004832881670024059414f80120bc20a3c00906cd0156004805480b3002402c414580120bba0a1c0090df104fe0048aa0827700242854137801208da099c0092bbd04ae004823a824b0024a5d4123801250d2090c0090955046e004928a823300241184117801238d208ac0091d2d044e00486dc820b002436d4103801208e2080c009046503ee0048c5881eb002472d40e9801239f2071c0091c4903660048dba81ab002471640d18012370a065c0091b9d03260048dbe818b002472840c38012351a060c0091d3d02960048e36813700247524087801235d2037c0091cba4be46a34035801208c41ef82328033085499c40178012006400b850b030a0b4200bc00909be17cc36d8019002e08e405680ab077a392400486c30dae08e46d480831c2a14fc48380351016203c3ad8747265621b40c78d7504c6559429295491c6e090c04d921b0601016e0048e908033290400c800903b60b4200cc0090032103c26f85f30db61aec36b94bb00020c1c1818545004e261442a8995200a26444a080a505c1006600494bb0002010c1838545004e106c4c54017801200642f98239002e02b407e401980de424c01180090be618e4119824500de03b40008545004e016c004806f000217cc11c80ab015a03b400b86390032030c085865b09be1b6c54f808702c61494ab8806a810f047c09080d9049d006600c80b5004e20a49eb406f94820024a5d800102ea17cc36b83071ed63b92011c0092199005e52080092976002407380e30886005c2f98233047a08e4055800109be030427780c5048a032401180bd061e0444181812100de0a8407c866905561a0c31c81ab0cc6152400a830b010e093416381128047002401182d08193038c07284430046005c08f80ef0246044421992a501961092062c0e50046110c07380c109de0a0c16e40c380120b42060c009000205d41838ee4816f050c36f409f8012397204dc0090e0a3852048c3692345020e0048ea081030024740405b905225da021c0091d3900f60048dd68077002436b402b8012376a010c0091a2900560eb8014803b09140ff401599f200546298cf6802b0764433400d87a60d3a004c001033200340048175005606040108311002a270c4f8946513e900560cc800d001205d4015818100420c4400a8103001a00240ba81990056))) (q (q (ReplayFast.packedGroup 6 0x1ec0a1815b08f2000a006c559009a00ec00c801b0ea601ac0bf8039045a088433081c30646037c932807b000618b405c84732316025c00640398032006c330804d0ab2070c00c8753230e1564026803b003601ac03d814324ca0114001862d08e606ec8c580fd01ca151c01c94e90c4202e409b814d039a4c5201cc0190a2d006e00791868033461c004c01900a605a40db8009045a087c31340098032014c0b481b700121564026803b03223174035817f0bda0fb401c83b1076601cc075810904ae06c413085710c3900660048019009a15640e1801a803301342f6855902fe00640e180e30b5e087c0528627028a023a052c04d0ab20304311408f898201342f6855900763174035817f0b8603bc0b986c101d618c40e180e3021a0bcc2d74019809a17b4004855900763174035817f0032022c311808f026e0a6c2a3812f037e057c140813a811f084c98d80b8811701342ac80c08033064402685ed0012156401d8c5d02fe087c10494cd011e544c04580190282042c052861d0183070c07140a58ab201ac0bf856d07220294130408f801201342f6821f0ab200ec309861107da0ecc0e1817f000605740a740098ab2013401d819118ba01ac25784b107ae0f8c1f0804f0386023c104800901821844001847b08f22c6406a40c18ab2013401d8c5d00d605fca89861d0116069c0ba840504c20064085847f014b0b3431988730275006605f8018801306442ac804d009e00ec03592f30012029406081cb0101023e1eb83e307c2325c04740a7847e012a003c007295d026e00381a4812b001c0f44091800e066a044c007130501e600389b080ef001c4ca4061800e2632016c245032a04aa012c54d02d5008e06d86450135003e2f9800f005a04140e34017883203c2007c0170046003c1098060801f003c00b84df18120092007c00f0199008e01185f3048a04ac016c0ab09be005c012c16302b2048403b4023802e084c0b88193002e084c01280230aae08242f9802d038603d40b2819f036e01e40df84ef021611fc8c4832e80f346ec0948109019d00b6011855701220594016403b8386054200bc5f3002e00ea025c0070305005e00b804b288e01863a981708097005c2ab81db009601840ed81590d760222030c499002e155c0ed804b80c20a2c0ac402d82b2076c35d86b90112198a012c4df0be612dc03583ee801f008c00781590d7600dc7908024801f17cc01d80f5005a15540e1800f1e5100b626f85f3005a3c840258181012a511a016c4e909be00941d886bb03790096317813d002d001e016818d09e2001c069802502ae0b7c0c5803e80e701e4039402d831a029c01680e8814f06340028153000e051cb16811080b301ec0d1402f841a087c00b402d805e001c08c802d01b6029c027857f00da016402a818d000e290409a86432c62051a09ac18d148200140038b0b0e3205ea053c059005a063400380051482091405380ed026a2c2c39e817a826b06345208135000e21040a340a783220b5415181ff02564a3c0804059831a290401680db031a001c02c804f00da015c38c8005014e05ea02cc19105120632016c18d00b200b402a4059831a03dc00381ad00b1054e0a9802f805e0632039c0731929056e0a181c8822712bc25e8112821b04340ad418d800e04e4079c1bf0055006600c818d01e503c621180f080530f64014410f8846061a004d347021e00220e7c41d0309006e07a801a80bf017c03e41b19f6611fc03e81b0833315540e1415b82ba11fa022c15b008a000a004c1e50011045e2418116800300040cc418189be0602051c2870145031625680c4839b1a1405141c78be61d820acc5f302b101f61b4807c838b0da41a341c386d20d320dcc3690691000e1d08002836f0e3c00141b18706000a0d3c3810005067e1bf80028313169400141858b42000a0bac58f000505a61c9800282cb0e2c001407380e6000a03cc079000505761b0800282b712540014155830a001c4d64153800e04620a7c1891929050e2d38002812b076c04a406780ce06ca098c437000503d6218800281e7352ca788d78819f04dc0d8850c818b12dc03583e6816f056c0ae815f04d501a633d80a3031e5484984868502fe30f402740558262264a028c0b7018a015407a401980d2006201bc0cf006e054c079865702aa137c0288143288e013c049928d187d01460aa84df019e054c0ed85a30522189c0a780510871055607981db0caa059416e40cf806e03cc32b81ab041a087c00b8515232e033c28941538bb2076c16e40f38bd600ea053c41f014e03cc0d5806d0afe0a14b17411b848a064408d4151892e000a08bc4c7226504464c58007017503c60ba800713c503a6778800281c710cc00140d78866055400140d5818200840e680a4819f145479440af821602ba02ac055022d03160ee81cb01c502de07480c5038e0352057c111056901de25c801e80cb08841f5404586ba000a01fc6610135006eabb800280230ae40b44009807e1d44455851918ba067a002c045000600440028009085e290400d848f06ba55f40e1404586d200440028009085e290402281530037040cae6801a808b01dc1228150802301940028009020610bc52080112362011c1ae80f0802351640018005001202bc0804005800a00440018045015f0914067804e800b) (ReplayFast.packedGroup 5 0x64413e4009801a002c2f98039148200dc06d81250142003c2228c5d09be023400d80090322041c06283e7036a3bbc14d819702260abc31c87910ad615bc0ba82b3002e005200dc27d001d0036958800b801a013c0058013814e027a005c00b043e003402780ad0026038c02f861b02d9004e005821f001a013c30d824e801b29040068013048a006c00f81ff0b46007200fc1950026006c00e85a32cd100760d5805501b6191401f400d8016004c1ef824502ee006c1e883dd015a02ac0388c95088600740df811f001a42e40ab811d029218d4080926505ea01d200ec00b01560f7c05680130852006c122817700e232540d58055003a07cc10981e5003e036c32280210cc200c2010c0e70cc203fc6e5401f848a05dc64a8109035612640518ff701ce153c04d80d109c603ec04180c901b200f402480ca803b00cc97a4013848a064401a8c5d00160f7c0bb83dd015a02ac01081bf002601c464a80b70886007a009c00b015a0f7c12281770156064400d81ff003a004c07c8c95013a064408d852728320212010c24500160f7c0bb8429015a02ac01080bf2576002c05580ad00360f7c1228177032200d40388c9504ba460ca0c8206804309140109571017a018c9f44021815e01c495d401b801e0644005802f04f9005602587b901c2061c97887f30ff21f7438f869328a203741b982f700f1002e07180410be200b4027806d004a10a400585191e8600540ce802900410056081801b0029002e02880410be20134095800b192629040718025005a06fc2778045009e146402380db0932019c0b64051808217c400581e30852357caf78094809b01040ca804f033a155c2a680e3009a02c402f8050809b0f2403a404180562904005842901c617b42c08c93008a01040bc813702fe0914309861b009e544c02380db0932050416b829901ad0106020824500de030c00d8020808306fc277804f0082186c104804701b6126486081af02d9011e30d857f05963a2a022c139037d010611f809e807717b401c40038006019201cc3eb000604aa014c05d00f9008e70d8e3d03823ae2005c00b0262002c0c38029037e042c0db8165025a0cec0114029830e06dc19d8127004703b408b80608017000c01d800b0052070c011854b027d002e001800b0166011c01d816b027d002e023800b0076000c22c81c50a32179c016803880770104001802b023e066403f4039809e06cc00a4023800602cc01140298aa200a2011c12b0202011c95b401b8132473a00cc095017e021a006c1bf09de02dc2614003a30e022c00c800d0036000c02a80230355000e0068559009a00ec00c875300a6)) (q (ReplayFast.packedGroup 4 0x23e47e894f9047a08fc31c85cf02560404027830501263b0a004c003000e015c2109004800f01dc000c003001e036c025800b0012122c00081ab070a1144008809102fa0552000c001013e000c005802b03b6001c000837905a6058401380a90012003c06d804b014e013c02b8089001a108416085671d110006004800300ae002ca9687f90f3e0914444800f01b6001c025804f0002433a007c003000e063c03493a7034202d40e7861b008500260c380078016001c09895cc800f000c07b80db0012002c02a83ff000a012c0d490b103720454003866d05822094030400d848a062402c400b81e6001400c40098bd609ba001c00b001a00ec0078245000600240278013002a4cc412740158016003401d80030012008c17680c7045d004e2f6800d001600ec00181032636003e2f6800b00121872006c00b001200342f68626801b09140278227043e0024005861d049e4cc40b640099482002c0048611048a013c00780db030e0034211841b00b602ec1658080801f061400680091482003c122804f0c22005c9058f6d0265002600485a30025002600480138026013a004ca410312043c520818701b606240048055255e1fc47e3949f00c1003e005821f0005003600580428013002c26f85f3001200bc08283ec8013003c00480a7009e) (q (ReplayFast.packedGroup 1 0x2406d803700aa001c00181ab02ce0182001c007000613c400480db006e015417488f9047e048a001c003000e13c400480db006e015426582e9044a) (ReplayFast.packedGroup 0 0x12c0018187005605bc0018187000a00049a78095017e052c6bc400389e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29337 : (runProg 6 (evenMask 217) (s29337,get4 s29337 0) p29337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s29337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,Z5196,Z1042,Z1042⟩,⟨Z2032,(R Z5862 u106 106),Z2032,Z2032⟩,⟨(R u120 Z2818 120),(R Z7434 u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4204,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨Z2242,(R (R Z6398 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u107 Z3037 107),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4560,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5550 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2484 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,Z5671,Z1866,Z1866⟩,⟨(R Z2649 u56 56),(R (R Z7171 u64 64) u128 128),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1134 86),(R (R Z5234 u23 23) u87 87),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u8 Z2064 8),Z6094,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 Z2889 120),(R (R Z7488 u64 64) u128 128),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z247,Z4268,Z247,Z247⟩,⟨Z1369,(R Z5357 u106 106),Z1369,Z1369⟩,⟨(R u45 Z2306 45),(R Z6546 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4598 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1665,(R (R (R Z5574 u23 23) u87 87) u106 106),Z1665,Z1665⟩,⟨(R u113 Z2511 113),(R Z6892 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3412⟩,⟨⟨Z936,(R (R Z5121 u78 78) u106 106),Z936,Z936⟩,⟨Z1888,(R Z5697 u106 106),Z1888,Z1888⟩,⟨(R u120 Z2671 120),(R Z7249 u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),Z5255,(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6190,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2957,(R (R Z7563 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4396 u23 23) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1420,Z5396,Z1420,Z1420⟩,⟨(R u109 Z2327 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3153 u93 93),(R (R Z7851 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4688 u106 106),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1755,Z5597,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6993 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩,⟨⟨Z993,(R (R Z5151 u78 78) u106 106),Z993,Z993⟩,⟨Z1953,Z5769,Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4154 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1306 u93 93),Z5283,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2225 43),Z6306,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2995 u106 106),(R (R Z7666 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4466,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5519 u23 23) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6719,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3211⟩,⟨⟨Z758,(R (R Z5067 u78 78) u106 106),Z758,Z758⟩,⟨(R u107 Z1819 107),(R Z5632 u106 106),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3522⟩,⟨⟨Z1012,(R (R Z5172 u78 78) u106 106),Z1012,Z1012⟩,⟨Z1986,Z5799,Z1986,Z1986⟩,⟨(R u86 Z2770 86),(R Z7377 u16 16),(R u86 Z2770 86),(R u86 Z2770 86)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1122 86),(R Z5202 u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2046,Z5962,Z2046,Z2046⟩,⟨(R u120 Z2867 120),(R Z7445 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4220,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1351,(R (R Z5332 u23 23) u87 87),Z1351,Z1351⟩,⟨(R u43 Z2247 43),(R Z6494 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4570,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1623 u87 87),(R (R Z5558 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2491 49),(R Z6840 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3326⟩,⟨⟨(R Z904 u22 22),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1873,Z5679,Z1873,Z1873⟩,⟨(R Z2653 u56 56),Z7191,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1138 86),Z5239,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u120 Z2078 120),(R Z6108 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u49 Z2902 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z272 u22 22),Z4293,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1403,Z5362,Z1403,Z1403⟩,⟨(R u45 Z2312 45),(R Z6562 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R (R Z7802 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z613 76),Z4624,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1675 u128 128),(R (R Z5579 u23 23) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2516 113),(R Z6920 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3420⟩,⟨⟨Z960,(R Z5126 u78 78),Z960,Z960⟩,⟨(R u45 Z1904 45),Z5705,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2678,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2678,Z2678⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1245 120),Z5269,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2177,Z6214,Z2177,Z2177⟩,⟨Z2963,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4412 u23 23) u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1428,(R Z5406 u106 106),Z1428,Z1428⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4708,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1779 u106 106),Z5612,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2550 113),Z7010,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩,⟨⟨Z997,(R Z5156 u78 78),Z997,Z997⟩,⟨Z1961,(R Z5774 u106 106),Z1961,Z1961⟩,⟨(R u113 Z2725 113),(R Z7345 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4162 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,Z5291,Z1311,Z1311⟩,⟨(R u107 Z2229 107),Z6330,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R (R Z7684 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z449 65),Z4476,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 Z1576 29),(R (R (R Z5526 u23 23) u87 87) u106 106),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6736,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z775,(R Z5072 u78 78),Z775,Z775⟩,⟨Z1837,(R Z5640 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z7109 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3546⟩,⟨⟨Z1021,(R Z5177 u78 78),Z1021,Z1021⟩,⟨Z1991,(R Z5806 u106 106),Z1991,Z1991⟩,⟨(R u120 Z2774 120),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1126 86),(R (R Z5222 u23 23) u87 87),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2050,Z6006,Z2050,Z2050⟩,⟨(R u120 Z2873 120),(R Z7456 u30 30),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4234,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1355 u92 92),(R (R Z5338 u23 23) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2274 107),Z6518,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3068,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R u107 Z551 107),Z4579,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5564 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2496 49),(R Z6850 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3372⟩,⟨⟨(R u86 Z920 86),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1877,Z5685,Z1877,Z1877⟩,⟨(R u120 Z2661 120),(R (R Z7201 u64 64) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1142 86),Z5244,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2086,(R Z6134 u30 30),Z2086,Z2086⟩,⟨(R u113 Z2930 113),(R Z7526 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z300,(R (R Z4370 u23 23) u87 87),Z300,Z300⟩,⟨(R Z1409 u92 92),Z5377,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6582 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3117 45),(R (R Z7822 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4640,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5586 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,(R Z6930 u16 16),Z2522,Z2522⟩,Z3455⟩,⟨⟨(R Z984 u87 87),(R (R Z5132 u78 78) u106 106),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1924 109),Z5758,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2687 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4126 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1278,Z5274,Z1278,Z1278⟩,⟨(R u43 Z2213 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2976,(R (R Z7643 u30 30) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4420 u23 23) u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1477 29),Z5411,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),Z6690,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3202⟩,⟨⟨(R Z746 u16 16),(R Z5057 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,Z5617,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩,⟨⟨Z1001,(R Z5162 u78 78),Z1001,Z1001⟩,⟨Z1973,Z5780,Z1973,Z1973⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z7354 u16 16) u92 92),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩,Z3708⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4172 u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1321,(R Z5298 u106 106),Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3015 43),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z477,(R Z4492 u106 106),Z477,Z477⟩,⟨(R u29 Z1584 29),(R (R Z5531 u23 23) u87 87),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2435,(R (R Z6769 u16 16) u92 92),Z2435,Z2435⟩,Z3255⟩,⟨⟨Z813,(R Z5078 u78 78),Z813,Z813⟩,⟨Z1851,Z5651,Z1851,Z1851⟩,⟨(R u113 Z2612 113),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3555⟩,⟨⟨Z1028,(R Z5184 u78 78),Z1028,Z1028⟩,⟨Z1995,Z5837,Z1995,Z1995⟩,⟨(R u86 Z2779 86),(R Z7401 u92 92),(R u86 Z2779 86),(R u86 Z2779 86)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1130 86),(R (R (R Z5229 u23 23) u87 87) u106 106),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨(R u8 Z2056 8),(R Z6037 u16 16),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2882 120),(R (R Z7473 u64 64) u128 128),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4246,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z5347,Z1360,Z1360⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z6532 u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3080,(R Z7782 u30 30),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z558 107),Z4586,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5569 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3392⟩,⟨⟨(R u86 Z926 86),(R Z5117 u78 78),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1882,Z5691,Z1882,Z1882⟩,⟨(R u120 Z2666 120),(R Z7238 u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1146 86),Z5249,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R Z2097 u72 72),(R (R Z6166 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2946,(R (R Z7545 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4382 u23 23) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1414,Z5385,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3137 109),(R (R Z7836 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4647,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5592 u106 106),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨Z989,(R Z5137 u78 78),Z989,Z989⟩,⟨(R u109 Z1936 109),Z5765,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2700 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4142 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1301 u93 93),Z5278,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2218 43),(R (R Z6257 u16 16) u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2987,(R Z7654 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4446 u106 106),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u86 Z1556 86),(R (R Z5514 u23 23) u87 87),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2339 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z750,(R Z5063 u78 78),Z750,Z750⟩,⟨(R u43 Z1802 43),Z5627,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3508⟩,⟨⟨Z1005,(R Z5167 u78 78),Z1005,Z1005⟩,⟨Z1981,Z5787,Z1981,Z1981⟩,⟨(R u120 Z2762 120),(R (R Z7368 u16 16) u30 30),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4192,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1330 u30 30),Z5304,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2238 107),(R Z6366 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3028 107),(R (R Z7732 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u76 Z488 76),Z4508,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1604,(R (R (R Z5545 u23 23) u87 87) u106 106),Z1604,Z1604⟩,⟨(R (R Z2460 u16 16) u64 64),Z6788,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5083 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,(R Z5666 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3563⟩,⟨⟨(R Z1037 u92 92),(R Z5191 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2018,(R Z5855 u106 106),Z2018,Z2018⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7422 u64 64) u128 128),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5198,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2041,Z5867,Z2041,Z2041⟩,⟨(R u120 Z2819 120),Z7442,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,(R (R Z5327 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u43 Z2243 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),(R Z7744 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4562,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5554 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2485 u128 128),(R Z6820 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,Z5673,Z1867,Z1867⟩,⟨(R Z2650 u56 56),(R (R Z7172 u64 64) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1135 86),Z5235,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u8 Z2067 8),(R (R Z6097 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z7502 u92 92),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u8 Z249 8),Z4276,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1372,Z5358,Z1372,Z1372⟩,⟨(R u45 Z2308 45),(R Z6550 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3102 u92 92),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4600 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1672 u92 92),(R (R (R Z5575 u23 23) u87 87) u106 106),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2512 113),Z6895,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3415⟩,⟨⟨(R Z957 u23 23),(R Z5122 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1890,Z5699,Z1890,Z1890⟩,⟨(R u120 Z2672 120),(R Z7255 u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1238 86),Z5256,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6194 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2958,(R (R Z7587 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4398 u23 23) u87 87) u106 106),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1422,(R Z5397 u106 106),Z1422,Z1422⟩,⟨(R u109 Z2328 109),Z6630,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3158⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4692 u106 106),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1756,Z5609,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨Z994,(R Z5152 u78 78),Z994,Z994⟩,⟨Z1955,Z5771,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4156 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5284,Z1307,Z1307⟩,⟨(R u107 Z2226 107),(R Z6310 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u106 106),(R (R Z7672 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1572,(R (R Z5520 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6722 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z772,(R Z5068 u78 78),Z772,Z772⟩,⟨(R u107 Z1827 107),Z5635,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),Z7087,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3524⟩,⟨⟨Z1016,(R Z5173 u78 78),Z1016,Z1016⟩,⟨Z1987,Z5801,Z1987,Z1987⟩,⟨(R u120 Z2771 120),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1123 86),Z5203,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2047,Z5986,Z2047,Z2047⟩,⟨(R u120 Z2869 120),(R Z7448 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z211 1),Z4224,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1352,(R (R (R Z5334 u23 23) u87 87) u106 106),Z1352,Z1352⟩,⟨(R u43 Z2248 43),(R Z6498 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3047,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4572,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R Z5560 u23 23) u87 87) u106 106),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2492 49),(R Z6843 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3327⟩,⟨⟨(R Z905 u22 22),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1874,Z5680,Z1874,Z1874⟩,⟨(R Z2654 u56 56),(R Z7192 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1139 86),Z5240,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2080,Z6110,Z2080,Z2080⟩,⟨(R u113 Z2921 113),(R Z7512 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u86 Z283 86),Z4295,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1404,Z5374,Z1404,Z1404⟩,⟨(R u109 Z2313 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3108 45),(R (R Z7807 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4628 u106 106),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5580 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2517 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3451⟩,⟨⟨Z970,(R Z5128 u78 78),Z970,Z970⟩,⟨(R u45 Z1905 45),Z5753,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2681,(R (R Z7271 u64 64) u128 128),Z2681,Z2681⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1254,Z5270,Z1254,Z1254⟩,⟨Z2178,Z6218,Z2178,Z2178⟩,⟨Z2965,(R (R Z7632 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4414 u23 23) u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1431,(R Z5407 u106 106),Z1431,Z1431⟩,⟨(R u45 Z2332 45),Z6666,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z696 u30 30),Z4724,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1780,Z5614,Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩,⟨⟨Z998,(R Z5157 u78 78),Z998,Z998⟩,⟨Z1962,(R Z5776 u106 106),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z7351 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3684⟩⟩,⟨⟨⟨Z141,(R (R Z4166 u78 78) u106 106),Z141,Z141⟩,⟨Z1315,Z5295,Z1315,Z1315⟩,⟨(R u107 Z2230 107),Z6334,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R (R Z7688 u30 30) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z455,Z4480,Z455,Z455⟩,⟨Z1578,(R (R Z5527 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6739 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3237⟩,⟨⟨Z776,(R (R (R Z5074 u23 23) u78 78) u87 87),Z776,Z776⟩,⟨Z1840,(R Z5642 u106 106),Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z7112,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3547⟩,⟨⟨Z1022,(R (R Z5178 u78 78) u106 106),Z1022,Z1022⟩,⟨Z1992,Z5810,Z1992,Z1992⟩,⟨(R u120 (R u86 Z2775 86) 120),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u120 (R u86 Z2775 86) 120),(R u120 (R u86 Z2775 86) 120)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1127 86),(R (R Z5223 u23 23) u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2051,Z6014,Z2051,Z2051⟩,⟨(R u120 Z2876 120),(R Z7459 u30 30),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4236,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1356 u92 92),(R (R Z5339 u23 23) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6522,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z3073 u64 64),(R Z7776 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4580,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5565 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6851 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3373⟩,⟨⟨(R u86 Z921 86),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1879,Z5686,Z1879,Z1879⟩,⟨Z2662,(R (R Z7226 u64 64) u128 128),Z2662,Z2662⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1143 86),Z5245,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R u120 Z2087 120),Z6138,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2934 113),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4372 u23 23) u87 87),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1410 u92 92),Z5379,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2317 109),(R Z6590 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3119 45),(R (R Z7826 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z618,Z4642,Z618,Z618⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5588,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3456⟩,⟨⟨(R Z985 u87 87),(R Z5133 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1925 109),Z5759,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4128 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1283,Z5275,Z1283,Z1283⟩,⟨(R u43 Z2214 43),(R Z6238 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2979,(R Z7644 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u8 Z369 8),Z4422,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z5509 u23 23) u87 87),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2336 45),Z6694,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3203⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),Z5620,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩,⟨⟨Z1002,(R Z5163 u78 78),Z1002,Z1002⟩,⟨Z1975,Z5781,Z1975,Z1975⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩,Z3710⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4180 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1322,(R Z5300 u106 106),Z1322,Z1322⟩,⟨(R u107 Z2235 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3016 43),(R Z7697 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z478,Z4494,Z478,Z478⟩,⟨(R u29 Z1585 29),(R (R Z5542 u23 23) u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R Z2457 u16 16),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u76 Z822 76),(R Z5080 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1853,Z5663,Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R Z7139 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3557⟩,⟨⟨Z1031,(R Z5185 u78 78),Z1031,Z1031⟩,⟨Z1996,(R Z5841 u106 106),Z1996,Z1996⟩,⟨(R u86 Z2780 86),(R Z7402 u30 30),(R u86 Z2780 86),(R u86 Z2780 86)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1131 86),(R (R Z5230 u23 23) u87 87),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u8 Z2058 8),(R Z6040 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2885 120),(R (R Z7478 u64 64) u128 128),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4248,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1362,Z5351,Z1362,Z1362⟩,⟨(R u45 Z2299 45),(R (R Z6534 u30 30) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3092,(R Z7783 u30 30),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z592 76),Z4588,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1653,(R (R Z5570 u23 23) u87 87),Z1653,Z1653⟩,⟨(R u113 Z2507 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨(R u86 Z927 86),(R Z5118 u78 78),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1884,Z5692,Z1884,Z1884⟩,⟨(R u120 Z2667 120),Z7246,(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1147 86),Z5250,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6174,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2947,(R (R Z7551 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4384 u23 23) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1415,(R Z5391 u106 106),Z1415,Z1415⟩,⟨(R u109 Z2324 109),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3139 109),(R (R Z7839 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4648,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1731,Z5593,Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R Z6973 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩,⟨⟨Z990,(R Z5148 u78 78),Z990,Z990⟩,⟨Z1939,Z5766,Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4144 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1302 u93 93),(R Z5279 u106 106),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2221 43),(R Z6282 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2990,(R Z7655 u30 30),Z2990,Z2990⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4448 u106 106),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1558,(R (R (R Z5515 u23 23) u87 87) u106 106),Z1558,Z1558⟩,⟨(R u109 Z2357 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z751,(R Z5064 u78 78),Z751,Z751⟩,⟨(R u43 Z1804 43),Z5629,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2574,(R Z7060 u16 16),Z2574,Z2574⟩,Z3517⟩,⟨⟨Z1006,(R Z5169 u78 78),Z1006,Z1006⟩,⟨Z1982,Z5788,Z1982,Z1982⟩,⟨(R u120 Z2763 120),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z4198 u23 23) u87 87),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1338,Z5305,Z1338,Z1338⟩,⟨(R u107 Z2239 107),Z6370,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3031 107),(R (R Z7733 u30 30) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z499 76),Z4512,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1605,(R (R Z5546 u23 23) u87 87),Z1605,Z1605⟩,⟨Z2479,(R (R Z6792 u64 64) u128 128),Z2479,Z2479⟩,Z3263⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5085 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,Z5667,Z1862,Z1862⟩,⟨Z2626,Z7152,Z2626,Z2626⟩,Z3569⟩,⟨⟨(R Z1039 u92 92),(R Z5192 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2020,(R Z5856 u106 106),Z2020,Z2020⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7424 u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1078 86),Z5199,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2043,Z5868,Z2043,Z2043⟩,⟨(R u120 Z2821 120),(R (R Z7443 u64 64) u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4208,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,(R (R Z5328 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u43 Z2244 43),Z6450,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4566 u106 106),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1621 u93 93),(R (R Z5556 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2486 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,Z5675,Z1869,Z1869⟩,⟨(R Z2651 u56 56),(R (R Z7179 u16 16) u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1136 86),Z5237,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2076,(R (R Z6099 u64 64) u128 128),Z2076,Z2076⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z7503 u30 30),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u8 Z258 8),Z4284,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1383,Z5360,Z1383,Z1383⟩,⟨(R u45 Z2310 45),(R Z6554 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z609 76),Z4616,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R (R Z5576 u23 23) u87 87) u106 106),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩,⟨⟨(R Z958 u23 23),(R Z5124 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u45 Z1892 45),Z5700,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2673 120),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u86 Z1240 86) 120),Z5257,(R u120 (R u86 Z1240 86) 120),(R u120 (R u86 Z1240 86) 120)⟩,⟨Z2175,(R Z6198 u30 30),Z2175,Z2175⟩,⟨Z2959,(R Z7589 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u8 Z356 8),(R (R (R Z4400 u23 23) u87 87) u106 106),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1424,(R Z5403 u106 106),Z1424,Z1424⟩,⟨Z2329,Z6646,Z2329,Z2329⟩,Z3163⟩,⟨⟨(R Z693 u16 16),Z4700,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1769,Z5610,Z1769,Z1769⟩,⟨(R u49 Z2532 49),(R Z7003 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨Z995,(R Z5154 u78 78),Z995,Z995⟩,⟨Z1956,Z5772,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4158 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1309,Z5289,Z1309,Z1309⟩,⟨(R u107 Z2227 107),(R Z6314 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2997 u106 106),(R (R Z7677 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4473,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1573 29),(R (R Z5522 u23 23) u87 87),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6730 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z773,(R Z5070 u78 78),Z773,Z773⟩,⟨(R u107 Z1828 107),Z5636,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3525⟩,⟨⟨Z1018,(R Z5175 u78 78),Z1018,Z1018⟩,⟨Z1988,(R Z5804 u106 106),Z1988,Z1988⟩,⟨(R u120 Z2772 120),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1124 86),Z5206,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2048,(R Z5990 u92 92),Z2048,Z2048⟩,⟨(R u120 Z2870 120),(R Z7451 u92 92),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4230 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1353,(R (R Z5335 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u43 Z2250 43),Z6506,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4577,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1625,(R (R Z5561 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u49 Z2493 49),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3328⟩,⟨⟨(R Z906 u22 22),(R (R (R (R Z5109 u23 23) u78 78) u87 87) u106 106),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1875,(R Z5681 u106 106),Z1875,Z1875⟩,⟨(R u120 Z2659 120),(R Z7193 u30 30),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1140 86),(R Z5241 u106 106),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u120 Z2081 120),Z6114,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2924 113),(R (R Z7522 u30 30) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u86 Z292 86),Z4296,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1407 u92 92),Z5375,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2314 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3113 45),(R (R Z7811 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4632,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5584 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2518 113),(R Z6925 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3452⟩,⟨⟨Z971,(R Z5130 u78 78),Z971,Z971⟩,⟨Z1913,Z5754,Z1913,Z1913⟩,⟨(R u49 Z2682 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4122 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),(R Z5271 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u43 Z2210 43),Z6222,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2970,Z7635,Z2970,Z2970⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4416 u23 23) u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1434 u12 12),Z5409,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2333 45),(R (R Z6670 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4728,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1781 u106 106),Z5615,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2552 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩,⟨⟨Z999,(R (R Z5159 u78 78) u106 106),Z999,Z999⟩,⟨Z1965,(R Z5777 u106 106),Z1965,Z1965⟩,⟨Z2731,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2731,Z2731⟩,Z3688⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4168 u78 78) u106 106),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1316,Z5296,Z1316,Z1316⟩,⟨(R u107 Z2232 107),Z6338,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),(R Z7689 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z459,Z4484,Z459,Z459⟩,⟨Z1579,(R (R Z5529 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3248⟩,⟨⟨(R u76 Z809 76),(R Z5075 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1849,Z5644,Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3551⟩,⟨⟨Z1025,(R (R Z5180 u78 78) u106 106),Z1025,Z1025⟩,⟨Z1993,Z5816,Z1993,Z1993⟩,⟨(R u120 (R u86 Z2776 86) 120),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u120 (R u86 Z2776 86) 120),(R u120 (R u86 Z2776 86) 120)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1128 86),(R (R Z5225 u23 23) u87 87),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u8 Z2053 8),(R (R Z6026 u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2878 120),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4242,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1357 u92 92),Z5340,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2276 107),Z6526,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3075 u64 64),(R Z7777 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4582,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5566 u23 23) u87 87) u106 106),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2500 49),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3375⟩,⟨⟨(R u86 Z922 86),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1880,(R Z5687 u106 106),Z1880,Z1880⟩,⟨Z2663,Z7230,Z2663,Z2663⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1144 86),Z5246,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u120 Z2089 120),Z6158,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u113 Z2937 113),(R Z7534 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z341,(R (R Z4374 u23 23) u87 87),Z341,Z341⟩,⟨(R Z1411 u92 92),Z5380,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6594 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7829 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4644,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5590,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨Z986,(R Z5135 u78 78),Z986,Z986⟩,⟨(R u109 Z1930 109),Z5760,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2693 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1284,Z5276,Z1284,Z1284⟩,⟨(R u43 Z2216 43),(R Z6248 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2983,(R Z7647 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u8 Z372 8),Z4430,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R Z5511 u23 23) u87 87),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2337 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z748 u16 16),(R Z5060 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1792 43),Z5624,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3503⟩,⟨⟨Z1003,(R Z5164 u78 78),Z1003,Z1003⟩,⟨Z1976,Z5782,Z1976,Z1976⟩,⟨(R Z2759 u22 22),(R (R Z7362 u16 16) u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3712⟩⟩,⟨⟨⟨Z177,(R Z4184 u78 78),Z177,Z177⟩,⟨Z1323,(R Z5301 u106 106),Z1323,Z1323⟩,⟨(R u107 Z2236 107),Z6358,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z480 u12 12),Z4496,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1588 29),(R (R Z5543 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6779,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5081 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1856,Z5664,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3559⟩,⟨⟨Z1034,(R Z5186 u78 78),Z1034,Z1034⟩,⟨Z2006,(R Z5842 u106 106),Z2006,Z2006⟩,⟨Z2787,Z7406,Z2787,Z2787⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1132 86),(R (R Z5232 u23 23) u87 87),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2060,Z6058,Z2060,Z2060⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7482 u64 64) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4250,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1365,Z5353,Z1365,Z1365⟩,⟨(R u45 Z2300 45),(R Z6538 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3099 u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4592,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1654,(R (R Z5571 u23 23) u87 87),Z1654,Z1654⟩,⟨(R u113 Z2508 113),(R Z6885 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩,⟨⟨(R u86 Z928 86),(R Z5119 u78 78),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1885,(R Z5695 u106 106),Z1885,Z1885⟩,⟨Z2668,(R (R Z7247 u64 64) u128 128),Z2668,Z2668⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,(R Z5252 u106 106),Z1201,Z1201⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6178,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2949,(R (R Z7556 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4388 u23 23) u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1417,Z5394,Z1417,Z1417⟩,⟨(R u109 Z2325 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3143 109),(R (R Z7845 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4676 u106 106),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,Z5595,Z1742,Z1742⟩,⟨(R u49 Z2528 49),Z6976,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩,⟨⟨Z991,(R Z5149 u78 78),Z991,Z991⟩,⟨Z1943,Z5767,Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4150 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1304,Z5280,Z1304,Z1304⟩,⟨(R u43 Z2223 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2993 u106 106),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4452,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u86 Z1560 86),(R (R Z5516 u23 23) u87 87),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u109 Z2358 109),Z6713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩,⟨⟨Z752,(R Z5065 u78 78),Z752,Z752⟩,⟨(R u107 Z1815 107),Z5630,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z7062 u16 16),Z2575,Z2575⟩,Z3519⟩,⟨⟨Z1007,(R Z5170 u78 78),Z1007,Z1007⟩,⟨Z1984,Z5793,Z1984,Z1984⟩,⟨(R u120 (R u86 Z2764 86) 120),(R Z7372 u16 16),(R u120 (R u86 Z2764 86) 120),(R u120 (R u86 Z2764 86) 120)⟩,Z3719⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4200 u23 23) u87 87),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1339,Z5306,Z1339,Z1339⟩,⟨(R u107 Z2240 107),Z6386,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3033 107),(R (R Z7736 u30 30) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4554,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1608,(R (R Z5548 u23 23) u87 87),Z1608,Z1608⟩,⟨(R Z2482 u128 128),(R Z6796 u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5086 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,Z5669,Z1863,Z1863⟩,⟨Z2628,(R (R Z7162 u64 64) u128 128),Z2628,Z2628⟩,Z3570⟩,⟨⟨(R Z1040 u92 92),(R (R Z5194 u23 23) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2021,(R Z5860 u106 106),Z2021,Z2021⟩,⟨(R u120 Z2815 120),Z7429,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3795,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5200,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2044,Z5872,Z2044,Z2044⟩,⟨(R Z2839 u87 87),(R (R Z7444 u30 30) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z206 1),Z4216,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1350,(R (R Z5330 u23 23) u87 87),Z1350,Z1350⟩,⟨(R u43 Z2245 43),Z6478,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4568 u106 106),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5557 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2490 49),(R Z6829 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨Z883,(R (R (R Z5106 u23 23) u78 78) u87 87),Z883,Z883⟩,⟨Z1870,Z5678,Z1870,Z1870⟩,⟨Z2652,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2652,Z2652⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1137 86),Z5238,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2077,Z6102,Z2077,Z2077⟩,⟨(R (R u120 Z2892 120) u128 128),Z7507,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4292 u106 106),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1397,Z5361,Z1397,Z1397⟩,⟨(R u45 Z2311 45),(R Z6558 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7797,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4620,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5578 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2515 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3418⟩,⟨⟨(R Z959 u23 23),(R Z5125 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1899 45),Z5701,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2674,(R Z7263 u30 30),Z2674,Z2674⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 (R u86 Z1242 86) 120),Z5268,(R u120 (R u86 Z1242 86) 120),(R u120 (R u86 Z1242 86) 120)⟩,⟨Z2176,Z6206,Z2176,Z2176⟩,⟨Z2962,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4404 u23 23) u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1426,(R Z5405 u106 106),Z1426,Z1426⟩,⟨(R u45 Z2330 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4704,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1778 u106 106),(R Z5611 u106 106),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2549 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩,⟨⟨Z996,(R Z5155 u78 78),Z996,Z996⟩,⟨Z1959,Z5773,Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4160 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1310,Z5290,Z1310,Z1310⟩,⟨(R u107 Z2228 107),Z6326,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2998 u106 106),(R (R Z7681 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4474,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1575 29),(R (R Z5524 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z774,(R Z5071 u78 78),Z774,Z774⟩,⟨Z1833,(R Z5638 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3545⟩,⟨⟨Z1019,(R Z5176 u78 78),Z1019,Z1019⟩,⟨Z1990,(R Z5805 u106 106),Z1990,Z1990⟩,⟨(R u120 (R u86 Z2773 86) 120),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u120 (R u86 Z2773 86) 120),(R u120 (R u86 Z2773 86) 120)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1125 86),Z5207,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2049,(R Z5994 u30 30),Z2049,Z2049⟩,⟨(R u120 Z2872 120),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4232 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u92 92),(R (R Z5337 u23 23) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2273 107),Z6514,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3067,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4578,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1630,(R (R Z5563 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u49 Z2495 49),(R Z6849 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3357⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1876,Z5684,Z1876,Z1876⟩,⟨(R u120 Z2660 120),Z7200,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1141 86),Z5242,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u120 Z2083 120),(R Z6130 u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2928 113),(R Z7523 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4312,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1408 u92 92),(R Z5376 u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2315 109),(R Z6574 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7817 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4638,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5585 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6926 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩,⟨⟨(R Z983 u87 87),(R Z5131 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1918 109),(R Z5755 u106 106),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2686 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3653⟩⟩,⟨⟨⟨Z88,(R Z4124 u78 78),Z88,Z88⟩,⟨(R u29 Z1267 29),Z5272,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u43 Z2212 43),Z6226,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2973,(R (R Z7642 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4418 u23 23) u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1437 u12 12),Z5410,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2334 45),Z6678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3191⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R Z1782 u106 106),Z5616,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2553 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩,⟨⟨Z1000,(R Z5160 u78 78),Z1000,Z1000⟩,⟨Z1967,(R Z5778 u106 106),Z1967,Z1967⟩,⟨Z2734,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2734,Z2734⟩,Z3707⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4170 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1317,Z5297,Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z6342,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3011 43),(R Z7695 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z466,(R Z4490 u106 106),Z466,Z466⟩,⟨Z1582,(R (R Z5530 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3252⟩,⟨⟨(R u76 Z810 76),(R Z5076 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1850,Z5646,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z7129 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3553⟩,⟨⟨Z1027,(R (R Z5182 u78 78) u106 106),Z1027,Z1027⟩,⟨Z1994,Z5835,Z1994,Z1994⟩,⟨(R u86 Z2778 86),Z7399,(R u86 Z2778 86),(R u86 Z2778 86)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1129 86),(R (R Z5227 u23 23) u87 87),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2054,Z6034,Z2054,Z2054⟩,⟨(R u120 Z2879 120),(R (R Z7467 u64 64) u128 128),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4244,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1359 u92 92),Z5342,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6530 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4584,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5567 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3378⟩,⟨⟨Z924,(R Z5115 u78 78),Z924,Z924⟩,⟨Z1881,Z5690,Z1881,Z1881⟩,⟨(R u120 Z2665 120),(R (R Z7237 u64 64) u128 128),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1145 86),Z5248,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u120 Z2092 120),Z6162,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2942,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z344,(R (R Z4376 u23 23) u87 87),Z344,Z344⟩,⟨Z1412,Z5381,Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3134 109),(R (R Z7832 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4645,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5591,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨(R Z988 u87 87),(R Z5136 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1931 109),Z5761,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R Z7299 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1290,Z5277,Z1290,Z1290⟩,⟨(R u43 Z2217 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2985,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4440,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R u29 Z1491 29) u30 30),(R (R Z5513 u23 23) u87 87),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u45 Z2338 45),Z6702,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z5061 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1801 43),Z5625,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2557 113),(R Z7056 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3506⟩,⟨⟨Z1004,(R Z5165 u78 78),Z1004,Z1004⟩,⟨Z1980,Z5786,Z1980,Z1980⟩,⟨(R (R Z2760 u22 22) u56 56),(R (R Z7365 u16 16) u30 30),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩,Z3713⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4188 u78 78),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1327,(R Z5302 u106 106),Z1327,Z1327⟩,⟨(R u107 Z2237 107),(R Z6362 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3019 43),(R (R Z7711 u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z483 u12 12),Z4506,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1591,(R (R Z5544 u23 23) u87 87),Z1591,Z1591⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6783 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5082 u78 78) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1858,Z5665,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z7150,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3560⟩,⟨⟨(R Z1036 u92 92),(R Z5190 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2012,Z5850,Z2012,Z2012⟩,⟨Z2804,(R (R Z7410 u64 64) u128 128),Z2804,Z2804⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3845,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1133 86),(R (R Z5233 u23 23) u87 87),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u8 Z2062 8),Z6077,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7485 u64 64) u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z244,Z4252,Z244,Z244⟩,⟨Z1368,Z5355,Z1368,Z1368⟩,⟨(R u45 Z2301 45),(R Z6542 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z602 76),Z4596,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1659,(R (R (R Z5572 u23 23) u87 87) u106 106),Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z6889,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩,⟨⟨Z933,(R Z5120 u78 78),Z933,Z933⟩,⟨Z1887,(R Z5696 u106 106),Z1887,Z1887⟩,⟨Z2669,(R (R Z7248 u30 30) u92 92),Z2669,Z2669⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1218 8),Z5253,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6186,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2952,(R (R Z7560 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4392 u23 23) u87 87),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1418,Z5395,Z1418,Z1418⟩,⟨(R u109 Z2326 109),Z6618,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3145 109),(R (R Z7850 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4684 u106 106),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,Z5596,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩,⟨⟨Z992,(R Z5150 u78 78),Z992,Z992⟩,⟨Z1947,(R Z5768 u106 106),Z1947,Z1947⟩,⟨(R u113 Z2713 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4152 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1305 u93 93),Z5282,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2224 43),Z6294,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2994,Z7660,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z411 1),Z4458,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1563 86),(R (R Z5518 u23 23) u87 87),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u109 Z2363 109),(R Z6715 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z753,(R Z5066 u78 78),Z753,Z753⟩,⟨(R u107 Z1818 107),Z5631,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩,⟨⟨Z1009,(R Z5171 u78 78),Z1009,Z1009⟩,⟨Z1985,(R Z5796 u106 106),Z1985,Z1985⟩,⟨(R u86 Z2769 86),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩,Z3724⟩⟩,⟨⟨⟨Z194,Z4202,Z194,Z194⟩,⟨Z1340,Z5310,Z1340,Z1340⟩,⟨(R u107 Z2241 107),Z6390,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3035 107),(R (R Z7739 u30 30) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z512,Z4558,Z512,Z512⟩,⟨Z1617,(R (R Z5549 u23 23) u87 87),Z1617,Z1617⟩,⟨Z2483,Z6801,Z2483,Z2483⟩,Z3318⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5087 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1864,Z5670,Z1864,Z1864⟩,⟨Z2648,(R (R Z7169 u64 64) u128 128),Z2648,Z2648⟩,Z3572⟩,⟨⟨(R Z1041 u92 92),Z5195,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2029,(R Z5861 u106 106),Z2029,Z2029⟩,⟨(R u120 Z2816 120),(R (R Z7433 u64 64) u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29337 ok29337)
