import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s21340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155503644696) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 14161281080) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 11140530214) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8855504637150434525356)) (node (node (lf 6198790635083801870468) (lf 1474612) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953395345) (lf 91268592222216) (lf 12953395345) (lf 12953395345)) (node (lf 581655) (lf 130855843250256) (lf 581655) (lf 581655)) (lf 2039929)) (node (node (lf 1225023080250834952) (lf 123155906297886) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 35737953443865) (lf 8707908114877520871436) (lf 35737953443865) (lf 35737953443865)) (lf 6510321741) (lf 3326247)) (node (node (lf 119307817394325) (lf 131955220676686) (lf 119307817394325) (lf 119307817394325)) (node (lf 57729259970569) (lf 11409817642) (lf 57729259970569) (lf 57729259970569)) (lf 16040911015) (lf 3506545))) (node (node (node (lf 1409392645) (lf 112160387203096) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 1062965521542905892) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395921) (lf 11408965674) (lf 53331750395921) (lf 53331750395921)) (lf 62129856946281)) (node (node (lf 13624270987) (lf 139650057355316) (lf 13624270987) (lf 13624270987)) (node (lf 133053122248883) (lf 8781695088973470040072) (lf 133053122248883) (lf 133053122248883)) (lf 9076798002143725928598) (lf 1941725)) (node (node (lf 14026940553) (lf 131952670539816) (lf 14026940553) (lf 14026940553)) (node (lf 4362592287) (lf 129751902421006) (lf 4362592287) (lf 4362592287)) (lf 1843297) (lf 3522881)) (node (node (lf 10551960982613777367054) (lf 9150404814656219037748) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769540) (lf 1062963872007028816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 128108608430249) (lf 3473791))) (node (node (node (lf 2617319431) (lf 9150539907251877609496) (lf 2617319431) (lf 2617319431)) (node (lf 15704883371) (lf 1004417078864248894) (lf 15704883371) (lf 15704883371)) (node (lf 123709085556937) (lf 11945836594) (lf 123709085556937) (lf 123709085556937)) (lf 1085498367919587536)) (node (node (lf 112711552868493) (lf 116561655005256) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517749035156) (lf 1062937482385784844) (lf 99517749035156) (lf 99517749035156)) (lf 15101272265) (lf 3350935)) (node (node (lf 117110136283283) (lf 123156845821996) (lf 117110136283283) (lf 117110136283283)) (node (lf 139650863194270) (lf 7010564470111323176980) (lf 139650863194270) (lf 139650863194270)) (lf 942183) (lf 3408207)) (node (node (lf 123705863954577) (lf 8855446071655795523656) (lf 123705863954577) (lf 123705863954577)) (node (lf 59928551661581) (lf 93469494558756) (lf 59928551661581) (lf 59928551661581)) (lf 7315742763) (lf 139647641436176))) (node (node (node (lf 79791760605864921497911300) (lf 105564391079976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234445) (lf 81372987424776) (lf 11611234445) (lf 11611234445)) (node (lf 696403) (lf 15972810808) (lf 696403) (lf 696403)) (lf 1745077)) (node (node (lf 113810124972175) (lf 139652204838996) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737953558581) (lf 7010564465713276665868) (lf 35737953558581) (lf 35737953558581)) (lf 1810643) (lf 3408153)) (node (node (lf 10268893319) (lf 113262583201856) (lf 10268893319) (lf 10268893319)) (node (lf 1026932878649892996) (lf 936838893184614436) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638241477) (lf 3473761)) (node (node (lf 10773348923201055662084) (lf 14161117196) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8707800064226900869260) (lf 8560226089090658467876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 110016382146554406048989228) (lf 7600977371862391160848)))) (node (node (node (node (lf 1106053) (lf 6198817661073102192664) (lf 1106053) (lf 1106053)) (node (lf 100066833784966) (lf 116011631378500) (lf 100066833784966) (lf 100066833784966)) (node (lf 62127843434573) (lf 114360350015526) (lf 62127843434573) (lf 62127843434573)) (lf 132507192090831)) (node (node (lf 7379454317793767399558) (lf 1671244) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105564660367504) (lf 855758700152291336) (lf 105564660367504) (lf 105564660367504)) (lf 1827033) (lf 13872496543862660726840)) (node (node (lf 114908697059469) (lf 9371765731446508404766) (lf 114908697059469) (lf 114908697059469)) (node (lf 94298575369917379513745432) (lf 130851279847436) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 1843421) (lf 3244331)) (node (node (lf 7969714099905612644488) (lf 131955623329876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99135754527527676485877768) (lf 11946688562) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1908841) (lf 3424633))) (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 122606955462698) (lf 11342766245) (lf 11342766245)) (node (lf 62127843385361) (lf 104465013653546) (lf 62127843385361) (lf 62127843385361)) (lf 13577312605488510992464)) (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 7010402336126691033100) (lf 1482805) (lf 1482805)) (lf 8120901717) (lf 14093884496544902398014)) (node (node (lf 10134659219) (lf 7084360464600666636328) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956063) (lf 801728704534691860) (lf 69823350956063) (lf 69823350956063)) (lf 1585320401457348688) (lf 3227973)) (node (node (lf 105014166282391) (lf 9150666023434607001652) (lf 105014166282391) (lf 105014166282391)) (node (lf 8560262142083443769480) (lf 15570567272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905372803273) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 1294366) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 15972810835) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 104465550524466) (lf 123709085556881) (lf 123709085556881)) (lf 16846348531)) (node (node (lf 7527046280383705464964) (lf 139651399532616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772698647) (lf 6567779557548658819084) (lf 31339772698647) (lf 31339772698647)) (lf 14564270233) (lf 3293449)) (node (node (lf 117110136283269) (lf 123157382692916) (lf 117110136283269) (lf 117110136283269)) (node (lf 175926223028280) (lf 9932570644) (lf 175926223028280) (lf 175926223028280)) (lf 1990887) (lf 3391829)) (node (node (lf 123708011454617) (lf 8855446074954330406990) (lf 123708011454617) (lf 123708011454617)) (node (lf 130306155323595) (lf 97867541135396) (lf 130306155323595) (lf 130306155323595)) (lf 15906726091) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 136350717116456) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125901) (lf 1044923083607834632) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 8560226103384309628990) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 927820697673220230) (lf 139654620758136) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35737953558569) (lf 855760899175546892) (lf 35737953558569) (lf 35737953558569)) (lf 1827019) (lf 3359007)) (node (node (lf 10671546503) (lf 139650862661696) (lf 10671546503) (lf 10671546503)) (node (lf 5302198343) (lf 11007164452) (lf 5302198343) (lf 5302198343)) (lf 15906676901) (lf 3211625)) (node (node (lf 95119098552453) (lf 1004396184921784334) (lf 95119098552453) (lf 95119098552453)) (node (lf 1695823) (lf 127554355527716) (lf 1695823) (lf 1695823)) (lf 16175177963) (lf 8855364976076177129488)))) (node (node (node (node (lf 1204359) (lf 6641584554839210524696) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 129756533358700) (lf 1384489) (lf 1384489)) (node (lf 44535523123217) (lf 7010564482205951082538) (lf 44535523123217) (lf 44535523123217)) (lf 140203773485263)) (node (node (lf 2885787659) (lf 1966192) (lf 2885787659) (lf 2885787659)) (node (lf 131954281611408) (lf 7674701293364533772296) (lf 131954281611408) (lf 131954281611408)) (lf 1728711) (lf 2056315)) (node (node (lf 14026940559) (lf 9150666011339979096094) (lf 14026940559) (lf 14026940559)) (node (lf 4228276267) (lf 10738581518) (lf 4228276267) (lf 4228276267)) (lf 794719) (lf 3522871)) (node (node (lf 972865490711117960) (lf 136354475212896) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 110514274869385) (lf 1310776) (lf 110514274869385) (lf 110514274869385)) (lf 66527500509225) (lf 3539321))) (node (node (node (lf 13221568645) (lf 7084360455804573614104) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 1071979318270083114) (lf 11342749833) (lf 11342749833)) (node (lf 132505178595533) (lf 8707800044979138199594) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107241)) (node (node (lf 9887797121270329483274) (lf 112163071557696) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3557187605) (lf 738678309214519308) (lf 3557187605) (lf 3557187605)) (lf 6510288921) (lf 1148555360443678942)) (node (node (lf 12013756563) (lf 7084369471799921393704) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672799) (lf 1062937482922655764) (lf 69823216672799) (lf 69823216672799)) (lf 1013431976714764496) (lf 3424585)) (node (node (lf 8191210140627843104918) (lf 7527172407557188288576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893214411) (lf 7674593222366639472676) (lf 13893214411) (lf 13893214411)) (lf 9150666052579048063176) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 116558836432926) (lf 11208417415) (lf 11208417415)) (node (lf 3020251149) (lf 7010393326728413020168) (lf 3020251149) (lf 3020251149)) (node (lf 132505178546321) (lf 129754318340146) (lf 132505178546321) (lf 132505178546321)) (lf 1990869)) (node (node (lf 1171471) (lf 131955086458956) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 90169349013516) (lf 105015642742935) (lf 105015642742935)) (lf 761883) (lf 3162383)) (node (node (lf 954862087049461892) (lf 112162400469046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 46734412161093) (lf 8781695095570539806740) (lf 46734412161093) (lf 46734412161093)) (lf 7315726437) (lf 3424599)) (node (node (lf 1008911880453079192) (lf 1004396184519131144) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 130306155323589) (lf 1071946878650089508) (lf 130306155323589) (lf 130306155323589)) (lf 16040943787) (lf 131951059927056))) (node (node (node (lf 84122371432581) (lf 100067101294636) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739076749) (lf 6125057697579801018376) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564368581) (lf 130854635290686) (lf 14564368581) (lf 14564368581)) (lf 16712130791)) (node (node (lf 1187857) (lf 7379454321087469649950) (lf 1187857) (lf 1187857)) (node (lf 66524279136297) (lf 8707718963693170966540) (lf 66524279136297) (lf 66524279136297)) (lf 2056403) (lf 3178789)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (node (lf 15503843527) (lf 801734202898137130) (lf 15503843527) (lf 15503843527)) (lf 7047274535) (lf 3244397)) (node (node (lf 125906229502117) (lf 14161133582) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929465358) (lf 7010528451209908797478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175177957) (lf 94568200896536)))) (node (node (node (node (lf 872488965) (lf 98966247473176) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 950352990869733412) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750395977) (lf 97867943788586) (lf 53331750395977) (lf 53331750395977)) (lf 1080995317913796814)) (node (node (lf 11476770955) (lf 105565196386356) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158069854226) (lf 107761266884616) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 1826967) (lf 2056427)) (node (node (lf 114909770817677) (lf 109962437656616) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362510381) (lf 7674728318260832927758) (lf 4362510381) (lf 4362510381)) (lf 1843423) (lf 3375425)) (node (node (lf 86871821664394) (lf 139654620758136) (lf 86871821664394) (lf 86871821664394)) (node (lf 128107668906181) (lf 1071961175657136190) (lf 128107668906181) (lf 128107668906181)) (lf 132506789404873) (lf 3359103))) (node (node (node (lf 11074183301) (lf 8264961083723387158552) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 1062965522482430002) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858284177) (lf 129753781469226) (lf 114912858284177) (lf 114912858284177)) (lf 16175194321)) (node (node (lf 112709673787531) (lf 131954281152576) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557072917) (lf 855771899526365196) (lf 3557072917) (lf 3557072917)) (lf 15101272277) (lf 9408965512754617893054)) (node (node (lf 83418980840614172431630340) (lf 9150449844055423057960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 140200551833759) (lf 747678905762365460) (lf 140200551833759) (lf 140200551833759)) (lf 1013431976446263456) (lf 3391821)) (node (node (lf 88521357598865) (lf 8265060189303468556360) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893197963) (lf 6567806592340562624548) (lf 13893197963) (lf 13893197963)) (lf 9150666052579047833768) (lf 113259361976336))) (node (node (node (lf 22541666230281) (lf 139648580960286) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315234853) (lf 7010402333927667777544) (lf 7315234853) (lf 7315234853)) (node (lf 8855378520966094717072) (lf 13153894456) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2039989)) (node (node (lf 87420906365067) (lf 123159127523406) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974220161174) (lf 7674611223571009454092) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 614427) (lf 3522833)) (node (node (lf 3691192343) (lf 131953610063926) (lf 3691192343) (lf 3691192343)) (node (lf 112713432342661) (lf 765702107344224292) (lf 112713432342661) (lf 112713432342661)) (lf 7315693605) (lf 3318163)) (node (node (lf 1351717) (lf 116009215295500) (lf 1351717) (lf 1351717)) (node (lf 130305886822541) (lf 8707718976887310499876) (lf 130305886822541) (lf 130305886822541)) (lf 1941613) (lf 7527172381168909221904))) (node (node (node (lf 92919001391241) (lf 123156845821996) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174653609) (lf 90169080578056) (lf 16174653609) (lf 16174653609)) (node (lf 974937) (lf 8707908152260916215888) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 44531361882121) (lf 94568603549726) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023605) (lf 8560226075896518934540) (lf 66524816023605) (lf 66524816023605)) (lf 2056347) (lf 3162407)) (node (node (lf 10330573028832560988168) (lf 123158993305676) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1646665) (lf 936842191719497770) (lf 1646665) (lf 1646665)) (lf 15638257863) (lf 3375473)) (node (node (lf 1026919682362613892) (lf 14966489108) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8781650092566125297862) (lf 7010564480006927826982) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057627309) (lf 109961363914776))))) (node (node (node (node (node (lf 90117) (lf 131951596797976) (lf 90117) (lf 90117)) (node (lf 127005875314855) (lf 14966587448) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 7674701309857208188966) (lf 1712209) (lf 1712209)) (lf 1957999)) (node (node (lf 7379382255801213173892) (lf 1490998) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174817449) (lf 7231889363602151653384) (lf 16174817449) (lf 16174817449)) (node (lf 974871) (lf 8781713156148537688168) (lf 974871) (lf 974871)) (lf 1693419988264484952)) (node (node (lf 79724190736521) (lf 131951999451166) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023593) (lf 8781695091172493295628) (lf 66524816023593) (lf 66524816023593)) (lf 6241820749) (lf 3522857)) (node (node (lf 119307280490633) (lf 136353267253326) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729796874249) (lf 97867272749106) (lf 57729796874249) (lf 57729796874249)) (lf 16577781927) (lf 3252619))) (node (node (node (lf 2483134469) (lf 113259898847256) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 1071979317867429924) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418129) (lf 7674701312056231444522) (lf 62127843418129) (lf 62127843418129)) (lf 62129856946257)) (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177462849682) (lf 127552476479496) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1777753) (lf 16779149532)) (node (node (lf 14027071633) (lf 136350717116456) (lf 14027071633) (lf 14027071633)) (node (lf 8523358271) (lf 130851414065166) (lf 8523358271) (lf 8523358271)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 88521357615247) (lf 9150449850652492824628) (lf 88521357615247) (lf 88521357615247)) (node (lf 7969930299079227113608) (lf 13959954512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789388489) (lf 3506559))) (node (node (node (lf 2617368583) (lf 9150593950447406153752) (lf 2617368583) (lf 2617368583)) (node (lf 128654404575370) (lf 1071979319612260414) (lf 128654404575370) (lf 128654404575370)) (node (lf 132505178579145) (lf 7674701316454277955634) (lf 132505178579145) (lf 132505178579145)) (lf 2023667)) (node (node (lf 112711552835717) (lf 123158724870216) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 1071944681640542220) (lf 1499191) (lf 1499191)) (lf 16711950553) (lf 3547567)) (node (node (lf 99516071190661) (lf 139649520484396) (lf 99516071190661) (lf 99516071190661)) (node (lf 139650796011678) (lf 97866467393556) (lf 139650796011678) (lf 139650796011678)) (lf 1892581) (lf 3440975)) (node (node (lf 123708011454623) (lf 8265069198701746569292) (lf 123708011454623) (lf 123708011454623)) (node (lf 100344827939109294114947140) (lf 7010564478907416199204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449960491) (lf 86871082516496))) (node (node (node (lf 79791760605869319544422404) (lf 109962437656616) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15906218155) (lf 738678308946083848) (lf 15906218155) (lf 15906218155)) (node (lf 1745107) (lf 7674728344649111994430) (lf 1745107) (lf 1745107)) (lf 1117025763797401780)) (node (node (lf 113810124955787) (lf 139653010145376) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772813353) (lf 7674647252368028483596) (lf 31339772813353) (lf 31339772813353)) (lf 1810635) (lf 3424537)) (node (node (lf 12282175639) (lf 123158187999296) (lf 12282175639) (lf 12282175639)) (node (lf 1026937276696404100) (lf 1044925284241702948) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638241445) (lf 3490145)) (node (node (lf 10773348927599102173188) (lf 14966423564) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8707854109071898132620) (lf 8707800041680603316260) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13429734148749316948012) (lf 8265060158517142978576)))) (node (node (node (node (lf 1138821) (lf 86871619387416) (lf 1138821) (lf 1138821)) (node (lf 126456052383911) (lf 116012436684880) (lf 126456052383911) (lf 126456052383911)) (node (lf 44535523155985) (lf 8781695105466144456742) (lf 44535523155985) (lf 44535523155985)) (lf 140203907735783)) (node (node (lf 7379454317793767399556) (lf 1687630) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131954281644200) (lf 1044909887320424456) (lf 131954281644200) (lf 131954281644200)) (lf 1777863) (lf 1693419987324829752)) (node (node (lf 9731956873) (lf 9371810767442782191646) (lf 9731956873) (lf 9731956873)) (node (lf 516147) (lf 81373390077966) (lf 516147) (lf 516147)) (lf 14832804045) (lf 3309867)) (node (node (lf 972865490711134356) (lf 136353669906516) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 99135754527527676485861384) (lf 104464342564920) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528037642313) (lf 3449251))) (node (node (node (lf 9463472261) (lf 136349643374616) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 1044957720505810986) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192721) (lf 7674728333653995716650) (lf 62128917192721) (lf 62128917192721)) (lf 1657386792662171728)) (node (node (lf 42334217707533) (lf 136351656640566) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639475) (lf 720657313635139596) (lf 3825639475) (lf 3825639475)) (lf 5973385241) (lf 14093884496544365527102)) (node (node (lf 10403094675) (lf 7379508369780556333096) (lf 10403094675) (lf 10403094675)) (node (lf 4228309023) (lf 87970862792724) (lf 4228309023) (lf 4228309023)) (lf 1585320401457315920) (lf 3293509)) (node (node (lf 105014166282383) (lf 7822284278442500816950) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262142083443753096) (lf 15839002732) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136905372803241) (lf 86871082516496))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (node (lf 3020251173) (lf 15973736558) (lf 3020251173) (lf 3020251173)) (node (lf 132505178579089) (lf 8707800049377184710706) (lf 132505178579089) (lf 132505178579089)) (lf 16577880243)) (node (node (lf 918828891648401546) (lf 113263388508236) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508519) (lf 738667308461096972) (lf 65424767508519) (lf 65424767508519)) (lf 16711884953) (lf 3326217)) (node (node (lf 810731505810817156) (lf 131953475846196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575585) (lf 104463537258516) (lf 12953575585) (lf 12953575585)) (lf 1990891) (lf 3424597)) (node (node (lf 123708011454609) (lf 9150593983432754987092) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713566560397) (lf 936838887815708708) (lf 112713566560397) (lf 112713566560397)) (lf 15906726059) (lf 109960827043856))) (node (node (node (lf 92919001325703) (lf 139649252048936) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611185293) (lf 1062937482117349384) (lf 11611185293) (lf 11611185293)) (node (lf 12544200349672429731908) (lf 114361960628286) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 8523800631)) (node (node (lf 927828394321764490) (lf 92369580261406) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35737953558553) (lf 936825693676175372) (lf 35737953558553) (lf 35737953558553)) (lf 2056415) (lf 3408159)) (node (node (lf 12282224791) (lf 112163608428616) (lf 12282224791) (lf 12282224791)) (node (lf 13893181639) (lf 765703206855852070) (lf 13893181639) (lf 13893181639)) (lf 1876165) (lf 3309929)) (node (node (lf 99517145063557) (lf 1004407180038225934) (lf 99517145063557) (lf 99517145063557)) (node (lf 61028331806735) (lf 129753378816036) (lf 61028331806735) (lf 61028331806735)) (lf 132507057873069) (lf 8855446040869469945872)))) (node (node (node (node (lf 1204363) (lf 6715371531134182948888) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 129757338665068) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192783) (lf 7674647268860702900266) (lf 62128917192783) (lf 62128917192783)) (lf 140203773452495)) (node (node (lf 2885804043) (lf 2031736) (lf 2885804043) (lf 2885804043)) (node (lf 1080969475229286544) (lf 8560145008904202862600) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 2023635) (lf 1040507)) (node (node (lf 88520417976457) (lf 94569274638376) (lf 88520417976457) (lf 88520417976457)) (node (lf 532533) (lf 97866064740366) (lf 532533) (lf 532533)) (lf 778319) (lf 3277113)) (node (node (lf 253979) (lf 139653010145376) (lf 253979) (lf 253979)) (node (lf 119311039013061) (lf 936853186835775550) (lf 119311039013061) (lf 119311039013061)) (lf 108807456308923179341512744) (lf 3187075))) (node (node (node (lf 10000375941) (lf 8264952076524132401176) (lf 10000375941) (lf 10000375941)) (node (lf 15637749925) (lf 14161362986) (lf 15637749925) (lf 15637749925)) (node (lf 114912858316945) (lf 114360618450986) (lf 114912858316945) (lf 114912858316945)) (lf 132507192107217)) (node (node (lf 9887797121270128132100) (lf 113262583201856) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825639461) (lf 747685508469276684) (lf 3825639461) (lf 3825639461)) (lf 8120901705) (lf 1148555360443547838)) (node (node (lf 7748434236364146507923) (lf 7379517376979811090472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691372703) (lf 10738630676) (lf 106115691372703) (lf 106115691372703)) (lf 8302034753247350751392) (lf 3457353)) (node (node (lf 8191210140627843104910) (lf 8265042170506912530496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15772262603) (lf 8560036937906308562980) (lf 15772262603) (lf 15772262603)) (lf 9150666052579048063144) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 123155906297886) (lf 13356032135) (lf 13356032135)) (node (lf 7315234859) (lf 7231754255613330292744) (lf 7315234859) (lf 7315234859)) (node (lf 132506252353681) (lf 130853829984306) (lf 132506252353681) (lf 132506252353681)) (lf 1990837)) (node (node (lf 43432789811215) (lf 136353133035596) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 91268860657676) (lf 135802505322663) (lf 135802505322663)) (lf 680011) (lf 3293455)) (node (node (lf 954862087250813060) (lf 113261912113206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11953940561512800755716) (lf 127553281785876) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7047258181) (lf 3473751)) (node (node (lf 1008911880453079184) (lf 122604673761288) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912724033677) (lf 11006312484) (lf 114912724033677) (lf 114912724033677)) (lf 16846250155) (lf 136349106503696))) (node (node (node (lf 110510650499205) (lf 109962706092076) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062944631225090188) (lf 738665109437841416) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295802005) (lf 8707800059272789360708) (lf 14295802005) (lf 14295802005)) (lf 16712130743)) (node (node (lf 9346855575561) (lf 8855193846986918133790) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136281) (lf 104463000387596) (lf 66524279136281) (lf 66524279136281)) (lf 1728667) (lf 3227941)) (node (node (lf 13745439023113) (lf 136352864600136) (lf 13745439023113) (lf 13745439023113)) (node (lf 13893165191) (lf 93469226237994) (lf 13893165191) (lf 13893165191)) (lf 7449927719) (lf 3309933)) (node (node (lf 810742502202318980) (lf 14966439950) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 100949364644900102929432590) (lf 7674611237864660615206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057823917) (lf 1245208)))) (node (node (node (node (lf 1409359877) (lf 100065759117336) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 1004396186398179364) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843418185) (lf 855777391849963562) (lf 62127843418185) (lf 62127843418185)) (lf 1144046262788374734)) (node (node (lf 13624254603) (lf 112162266251316) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 8560226073697495678984) (lf 100617462112403) (lf 100617462112403)) (lf 2023623) (lf 17114816755)) (node (node (lf 14026940557) (lf 112161460944936) (lf 14026940557) (lf 14026940557)) (node (lf 173727132581932) (lf 8560226076996030562318) (lf 173727132581932) (lf 173727132581932)) (lf 1827023) (lf 3440961)) (node (node (lf 1302559) (lf 7084369478396991160372) (lf 1302559) (lf 1302559)) (node (lf 119310502109321) (lf 12751994942) (lf 119310502109321) (lf 119310502109321)) (lf 132506789404841) (lf 3383707))) (node (node (node (lf 13221666949) (lf 9150404799263056248856) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 127558314950712) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 130853293113386) (lf 132506252353743) (lf 132506252353743)) (lf 16175177961)) (node (node (lf 112711552835723) (lf 136352327729216) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170917) (lf 882793497290637324) (lf 12148170917) (lf 12148170917)) (lf 14564368585) (lf 3162371)) (node (node (lf 10182981059645083369476) (lf 9371810772940340330536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105565935550622) (lf 91269397528596) (lf 105565935550622) (lf 105565935550622)) (lf 843877) (lf 3440973)) (node (node (lf 106113677910169) (lf 8855355999663247949896) (lf 106113677910169) (lf 106113677910169)) (node (lf 1679437) (lf 7010528450110397169700) (lf 1679437) (lf 1679437)) (lf 9150666052578913616040) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 1376296) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403915789) (lf 7674485120582419595272) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855446076609906966672) (lf 13959299128) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16711852213)) (node (node (lf 113809185431691) (lf 136353267253326) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107986125593821334) (lf 8560054939110678544396) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1007643) (lf 3178773)) (node (node (lf 3691241495) (lf 136351656640566) (lf 3691241495) (lf 3691241495)) (node (lf 117111747289221) (lf 801730904363253796) (lf 117111747289221) (lf 117111747289221)) (lf 6778560549) (lf 3375457)) (node (node (lf 29140078370853) (lf 950357387305697292) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306960629901) (lf 104464611000356) (lf 130306960629901) (lf 130306960629901)) (lf 62129722662989) (lf 7600959357463881646096))) (node (node (node (lf 110511187435657) (lf 131952938975276) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953428113) (lf 747672308692598792) (lf 12953428113) (lf 12953428113)) (node (lf 729111) (lf 8781695128555888640080) (lf 729111) (lf 729111)) (lf 17114783927)) (node (node (lf 10035389073414974177288) (lf 100066161770526) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638497305) (lf 8707800028486463782924) (lf 31339638497305) (lf 31339638497305)) (lf 9224371956932425629850) (lf 3211559)) (node (node (lf 88520954929301) (lf 131955086458956) (lf 88520954929301) (lf 88520954929301)) (node (lf 40136939708425) (lf 1044928582776586282) (lf 40136939708425) (lf 40136939708425)) (lf 15638257831) (lf 3441009)) (node (node (lf 1026919682631049348) (lf 116009483894820) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8191291231262545068174) (lf 97867675353126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 15906676941) (lf 112160387203096))))) (node (node (node (node (node (lf 90119) (lf 136349643374616) (lf 90119) (lf 90119)) (node (lf 127004935774343) (lf 116011228725310) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535523156041) (lf 104464745218086) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574799)) (node (node (lf 7379454313395251101828) (lf 1572928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174620817) (lf 7674611221371986198536) (lf 16174620817) (lf 16174620817)) (node (lf 103367511432038938879508502) (lf 129757942218856) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1693419988264484920)) (node (node (lf 88520417992845) (lf 139648580960286) (lf 88520417992845) (lf 88520417992845)) (node (lf 66524816023577) (lf 127552744914956) (lf 66524816023577) (lf 66524816023577)) (lf 15101305045) (lf 3162411)) (node (node (lf 119307817394313) (lf 139651802185806) (lf 119307817394313) (lf 119307817394313)) (node (lf 99135754527527676485877828) (lf 855781796473192498) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15503777959) (lf 3375481))) (node (node (node (lf 4630618117) (lf 116558433779736) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 14161313828) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 8560145027595900534826) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913489)) (node (node (lf 13624500363) (lf 112162400469046) (lf 13624500363) (lf 13624500363)) (node (lf 133052988022930) (lf 129751499767816) (lf 133052988022930) (lf 133052988022930)) (lf 6510288981) (lf 2089087)) (node (node (lf 7674566190327676371080) (lf 139649252048936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35738356211743) (lf 738678309751390228) (lf 35738356211743) (lf 35738356211743)) (lf 12986944728738600517712) (lf 3178821)) (node (node (lf 105014166282395) (lf 8855337974269622157364) (lf 105014166282395) (lf 105014166282395)) (node (lf 8560226109437932765320) (lf 1062977066146562152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835899561) (lf 3539327))) (node (node (node (lf 9597689991) (lf 92369580261406) (lf 9597689991) (lf 9597689991)) (node (lf 128654404575370) (lf 14161526846) (lf 128654404575370) (lf 128654404575370)) (node (lf 114912724066449) (lf 8560145031993947045938) (lf 114912724066449) (lf 114912724066449)) (lf 2056435)) (node (node (lf 774698310208405636) (lf 131954818023496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772796967) (lf 10738565132) (lf 31339772796967) (lf 31339772796967)) (lf 15101272217) (lf 3178761)) (node (node (lf 117108257235077) (lf 100067638165556) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581121) (lf 936830091722686484) (lf 1581121) (lf 1581121)) (lf 1925349) (lf 3457359)) (node (node (lf 106113677861009) (lf 8855365009061525962828) (lf 106113677861009) (lf 106113677861009)) (node (lf 100344237589254090412032012) (lf 8707664933691781955620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040960235) (lf 92368640737296))) (node (node (node (lf 79791760605869320014209030) (lf 116559507521576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 765699906710355976) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990867) (lf 8560172060188781084734) (lf 1990867) (lf 1990867)) (lf 2023543)) (node (node (lf 113810124955783) (lf 136355548954736) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772813337) (lf 8707664920497642422284) (lf 31339772813337) (lf 31339772813337)) (lf 2056413) (lf 3490073)) (node (node (lf 10671546515) (lf 131954281152576) (lf 10671546515) (lf 10671546515)) (node (lf 1026937276964839556) (lf 1062939682751217700) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1941733) (lf 3514795)) (node (node (lf 10773348927599370608644) (lf 116009215311886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8707854107422429315212) (lf 114360215797796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13429720636300764741676) (lf 8855355968876922372112)))) (node (node (node (node (lf 1204357) (lf 7379409281792660979736) (lf 1204357) (lf 1204357)) (node (lf 126455112851590) (lf 122609506451536) (lf 126455112851590) (lf 126455112851590)) (node (lf 53331750412361) (lf 129753513033766) (lf 53331750412361) (lf 53331750412361)) (lf 132507192058063)) (node (node (lf 1138699) (lf 1736788) (lf 1138699) (lf 1138699)) (node (lf 131952939434128) (lf 9127264264) (lf 131952939434128) (lf 131952939434128)) (lf 2023641) (lf 16712016089)) (node (node (lf 114908697059465) (lf 8855337962174994251806) (lf 114908697059465) (lf 114908697059465)) (node (lf 516139) (lf 738678309348737038) (lf 516139) (lf 516139)) (lf 1810645) (lf 3162419)) (node (node (lf 972861642219094152) (lf 139652204838996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 114912455614661) (lf 127554087092280) (lf 114912455614661) (lf 114912455614661)) (lf 66528037642281) (lf 3473785))) (node (node (node (lf 10000343173) (lf 139648178307096) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 1062965521945559082) (lf 15637749927) (lf 15637749927)) (node (lf 114912858317001) (lf 107763548586026) (lf 114912858317001) (lf 114912858317001)) (lf 1657386792662138960)) (node (node (lf 9887652990688889487364) (lf 139650191573046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638579221) (lf 7674512144379207122956) (lf 31339638579221) (lf 31339638579221)) (lf 6510288969) (lf 14093884494345342271550)) (node (node (lf 12013707411) (lf 8855247895680004816936) (lf 12013707411) (lf 12013707411)) (node (lf 8523341879) (lf 855771900063236116) (lf 8523341879) (lf 8523341879)) (lf 123709890896033) (lf 3342661)) (node (node (lf 105014031999119) (lf 9150449851752004452406) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663051) (lf 15973220462) (lf 1663051) (lf 1663051)) (lf 132506789159081) (lf 92368640737296))) (node (node (node (lf 10134610055) (lf 112160789856286) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 5460866824533992112136) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 114361155321906) (lf 132506252353737) (lf 132506252353737)) (lf 16846315699)) (node (node (lf 918828891447050372) (lf 116561923440716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 7674584201973245181964) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 761931) (lf 3178765)) (node (node (lf 954846693886673028) (lf 105565330604086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953567392) (lf 107762072190996) (lf 12953567392) (lf 12953567392)) (lf 133056612319460) (lf 3473749)) (node (node (lf 864779649745617040) (lf 116009215262728) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 130305886871693) (lf 1044925280483213348) (lf 130305886871693) (lf 130305886871693)) (lf 16846282987) (lf 116557896908816))) (node (node (node (lf 110511187370119) (lf 1409068) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218149) (lf 1071944681372106760) (lf 15906218149) (lf 15906218149)) (node (lf 102762089264516544363790356) (lf 127556100358206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130803)) (node (node (lf 927828394321764486) (lf 6715371534432717832222) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524816023607) (lf 9395699724) (lf 66524816023607) (lf 66524816023607)) (lf 1826971) (lf 3473695)) (node (node (lf 12282159239) (lf 113263120072776) (lf 12282159239) (lf 12282159239)) (node (lf 15503794375) (lf 1062940782262845478) (lf 15503794375) (lf 15503794375)) (lf 1876133) (lf 3342697)) (node (node (lf 125906229469349) (lf 936826793389326350) (lf 125906229469349) (lf 125906229469349)) (node (lf 100949364644900102929465414) (lf 130852890460196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906726093) (lf 86871619387416)))) (node (node (node (node (lf 80273610948740) (lf 7084306412609045069848) (lf 80273610948740) (lf 80273610948740)) (node (lf 22542605918217) (lf 1728672) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412305) (lf 8560090984400371990570) (lf 53331750412305) (lf 53331750412305)) (lf 9372026984762366017742)) (node (node (lf 9597722763) (lf 2080894) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 104462731952136) (lf 1466419) (lf 1466419)) (lf 1728663) (lf 2089211)) (node (node (lf 9731940489) (lf 98967321215016) (lf 9731940489) (lf 9731940489)) (node (lf 532525) (lf 7674701296663068655630) (lf 532525) (lf 532525)) (lf 1040479) (lf 3244349)) (node (node (lf 10671579283) (lf 136355548954736) (lf 10671579283) (lf 10671579283)) (node (lf 128107132035269) (lf 1044939577892864062) (lf 128107132035269) (lf 128107132035269)) (lf 108807751456828358694338600) (lf 3219847))) (node (node (node (lf 11074117765) (lf 9150395792063801491480) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 14966669354) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085573321) (lf 8707908131370195288106) (lf 123709085573321) (lf 123709085573321)) (lf 16175194349)) (node (node (lf 9887797121270329483268) (lf 116561118134336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825639445) (lf 765699906978791436) (lf 3825639445) (lf 3825639445)) (lf 5973286937) (lf 1148555359906676926)) (node (node (lf 1220629) (lf 8855256902879259574312) (lf 1220629) (lf 1220629)) (node (lf 140200686117047) (lf 738671706507608084) (lf 140200686117047) (lf 140200686117047)) (lf 1013431976714764448) (lf 3539273)) (node (node (lf 8191210140627843072142) (lf 8265060184905422045248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13758980235) (lf 8781397866791225835556) (lf 13758980235) (lf 13758980235)) (lf 8855486620552901755048) (lf 109960827043856))) (node (node (node (lf 7305658333200028598407) (lf 131951999451166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 7674476113383164837896) (lf 59926403964941) (lf 59926403964941)) (node (lf 8855446076609906966728) (lf 936853181466918968) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2040037)) (node (node (lf 81605370651179753903570950) (lf 139651667968076) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 855784546461073558) (lf 6567806579146423091212) (lf 855784546461073558) (lf 855784546461073558)) (lf 1007699) (lf 3375377)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (node (lf 117111747322053) (lf 129752305074196) (lf 117111747322053) (lf 117111747322053)) (lf 7047258149) (lf 3490135)) (node (node (lf 8265006124671624741008) (lf 1044957718224109576) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 130306155323533) (lf 7674701308757696561188) (lf 130306155323533) (lf 130306155323533)) (lf 15772246187) (lf 139647641436176))) (node (node (node (lf 92919001325701) (lf 112161729380396) (lf 92919001325701) (lf 92919001325701)) (node (lf 12953428137) (lf 8560027915313891016712) (lf 12953428137) (lf 12953428137)) (node (lf 8117540287063797563540) (lf 114362363281476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114783987)) (node (node (lf 44531361898509) (lf 9150341752166807830558) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953542185) (lf 7674728317161321299980) (lf 35737953542185) (lf 35737953542185)) (lf 2056395) (lf 3309861)) (node (node (lf 31337759285257) (lf 139651399532616) (lf 31337759285257) (lf 31337759285257)) (node (lf 15503777927) (lf 855777398426681386) (lf 15503777927) (lf 15503777927)) (lf 16040927463) (lf 3342701)) (node (node (lf 1026919682631073957) (lf 116009215361044) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912858267791) (lf 93469628776486) (lf 114912858267791) (lf 114912858267791)) (lf 16175177933) (lf 98966247473176)))) (node (node (node (node (lf 2483101701) (lf 105563317338136) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 122606552809508) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388905489) (lf 936842186350592042) (lf 44535388905489) (lf 44535388905489)) (lf 1144046262788341966)) (node (node (lf 10403045515) (lf 123157382692916) (lf 10403045515) (lf 10403045515)) (node (lf 133602945179827) (lf 8707800026287440527368) (lf 133602945179827) (lf 133602945179827)) (lf 1630359) (lf 17114816747)) (node (node (lf 10805715081) (lf 113260972589096) (lf 10805715081) (lf 10805715081)) (node (lf 1564735) (lf 114358739402766) (lf 1564735) (lf 1564735)) (lf 2089183) (lf 3473729)) (node (node (lf 10551960982613777399830) (lf 8264961099116549947444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595131529) (lf 1062957274937262148) (lf 128106595131529) (lf 128106595131529)) (lf 136904835915977) (lf 3408255))) (node (node (node (lf 13221798021) (lf 9150449835259330035736) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966025822218) (lf 1728568) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 123709085573265) (lf 1044932977064607794) (lf 123709085573265) (lf 123709085573265)) (lf 16175177937)) (node (node (lf 95117487743109) (lf 139650862661696) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170901) (lf 936836692819181580) (lf 12148170901) (lf 12148170901)) (lf 16711885013) (lf 3187075)) (node (node (lf 99516071190675) (lf 8265042157312772997160) (lf 99516071190675) (lf 99516071190675)) (node (lf 139650863194294) (lf 93468420816916) (lf 139650863194294) (lf 139650863194294)) (lf 876645) (lf 3457357)) (node (node (lf 123705863954585) (lf 8265069196502723313736) (lf 123705863954585) (lf 123705863954585)) (node (lf 59928820162629) (lf 7674611236765148987428) (lf 59928820162629) (lf 59928820162629)) (lf 1925227) (lf 131951059927056))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315234829) (lf 7231790284410349322248) (lf 7315234829) (lf 7315234829)) (node (lf 8855446076609906933904) (lf 15570108472) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1876181)) (node (node (lf 87420906365063) (lf 139651802185806) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974220062870) (lf 8707628891700623392780) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 104576584825608356753915930) (lf 3227925)) (node (node (lf 10268893331) (lf 139650191573046) (lf 10268893331) (lf 10268893331)) (node (lf 1026937276964864197) (lf 90170691354660) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15906709733) (lf 3408225)) (node (node (lf 10773132750418941878276) (lf 1004407179904008204) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8707854109071898132676) (lf 7674728330355460833316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129722466349) (lf 8265042144118633463824))) (node (node (node (lf 110512261177481) (lf 136350985551916) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174817453) (lf 8560036922513145774088) (lf 16174817453) (lf 16174817453)) (node (lf 778263) (lf 127557308317776) (lf 778263) (lf 778263)) (lf 16577781943)) (node (node (lf 1225023080250851340) (lf 105563719991326) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 66524279119913) (lf 8781587004781436207116) (lf 66524279119913) (lf 66524279119913)) (lf 1810525) (lf 3227943)) (node (node (lf 88520954929289) (lf 139651667968076) (lf 88520954929289) (lf 88520954929289)) (node (lf 57729796874309) (lf 1062942981286101034) (lf 57729796874309) (lf 57729796874309)) (lf 16577847527) (lf 3457393)) (node (node (lf 1324114368224616454) (lf 122606553661476) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 8781650092566125297806) (lf 936839987327336486) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15906676909) (lf 113259898847256))))) (node (node (node (node (node (lf 1161938600137375748) (lf 139648178307096) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005875298439) (lf 122608298491966) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750412365) (lf 8560226090190170095654) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735787)) (node (node (lf 7379454317793297612932) (lf 1638472) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174817425) (lf 93467615510536) (lf 16174817425) (lf 16174817425)) (node (lf 1777875) (lf 130857722298476) (lf 1777875) (lf 1777875)) (lf 1693419988264353848)) (node (node (lf 9731956877) (lf 7084369466302363254814) (lf 9731956877) (lf 9731956877)) (node (lf 66524279021593) (lf 129751768203276) (lf 66524279021593) (lf 66524279021593)) (lf 15101305037) (lf 3195179)) (node (node (lf 720660063086346376) (lf 123159530176596) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 99135164195684672269221896) (lf 1062947379332612146) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9076870068535266164902) (lf 3408249))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786378424328) (lf 14966620196) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 53331750363153) (lf 8707718980185845383210) (lf 53331750363153) (lf 53331750363153)) (lf 62129722695761)) (node (node (lf 7453250302387237781643) (lf 116560447045686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133053122240658) (lf 130851011411976) (lf 133053122240658) (lf 133053122240658)) (lf 5973385289) (lf 14093884496544902529118)) (node (node (lf 3422724115) (lf 6715425583125804515368) (lf 3422724115) (lf 3422724115)) (node (lf 69823350956087) (lf 765699907515662356) (lf 69823350956087) (lf 69823350956087)) (lf 1585320401457348696) (lf 3195205)) (node (node (lf 88521357582479) (lf 9150485879449511854132) (lf 88521357582479) (lf 88521357582479)) (node (lf 8560262138234951729288) (lf 1071984265401319528) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108474212521) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 94568603549726) (lf 10134560903) (lf 10134560903)) (node (lf 15704875146) (lf 14966833214) (lf 15704875146) (lf 15704875146)) (node (lf 132506252353741) (lf 8707718984583891894322) (lf 132506252353741) (lf 132506252353741)) (lf 1990835)) (node (node (lf 918813498284261508) (lf 136352864600136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638441930791) (lf 6272631652368769122316) (lf 34638441930791) (lf 34638441930791)) (lf 16711885001) (lf 3211529)) (node (node (lf 117110136316053) (lf 113261777895476) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592313) (lf 1044916484390191124) (lf 4362592313) (lf 4362592313)) (lf 1925351) (lf 3375445)) (node (node (lf 123705863905425) (lf 8855446073854818779212) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912724082885) (lf 8781451909986754379812) (lf 114912724082885) (lf 114912724082885)) (lf 16846266603) (lf 100065222246416))) (node (node (node (lf 79791760605869320014209028) (lf 131952670539816) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130303739125925) (lf 855771899257929736) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 107764890763326) (lf 1728659) (lf 1728659)) (lf 8523817079)) (node (node (lf 711647915559436422) (lf 139654083887216) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 66524279136309) (lf 97865930522636) (lf 66524279136309) (lf 66524279136309)) (lf 1810587) (lf 3522841)) (node (node (lf 12282159251) (lf 136352327729216) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 1071946882005975076) (lf 1630279) (lf 1630279)) (lf 15906676933) (lf 3539297)) (node (node (lf 99517413531813) (lf 1004392886386851854) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898083468) (lf 8781695104366632828964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13429734148748914294828) (lf 8265069165716397735952)))) (node (node (node (node (lf 1138823) (lf 92369177608216) (lf 1138823) (lf 1138823)) (node (lf 126456052375686) (lf 127557510103144) (lf 126456052375686) (lf 126456052375686)) (node (lf 62127843434569) (lf 801734195918815274) (lf 62127843434569) (lf 62127843434569)) (lf 140203907735759)) (node (node (lf 1006739467) (lf 1835104) (lf 1006739467) (lf 1006739467)) (node (lf 131954281644176) (lf 7231979435594699227144) (lf 131954281644176) (lf 131954281644176)) (lf 1777815) (lf 136905708339416)) (node (node (lf 10805715087) (lf 9150485867354883948574) (lf 10805715087) (lf 10805715087)) (node (lf 417835) (lf 855771899660582926) (lf 417835) (lf 417835)) (lf 1810637) (lf 3359031)) (node (node (lf 972865490711134344) (lf 131956428636256) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 128106595147973) (lf 129753110380600) (lf 128106595147973) (lf 128106595147973)) (lf 62129453998121) (lf 3506553))) (node (node (node (lf 11074084997) (lf 6715425574329711493144) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 1062972119015325738) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085573325) (lf 8560226092389193351210) (lf 123709085573325) (lf 123709085573325)) (lf 1657386792527921232)) (node (node (lf 9887797105876965343236) (lf 109964048269376) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187621) (lf 81373255860236) (lf 3557187621) (lf 3557187621)) (lf 8120967257) (lf 140204310388927)) (node (node (lf 12013723795) (lf 9150395800859894513704) (lf 12013723795) (lf 12013723795)) (node (lf 8523341855) (lf 1044923084413141012) (lf 8523341855) (lf 8523341855)) (lf 123709622460577) (lf 3408201)) (node (node (lf 8191075032088930599054) (lf 9371810780636921724982) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302231115) (lf 747687701855387684) (lf 5302231115) (lf 5302231115)) (lf 136904835670185) (lf 1179664))) (node (node (node (lf 11208351879) (lf 113260301500446) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 720652915320127496) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085524113) (lf 127555295051826) (lf 123709085524113) (lf 123709085524113)) (lf 2040051)) (node (node (lf 918828891648401540) (lf 123158993305676) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015642841255) (lf 8707601870102859120652) (lf 105015642841255) (lf 105015642841255)) (lf 1007709) (lf 3244301)) (node (node (lf 954862087250813074) (lf 109963377180726) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1613893) (lf 114359142055956) (lf 1613893) (lf 1613893)) (lf 1876069) (lf 3359063)) (node (node (lf 1008894837821472912) (lf 1004392885984198664) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 121510062301381) (lf 1062939679261130788) (lf 121510062301381) (lf 121510062301381)) (lf 16040943819) (lf 123154966773776))) (node (node (node (lf 110512261111943) (lf 98967589650476) (lf 110512261111943) (lf 110512261111943)) (node (lf 15906218125) (lf 10738532360) (lf 15906218125) (lf 15906218125)) (node (lf 12544200349672429731860) (lf 129755123646526) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 17114800375)) (node (node (lf 927828394254614662) (lf 7084306415907579953182) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772715033) (lf 7674701295563557027852) (lf 31339772715033) (lf 31339772715033)) (lf 1728715) (lf 3490079)) (node (node (lf 6715326495144419672198) (lf 123158724870216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13490512007) (lf 11141382182) (lf 13490512007) (lf 13490512007)) (lf 15369543845) (lf 3178861)) (node (node (lf 99517413499013) (lf 1062972117136277518) (lf 99517413499013) (lf 99517413499013)) (node (lf 100948774286038799349235726) (lf 6567806593440074252326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906726061) (lf 92369177608216)))) (node (node (node (node (lf 1089541) (lf 9150341748868272947224) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 1826976) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434513) (lf 8707664936990316838954) (lf 62127843434513) (lf 62127843434513)) (lf 1144046262788374758)) (node (node (lf 10403029131) (lf 100067638165556) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 8707745983091911983112) (lf 3691421747) (lf 3691421747)) (lf 2023647) (lf 2056435)) (node (node (lf 10805715085) (lf 100066832859176) (lf 10805715085) (lf 10805715085)) (node (lf 434221) (lf 104463134605326) (lf 434221) (lf 434221)) (lf 778271) (lf 3350935)) (node (node (lf 10671579275) (lf 139654083887216) (lf 10671579275) (lf 10671579275)) (node (lf 114912455598217) (lf 1062953976402378814) (lf 114912455598217) (lf 114912455598217)) (lf 136905372803303) (lf 3416479))) (node (node (node (lf 13221601413) (lf 7084369463003828371480) (lf 13221601413) (lf 13221601413)) (node (lf 15637749897) (lf 950367285460631602) (lf 15637749897) (lf 15637749897)) (node (lf 132505178595529) (lf 127554758180906) (lf 132505178595529) (lf 132505178595529)) (lf 16175194345)) (node (node (lf 95117487743115) (lf 123158187999296) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 87970325921804) (lf 31339638464533) (lf 31339638464533)) (lf 8120901657) (lf 1148553160883421374)) (node (node (lf 46732801155093) (lf 9150404808059149271080) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200686117023) (lf 90169885884436) (lf 140200686117023) (lf 140200686117023)) (lf 1013431976714698912) (lf 3375437)) (node (node (lf 8191210140077751713934) (lf 7600977402648716738632) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772278987) (lf 91270471270436) (lf 15772278987) (lf 15772278987)) (lf 9150634525732254580904) (lf 112159850332176))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (node (lf 3020201997) (lf 76974940848136) (lf 3020201997) (lf 3020201997)) (node (lf 8265082710607389065360) (lf 12751192120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2040021)) (node (node (lf 9961593089371192508422) (lf 116562057658446) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1107989974220161190) (lf 7010528436916257636364) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1007691) (lf 3457297)) (node (node (lf 2080579607) (lf 123157516910646) (lf 2080579607) (lf 2080579607)) (node (lf 125907840344261) (lf 130851816718356) (lf 125907840344261) (lf 125907840344261)) (lf 7315693637) (lf 3391835)) (node (node (lf 1008911880453030032) (lf 14161084424) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 121509793800333) (lf 8560145024297365651492) (lf 121509793800333) (lf 121509793800333)) (lf 9224444023324234301610) (lf 8265006115321614434320))) (node (node (node (lf 110511187370117) (lf 116559775957036) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611218065) (lf 8781388844198808289288) (lf 11611218065) (lf 11611218065)) (node (lf 729159) (lf 129755526299716) (lf 729159) (lf 729159)) (lf 16577880247)) (node (node (lf 44531361898505) (lf 9371702681051725103134) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542169) (lf 107761535320076) (lf 35737953542169) (lf 35737953542169)) (lf 1663131) (lf 3326245)) (node (node (lf 10330573028832560988180) (lf 113263388508236) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1035941177416278150) (lf 882798996190953514) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577798375) (lf 3285391)) (node (node (lf 1026915284316102788) (lf 14161182740) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 131405666967695) (lf 801731996895559718) (lf 131405666967695) (lf 131405666967695)) (lf 16175177901) (lf 105563317338136)))) (node (node (node (node (lf 4630585349) (lf 109961363914776) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 1044957720103157796) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192781) (lf 1044928579018096682) (lf 62128917192781) (lf 62128917192781)) (lf 1974385)) (node (node (lf 11476787339) (lf 131953475846196) (lf 11476787339) (lf 11476787339)) (node (lf 133602810945683) (lf 114358336749576) (lf 133602810945683) (lf 133602810945683)) (lf 2023575) (lf 2056429)) (node (node (lf 114909770817673) (lf 123156577386536) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362592311) (lf 8781695092272004923406) (lf 4362592311) (lf 4362592311)) (lf 1826975) (lf 3506497)) (node (node (lf 10551960982613777399822) (lf 8855256909476329340980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668906121) (lf 13154648132) (lf 128107668906121) (lf 128107668906121)) (lf 136904835915945) (lf 3441023))) (node (node (node (lf 1006706695) (lf 8265096191712208519192) (lf 1006706695) (lf 1006706695)) (node (lf 11544125578) (lf 936853181668393022) (lf 11544125578) (lf 11544125578)) (node (lf 132505178595473) (lf 1071954575231483954) (lf 132505178595473) (lf 132505178595473)) (lf 16175145169)) (node (node (lf 112709673787525) (lf 113263120072776) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148056213) (lf 1044923083876270092) (lf 12148056213) (lf 12148056213)) (lf 14564368537) (lf 3252619)) (node (node (lf 117108257235091) (lf 105564659515436) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019871287656606) (lf 801722101290909716) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 876647) (lf 3359055)) (node (node (lf 106113677910161) (lf 8855365006862502707272) (lf 106113677910161) (lf 106113677910161)) (node (lf 59928820162573) (lf 8707628904894762926116) (lf 59928820162573) (lf 59928820162573)) (lf 7449976939) (lf 136349106503696))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234469) (lf 8707529810309797806088) (lf 11611234469) (lf 11611234469)) (node (lf 8855446076609772716176) (lf 15838576696) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1876149)) (node (node (lf 113809185431687) (lf 136353669906516) (lf 113809185431687) (lf 113809185431687)) (node (lf 9076653868811560468630) (lf 93467883945996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827037) (lf 3375385)) (node (node (lf 10671562903) (lf 112163071557696) (lf 10671562903) (lf 10671562903)) (node (lf 954875284611965060) (lf 855774099891798052) (lf 954875284611965060) (lf 954875284611965060)) (lf 1908965) (lf 3440993)) (node (node (lf 10773348927599370633253) (lf 1071979316256817164) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 8117504253868195217548) (lf 107763145932836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13429734148749317144620) (lf 8855337954478412857360))) (node (node (node (lf 110512261243017) (lf 139649520484396) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174653585) (lf 8781397851398063046664) (lf 16174653585) (lf 16174653585)) (node (lf 974919) (lf 129756331606096) (lf 974919) (lf 974919)) (lf 9372063017957968363702)) (node (node (lf 1225023080250851336) (lf 113260301500446) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 66524279119897) (lf 114358605185036) (lf 66524279119897) (lf 66524279119897)) (lf 6510321749) (lf 3260711)) (node (node (lf 88520954912905) (lf 123159127523406) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535120437257) (lf 1071950180540858410) (lf 44535120437257) (lf 44535120437257)) (lf 16040911047) (lf 3482023)) (node (node (lf 10847144912192706764806) (lf 116009618112550) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8781650092566125265038) (lf 1044926379994841126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 15906480301) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p21340 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8a53bcaa114ee085c53f473f8f361cfa6dbc02b018936d62848db38a3206f426285349a7f118c69f4db18b2212cc02e836908220e223bec77f0ef936be2c686889b5b147433786b29b53057c28f81b9035e063c0c580d91b5136ae28786a29b5304f40344cab886e32aa377c32f0293145437741418292050400a4da780b636962c5838885af0ec427d42d585aa127c16b46ef8dde06726d1c67b1b1936860b18d9f897e062a6c6c51d1b19351e0ce8d47069136761fb80ea9b3701ec65c406980e201a400a4d9988c20d44235470f8f361c3a6cbcd630f0936561b4874f8f361d3c2424d938cea19e42a64d699ad20d226afc4db1abd364628c844d098214c25aec2af16b91c8639187209b1f1e843a2c77f0e89363634a86b29b17114c29b4d898966162c3444d87815203f2291c4ad084a148a6c2c57b0b69360e64480149b0310fc1ff4d7f88fe0e226b9c56303e91d8e38c871f0f361d9437487631ae606726bec13d00291b8e3c586e28cdb19c4336854c9af71c6438f879b0eca1ba43b1819d09a2149a6a2cd450f3135be6b786e88d3b0fdc30c469b8d3a1a6c2a64d7981c20fea6bbc43307620f7a6bac3ad07c918c63b28762811717143188d2e81130224004808a9ae711ec2934d718c0e182c2a642e58996062a166c2e50599355e28a8d569adf1e6c3ad4d6d8a3e0ccc0b581b09aaf149c3ad879b0dd21e646ab4d4f8996353a6b5c19701b206ba388c7230e2135a63b187650e3d359e26385a90d1d35963ad8d638f361e626b0c50f0bea1a8a6afc5150cd60cc43544d558a3235526aec36b0751356e28b8321032606723a4c7490e5f1e5c3974d538996354a3a5c78b0e9511be23084a508de356665b8c908dc31d243cb86e09aaf067424186a89aab130c6a54d538376057c0c54d518aea1ac26a7c1630315353632786550a99352e28485349a931d8c3b2878e9a8f1ba46a2c79b0e31334e28c8cd29a87065c0d84d418052078269fc50b06aa11d237cc0610df21e4c3624d3d8b0a160c2504d3b8ba2185a69cc67b0d6534de2a58131054934d62a38d3380920832372c78f0eca1b92698c55f0b6534be2ae860084d3041c06242458b96026413482449a5b028c27d47158aea08e2067c2870197032c00580ce8de71c543794d2b898e1282694c5cb0481349e24f818c9a4b18ec2ae857b045a16ca691c5c504e5346e2e18d1e8e0f15ec1168ce88a77010c38381fd0a7614fc0ef8d1b1a3d1c1e37c86fb0f261e54378870703be14f468f452f891612342974d21825a0af46734d1f812608f268ec09f0485346e38286f08e571d643954d1999f61bc21edc3cd07b613ea68bc36d07513456019814a9a2715c42ca4d118b821792687c261048934361b78014816702440594d0b8a8e152c1078011054d34260078013041e15241534cbf897612823c1c03b197d1c2638486bf19a11aee2a58616800f1aec00347158f061c52683c5d309f534163c187708e1b0f641b246dd8dba1e0c36746e78f261c32361c1790d861b9a681c4f507c5340602984a099ff15d42da4cfd8aea16ca35ec5c10d7933a6027820c8d7b02441e086bc8eeb00440a846bd8bc21dbc35e8ce88d831b043ba4cfb8f261be237ec03d0ade07e235fc6bf0df9171e2e385c909f533e62a68015040e153400a867d02da0b7267bc56d0c8e07ec00682a299eb1bec3ca870699db08a467a81f70a8615146764cf58012002c1068547048533ce2e5824299e300f42b7836099df00f42b783628e0b1e4c3824ced841a003c12143e7891e0b721f0c3e709c60f82675c3b507c533a6382823c99cf191c1524ce5807a15bc0fb4ce38ee233863c186f299bf156401381e499bb1754052824499b715b432382a5001a07ea66cc5d10485334e28284b90a65334602181fc81db1e6c37440eb81d6003c07647df8c8e0aec33147db8fb6334c668841b080a1fa23edccd919a21f7c20487da99b333644dd840b137d33662118417136d204e18182ed060a204a66bc2f1060e20da66ac34718d5334e214841d08222712668c7e10fca103c3ec4ccf808215c40fe4ccd814a13ea050c09d014213ea487c6670d1224361a487890f161c6a297c5190a5e1ac427a83f88b7716ec478890f0b1a2432488c78d0e671dfc39948f38a32130422785328b7716ec47a858b11e516ee2c78591122116e62dd85430b71332e28c846309721282664c519085e0ec41fd4cab8a3632aa1ccc09904c203121c7c399071e1282663c5d10c313316357861a9987174c12146158b9e1852660cc9f036e0eae0cb8014874b0eac24583a4997f11cc65ec56b06c9173e2e785cd09f532ee264818c997313240c74cb78eba32d63cb87489967065c05343c5875e0f12658c3b9080132be0a3818c88fb120c23e86a8995b146c1b583b1085a0fea655c36b07fd32a628c84410a0e14c2653c3b107b918762e882468c3718742a3861a994b19ec1a04ca38996063a650c51703261a4c0cf86ef8d52064637787650f45061e0c8848f030d327e0b28195036d327630880e89937157c2d84c998bda17ec2a64c97862a21e264ac5ef0bfa1532649c4b705e61a1a192c3251919324628884a509fe149a647cc91191e26b417289a2992320f441d82e11069323e17b82eb134132360ad819c9917144421584b10a55322604b809b09f5) (q (ReplayFast.packedGroup 6 0x3b2e03f8ec982c632e2763ceb50741378635986b50cea3782725cde30a12111c2fa8e4b1ac13b162fa8ca69d8716445514ec18ce6359a0a9c7990eb5053e0a9800d029d3afe00580828787129c1e14eaf8a12130c7574ebd806a03123a7c37b0e9d3aee27185309d73191c3314eb7991a1d6a75ac03106c903fe3b386d901fd3ace27f85249d6335bc6484eaf8d2a19bc358868f0d46195432785751d4d3ab61d883e49aaf064c19786931aad3aae01a81fa8b4f16842d3854c9d5315943314ea78b8a153272fc1931cbd3a9639686f69d47184c308854c9d43159c1b04e93832e038c0d7437786ee128270bc15b1c2d05566f58751071205547494e9f8ad60d7274ec16101093a6e2fa85f106c13a6604a80c49d2f0b9c3434e9589360ea2749c057031d3a460b1818e9d1f0dac1fc4e8d8ea637ac1c24dc58be237121afc03706bd3a2e24f818a9d1313dc1f14e87806e3a162b583629d070da46574e818b561a3a711c4ff094a10641a88e229cff0d8c2b383e29cfb013c1074dd38b22374a653c431194d39ee337868e9cf31a5473bc66f0d6139d603c818e9ce7122c24e818c8b4b16942a64e7187621002737c4cb031939b62b783649cd71d143b04e6982be063a733c407195d39961b5845a9cc717143004e47897614342fa84431a7e0d547234e618c061a9a72fc32f1be51d5628a81590cd61d543d186a69b1f0fb46c786a6819302540644e5d890205e272dc4f507c93966101867d0b0d385e0c98e169c9f199c7274e578022052a376c7450dd939566f784fa9ca70f540644e519c9a0e9a727c6050d4d393624d868e9c9713d41f18e4987ba00dc1b14e4787ba0f841da8e4580660312721cc9907660f72720c4d70d4d357e26d86a8991b03b46b18d5f19191e4e25c87929c7f1534304c3b70c120fe271ec6670d4d1b9671586e51ba138ee009814a9c73027c66c4e379c561b946494e358056032400780829c6717643154e318d2638be33386a89ba30bcc6e84e2d86d60fea715c15905e605e2714c4c30a711e2e0b6878a9c4f130c2984cb7996e11aa701c07d1c0538966b285269c07131c2d78e028e7b11b465a875d0a4d0f0e1a8846d07861cf43a64e2388da32d43ae85248e93140c1a8874908d9388609581ae9c3f059400a4e1d896214aa70dc56b06c138661d883f89c2f1a4c195814889b313641f74dfd82ca04ca6c0c581041d35ee34a86b49a8315841b04385870a1a0a682c58b0715335e01e856f03f50e1623f8384999f1a543584cc19bfa1ac2657c3af07d932861d883fa8dc31b8423647978c0a0fb23cac02d006211d2025c04b09411e4e28285308f17059c00a4789897e34123bfc5111af51d8e28887628eef147c660446f89fe11ba35ec2550d791db61978ca08ecb146c6c047598ab635023abc30319ad1c8e10e8cce8a2f12fc657419f8a2e067a295c5110a550fbe28983ee88d7118423545298a2214a2354c5150d51068628b81a08d57145435546a78a2a1a9a1f9c51307e50fb628983ec87e3144c1f847038e461c0a3aac7650ea91c9e3ca87268e7b1dfc39e46d78efe1b5a3a8c78b0ea11d4e3c5878889bb1e5c26e47178e2e1db2396c7170e591b4e3ac86d28d931d6436447138eee1c4a003c793000d1b463c986d089bb1d5c26e44858ea612123a8c75109091d563aa84849c2b199c377c69303261bba709c57103fd148e28885229c23056c0cec5170339149628885249c1f09042a5823f1c1b004c15246ad8a2a1ab2649c66919250c9628b83249aa314746a84dd78996375a6a1c51f1a85352e28e8d4a8fbf15b43ef4cdb8576336a67bc2bb19ed32c628d8cb08267119c09945378a3214da29ac5190a6914ce28c85328a631464298447588c611d21fdc51b07f514e628c853887fb146c1fe43f98a360fe21ffc51b07fd100628d84008d73147435c46b18a3a1ac235ac51d0d69382e0b18ca2836b147c0da41af8a3e06ba0d8c51f036106ce28f81b28d67147435946b78a3a1ada6d6c6951b59368e19a8da299db097c6764ca9898232a264fc51f193d38260ae81889c0f00c404041b78a3e06da702c36d0941380e1b58439075138061d883e29bff1ce400a411f823e02226a8c6791aa137f632e86511ae137162f48d929ad7146c1b584a09a0b062c0c7813f00d11ce628f8d6a8e53341439447319b8a1cc2397c369078a0e1c39787389bf7058c0c647498e920e126fcc0d901ba0052293c5110a4d37de0de818a9beb0ec4283842f07b937ce28b8157033937c6212862c9a8b35141a446e988f61ba26f7c6990d2e15326f6c43307b937ae3c587309bcb17c46f24de9896a05e26f3c6951ac1362e2848d8a9bcb17a42a64de38a1236426f0c65f1ae11e6e34487850f331e6c28a87990d51377e28c8d4a9bbb35243444ddb8d261454196866b0d51355e6ab8dd988f611e40a44dd78ce61a3a6eac1950755362e28c81c11b1535e628f836b087235e26e9c2f11ba319a43444d398a3e0ce469c4dcf817e0052236c46108d9373622981cc9a8f145c6a346e98a2e0d2438c871b0f361e2c3748789033a120c3444dcb8b8a364a6e4c3690711371e3c48dc58f161dea6e1c68f0af212826e0c351070905de0ab81769b7f0c0c5c84c8d8a2e0cc46464dbd844a29e26ddc49d031136e62dc8ba88db31c8c36c4a7f8c7a) (ReplayFast.packedGroup 6 0x368c35184e30cbe15b42de8bc50c9a2b222decd8d0cf2126c34a86b51e660a1c499861886372a240f88d8d0cf219d424d848d0d2a1ad46d68da31b263a8c6b885bd0b8a1744351850d0a12143c33187db0b6621c418d82a7069a004c0068ae1022e2b5449ac935158e094412b8bbe958f2b741258ace926b24d41298259158d2b8614680c704e52b5613d886c926b02a412e827310d90c6e331887105520d1449a8ad515ae2b8c2ac80230636079256ac66310e224d456a8ae9189e0aa456b85510bbe1dc46708ae303be2b841108bf695c72f0c1868bb895c3085c0ef4ad7988e0c3460b45df8aa2189c2ef4ad588b6046c570830d15a924d61248ac9051a045c5c448718fbe0d34438827b022e21b4573825d04a2305a438c28d08b607bc1b283a115e11f6e6c686751b5a1a5435a8d930b8a1a8c28686630a1e14242738d711d462a240f8849b093e12346d182750502116c065887119ee08c411983a90fb621b4571825d189521c61a680cb0ba217145dd8ad70196116c10882a90ba2171415e82a7002632740db81cf031a01fc3ed8871126a2f6412e8257061a2efa5eccafb17af094c56c487197ae30745f98c23058e21c25ebc30d18062f5429d8b14977700441538ad7959221b2544c1f11b1a126c24686950d6a368c56b86070c2217142e88a890d463adc68585090a1e0124140845b045a0ea4578c7db15d3310c1868c1295af36346c986951b1a197435a8da31cfa19e41058eb7050208ac00480110cbe0d346c6849f091a36b47548eff02a2139c0c681b7039d24ce083811b07f507c634a86b51e8a07c443681f10d2a1a8c2878da31b1a1ad479f89330cbe2b5c0658f41061624d256bcf4105022a241878bf0951319e41054933861624cc5448f4b0d2a1ad42e281f11b1a2f146c9855f0ad22b5a544c9331512363434a86b503e21a8c79f865f1e82143c33c86751b5a24d40658ae91ae20a0469881f715ad2ba649a8d8d0cf219d434a86b51b5a00d46b882811a622b5e612824b17ad2a260f886950d6a368c5e28a88926707c434a86b51b463d1c351850f178a24cc0658935151321c4162830f183524d649a8c2704a22bc249ac25304ba2b5a499c6950d6a07c47a38bc51e7e197c6c6849b091a36b46d18281050e2a247a1893317b2094c5dd49338b1233940fb8035005e2ba41d382c5043624d449b858b12652a26489821b043a085c5ed81f7005e2a227a5c1f110d92ba660d825115d13d260bf80809e8f1a5435a8f458b8a3cfc6c6865f1b253d0e12b824b15ae045c5ba4c6b8ad207da0f8c69503e21a8c131830f05292fc61858bf0852b0c2c61441f19e7e363433c86750936123434a86b51b5a1434284850f052a079c0f781f106ca35c47518d3104f6116c1d087db061631aa76bc30f18510a5635082951e7e363434a86b50cbe3b5c6c985d104e600cc1604ed79e7e197c12486950d6a363413a827d04f63b5c1398f418ba2364a76bcda31b1a19e41058dad1a623cfc32f850f0a1a0d9428482a90cea126c24686950d6a0e6406380951d46116c1d087db08b6316c63e8c3317ca302458e82210a75268636c8766933f12bc76b49279342249c2c6899e9e7f368c440829711053cf621785309e7707246ef4f398b8a092431a8600956b15b40fa4ab1956a092c5584ea99b1a1a5435a8dad1d521a8c32e8dca9e673634249848d0d2a36b428e80cb0a1e3ccc7544e459912391279bcac5175609545c0431186222e0276bced70d112f162e8824095cb01d4035801483e708c40f94ac99e6e2b24127824d15c92b265e2825515913cde60b8bb904b62b5279ac01302a13cce6448df901893cc601981509cfb160473e4f2f895e149a660c6950a1a3302766c5ad1d993cb6280841f0a493cae07280e300293ca604a80c69e4f00e401e84749e4b151430c4eb7841e19e42c086b88293056c33484af0662052475b8526998333043514f238ea6324a790c4b90a0a14d226bc4d707d93c7e64a86a28c9b0a84326864b0d653c762d683a89e3734f41074169893a05a41fd8f198772005269fc4bb1a7d37e6019803708e90eae78583aa99831a546e28cc0875737e40d9cf0b036a06cc0b483aa9db300d476c4f17812a03a278ac7170ded3c4e34981529e2313d41ee4eb1891e12741d34e119d623842787c37301be0fea786c54b0cc52c9678682b116493c3659482b916b53c2e0ca816503613a9675283529bfb06546fe4f098a1e3c1e2ff86a29e0b065427d4f03875e0fc2780c5f70d453bfe2848ea99b1a1a5433a8ea90d45387e0b48e1e8f2f106c1d783690f2d3bd62838ef49dfb19a433388ac9df7130422783a89b2b144c6ca4ed38a0e3b4a77cc4c1089e14e2242c73309093bde2c58ba89deb112429b4ef38982113429c4e2b896e016c7154ef186a22e7a592c2af16493bbe077843d01cd3bb667086ce9dd715243314ee980723b9e2b681fa9dcb0cb419788fa907f12bc41f4ee38d2e1a8a770c03b06c93b7e6cb86889dbb133c293483f895212dc41f49cb8af215dc2504841908212c44e54edb89fe129476d46f383be0c6e379831a9db719ac0a9c1530a493b662b4827103f511b61a8846c9daf35242924ed58016090a3d2c43b0a6d052626884cf02911c4638887a49da7111c29b4ed1898214d2767c381173d3b361b584370751))) (q (ReplayFast.packedGroup 6 0x11e43454c0b8582191c1534c03887238b25f9c6670d2618146c74bd1887a14cc245848f07f613dc0d7446d8a0611b2484c31f064624225e3c4b71c6d1b9625b86e48e93129c3a449038b96240a574c9b715d12bc62098af0978b00b47a44841907e21025dac4b71ba11c1e2b587069513141c79e43b987722a223edc0990fb507ce01781f29593098c694470d89721c32563c4c51e752a8615f8ee894ef14247134a4b8d260c8c7174a3187fe0ff41b98f18945f148c21287610efa18ba515c463197d0fb6206836907d928a60dc815f031e1ce403446a78d261a9a503ca0714ee08741118bb4944708c40fb4a1b89f21a8a503caa1181608545f349e989fe054a4e8cac9158d26d619784838d520676241819c930b19ec4c249b3846632724c2c1630941250e0af82e4928305ac16e490384c6180247fc8ff05560abc5e848ff978e0acc61f48f983f609d40fc48ef8132343a398c7310c5d1f5e06d83b907f51c3628284748e0f11cc1b145a58b3e16922e6c5750b9a15322aec5191281137e28c851f039d125e01b85670e190a763eb89b5083a26ca077c8ef09be250c18e8961178a292c077829d05060a04186851b0a3a186c28f89e91462240c4c28605065e23fa14ec94309be0c745e28a4b092e126416c829d11f22fcc383830d1452286c10f8a2f044227445158d350ab91c1e4a1831d178a125c24c82bb05b103be28d851f180603ac1408bf301de33a4383854303ee273a077c51b0a3e002400580ee89bf23bc69484de93bf277c12b8a2289bf137c27586a29287275452348f991de147428f88f9065e250a4e9c9d31836281a509c23f0482002c75149fd942609644fe4a2f84960964517453b849614ea635c03518d53a8e2a281f69407280c5034e7d9caa078a735c099047d32762b18c1d806a07da5fbc345183928ee08780ea943b15ec105455d8af615742a649d394760d145fb42358ac608d401781f6939f273c4e98a1c9477327452349d393a6088c51d4e558d921bd270bc5470c0135be011808f127724ec0f2490b8656242a35ec5570d7932ce2e0823c97e316041054bef8c0a222a525c49709320b724f9c04f0411258664e8c1a91df2584477851f0a362fc2477c96111de0844525829113e6043c50b4a4b8a36147c13d8bee9207146c28f87d11206034c4c0496193aa292c52347c991fa258406987c88bc316fc2f0433186520cc44a64a4b8a36147428f8c9d183609ec13e89850c360cbc47f8a4b1205327628e851f120b0c84191890498970cbc4244bc58a3a147c5e289050656257250fc8491aae22524eacc4b17ed273e4e78225043e287a4e7c9d50442273a627c02d0109312e1a58a16988f0124622c57b0419310e27584df1e0123be4778c2784ea216a612c66b1c2d308e1bc84549487346402148ef97ee308c4774a03868e280a477c8ef183a290c5034c2384ee23dc50b4c1d91ee281a525c6051495290e28d851d04ee09fc091810f11de186c5218a4113d60fac48e493b9dda02b247bc5190a3e074a103c015040e0b6a477c51d0a3e23dc477832f127523de28e851f06420c8c47b4c1b8a3a147c60bc8fd065e25a260ac34105b12f660208bd8982715141234c1184560124607c5810419300e28d851f021603aa5ffc04103fd2fee07880ea97f303c4063404380862f625fbc51d0a3e0d025f9c51d0a3e249419788ea97e309fc5f7c0eb13e52f662b981fc930b146c28e851f120a261406987d4978b147c7724bc3894a3aca5dfc61f0c3514d626285349777132c347469d8b96098c68e46338b8a1604319869c9773008c0f04bb38e5a1b2a5a0c4c50392062a59fc64705452c4e01581031e512ba657489bb081a27124dbc41f136d2bc6204840f137126de2098425136d2ba62038419137d2b8e1fc8401021a117a570cb3316d20adc5c84add969e2b5e5f282b718b52a2e306837107f12a260718cb294fb143c72a4a758256027400a492d895a14aa495c477090214946b7819c924f12cc2c58e8c8d4f104c30289270d4e11e423f85251cd60fb2493c7a10f461d1431883ed08ee1492462c4ad084a054a433c0310ac20e741b048638b9615a413386008fb7099401a80cc8d6b1ad45e68bb3043229d235ac6b50426087c53e46b5951608545ff464d8efa1d822efc50d0a1e0d922dec8c50b1a218a18dc8670b16218a0f8c92d0b1624aa067c00d018d00ce6c686790cea0c6c32e8033019e325432f856d03e209ca2a7c37906a507c634a81f10d6a368c326861d0016004c0a8888115ae2f22067c7db10d900ce34a80331ac209f406740338fb61a546c6848d063619742af854f0a8a2a240f8867909361ad46d185650d46138c284850f0cbe15ac2b685bd04ea09ec13086190c9a00cc1fb845f074e00ac570801302a22f242ef8c4517f22d0410b82b91229177e6d1864d03e2177c1868c148bbf368c32681f11832368c32681f117f62c4c5a18217057214ea019c1f11b461a54351864d0a1e138c6c6849b1b5a0fec574809515c2005c0198bc9124e177c56bc2b905662cfa2efc1e515ae0c3437b85c1188a1b042ef4927981e30445f78c15058e0acc49347db863615943ed4ad5959e2f0412b8ade959f09441258ad0959309441258acc958f2b6412b8bbc926704b41534871958a095c5b447db849215140f886950d6a) (q (ReplayFast.packedGroup 6 0x23324d0c1c111e51b9e21080ab08fe15064d080fc853333ec3738bff0a820a62000c553070200045d9835294eb12bc2c585231a921a0a4d2c18f031601140168a7483e33d2c0f8859113490a8632382a09eb70afc7ad47238aa61c8c1a987270df5283604f8246871311ec24083889417282c50684fa936b10544da4fd99fae35945254fd7895e14aa1f8c73f1ac60fc27eac33306990dde69e8376905f0d144178c8e9c83174c12046b982be06ec65c447f8a02108429443f38cf61ae21f8c3f307e211fc72045d581c217540e084e309ce0fec7e9c49d035d3a3600c8551078239861c083529a9f058c7058d4f0ce6375c6908237188e0b6a6d4cda9032a28a2726c5cb1a3937662d48dd69a17064c3498dd90a552f460078246834310540cfc1a10eb6067a2eac1c117a111ae252846a88db129c23640a58baa0292684c2cf1a12342c1234155896605520b4c16502d126fe2598e8c8e5f101439749b58856109c4df46ed8766175a26dc36708fe39842004477891639321f7c1931ac603b434989b4833f034c20a84db0a5613442668477033e1bb41f74fcf991a3f3a76ec22d05211ab6213892c89b7105429481a10eb506760768d630d561ab426d819c8eff0ca438c871f0efe358c3188edd08f928be2c78a2e9fa319c43474fcf8eb614a27e6c03903f53f2e2ce868e9f932654302898293370dc41fd483780b20bbc0bc44d98ad60f720d0c73f01da034c0d0819f09021362418c99b10620b9c41b4f89895e3e227e3c49d05b9316662c838118b93ba62be867e8b4710e477445998b461662682c3511a093f162648eb103193f0e0798a949f83079c16045998b3215327dfc3b5014d3ef6215852a9f7715fc30c46298b1618a27dcc3e507c20ec422e4c1582c630527dbc5f508860f727dac4650cc53ece1d883fc88d713fc23542d78a360b5a1adc35b08e93ec662f8253184138ce1d8842d180e0f8c3018e32980f0ec42168e8e97c32a6c5f08215180d360e24a81611b053ebe1b884a09f5b164417e86889f57272c2d94fa98c0a22ca721cc8901991686287844500fa0d5432883a50b42390c2d34fa78ace0d92494c929102a0bf4418492985fe0c1c4944f999f3222127d2cb8104a62eaa7d1c03902a13e86182881a9f333e6418a827784ee21b2383c03b0e0d080610080549f3f10942954f9d89160fea7c4c7851f121e3a6f8c58b1be13e6e70d84749f3336fc42d479b8cce1e6a7cbc50f018217fc7c2481185f20c0c18288109f2b29bc5b4821516dd3d463c284cf1ea13e4e33284a09f13358c3188f889f230c4c440490f8b1a243a7c7c64d0c593e067c087f2864b12bc1924f8d8b1a18b27c5c369080a0e1a764c07b1d9132862198ca088a311441d44f7f85fa3dfa6e9c4b31ba53e2676e8e2e9cff39fc1ef4f8786522e6c1a2819b06813e161d8843307c53df62628f7c9f07156c0f24f81860a2e42307cdf9018d14be297860f0876138c27283f909361ac2741c4051d053dfe2c886849edb131429943259eda1e143c780ed0c620c9426885268d17162c259868a9efb114c29c438588360e12417c2ed05f20c144174f7b86060d221c2c50306a2162c1c24ecd80fe3b327bcc67d1c093dde3ca818c8dd3163418186e89eeb159c1ae438589660e1265dc16300fe32ea3c3c65f0ca615323a6c0d310451b3e333832f0d2638bc3cf87530d051afe35f86ce8e67130421a8530870b11ac3a68cb50e661e1c1c2490d8b1a1a12343c90d0d0d2ed62c58bb493370bfc179899a992b37bc64a4ec7886a0dac2608ec71a8d1a2e3a9868a9ee71c6c1a44df3860a12dc33383291be514be307843b0f4a14bc2984f719ae21ac27b7c67b0d613db633482ed0d0d01961d780649ba303b46b18dd09ed71a547804c958d46194464a4f6980fa0ea26e3c6851b8e18a27b3c0351e653d964e585b09ec708c47a44f6182c60b727afc2dd05aa19dc1524e6d807a39b27aec08914dd35466a88d309eb700e40fc4df38d0e1e140768d631abe37ca7acc0391e753d5e04a80e69eab16345c64f53825a0a9276fc6671c5e163476f42098412082c0288d3c814b02941234f519ac638ba620c2b118813d3e2c58c7c9e9b123424782da8dcb01642c686e49e97187c2c681f09a830e546a04eff891e123477f82da9e8b0dbc03783a687df034c1f74b8f9e8a2e3a7a4c56d04d630727a3c30717213d16598817514d5059e16a82dd02ce0a927a1c56b006e0d927a0c307123d3cfe33d86b69e7b122427d4f3b8ad207ea799c56d03f13ca619789929e331a543514f0d8cce38b277fc20100290f9e24683e69ccb0e9c73283a49dc3159c7704ee986d61f5a74bc6691d2d3ade1a88c749d6700ac16e81151d5308ac751c049010932de20c8351196e1492745c3fd08020dac22f4e378a8a3c32716c1570ddd3576004800b01cd351e26084351ab9243e194879908f6243a374c19306421ba40c983211a8d382615282de8f33199c19483491a8e1c6426d87989ba338bc26d8df29a8b0c8c6a28a4a9b7712dc18286889a6b2e2c1868b728b7b0ebc1b48bf2863716f42c8831a9a1f12fc09f8e08997f05740994c4d891a3a2a61fc48b1b7524261908908983715841b247e78992062a26ecc33061e3132033c423083e10243f3406588c2140c26e400180ca000403346858d0a) (ReplayFast.packedGroup 6 0x13044148ef50a6e207c41084030b79043603487f3081a220419b8895021a0c7416642e5912a2244172885a881b0a041438659021a01a419b831d1126225442d84af05e21034791879f1bb5111e415892305de2e42206c82d10520b963498ede821b0ccc441406986660cdc18e844705ca1034086806912ba256c3498667095236a426289e912ad01a62068447063a01a427f84a51d060c7419b815f037e366c206810d00d2111c27f84a50f1226645e1875f0ea6374c14089248f133a0c4ba406980d2223a086c10d05cb057c0df87890996388417247898666220c4498881066e225422384a91bb6365c74b4447911a06fc0af87390f1101a60df815f098a063c0348446881b3404514815f037e366c143840d12da104c4b8440d884a10344c04a298806057c0df80e1035e13dc0ca83fb091628a2680c88f08063462375c15f0dd51dfe20986050efd0b3633582cd1bb5311e2c5879a97e3056402d84b505d605e67b9817889af0da4207860509ae38f25f0c30715192e3e3398e80970f39845d64711801607ea166c711052f056414b82cc96fb057c19e81b096ef114c53b417785ee04dc0bb4b7186723cfa5b5cf271dcd0dde68083768b5316a45b54b6d88ce3c125b5c4cb1776126c1d083a90cae195475a422f845e311a5aec50f1d8924ce323893296b319c42cb868e96632d745c14ac18a9219f415282d89577007c5f04ab7838a39d2559c07903a529ae22283e2906f017c6f4472f86a21cba36dc4b102b220da105c20b17e219e466745e1886e3a3a223c1c71485035e223879280373c846e68792802f31345dd400784a62dcc2ec801716b229ac00d8b7701ae0de400b8b590bb209241088231045229945b5801f00822b04003401b802e2d64124856f0036288c532401b96e6005c5ac803d049215bc0fd82a919ca084406b837915420aec5938b71003605d4093822916d6010455d41fd824e07f206bc01716b209242f08a65156608441148b6b16e62adc5bb856f007a07ec154803d0ade0d8c234870705762c9c5b8801b02ea049c06b81fd0db52ade00b8b59156608cc5bd822916d61784532804116e60844124801f07022adc560c2a915420aec5938b7102ea049c55dc06303fa1b1255bc5d9002e001c5ac4ab3802e2d642ec8a6b9e923cda0ffc0410ae208740ff45e1802e2d64124802f0bb208c479b81150bc1293e00780c48bc31784062472d845a3612134c09504d1005e1278b80800f092455a8aa10ada3b9c7558211002e00f40178a4f14d635cc114872d16fa2cc46ad8ba5171e2db404885710082018c3628cfb000e2ffc09382c319ee2e1a396c255164e2ddc5bd8b7316d60e04746817500821b2e39686cb00c5293e108824915562b0455d8a4f1ae608a42ab8abf15662adc1c08571008205d4363c0630d8e1b2c393871706a617742c94b6596b2094c5b2501584b2092c5be4d2f8c7634ba535ca6b04aa2992511c02f14453a860188ea0a027094412b8b58a02309445c04d5b974a0e045ce4ca384a22dea3cec2490195020e1bc80828dd701e4651447d8f3a1bac349847d1ab539462638e50a01f013c0744d45860a35123a3c74708d9403670f84a08ea30b2416587509e271a4c355477f8efe2f0a741c66b1e251d1e3a3873f1d05402e0158083001e031a7adc5af1eb540260e18dde9f57143427d410d899636a203ac075031901a60af81b90e7204340344f738dc63dca7adc4c7075139861fb861a9a3f158c7d54cd18ada3d6a5f0c5531cc100162b985c3000914fe67d870519a214fc68f4bb1a0122ec410e8be0a01307641118be094b72c6c52d838116312a1661583811509401e18185910cce267a802c50b06aa0f72801c07f1971400623282a49fff08dc0c34db18092313a488c9111b6126160af81ae91f70c8418f88fa929b14744c2493b8cf6128247ec25b0ab224ea195c8fd065625327ddc4a10b9e3eea6c1c15d1b053ff628485309ff715dc4e5838f06c612f42dc4d2b8b6a16cc3398d2a9ff3045c08381ae9fef19644a44e2182be063c514810b1c413dc60cb81ae9aa31a546a84d73846635ca68cc1bd148528ee0d58a3a97c700745ff8d1903c12f767b88be30aae2f727b8c55b0ab231ca6e2c6950a121a8c32f86531b8a3dc27fac16305b114a620f85289fe7315c15982b517b63d6c5a54ff1845a31126c4c2f31b11269624689a49ea302245304a45948a0824602490f8606243a6afc05304191dfe1f8875a8ec71c643bf87631ac611e46af4e4b82c201b465c4a75895e199c2c58a751ea21a0a685cd0b07de1d6a26cc4470bea14243518e4b09ea13627f7c495090e06323cac7951f35337e05d80c300291c263848d1e9487131429c460184921802385c25919bd078e52181e28da7100422c45e1801e002c0424299801e002c04041398c46178206bc1270271024e0498d1b01ae1b4c38541fd858a0a62002c1fd000a08f27f6c1c11df13fae2278fe9898214c27f3c1c70a693f962648d0d002a01b41d14fe381e2016c7ae4fe1866e00ca7efc0451e2d04360868fdd832a06ba7edc1c90a69175621e85d49e9705840dc80dd035d3a760c58e9d030d0c465cd8311171139961278d109793399422f4b379e962cdc1588bc89e970ae41578b42876f0edc2004d498022004c0744bb38c0a0fc2466c4ff0a02)))) (q (q (ReplayFast.packedGroup 6 0x2caa594cb83056a2ca26d4c4f909ce3c1a658cf3315c1038e0718cb08d77152435d4ac199ce00346be496d9e1605ac0da896d158233a26cfc917065a2492038c1c500e2061a6cec4450bfe0f826cdc5ff0a1e3ee26ccce1110c9365e1d88dec95cb2b940c34d8b831a061c0af81d29b13130c54448ab8b1610a4316483b90be0c0c4554813902a204c18082e9107536162fd83e4870f12d46f586e31cba0e1a6bec2bb1e6500962ab802506a520566be88151026205a6becd7d12620bcc49c4d7d85d6204c49b4d6587ee11626adc56904da288c1e8826d19de339411983a883c3155411181e0847b150c70b409181220854126823c9a7712840878a149a47143c1f1497b820e3c5a4b5c4bd06c516ce2b182330b652106420897b108710944b54841883210843e540c78d46143c063483f908220fc25284ab1085206662b8819122a0bbc4a24baf975e16e2685c0091cad341606083e29a03080c16e4cf5801638ea16fc16306ee0b7a670cf4b1bfd32de7fd85b4916b04dc45a4cb3801a0212652c1c51d91324e2af868e98d7119c8004c61885e0ec47248e00989f0ad42374be38926125416c471389de118c2708e6d19de0e541f146ff8e261bfa5e6c0311f4d2ed61bc8088975f15841d141e3842a078a391c3810e452d9631a8a2d8b8a1862510c03b029928665168a2104a62862516c259049628b25a0c4871e7928ee180892e9377150c2a286169373109c21589ba87eb06ac1a585c303560d2c19d81ab0696043c0e68a3b1682074c26283f51b3a058c3358a488fbb129c6cc47d98fb2108c20f87dc8fb31f6421589b8968306ac087834b12a2074a55bc41d1d6d2a7627183f894d313bc1fc4a4986763dbc1a04a298022004c0734a1b967a2a1c0ba8c2093d3185c69d8d2293671b042f249998ae62f8a2e1cca5067508f62e18bd919ea08f24cac58b14d126361c08a9c9317025408483f7201d1d8e1948762865723ec19548fd804623f2391c01f0e45000600f800093130c84685455b8052156a4c3c5591cc91f1e28087c68e170ae438547a58a121e924c1c26b136526061388c6a92eb12cc7d643c38a060f0a4b8c50f1f6d24a62568f9e9023204449447e98a123c023b9c6710af62eea3acc5c10e561dcc2f2455b8ab63a943ac4771867a01a41a141e58ede1dc43828ce11966000c0f2450b979a08745d7435b8a160d6a311c62318c11b46546821517a5101e20387e88d9b1b44366496d82d63d7a4adcbad1746188c5d54959838e3df24aac6310d59254e0b184bf156d254628485371ffa13140e6494f891a333a3a1c7430f3e135a4a1c1cb1df1209626383a69047072c79048218d26393a0a5c6610295203e0e08ef48fa32a8438647c7894a32da3cdcb81061e2e22375c1b90dd51e2619186aa8eab3b3c5d446ab8d261814355470fa02a2d9235cc069069919ae27884eb094112162738a1a881b141c29842e598be0aac6284069869601a2086c03903ed01a608688910d721214387810d00d20ccc19b831d081a057c330888f095e225444188810d260b9c3cd82e50b16400c443440d863a1d543f98681063a1034718866b0f5d1d564ab8993104e1a4c7178f230f3d1c3e35c86df8cae224a35cc10d11221ae419b88948d731ae403487af0d260ccc18e842b111a3b6c44146b9890a223a335cd65191517566518abe895312bc2548986890b12142dec4c11bbd121618e8485066e25d42de8e310f3e1d4c199894f158e324c40f45bd890a35544b984c12011121619b88950baa04340348333063a12144ac87c70852129c1bc8d55158e14244ad881b0a6e38c42c5805b0f3e1d4c6f58d051b92254421785bc890b04340348ddb0f3e1b8c33587d11aaa2b1c24289948cd7376c3cf87530cd61ae46c486db9aaa224a35ccddb0f3e1d4c33585d5094e1ae42c586828d732b1c6aa882a8bab3c840868333066e26244aa898d0baa2b1c41245d58cd6376c3cf87531b1235544c544859c5620a20acc88711120d44446410d821a070c779806902b2057c7ed8b41098a139c0c781af008a0a0c6274159821a070c7908ed31de601a419983371aaa402428487a509461ebc3f98893112a220c4438889111a3bf4445851502b2016c1a8846106d212147c5415382a60b36407805b1231054e02c805d103d04361a582cd021a223c0af806906660cdc18e85d50db6224c44a87af111a12bc77e869309fe054c20a84270842222c4438889195a392c26486b901c6062c0168d7c8db7051c6cf44478d26111a2eac27d10da16a618b8880888f38bc6b28f2e881b257414b8998859b043419987f305060b345c882f3060e245a166c44712b50a5e1798b90821b0cdc4478895052e01a408642978fe601a43d783330cb20a0c441866b052e1b6c42d4297863a1b7c38782971101043632c828302be132c0c7894316b200b432a865702a200440ca80851bde06bc6b08d49086e16a2034c337112a01a408681bf06660c742068d5512ae0b347fb440d821a223c6c585d50d2601a40df8333066e186c3aa840d11211d5619b861b0666256c4c18fc92012292425184c10eaa0da44b9440d863a38bc3cf87a10ea61d1477c8ef50b7a10344a88bb512d516f64a98bb512d910363028797129e0bcc6304069821a01a40df8337105a209c2ea88231aaa40246c585091056) (q (ReplayFast.packedGroup 6 0x39b225ec4bd098e33ba681c4e51a0538c62728e5a9a57139c744405180a234aa3ecc68f098e0222015c11500563a8a3e2c4290fb107e62b7803d03f209e40fd415382a61f143d4467f809e25ea17dc8110eca0bec41e46498c9219fa043c00f0016021a5dcc5750afa1a3a40dc24904811ca628f900c8dbb387c0db46bf8f160b6a2e8ce311091010e0478042816b206c2458a88816300d401e83e4800702c400180b480c3006403040058e0a00122e0c421131d0d4e1bc836081cf03c407341398b82095438440b38ba223ba021c01901e6010a011c0231dda2ee2011c023016502be09c80290e520d4a021c0430d7e02ba09dc6dd027538fe736866119ad26e608d826f01951f9621089b8880f101c3f24e398ad209b45114e1384be38e23d6c7b506a21f32166c2cd0f5902b604780f3015926761638e12906720cc175899c87ef0fdc6634bef9112222c2028886927b016449e4b9d9f5222f2149c24905252bc6442831f110526f6442894786462252406c4c1173920265f788948d9b2bc44de841b1385035636680d48f97251c4c9419f833e203402e88088f8b1f2c02f87c4833f01640cf4e3b91aa232420288dc927b016c49e4e318f5e034e069888a9c1723541a888c89a6f34dc27d4d07814a341a6fbc4c502be37da4b2c249051d251e302897e8c1f118c30749119f52259228ac94b0c0a251a269c9111efd0556333860502aa0da426941558cce14542c5874306d20552680c67d1a0119a633482ed0d112ace25f8ab31b41114603d845083c300740318e5503c10a6e09e829b1bf90fc630283f09bff0bb426a49518876254226bc40f0b16135a6cecc7506be2bfa26bc6050c5a1de439f8d6309ad093e1d88e0914f9079612781e49b0b02e47054765868a1d92649c50f1b09291e0608d9c90270d144094105820a3a62156c673192507f615681fc83c300740f0402587820092305c4bf1bfd181e73c86070c163532522ca47148938be1bc8fe29bc31a546f04d838932360a715c323132507f610c81fc9763015c5d8447d865e11f2710c2ed1f41384633e8e109c2f34341d4460f9912183a708c49b0cee38fa4d9ccd70fa11aae4d986f6832306443554cb78bea110c65b90049c17112c6754e098a3619f47d74cb7876a34fc1aa8443027e3f921c7c38f196d267617b899c9bff05141ad4ded9a92327a6f4c3711991374e01e83a49b9f123c0d74ca1994214ca6e6c5d9090937262648ecc95672acc6fd4dc1883237026ccc0791bf5257618f895c9b1f19cc7fa4d778e920b6a1dbc3b708b1357e2878d7698c305ac0d849418a0e318240dc42f1c311d262508d3d1abd0c9e193881a8d670da4202874880eb050c03a433996e205ac19c867b1282160467486b3036d35f611689418cf60ce44a04839999e17bc6c940c7818e09ca419c83305c220e26a8c5091e3118662a486188d371a6c73b4cb999c6261a658c4f3035d328627381ae8c33152c30c4bf181c23282072ce9301ca005239ac32717e1037606e80548d871b0c39a4775805a1dd40424c8d975609bc562418f82c2063a038c14300e12e7621a8538970f3a2c22d4b838246045c57f4b5d88622d742b5891496d7072c77a44d5895e1352377c3ef0eb63ef423d84790ddd2d0e0dd8fd4967f143c2ff8f188d6713e43594b2b81122a321f8c41307e129ee05c8dce9477316c15982b517ca33445a744d59ad23ef2269c4d509a5268e2848536929f085c53d437786ee34f433f44d389a6363a355c32f0d55062626281bd02be06224a2c70d07a61e4a492cce7166d22d645a87f6923b106449647658eca20d240bcf0f076224723b2c81105ee0bd440b443f81c210fc1fe876509ee3f4a41ac811106a28ec4d14923897e118c6fc8e4292430aac15a8b42923b002400780cc9237122c246858692333b540fb47dd8a061f7248bcd291c821a8a289cf29120101962898064922b13d45458dee91eb004c00680cc91e3118c7d548ed8a9219f470448eb89962d646a6485f802200240a84711897e1c423cdc4af0a491c462868b6a8de7090411f85450e2116f619689448b2f004c00680c48a7f002c79a43c38b2e35321d7c56d1d550cd61d783c2852f2e945ce837d174107be2bd8d33167d07764a78dde80d301a413a827d04f616f40f74069922a01a413e827517220d3419a8337063a14fc476820b16de0b145c4865911ea354414b8ba910120aec15e85bb0992077229fc85f032619846cc41ef84ea247a0eec18b02ba302a034cb2b04ea23ac49180690856247a034c275122a0d3403482a904fa09241a28ba303ba2eac29f8b6903de097c6be879a8a7f156437941dd849209b4137826316d22b145c0879b0046077416786f116de33ec382853f000a2e1c58848eb84fa09d4490419f80b623c2034c34d063a09ec13e82750f8a24844928069122e23ac646875b1246247c215892908fe067c5d18919123610b448e492384ea09ec13e85bd8f8a2b1c6aa85bd124503fe21580ff19151506215854119152d6e2838f6c967f058c7058cb90b712cc6215862e932b34f469945bd924216f404485b91232054c4ca4b2b84f609d43e24ae196522b84658800d167d033e00980ce95c324cc594491584ea2454560cb29158234845704ac195822ca659582ab16520acc6688b5a96572e0c59882b119a2) (ReplayFast.packedGroup 6 0x368c3dd84ff058901a64498209009e070c424804f00d2368c1048ac7038609f41cf81491e1a06d4034414990160524416439f8a421f543e141498cce14241cf8e151052052440f439f8e661d343b6405980b22f82104c893090609f44c782750b7601a410484830f9e09f40b5804f0376147c7a08a3d123e01642c68a8d18ba0224698839f1ef11ae66f78f1e8b7708242418a79009d120e0348209009e06ec3d787f304fa2244645875f0ea606d433380e5184d11ee25f8f271e650b163d58d570f8108260348da30411082e46d875711a50826447827d112a1ebc4228848836b368c44a40699106224c13e80690f5e22443728c2680d301a43f9414988f6350a034c149036a013c0dd8068836b05245638957033e05245638c25132505260278149037621220a4c149033f013c1a580328293220c0a48892809f013c6aa888f009e1964027819f058a3f847ea81b5189213fc24141b584ea26620cfc04f1a9e132c13a827d058a057c6a982091061039625b8790809f1ae43d7820b04fa039402785091da209d404485b90b76067a027c04f04162402072c04f041601a65638900809f09f444888930f5e1ed416280e5066609d44b686ff066601a40b581b501a2205c13a896d1e16148413e877f0fe6013c44540e58f6a1ebc034866711060bc444b404f809e03923dac2c51fc22252162c8490417082c16286571aaa1ed4447888d09fe355a3dac6571aaa223c4468b91189e196445042c5858a1f4c3da8991158e1424768882b04ea24f44b947d3858a082c13e87b50ddf239437788e88f6b1f4c162c20b04fa1ed416287e5131e2b1c78688288fcb09f44cb42c58f6a0b1410587e513263c3470a882708f62cac48f8ecb12de350e2c586ce9657385423d858d0d9d1f9613e85091da201a413a8b2a8fab1f543e78ac71e1a1ea23dac27d0f6a1f94422c6ef11211f9610588948f6b082c13e87d50f7a12bc0cd83ef0eb63cb44948fd71e5e1e9c3db87b5080624bc27e85ff108a3802162c20b03360d0c1a6420b84ea082c03440ad8fca02b2105cda304160b124e0cb9104362dba056c0ad138210744e34c0185722f4a595c58d1b710bbe10882ef00b22caa540cc011502087c5db4d079a0e091a620c59f1fa124864908c411691063e035818e826704fc0994d3391ce355c42a4ce19f9e220a0c5c4c7031532fe33884c71f9529e60dd88268f4f1f043d387be8427084c53c4cb78fe60c1c4494cb397d2317410f8aa2996338cc4454c8f9d823d72162c883058a323c15d82a08293052444a4c8f96de2da4626c213172121167258f5719591ca62788def0afe1ca20cfc19f15451fbe3f78f0d1089312632b888c988f3b5c6244897895e16346ee8fbc8f4f1e9c78687aa865b0cb44414483912e1fd445084b109050cb6196889496bb108421588d09477302410e8c7c935326dc237484190821f3a4d3c36d06e21162497c41308561ee20f8ca3b18fa07c449789a90b1e269a02ac05500292ba61ee824507bd2b8e6908ce714920632570c04903192b062658ec10ce6058c5c7818d00920b6c6738a49802232ca50ecf8f0a4d27ce08a81869373057c0dc8ce0936313dc1fe49af8a4610942c78f8e858b2e445c482c516dd26962dc84c91a3d20c61468b9116de33445b4821300d1082628f89f3196208222b0ca5715da0894582418b8ce23812027c1bb02be0ccc6a181b51ada050c27b818b189a061c24584c905ba3acc0228c110456013c042828d15c600c46cd407183760ccc0388560905f313c5a4481780b203fa2b0c28112d90e3e2b0838e8f2b12fc3ca47c5812e397217dc21105f51d5e5ae8d6080e306fc03846cd86021d5a100c82f106104263668ae8815b03c43e240958212025200cc019015905b60b6820088a3132422845e3902e178a0f2c55903c91f660de87d8805708ac01547118cc21c424ccc2a915c1182e3058cb683df07bc50e49698ce2370a3acc2550eb124f60b88e2e9233356c736491185522b023b1c21513311bfe330888c8bc33a141f244d18d2a1bfa267c3b10bc103b619480ec890738946ed43ab927a2982027c0e9009e269416e40ed8e321d8c0768d6309a2133c2414071866601c41d5486983a22e6a3c8c3071b5d1c0e38187909077109c21089b08dff29246bd46e18a863baa174c83b05d20bb443444b58602017c25a44a7894e1bfa361c657116912d625a86c31f1505de25a8503026e0d4437081768f2b05fc3ca49098ce6058c16d433192120cc2485c13d197d12ce2598da4906320c4647475782e21d5c17789ac8fb31314734432f91d20cbc42b416f922225a2026c04d02dd0cc6198890b135d0cc619887d8920f12cc62341918322397a3ecc32d120d1cbe3bd862e8dff140c39745e78eae2052184c6ff0611160e1ea89b8809334cc2c18049188a179c3ec47eb880e1faa133c5cb04ce15a448c469b8aca1a6a732c1031fbd2ba657489c1138e10144e44e5d8b2e06624dbc881026e1fca366c9b70d99394e0b28fdc949f003c75f409584e2025472948399932032a3b9c5fd107101462bd8c4500a601422f3cdd70ee6083a2f1c009149d14f62f1853d0bcd396e04c82651d791bb635886ed1b25395e1358ebc80970de422f4047808e012a72ac02f1e65031612480c480c301040304e4f9c621a8a724c6fd0cc2))) (q (ReplayFast.packedGroup 6 0x58c33082031a020b6c084834b1ea63682084c6610a9203940b1867d04060b6c0dd81f10462042413c84bf08c638247a9845d11022b743d789b5111d07c625f8f531bf506ee33e816304060b6c2a48661199606ec1188f531ce506ee2a184bf08c6058c70480e5021209e40dd867d199615fc28c89cb04060b6c68085490a8e1984286823903e23d4c1528df700260d0412386950dd907c622c879519a506ee25f85ff08b23ff2084c67d02c6080c16d80e5097e118c70485490cc204246a482a482130394147859b0cfa058c10182db0cc2383c25f80d70a1a042423a8f9b1d3606ec2758d60837712fc23184a10afe143425f8475051e1c4432083d3034324d4436410981ca0a3c10187110b3608e433e816305b61984707821102fe2e445b48b6f17022c44159853a81cb19f42a48163097e1984072820303423662072c163097e118c704867d0a921984286847b01ca01246d18ac7038a01641438e911b42045408481a19ea60b6a084c61b1a7a15744ef87cb131d039625f80e50212035c2868f9b08ea19f40b181a11d3607c20d0c6a30cd606846814109822e27ca072c6610a1a058c06b84bf08c604fc08480e50375042633e894d0afe333a072c0e5021207c62ff828a8213039432b850d1fce16e425f846302c638243308455021207c2072c50d1fce195c09f866108f6330413f82090bea03941058a2704ae092c4f182451469082e09f82090a1a1a7c660865702c609fc7f385f501ca18f4330847b097e118c7048d2912462fbc4e842099982035c0b184bf0cc2143423181bb8d46121427589b91a7a0d0447641b581720ed469141a18242048c61f414986262182080ce0d048d035e0b1850d01ad03fe5d88a9e81cb24fc489887910ea21f443f88730a02106480340d389d6143435140ad84063d32038cb73164e05d453240599b46225402c80711092224c0568d5680b31a4c03880590cce034c14380e500e20bbc42440e592a6329444684ff18962244462888681a7034c3d7807101ca1d6c1f7884881cb12bc7de889081a7199c038805910921ebc1f7876d05de1d6c06986ad1b92221a056c65700d101c6024886d00b20a0c4488fd5037601c432b8659111a053c4db882f110101c67ea81bb037e06d402c8333050605ac2908071036e13dc3f988930f5e1a4c2588c8b08561d6c3af8d631bd6208471e888b0c06136c7458c071b4e221a038cfd5037e1ebc0688fd5037606d4373842b0fe6222464580ff0a82143c3ad876100b60fc43be80a91962221a02ccda3112a01644498657111a02b45a1865913510166056804900e20a1c5a1886d0fe6216c02483070f5e016414c8db7047e2bb41288c2080e3224405680710fe63f540df80e519161eba072c6670ebe1d4c072885a80e30124038828c815b04041438149015a06d444984af0fde199c0d0858d18963e2434141a190aa38b44014149838a0b62080cda30202052416681a1112a312c22341a189fe223433085a882930cbc0d087be820308240b182cd1b46148432b84cb1bae22340a4858909fe324423787670ec204d436c877d031a015c1058d3308562cc412e8100841719645604209859a368c0248521039e0c6c105828d052e284c104420b8f4e0cbc0d0c8e910ae1bbc6ab81a10a02082a18dc521039e368c44a87ef05de3d1c3f642ef9e1a1fca16ccd4f112621246d18895050e329418d84af0d9d0b3602488471b4621fc4898d5707de140427f878510ea21dc32b887d095e199c78687f10cc221bc48886cf12ea07142c688731c8e21ea156c25704a22f0214bcb811f4a094412585f1158a30745b440ad9b4602b213ec007052d035e25f80d684f7097463f4275a0262ac212dcb691756096c56242099d82073c5c88b69191e087c16641679b620b6a06bc1451eed02b632b888d09fe287a034c4ff1119012613d804880a302b4420404f81ae1362026c50d19290126034804f00921464261804d0ce61964156868f0c9e09f4028404d80d219640348049009e070c13e834b006609d428484c3158e195c0a782a10c9e195449086b90ce232fc347808919fe15e40b3804d0d46098c136826f112a3b945228a9517b631c4614809115e5013627a866b080228a40264167912a3b9417740498f5e01a402781670cae19cc446827d04ea0d2c32c8209039e053c28f816b05ba0b640248c6b0e92122c263865519ce00440068ded193e303c47c8e8501a20e7c1d5848308be02b40a98a9e890738646cd84031b0d0eae36b8761192222721cfc39f08de313c600439f900204dc1d542c58abe1cb2104c6590ce6132c0b18d8f05ba193c7a98ae0833f13c427589cb1bdd059e0348659009e0d2c13a819f00d2059c0dd8657029e0a8449088a10b7a20620b3c209009e0d2c13a827d033e1ebc03486570caa059c2898ff31291059e0b388488413013c1a5827504fa067c3d780691e121a6434b86570caa08240dd814f058a32fc2a642ef8a2a31c2162c2a101120b1449085bd18ae2d2c54a81750fe90b1640388ad11420bbc6cf8ff2841317fc78481cf0412132c32a86570d3213d427584f10bfe143c6f7866d197e25a4347845d093a05840ae85750802337c6ae85e08413195432b84f50a1e0f741f18e87197e37ba0b3cb5d119a338444a40518696059c13a805118d62f8a0a4c6570f9a) (q (ReplayFast.packedGroup 6 0x8627a850f0d3e19841f28a6b19dd000e28787b501e20eec32683c501821a0c448861b0dde029434b8e310d3229ac383824719de004c2348661054a20245848c5316ae000c0938021056204ea326c50f0da1181614081f08a4719343bc8d630a4622dc471878911b1148e3c086310ef21cfc5e188e111ae23043028523099a0fb2326c64d11b2103c461464d884a104c45f462f8c5e1934295418b888a143c28f83c50efe06d427783b31c3e062a353c891111a22dc45e88b309fe1a9a3e0ce1f035d1efe2a383b314f91ed613f85f508960a142898f4907c11eae2b481f708ad1e9e2f883dc8f2b147c5b6801514f600f41ef414182820aec6fe446b9ab211aa3c8cb39166a085c5a343ef9f8221b2124c24907dd1dfe682886c809b0134436477399be21b2024c04910d9032612480c88edb09246db4765849220e23a5c2490f891cee59f886c811709240454737849238fa398c2491f991c4612487108e5b09244d946ff991a21b2379c77310d9031e063886c8ddf3c2443646ed8492390a372c2491dcd1b6612488f48bc709242f146d18492245a11ec24904791b3e1248e448d7309243e843af84920eba356c2491d791a0e7cb886c8cdf291c43645978492165a321c2491cd5182e4f4886c820b092408245ff849233ca2fec2491c9917e61248d2e8bef09247314269849209a22f9c249144517c61248cd68bdf09246b945eb84922ad22f0c2491d5516f61248e408b771fa443645b584923cea2cdc2491eb116661248d28846b092411a457f849232722aec249142507ce12481f28a9309245504541849238d229dc2491a39144e1248ce48a07092466e44db8492336a26cc24919ed129e1248cc2890717bc436427184e221b2136c26d10d907a60f4886c83f709240fd426584ca21b2135c26b10d909be137886c8187030c436425f84be21b2131c26310d90986130886c88db092464b40bb817621b20f3c1e710d907d612481f483ef09240fb428984920a22145c24905150a36124828c847f092411f44618bd621b213fc27f10d909e613c886c88af17e443640cd84920332228c5fd10d910062f9886c816f02dc43640bd817a21b21e2c5ff10d90e2e0b58f78852b1ae443640c1818221b20b9c40506a2140c23084a7078a1cdc39d8d950e9605cc23642879ee200520f8c401009215b455a8c1d0cc219643ef886d03e209445c08c1906960a520f8cadf061e2b9a0f7ca8704a2295a0e5ca5715ee2b4c3918b04800b33ec00241c582ea087c73e8062821b072c086843d134504364a1810d050e072c6aa88871126222c26b8890821b250c411888d021a201c255828711ce0a04435804910da232402f858f16d62354705841b0bba1cc41c5410d8502216c02481f1038a061c108810d050e07ba086c56d0219111e4778108880f097457c41f1822a08440e2804910da07c412d8f370803012450941f19c7207141a68115009234a40f84343835e0d0a0f7c211042607bc1f8ccb307e208841118a8c87e336f45e942e385c60bf44d64243826609fc12143ef99b204ca1d5c3790b690e7e408876512710dd66358d36865f16045b2421984d608a460e421395021b4410c821286370124183886c83e301240f8886c85df0bbc568825d17d50bbe12c82ee860f2da41258b8085df095c58342df80921bca16ec0491cd5019e03382dd05be102c20a89c685bf1fac033c06705be104c20b87e285bf019c3f0842b13850b764e48407084227120c5c18b1a990b660038ba0859b19bc339833c853317dc43642979b5221b2147c63d026509ce2e2857d0c861532120c5431e49082e2728f10840f0124694405980b21dc20f8c34b04e906861be8a9282cf132c6938bba82930f54206413384e60682084c10917d6094c5e041098496096461c40e58292217206bc413083e25da069c6950cf6333c065865d0a1a1a8c3288ea68197034c33e854902c619840728049194a032c06b8f5305b6080c14640d7994a012465d828c8197034c0728ca500b2012423184bf02c63de427684e90a3a146428f8e090a8e035c330850d0c16090407585130196029c0848475031a36841cb834b14821eec4f580f513b9042633e854902c604fc7a9820681cb0394069836d0a92151c2cc845108c612fc0b18f791c12147428f834101d625844f58bf70f91039623184bf02c6034c7bc851d0a3e19f42a486610a1a03947a98c1481cb118c25f81631ef2147428c851f156634fc4fc847b144e0ae444d81f11096228444e8899083e2622069c4bf0a92035c330850d01ca04240b380d302663d4c1528f9b1492343c0e9804f052104ce06b816308c612fc33e851f09420dd40728109010a034c33085491ea60632069c10901ca059c0b1867d02660a2414885f708c612fc70480d305bd04ce0b3810901ca04cc14442098ab21d8a0f8c8b90626227a099c1670212039433e80d702c612fc286846305223dac62184a106ea04cc6ea83408267058c23184bf0cfa059c08480e50522310c25083750afe272c2fb850d1ed6198423d8e0902660d046da86a30c82115c66f8e310e0e06ee59b888082cf0424072867d0a92035c0b184bf0cc207c41a581bb1d22059c74e41f180b22b1c330850d021211ec07284bf08c6058c33e80d705ba34f42bd8ea3139e247a0ddc34b1ea63a72084c67d0a92) (ReplayFast.packedGroup 6 0xa94138431b8b0e1d92152c54904d90a4e1d7826a84e3138427886a2804b09c401282a50526124424383a9004a15bc2f942a588c6009473683d109e236aa149c4631cda13bc24884e1090e246413583e284e3118c0128491090e246401289830e25081e2488487088a3da2012c491090e00941d3898304e20094243849107460e9c2b68207046618fc15282930246276412e831b14210a962438491004a0e8c1d3863f046609c4103828d0066048c508825d13b109c627084f104da1a8a012ce390ada17cc152827103ce0aec7a48379004a0c3c4ed4025804a0c3c51b4025804a0c3c51c40258aae0f043ac80248637240c136825114650a9612f8a3284e3118c2338fa308ca119c152823592422202103c235040e110c22284ef09221384243827107ca0c6c71c83a6863708cc0f88292858f28cc12889e084e308d413882330afd09c624884871ec60e9a11ac4ef09c209ac13683e4840f13bc24884e1090e0f741ef83a3074208d4138400788c61e741dd8207000e125c2b48a09130638e410c8a0f139a1c8c4ff4207858e1b3410342c78e9a001e72d80071421081e1228a3280670b1c01980490636081c1288ad51c7207c40f7822904661cdc5fa8c370f5e30b4055872285ab107c21587b6858f081c18d8049050207c456a405181561eb2019c61100660a0c0f840338c221e9c3d1831b009208f430085f703e21724019869b0e6e38e414082331ca2196423b81fb0b36002400582c708be014455683f915d62bf415a851511410b1e0e18a771dde0eda019c7a30696184402481f1063600cc16387370d7208a43ef82d5065a2bca163c0490f4e18042e4861103e217dc18d85b31c7208a4140873716122c1444880490c4a2bcc5768ad315fe0b1c5c38bc903961ebc06883e70dce255a2d9c049047a16cc308c2070636184402447a7809215a4103831b0c211e8e564804906361e7a3d0d01115791e7e8088ac4863701243ce831b0502260218dc24500921e7408b831a8d5f1abc7744795924a22023c4ca33049628923c0c67d1f8e161a3bfc5b50f4d0f6e3a583da8e9b284412c89fa8e8b3d9411c46cb87022aec00f86ca86130b1c18483348e731ce4497841711b11ce649787ba8e6b2de41258b608e532d8c12b8abe80ab1254248846700a91bae57d82511861019e0338a0a8d9b092c4fd46ad99462dec55f824b13022d8a353c6a715b6097461a46a784a60944580468385de190c08442ad855a0122337c5c90aca1802302c5090c0919362848b411ff919261298b06855b0ab4308cacf15bd0ab61568048847f140c2de8d2d047d1836086828c8c0b16f435145e794ca092c531454b8a8e152a2d0cbab04b22da22a5c54b0b4116c618088368a530bac6b444ab809e1e7223ece79177218446a644058a0214a21afc4ad1b8109362a287be80470934011435181e2174219ac21b1339093e2028334805300a47c14095806a0252121c6470a9905ce28d824e82b3202444840898fe605cc2618de300ca013c44380f100b61cd40ac8883171e3a7c0448a9882e7378c032804f02e610ec1d6835f0ffe1fec3fc8351083a367463a80a91eea090a1afc1730876378c032804f06be222418280650876378c443841d18b50d7e46f88d3118e3a7c55b417386be22343f988931bc6013c74f888900ca199c44384ab01e20d4402d8173153202ac1c3c27901110d7e6f18065009e22fc46b88cb0ffa236c1a8841d00b60c141c3879f1495090e736813280cb1ebc5bb804f00ca1ebc22987931092070429c848f1fda1ce4121815908f9090e7ba8e6d06be0d742a2824288fb07045cf406580ca224c6f983290336114c3c989590ffe013c3fd86a5068a378c74f87f906a20d04633406583361a4c0c9847d06261ec402787b7068a19844a887cd00ca1ee22d0cde50b2737bc35145238bce204c291881486af18346538d6b05ae0d5c70886488a4b091c09945238d9a20f2266c74d101511a608e808887fb322435643ed89c63e721dcc79d05dd0eb621d8ffd0916182450683fb09ea140c2dd42fb85f620d21cfc3ff07fa122c75d438b846e042c1484369862e0c5444c42f785f20bdc40242fb85520bec1cf42b184220a42139cc3115b20f0461541e982fe075a0c5c51f0715050631d8dd6827704fc00a40dd9c5220342d840b98aa215c410e85928043387c06e80148007203c00180210171049e2ab8d1080070c5400140b9878a030409386ee8007223c30288bd0d2602e400186050f6a04ec2f885eb028202fc3724141913222446af816f11660ac420988bb0dd6195c361814f155e2d3c59e8255088a148c315413b8172181445e87b51122143c1e280c10d0622cc209813b0dfa19bc1f288af075a0da43538bf30cae22ea09dc7b50c0a1a0c06083c50a1e07a415888bb0cae062c3538cef1ae9049e71882770df902e630288bd0d2602e4010c0c100421bba05cc6050cb222ec001850f0f6a049c0f581ed056210cc0708fb307622fc4787848b093602e41dc813a81730ec46bc84331e1e02e41398a7b028233ba158c4af117a22440b788b31c7a104c3d087a30e8a18c45e18525111a13342d083ed115d09ce287843301c23ecc1d88bf11e1e365c139848b02771ca43ca41278a1e144c43081271abe26046cb4127917a22440b788b31c7a104c3d0877d1f19))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac233801103d229240168e5308863c5c1ab84ce80e304a40968011026a02a414886a30d2213d432283cd1ca63c2c0688f17063a0cf40fe8057045608dc038849b0cca19f430b855307f2100c3d780fb0daa358c35488e308de23820fec29103fe169c0fe41ff912208e40ff82031102185c19a82e4879b224409681d7027a04fc440866305ca157c4dd833591fe18845f482b318b90b6e0958467078a04cc060812d055e147c12681290092193c16d81e903ae060447582910b4a08e469e8d4c85b704b4327812b08ce147c1268011078a04cc05d80c10092394c7858f17059a0cf43ab82910b4a01c41018d4c81fb03f436a86d71ac61d8435484790a550abe02481d3044b0d0418841e5867e0cc45ba8b5f172e2e144c382af03c9052e0a5814c842f1e2c14881ff05b619f43c341ff84061e1a0fecc9b1dba15dc16d41398aaa085c68940b381662cf4108823304522d4c59d857103fa09b41358b55155e04e4585830d16960fd459941fd84522cec1188a6104662d4c0598b3d04a609445aa8aaf0c6a15a42fb83bb07b21c8c5a640b38166097c557825d15922d52031c59915a9007e26c8049003e33b41e6401f80920b8c00f856104ba0894552401f809207fc19a825d154a31dc6428c0d003e0e0402085eb19a2018c15d8b550d8a07f462844d980920844119822900c20b8c0ff833504ba2a9463b8c85181a007c1c080410a921b2c0318b5501561b140fe861118a20b0c26c433595ee2c1c5828a5715a6155c1c0801f008215c436341ff809207fc12e8af7160a295c569804101722b1419a834b15e507fe55281750a922d52030c04900660eec2cc81ef15be30b46108bf503062aec02080610e4a1b2c67d82f303fd072e12881ca830730dc1288b04805b00b40c180808b0318e473043f78b02262c1fb81328b270de4383457f8abe090a0a2c48f19e239b40a28a2a881325fc20489788a1711bc432424b97ca092c6194505850a04544c18513074913be08b85a087930f241e6cc3904ba2b7a1e4c2510c910da625f8df91b05086e10d86b506d2253c53943698446142a163c4230b810ab60918fa4844b089464241fb822a0a220fac1d31701000e0e8800303ad06665aa8b570c422d4a003c00704d9025604a855f0b6505162468e9480a300bc1b4404380a2010a038c6bf005a08e2017c1451aaa2204563802f028a3c84163814f1d722cda017c049028a3c84163873103f607d42f0800b001a00bc44682df15ca1fcc09b807104a22aaa0a2c1c9028a141425c8ffd055a00cc1e8847519ea0664024872d0bfe2b52156c14500921cb41778199828a0724152810d0092165c2bf879c828b0b1c02482ad03ea07240a785e1050617c428483cd1c9e1a7c0a284c30fbe08d20a2c2c700920ab40fa85e105060f342f885091c9e17b40fd800d0016070c28c840d0792111c0a28198888f31046a643cd8a120b1c0248033099a13bc2618c40855b070c152810d00920ab43ce84470d3e160c1e6874b0c99111e1568049054a04343ce85070d461a6422344cd8a12164a156c049055a00cc3028132855b133471b804910360ab2266c04f0a0e07240a782c7054a130c6c484cd0c1a167c30d81bb058e0124323824319321a641d986050bad18360278049054a1832266c68f0c9e19c42664199833213ea163c56d058e1514024844705de0122358c31511751a6e375825d17ad0bc643082f11145005e7ff801686ff157c2e641a183422a44631838118d106860d08a8f070631920d0c37f0341154e328865d0a9904ee09d84bf031d0956541825514a501862a98060864f2074193895c84371ad4110821a87fb00041fe46759c56258a312c0111e2e394a308c01f0702010437c81fe828b118c7da413b828a04ea17fc853083e213217bc2f711760bfc3fb459585822cdc4a54061870215c403085948bf7075c7d240a3802a028c66640cb8cba1944065854c8af7058c2bd45dd899631022bdcdd7099632fc2cf857b15c624222e4c6ef078a38c22d9c5090986310432782948aff34544a24515995237d421787931d0d13be71b86630c023b8a195c31d07e60caa266cdef19321a8a22fc02f1ba5032601a80c887cf2cdc160888087cb19146f780cb0cc50f7e02f87a8876f2c4407a8ac484af1ecc05588b083c72f9412b8afe812b19cc04a401d803a078a17acc6f04a630a2173cd930d610b8e62f825d15d90b8617182f505f20b8449b42e385c624e41738930853b20ec14e421b8436089453840b98e021c5c37d872707022aec2ee80b880c30e043b4876b0e4e1b2455d80ab00c10a9615286750cf2354464c80328637157479b42c78bf600ca152c0490a123c646c680330b320d2c4d183d504d309a45624271899a1ea2134d01100910866140879c839f269c2c3409589861a3a003c233051500061388e39054a09b42b482c7006a26044c18219012a001c140828304d2121c0198149077626041088fef08c6009467784ef09220fec18d861b1fc2073c50489f5139a28044f28a0f02ea1334000431b88ca1244249831a812b09b42b4802509de12441ea811b012a18f479c86d2800f0b1c13885690432260c13684f30926125426d82db07be0edc0038ff906760cac50243df88ca124424986350b0e37921dbc27104da045c4b242c784e209b456482c6854b) (q (ReplayFast.packedGroup 6 0x2cda030c04905de00be0f8801f005e07b4030834b04520a0c11980b5009214246ef89a31da2123424780fd0066133424281cf09b63594056834281fb049c21780fc816b0a9400f40618092007c01781ed03d608cc1188283045201842cc860480c3018400f834d0386012405a80eb1a8e041401983c8820b141c544842f076212e473f40b580c201241e4801f054a00cc082801f016a0d340e1802f024e1e0409d85d1162d04ee00f82a50659041630d86bb1bd23262030c01f069a0724152802f0a32012416e81050b2e1e7428383fd0cc237bc0a6806107aa052406880fc80c3007c1a6802f0cc232a415288910386072402489410c3606647d88159154e2c8c0ba827080b3097463b401f82760184024801f079200d437281f100b2086200fc13b05ba0b7c077804904760004030855d047e07ac0f682310466177c00f413b80c21a0c02441299866094457f406180660eec024812903e208a41188233042201642f88ed903960182094c0490066166403840598092143c3688058824f194c07dcdef193236aa02cc059069601c40f88233009208a411883bb01f60944129830d152a31b46028c6f15e60f643918c6681f70aa40f88211068a308461b8bf5150e30a40208309057e286a02cc071069a07c407782810002012428780590d2a3c6419b83db04d101661a68059111d01c60388307000901c60028ad5000a030c03880ef0a1e03ec08b859718161a7c3c486ce81f7045c00280fb00e217d406186530252049c077878907b504a619981bf02d61d94680828c824f1a7c03840fb8186196407d40fd8c36246a07dc0fb000a1ac456a81171f3103ee07289650009039600285f5021103461d8899a8187220418b800480e30424002406b822e2b52016c319110100ae4a38c16800b143c1e286a30d2e0a5c39d8005005a04cc06180bb01820eec035802b0a2a0c340248bc1167a30e42ac870b0dee1b0429e85e50b7e30ec1bf8c370c4e01c42c086dd03e900ae1e28005005a04cc06083bb005603445e08b3d1872009c2ac870b0dea1bdc39586c10a7a187c39c807107a611742a78c2c81a30c34035402b87760f14016800500d6143c35182970e7604cc06180bb0182013c4a28ca911223a1c105802b01a2387c0db858101f603f44a380491739034602481cd16d2039415c8b328057012439d83bb078a00b4002806b0a1e36cc015833080d72d2c5ed8c2900d631ba015c02d0a1e13141e28ca902662514743804f0e761a8c27584f1052e00141dd8163031a00ac7b0867d0c2a03ec0ac80fc800b0124287873b01a200146d98340800b0f1439d80d1009e04cc28a8ca9005a2514743889101820eec30d813301f603f4093812916aa06644c382c50ede2cec002821504223d42093c04917be2fac09386210ede2fa41628bb705620012094c2b900d631dc01486f10e0a346c590867f1cca3034109800481fb2fb4643806b16ad03ee0948c3a81cb2e7c5c08bab0052338c09340d1805a0f1409980c100920eec06881d701f50346024873b078a039419e8133005a03443ab850f0d461a6406180c1197603f416282cf1d5207fa07ec02d00921cec1e280e5067a32ec06887571122143c351831d01fa08dc6eb888f112a224c53a888681fb1a5c11c81871ce6157c2e683f51ce103961e2813301a21d5c07240fb97022ccc5b4806b1755034607d84030a1e0f1435186990d220a5c39d831d02660304054804906820cf40b5888f0f5e221444a8fd901fa224c06886591a9a06bc2bd81d682532f0459e8c2d18721c2c2ab85bf0d5503ee1e2802d026603041dd8071111e1ebc20a888a80e330cc5f28c7f169e01ae65c870a805b00b4440831300922212016c071005a0f14099806b018636d40a5406b8cc201ac13c8135111e142c038806b00920f1409980c1018600b43ab814b02be197c28786a3052e03ec0d7867f1cca084a07dc1e90302067c1f8406b80e200b41e281330e76143c1e280490d461a6427882970186052c0af82bd0a3e02ec06087730f0e0a4403582050472272c0c08eff16f901c607d83c5026600b402480c100e2030c0a5812902a20a4402480c103a602ec09d4129878a04cc061802d02961dcc02480c100e2074c05d82bd0252063c77f83c5009204cc06081d306760c42094c0fb078a04cc072c04901c903ee1e28133018201c46f3804903a60d04690831081cb030414840c7843a1b2a038c049009e0f146a8802d02660304148834100e2031c07281cd02f605fc26281291a4203ea094c6970d3213c41e28d51009e146406180bb0cbe196467c8ca906ee1d12072cd21078a04cc01680c70d32030c072813f02a2032c68a40c7878a04cc05d80c30182031a038c3c50a2900b61e28133005a1454038812b08ce00b428c824d078a35440968129027f0f14024804f0266030406180bb042d04a602780fa80e301c4024802d009e0f146a8812d0266030419e8ded039a04f407dc61b02b223fc44040e5878a354402483bb03c901c61e28133018218940168d51009204b4112402d8e7604ac096812908ce00441e2813301760304024850f055e147c12682db00e209e401680fb01d237b4729833d03ae06046bb813d027e0b4c33b86630abe086c07240fb8a1e01241e28133018202ec096812b055e0b6c233851f049a1d5c038402d8252) (ReplayFast.packedGroup 6 0x18ec31e801f010e144c1338e39074a221c13a814103a2072a043c1ef0c760a1442d8087023a0fc2043c27f03de18ec00f8ad50bfe18f42fe828510b6049412d80871d820664449425b9bae01ec44988870b221ca200fc1ef0c7a18ec31a828504fe045c00f81071302091439a82cd0d5a179c6558383110d07be13f81ef09de0a147a441ef84fe0bbc13f828504f901ae13f828504b6045c03581ef04fb15741e441ef80d6096c08b82ef04fd01ae13f85990c7609fc12d811d050a045c091806b0a260e94443818302520e0c0f74275912616440c1406b84fe01ac12dc27f050a09f412d86350c7618f421f82c504ea007c08382cd90b6179c39a82cd04461ab2166cb0d16ce0fac4454275858a09f413a827e858b096c31e827d04fe17f412282c484b709fc13e825b09de09fa13ec28504fe144c3da82cd023626044c187db0a0a09f444342cd84fe0a142f582cd04fe0b5c0858111050a144c31d869d074a221c32c885b1126164435642d7859a18f471c8124859b0a1418d827e858b049408a887104fd0afe4128886857b13fc39e42b598b22a32159c63d02a1041608289d08043065c68680208563124423285a707510abe1d3888681af035c20442ab8886221a152c0cf19cd0a7602482150d7d0a1e729828685232c3c0798ab8851f0e04443428d802a07ac605428b9ad2387212ac36b110d07ee260888682a735442ec86870692199438d871d199e1d4c3be86030d0a18ac2c5840302073fa444340eb828e37ea06dcd510aca36346e58d7a819b1ef420e88d0818b0eb406240c984f2216a062c0c9018a04cc21d804f039e14247fe87a50916131408b83f9039a1e7431b80cc81931424064843b0b7615b448a40cd8876389c449827910b614dc3998d1902a611a476188868193040c02780c901b60334064810301d6031421d82850216043c2898d470a66221c24582550c1214ea064c43b018a03ac081804f019207ec32042558d361a9c1be838304aa2a5a0fdce130791007e00f81fa8513007c14e402b803e00aa001c01f0005001e00f80068507007c4e94281803e0bda138c01f05e109a600f832a84af007c12b4259803e0e2a129c01f0a45093e00f82fa8487007c166423b803e23da112c01f09a1087600f886882df007c0b74201803e080210cc01f15e1085e00f89bc842b007c2e1401b803e006a0e9c01f03a5082e00f82888407007c14841d1803e07420e6c01f0399075600f81d483ff007c45941fd803e22da0ebc01f0fed068600f83408227007c4af410d803e0cfa081c43b018a14c424581cf07f503ae6c885630876389c06282330b6e073c54540cd806a0332062c63b003e14bc21d804f018a351c44387931eea18d41cf80eb07ea26f40d040eb8a7214dc2458a9c818b031421d804f01d6040c23084010f263b1c71c838708761314521853102fe138c1f38a8b0485040e71c863508760e7c34e8ad481d710ec31a810b073d031621d80c50206044c29c83ed0a6d0316255826e81332da45378f95044631145d440058dde00141308d02812f02640868037012e03ac062851281d7043401b85f509de03aa086c5f5013213b427984e703f9031614280c4813317d408685f103ae02641e7802501de07f611f83c883af02646818d60821b026417740b3898e25aa04cc3d707b202640598d85021a144c08b84a70e1d043614280b387b2013c086856f0166396c2f98175803e15246c585fa8167043472d810d0a26260c25e85f107b20f4c027834f0a920aec2388e871bce132432082291e9a007c19e8fb101660bd433a8327068e259c2358175178e26aa086c3d9006e03ae1cc81088133007c1ec83cb07a600dc1eb8b4101d612442338463004a2864086809905120054743806f1e390436075810d004b118c0128cee821b0f6408b874c81d70f641e583d705ae13ec07785f1021a007c07785f11102147c07583190f9227bc12c89e682a7221c02e83de823f007c0fe8659110209fc13c811f03ae244208fc01f04f209fc14c86570cb207f40a78881009e355453b8de31d3e047c0a98149116a293452e8a5f078222c20fec27f0406196413c88811caa07fc6ec81fc83ff196472a81fe840b14242a582468407007c13c84cb0532195c32a865916b2216c2668d8b19a2217c106821283ff195c32c8a490eea19643ca41fd80da07f41508b3683fb24cc5e28b2883eb007c36181d7029e2aaa0f8c28f13a107a603d8886825b093c3a386210d6500e65c8803916d20acc440403980720ad444040399666342c67a8039002a04b45c482ab110107961d28886839f138c27a86a283972ea45d1837d173d072603f88868387186c64041bf97062e8c08d8ac4836f04d46fd4199803e3e620c7c01f1c42228c17987f6830310a47a7417b8c660fda0adc5291c39014632c805082a3007c4b2414d803e075a0a5c01f05150526189813f8cb2220209ec16302ba0a8a09dc01f050a22041708bd2821b045c4fe4105824609d207ec15d027a0632076c41f1085031e19483490f3203b40ad88a8816b007c0cd80b503a609dc4488895121e216a05acf871129010602080c680c3007c4424049803e0cea017ccc70265007e00f802f054a0432019c5bd048a36ac3ce402f806600bc02481090092190c0308033805e01240318033005e091403840ad829e))) (q (ReplayFast.packedGroup 6 0x60a8800100c600b400381bf0d35001e000806305590006031800100e2001c010800102a2018c0388e39005a11141d283d902510086443802100c600b444880350cb2224c2c581830b0631f201ac06300aa0002010c063000201c471c802d0bde3b642f88035110e010c0108063000201c471c859b030e00e201ac063000201c42f785b508be11140a8402182460542000c5a9017e00040f5814a800302fc2b486010002010407785c7047a37bc01a8e390042014439b84c1017e15a40fb82331c720e947588f45089e016404e85491f8a073204ec1a3034a1dda02cc0411da101460fb8051112608cc0318059005a221c1b0804308b22244091858b0ba9008605f856903ee08cc0208001047a37bc01a8e3900c601640168021110e11541b080428043010405f8001047a15a46f7803500c60164016802108b6022c7d38711029a1e82010c0bf0ad207dc11982290c02000402080ef0b8e08f46f785f71c7200840098661032a04ac0988e6d02120a747e2821c804302fc2b481f7046608a430080010082171c11e8def006a38e40318021019a02740ed83a5024a3e9c38881d0819b02fc71c856903ee08cc68680cd074a051470b40cd817e0104000823d0ad237bc01a806303b500d601a8ed901de1bb205fc063005a2b542c1824a81731ebc04581c7110e03cc52d40ab880e31e202cc05900c716f402085990d4501660a5815100820164083811b00c60ec405f807101a21dfc0f6812680c7054402c811b0bc6041c28d80410db2018c0008035002a28c437687d70d321a541b8861680c701640a8811b022e00b439a405982a2052c01680590466041202ccad502a201640908439110e048c2198cf1018d016601681288087010c0e382511509010e57c8251185d00b60218059005a013c0a8402d80b200b444380430f5e104421484270082263c2fa8097194e236202cc02d110e010c3d78063005a221c02187af0822107421480cd018a232a021c043005a006c44388910836222202ac00700e1010e02a8403081a3bd4245810f1992010a02ac01b005a221c4488425111d010e016888700362244207888a805b01640208feb00b2006c0a5807d0806010c016807104660e9402a83d9015602e465640ab80b2006c05588908173043c3cf4055808600b403880590036052c03e840304660e942f88891008201546918f8507661e1c1b68efb015501560218059003622440208117020e23cc65680aa805b010c02c801b1122052c03e802d080601042818ae906b202e424384950926124410382b11a7608b42e581b500a902e602080590036224411f802d8a32146c077802d03fe104c0fe40ab911e104c18a81fe80b3010c2018151041617d404b85ad12e20f841d283b50ed9010e02c80430f5e02ac089842103f902ae02180590f5e2224210846c81531ebc16388cf05aa234202cc0431bc60542021c0411fd6006c44880d70086043c601866f039d010e00d889101ae052c0cc8e0311250106271850f0a12010420180590036224406b804318060dac087810b0332052c7ad889280b3143428780591cda010420185090f5e018c443808b841608c411983a480c7109c20e88ce80b30104284850f09c6022c02c8063022e2b5434e801b1122035c601804280c71e74031408b8082100c284850f09c60164054801b1122035c0218e8f18063ce4045810b0ad60e92054c7af0f3a2b5434e83b680b30104284850f09c60ee4201801b1122035c0218e8f1806168c08382488087221c076841b119d010605c80a90d420bbc350804301721424286850f1cda078c12e81ef02461ebc105814d015608cc1148171190a303402c8041154907be05c825d0d422eaa0f1c1210462082a0edc1230f3d010e05c80a90a1a143c0ed81e3025239b471c85690b9633b4431869d18ea2a7c79c85f91812006c58e8a3b19020e9402141db84f602e20dfc11705b102e6030850f037e1e7405c82b315fd02e628781bf0f3a0bbc0df820b0a1e1e742868e6d046208a41198a570632220410582110a1e1e7457b8b05160e19641718ad3112602e42b882ed17fd071e57a8a5515f20e94147416784ee1eba0abc435110d05060e387ae823f01745ec410984d200aa019c033023e196444086570036098413580c3019e3cc41528b368067050432c88810cae006c10585ab00660f2417785bd03e615246b0816702ad00ce1d78033021105060a085f50bd20a6432c88810cae006c47581578632095c0fa41418cb217a41e186550cda193c6f285f50532195c0a08f43048a006c1058f390c7a1ebc475824b1ace11dc44385410512396421388330569050632c8ed88277132444340c78eaa29ba043c423082e232a035c5790aea0ffa032c98d18e5007e02486b6803709fc142885b003601ac00f88810bd6181c0ed813a803f007c030806b19820194254828510b60c0c32f8de10ca60c746b88ccf0cca1a1a035c06104fe007c00d828506322204035888f0cb2224c1748325018e22b2035c06b1091019632c8892803f114c4ac806b00360a1413f80f114ee094c0308de3018a013c03283191102371408689051c76315200dc28510b601ac078801f009e256400d80c5010e378c443806100ca25f442c88e11c16237440381570969021e00f806b044a18d46a8401f850a216c035827f03de) (q (ReplayFast.packedGroup 6 0x2da407c80af173e0374537821f172102be2ac83bd015d03e60528891012e2e8c06480d716d209e442d801b00ba29bc1178c4d16dd035e448863b175609e400d826b04be2b141db8b8101f21af45378b9f0062011404280dc8193006c31d81ef0466168204bc0a51122035c06481cb012e07941dd801b03de084411881450b42091443841cb91222ea45d184570c82006c13c885b039629bc60889c08397088c07c8b6904d62b12064c0a51122035c5d488930396164404b80c881af0294448801b000209e45d188890842102c052889101ae07f406281fe81af216c6df8892814b224c5d18001134602945d486270b1a2eac42d81a302ce10ac21188ce814b268c000861f174602942ec81a301ae093c692824904da092c12a885b07fe09647ca424f814a2e8c30f85d90abe000467e824b8dfe059c11b80f914dd02962af8001142e285430f8ba312b6073c242857519fa059c53e842b082e108c46580a5119d092630f842902a200040b34145973e07941188b69060e156a09ec25501ee04f2020c1450082052a081c063020508fe02f8929084a163c3af8deb0dc60e242d8423d876203c2103c1fb040d03d602384a1010a03d211dc25501ee0ffa11ac1eb1a8103ae25f80ea845305040f58b5a8443000406081c4843b15ac0aa420b84f22242103c07d0a65056e10383150416030418f88911112107c0ad420b89620c7c175889102b60d242018413083e1c7c318852709fa222c44481a31c01081e448842b063e056a066c0cd020e11d2101c14b183604f2100c64b054507de02b82ae81e309541fd408381e2020a042c0f10109012e078804a82fb03c40be408181e202020fac0f108b503a607880e883e703c45da41d381e2074a0f8c0f104050536078814c839b03c40e641ef81e2082a092c1250f5d041608287ae81ef03dc3d7407380e61eba0f4c1e90f5d030606087ae83db112c3d741eb88921eba0e0c43d0f5d046608c87ae8247048c3d74117822e1eba088c1110f5d046e08d87ae821f043c3d7411d823a1eba090c1210f5d045608a87ae837307043d740df81be1eba070c0e10f5d036606c87ae816f02dc3d740bd817a1eba0ccc1b90f5d042e08587ae8037006c3d740a9833202a2002c1a30009078611181e0804f0adc01341e3894a0af20edc50f1c9d0256000809483ab275414141c7800217220e2c1a31a4506fe0008296836b068c6d541a58002120a0d1c0010789062e000829883070004228408586f202120bec37908b905d61bc835c82ab0de41b1415186f216e20a5c3a9110d05161d08886827b0e8c443412b885a221a094c437110d049e1ca888682270e5c443410786aa221a082c445110d03de21c888680e701cc44340f58722221a076c38d110d03962ce888681bb0e7444340d18726221a067c39b110d01b6036888680ef01dc44340cd8976221a05fc36f110d02e61b688868157131c4434027804e0712052c0c501b9028e2078154813b000414a409b80021bcc78c4007800e2a7a045c41f1111021e44389a10f5d01fe2d7888680fb221c22787ae80f705ac33d8b711a72139427884f91f7501e6226888680df01e43d7402f945a00ba033c0010e750196265847c80c71104443405995e63f0c58b405580aa294407a8a5880ab03dc07c8aa880a32c5457780f31521013672480511cda33c401e856f0bbe00940208783000209dc13c82330452079c12f826b04da12ec00084850d463c640e7804d09d601547bc82a10469015625d8d1706da127c2c385810c36029c6a3878b029a0a843b8831080a301047368cf10f06194433084bb031a04f411a40438a3a19e4250404180620104021856f1cda33c42ef866100fe11ea021c04110ce00c400087830ad6386c2ef836500f601fc1cb839b10b6015402882990f2602a40218be480ab195c33083e505420f9a028c06d00a21f9c231849906d20574051813280a301ec32b88930cc201fc42d846302fa08ec307888105fa2654028879105722f3c56583bf1111014656b8b448087316c1108c7c808300c465e80430082018c433801b023a224442d86571126093c7aa40438082018c0218e070022342c3ca404180020154018804300ca09e42868067072e01440378391073608ac3d78063008204cc3078b13019e13d444883fb19ce021c26e40418a1a014423180a50f06010400a82470c3a341c0ca81310d3204240e6829d00b22e4a020c6510f5e027c70683fb0b2a021c3c9804080cf0154021803106c2402c52785450a490196000827680c700c43308cbc80ab2f34330805480b3073429980a880ab3a841cb8001179a120c02187830cae154c02a820100b1015625d84630316015403e824f00b32f4c5a482b91101015602a81cd19a501560ea803880a3146427484eb09da146c26f8066808708c47244041829a2e8a01ac033112500b61488a6680430f447d3400798fa0e0463a40018082000400d820b000e08cc11882290042396c3ce8e570bea013c04b809b07ba18e40ba8d610ada246c6f74021805a00840948021000218f41e44021800201042de8a7f0002140c003801b005a0084691856d006a17c401e866106c900d61058233015608c404581c7110e09740324021805a000400d820b000e08c454f82330bea1a7439b80b8800f000400d802d00821b44072879d03e1) (ReplayFast.packedGroup 6 0x341a023c509009e062c2b5835302ea002c25c8205043d011632d821c807b162c493872e8007000c008804c804b173c2be854c8007013400180fb0ade00f402d80631ff9000e028802500ce000a012c045018201440f3801b04da097c023804900ba224442d80ef112632dc2c68d35042a00945c6405d807a15bc00281050cb60552024c03d00921e2c1da805d014e0444002405d807a15bc69580f902090126024805c808f097c02280c1007a011c70f819701b23efa023c0ef03ce011400d8051018209b4023802504be216c00d8891057619644498cb70b1a01c2012c03d004a0e3a023c01b1122216c077849f008e04440708d2b0362090c6628cb70159011e01e849f091a224442d80250366090c4498cb71a3e163462e404580a2053412f804503ce011c02ec2bb0621011e01e856f0166009407781f10486181c3b881a102d60aec6bb404583ce01441358045029a216c0f88047019a041a023c03d0ade0554065404583ce01440f9811301de0094067803d0102011c022823d04da041c41f800f00ae07643328d031a56216c0a68893196e1f0402e858d112202941a88109042a2c3a028c26b00a203ec06e81e90226143c2b7803d0172079c077802501421eac1f18d2b07660ed4036890b02ba0a7c07a854d0afa1902050c05101f607a40f381f080bb089c381868880a3143c2b7803d0172079c08082290256014402e8063029602fc07e8773002a09b4675405d90b615bc01e815500ba03ac0984051809e00f42b7805102aa196c0a840518ade00f405c81030452013c077802500c601444d281611b06057400a83b5038901460c48dfb01de3abc737832d021a03f40b08d8300a2028400a4103807a15bc0a38155020504ae080850f0ade00f405c812b07a614c2095c1e70202216c114856f007a02e40958dfb025e055402e81318cb62a34449830304e104be031826d1a0504ae27a81010ade00f40a3815500c60712080c10109ea03ec2b7803d0172079c66880fd030e06340b0815f0ee6074c08281c48203143c2b7803d0172079c0808d830255040607d850f0ade00f405c81e7004a04040b0812b99a20632080c1e701de03f400a83b509f6065c08081d319a2061a080c10504da34aa07dc56f007a03e63308154819b017453740cb85560012063c13b03f60742061c079112102ee02580ab00fe1e0c1574007800e0792058cc47061a0c2c60c40ad98be188c62d405b83f612e40aa40118346004401a81cf038900d600082028027072407c40118002004c440805b10b600d40088265016100d6027803500660bf44494011802202b405d805b10b6220444982fd1122004c2018001121a1e343be8f8d018e10bc09582610185031e0338881062605ba05dc0110026143c32b853f037e06d427884eb1a0d02b60088001020a03042c981c6802300440dd4035809e0aac0f68431006600d4449868509a61e3c4aa88d8812b22040a780c680b7025444080130022143c0d18001037e06d427884eb166e016c2c98e310176341a02dc0ad036a1a5c00981a30002016c08382611c61031e0a68b24815b1954008864f0cae025444080fb0bba02b2061c50f034605f42c98eac812b00040098265038e220400889210ada11cc2c980d1012902e609d84bf02a902c637e81c680e3307c1878c3c8027004c038801111020a4c0d181db0b262482009c0710346004c083829303b5004e00980ab00e215b43708def036902560da86990d2e111c331401380e2143c0d181b5039e1a6434b856d0162198c2238f328023143c00881b51a42339c34c800d019a004c06187df1e6602ac223401399ce04bc0da869905420044323801300b619cc6a680b90cd5016e0d181cf0002198c2b582611925004e00081a30022034413081da802306fc00880950a1e068c00081b509e21a6469082a119ce04bc440801303b611d4060805b00661f7c080405b912205f470481731a9a15fc2b688930b162d4c15c8be8802706d44408ce7025e003400982a10d3213ac27880110ad605540cf86570196224c140805b1122162c62e405b8a1e07e468380c2802302540638489090e191c0df82a1049a339c0088013001a016c2b6813080b722040da81a30002198c1f2847103b60304041814d00b629ba063c1a300021a3432b86550996339c008800d02aa076c0608083029a031a01ac58f0b2200d44484131848e030a04ac04f1122018c0f58519012a118c25c86570cba34841508ce706b61c340088131025e0f1c12688f11102224c065819f0b16020c551805b80b60c4c0eb409580c602542b58155001a339a04ac1a304421f7c15081db012a3d9a110c5190a1e04041d9869906e9040632381010185087e7938df90265046653b81191aa901de0a0853480db01dc036420384c209ac03841ff83f6095410140c5818a22420fec1b90a66138c07083fb093a3282036c06d002907be30f81f08397108420f805580362242028c05500a1051613c8a2d065e1c5207cc0b90295001e214800681af224415784290096001a064c31300c102be1e88352814b18e400240978aea0eaa045c23703e1001600080971c522e8c0198891000a0294045888e814b088427a81b4800b00cc448842b082e108c46c88cf076207141358004812f0294448809701922e8c13c863b0c6e216c5d58bad01ae)))) (q (q (ReplayFast.packedGroup 6 0x24a4002408d8dd20012045c68b000902261c28004810b371c00240838f2e0012040c01f0f0501ee5df800480f3007c1b2407188360012037c42b000901562c78004808f162c00240338c5a0012018c55f0c9e039404e4027800a108c01a400580c200cc0138895111e001402381bd006219847c8404780aa00cc44780c5004e24141a88bfb03422c5a002c01f111200047908005001e223477880c28067011c44985210065011e00f8055008e22242108fd8808f2254013c027003e2224030804700aa11fc3b38721062a082c19c806f1126018442d82191ef5009e013888e80df009c0194047808e009e0138d50808f01540e98047044901b6257805703d201bc48e841910b61d7c18185911bd635fc4cf406782d2019c0d7801189ee0042033c169050d00d6444801f803e143c0d18035039e0f8a00fc035003d00be30f802e80c7187c04b405d8c3e0eaa025c61f0095016e30f8c2280b3187c0fa40518c3e056a027c61f02a1012630f80d6808f0294448403380662242022c61f0151010e30f80b4807b187c0e1403b8c3e0902018c0891121009e0c58890804b187c69840238c3e33f2010c61f175d007e000800f038d006e44784131115005e0f2800307e100461b980df07f5003e00780d10022000c08980ed024e005c00f80211bbe01e403e81f11122055c28c852d039a008c6a88217003606a43b884a105a608e2011c5190c36090430c8eaf00f6086401184a1008600943578cc7032a0a9c058402382ca06a40d382a700b209840584021803e005c007801100fa055c03c80ed01a20084516861b008615f46a58d8d03520732010c26f001e004403c807d02ae044c20180210a5a1764448888b0136056444a862b154e2c243bc80f317650086131826f0bb2003c008807900fa07c4108889102ae049c0898403000607740ac862b16fe2e9c5b38a6d15861de42aa80f30e7e008c781888a803f13c427086a308c6003c008807d02ae044c13780210012002c0748046802f003c008807900fa07c4008800f00fa055c03c8063024e044c06880030fb208e45fd8351002e127c0b181611b02007c0ac8b22802f1e0c0c64011801e004400b885b04f2009c44780610062074c0af811301a206341a7813503c611cc4464031911e044c0688e9104322244076834f005a224c0c381350176078c083888c805b37fc441402780c200ec008814d002e216c13c8891001e049c06881d5004e00b43b88e7b1126063c1a484d50e36200479188a8805b003c0898127002e216c0018239002203b406882d1059e0b4c250846708c6025451083ee804f00ec0078113024e005c42d8003047200440a6803104f222440768b8b14ce2e5c5ca8b5f0c4215445cc817b161e00b401f83d303c2009c1828b2d0176224a01dc00f0022053418e8061140600ec1908848807703b40688219063a31840b5821709e624ea018c00f0bb20044089804500420024005803101ce00f2018c3d1008a3b840108497001e00c409481130a36159c2ec8017002203b4068800310b601240af814d0076098c0d68b81061a2e6a024c04f094201242e2857d1b26182a027c9f7144a0ae450a888100ea0532024c00d0012012403a8dfb1102080459b4049892617640a686ff14de2da45d68263170202441868b6f17360b4c78d40458cc20324440403d83a600ee37f8a6f01e62c42018c01107a218f40fa401b98da31c43108c6e802f000c0078113024e0fc2008c00f02ce049c08980030061003e007812300220874001803b003600f4007814d03a6057c201834f008a224473788930b16005a022c63f04f200c61f8885a8023006c01e800f029a074c0af84bf002200ec0c6401180b6006c007803d029a074c0af85170021006e018804e801f003c449801b0c7e09e442d85911751006e00788931122162c01e8403069e005e4df875f125a223a007c00f0006005c00d80490266046c1e98bf88037005c00180370266159c1e8865702e9005e0078017001a091c2a2865702a9005e0078003002e0024018801b0c7e091c2a3827900a2216a00dc017006200240078593007a000c00d804b04c6091c30e85d300220b0460582c3008a34245b48bab14de2dbc1048bac808b0fcc10b8b9a8037059c42d82470a8a151c1d58050802f164c00180450f29003e2c98003001e002c04680490036224400b80b702ce048442d858f00ba3fc4109405d957e2d8c5d28b2f057223f200bc01b001601240078593007a000c02583d30266027c0f88891002e022c02e401780ba020c00b8ef7112501765888a6f01e62b1200dc00b001e000c00d81ed04f2216c04280988037003c00d83530a863504001827910b60214028c20d043501262b380ae808f27844eb80f313e100f6023889108060d3c02485d90ace068c0ba8657007a224a027c56b043a0d4c3308010809301246a880471122100c1a78051009e016e2b5835280a301246a88047000607ac0e081670236048411a83530c36056442d8133140e150c2a28bd1041901266a880471122000c01b803b009207ac0e081670246044442d861b02b235542c781511112320c58f8b0317ce2d442ed82b91add01266a880471122100c1a78049009f004421786591126162c0ac88ab137e1dea024c003006e04cc0058c13000600dc099800b0a1214640ba8463090a) (q (ReplayFast.packedGroup 6 0xd200ac32300c1001619480608007018400280028023198444086df001f018417c808a8007000c070810f001e008405a8ba28007018418a816710b6004408e80030046005c03580248007018401a8011022e047418a816710b600841f4807100aa000c00a855f00b9005657c8a9b163600fc00c808f01a9000e01a8061062a059c42d805500e2004408b811d0a360fa401983ff0916127424d8749006e31ec01a805500e22a6c58d80ff007e09b412f8003012609ca008c035001e009c008400f8042003c4244011806a0044092802110a6019c00f80728023018401a831502ce216c08a80bd002a290c0088501003a02b401486031362261200ec255004608ec09d8603003900a601a80210a020154056891d0c061d7c1ff8a311bd60d9c687835f10a10046010801110a5005642d80210052004442987ed02321424103804f006100460308315017a02dc729801500221f02018c03500e2015401c4021806a0184003831502ce216c010807100aa00c463e403980be2a6a018c0610042001c18a8167006200de2af8036806300d4010800700e2043c5d1402180c2001c18a816710b6095401080ab00820394011810b19d204f4026821280470954055804101e2138c018402180c200e412a8007062a059c0cd88930046031c0108040804701145d1402184aa001c08e810f0042008c11d403983f63ff201bc06b009500ce2488a68805f07a4734402d816600d2014c035004f072c5d1401f80e22e8a00ec03503961404449879b0ec201043be85890065004e35282171e25003e070800f09ee07047ce81fc801f07040708dcf03f9003602d8ba2801735444d181dd0bb2100c301808480131a4c051400780c200167c880cb062a001c002865903ce198400480350ca6197c005800d0392003c3ec80cd00f60d445fd8b22801b19644498661001a00d2005c89300160724006c0891119002e6a88509013a026c30981448013032c00380051f2200340058009098a01d40a181630519003e0ab80c8800f1fcc00380050026162426185090caa193c7e8809c800f001400985891126011c00e8035060a12dc00381fb004e0c546a2821706921c6400f8367090201040bc800f03ed007e46e873f019a32ba00ec1fb02ae00ba009c0050292224c3f98305096e001c10b8349005a1c6a003c50901860c7406d4005819600a40a6888f00de0c5400f80050946132c09d84bf030a14ac449804700d21d7c05880a90ea619a400982f91102079c4df834f0aae00ec00340138052053426588930276011c447806f0071001600f8029029a074c0af80051126018c009818d0b26001c0098029029a074c0af83131102145c002889301fa01d418a81e700c606342c9888f01221d843be84ad003e01bc2c480b1006617642df8bdd007a0124048875d196a1d7c3ad806f045a3024301888103ce12b4108806f0a22014c0d5801d006e28c46be80cc803b15cc256806f0a220b2c1648a9f00ae03cc00e8709159a09845de4057963227b43a74053952228fc6318bd506f61d443b14049863a335201ec211151a2f2c11681df17fa1bc467d811e8027223c014814d000a224c00f806f02fe1964440823115b9001600f8029029a074c447806f062a12bc7eb87610efa001417682f91102004c2c480b10066176411b815f00ea079c28b80c117ba00ee5f28a9f045a1d8c6044037818a1f744534013805205340e9815f000a0be4440831503ce223c0378fd70ec21df43af8deb003e004c6408037007602e40a5403b8172072201bc367006e015c05781c8806f08e40298585041e2dc406680b904a9004e03a8603013e07240a581e50a2e095401d8078800b223c037801f005205340e9815f062a026418e80390b12011c00981c90296079424d8255017e000c01e800512f600dc3bb403d8d6e033401e40399fae1d7c016c7530d09007e014814d03a6057c447806f062a016400f800f04aa04ec0e48063055e224c2c484af1fae1d7c3a9866911060c540078029029a007c09d805904aa072415781d302be147c0318589111e01bc4498fd70ec21df4019860301c61d7c3a984af005a0be4440829b00ea3cac0b68014805b1a2451e8f928053223c0378ba3003e00a409d802d01960724734402d911e01bc5d1801f005204ec02c8255062a003c06581c91d220abc47d807f005a224a014c88f00de0c545d1801f001e016412a80cb00523e044494029973e1a04055807f00922ea4115823100722dbc5b482a902723c54014406380fe0724737831500c602040f2406380b2003c12a82be805f09540204005805e001202ec063000900b6016800480970174002401f803e012c002405b800a007c02d4059800a007c02c40d189ae0012067c23f000901460288004819b20240024041803e0102003c0070009013e0278004819707bc002404d803e0132024c01f00920012064c01f03fd031600f88a48187054c00240c1803e306a022c01f008a001200dc01b0009010e0218004817704b400240b98302001201ec03d000902d6002801f05fd00ee01d80048167101400240b18c5e0012057c4b3000902b64d780048153287400240a7945e0012052c1910009028e48380048143028c002409f9be2001204cc4d50009009601280048047008c00240218042001204bc7430009025631480048123) (ReplayFast.packedGroup 4 0x223c0038199001a03844c280010042001c0b3885b1b9a029a006c019000e066400640118036214c048875f002200a4428401b9092001c09d8199005d000e07b8002801f003c011888f0002001c00d889302ce00dc42d401b80360094016875b0336225401580cd03390096016875b0e7e00846d68e79063a180c4458193125600ca011c00f0fe6008c01288930cae223c4468003000e00a407b402580020102011c007000603dc01184bf111e00a44464023804601944494023800e000c07b888f004200d401280d3111a06dc01140258072220a007c007001e13140258024801f00c40078007009a070401281410db6222c0508894804b00c400788070ffa009406887411126195c65a803f0ffd013600780070a12000c2998a770282224c40380d10ff900c60038509040e05043f9400f800e003c0fd807d1ff9003e003850900ee35440d2869503060b9c30185d91d5e224c00c8031012a1ffc3bd8661001e2202025c1c1000500d601a806d00c101260678060808b0144030404385160182020c04300c100fe3ee8034807b02ec01a403b80c205dc01a4039864a018201bc08d00c100ce73380348063022401a40298f8e00d2013cdbb00c1009604180348047388c01a40218a0200d200fc30100c100761828060803301c401a40178396))) (q (ReplayFast.packedGroup 3 0x4fa007c00b001a224c32b8011001e235a008c00d014a000e000800d0012000c4498eaf10b2195c470800f807604fa001c0470032000c44a400b800e012c0004003801a0004001801d1aa217640428603013500260018001000e003404381b90db60074023800b112a000c0038001001a06e436d801d010e005400440038a1200060068007111e003c001804910b600040038166801f223c016875b1ac6003c06680131129003e0038017001a003c0088893003a1a5469c81d11721005e006888f008a220a008c001001a36b418e816710b6007c44780170085003e0b8800d8fe6003c00680070a1201da006c01b0022) (q (ReplayFast.packedGroup 1 0x1c03e4005800607ec0004003801600240068003001e011c33380270f0a1d4c04b884f000a3742007c00b001a00244498657001e2144427803d026e) (ReplayFast.packedGroup 0 0x18001000a3ff2001c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21340 : (runProg 6 (evenMask 217) (s21340,get4 s21340 0) p21340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h64 h78 h87 h88 h92 h93 h122 h126 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u29 := (R (R (R (R (R Z5104 u14 14) u23 23) u78 78) u87 87) u93 93)
  have good : Claims4 f s21340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4916 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,(R (R Z6254 u16 16) u92 92),Z970,Z970⟩,⟨Z2048,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2048,Z2048⟩,Z2783⟩,⟨⟨Z188,(R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87),Z188,Z188⟩,⟨(R u88 Z1244 88),(R (R Z6805 u64 64) u128 128),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u43 Z2223 43),(R (R Z7841 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3052⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5230 u23 23) u87 87),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1430,Z7027,Z1430,Z1430⟩,(R u45 Z2331 45),Z3506⟩,⟨⟨Z604,(R (R Z5568 u23 23) u87 87),Z604,Z604⟩,⟨Z1853,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1853,Z1853⟩,(R u113 Z2614 113),Z3831⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4971 u23 23) u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,Z6334,Z1004,Z1004⟩,⟨Z2064,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2064,Z2064⟩,Z2841⟩,⟨⟨(R u65 Z233 65),(R (R Z5126 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z6875,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u107 Z2241 107),(R u126 (R u122 Z3201 122) 126)⟩,⟨⟨(R u88 Z398 88),(R (R Z5336 u23 23) u87 87),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u29 Z1575 29),(R (R Z7169 u64 64) u128 128),(R u29 Z1575 29),(R u29 Z1575 29)⟩,Z2435,Z3619⟩,⟨⟨(R Z749 u16 16),Z5595,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1884,(R Z7384 u16 16),Z1884,Z1884⟩,Z2664,Z3884⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5044,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z6608,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z2086,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2086,Z2086⟩,(R Z2887 u128 128)⟩,⟨⟨Z289,(R (R Z5159 u14 14) u78 78),Z289,Z289⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z6928 u16 16),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u107 Z2273 107),Z3328⟩,⟨⟨Z495,(R (R Z5426 u23 23) u87 87),Z495,Z495⟩,⟨(R (R Z1622 u87 87) u93 93),Z7240,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u49 Z2496 49),Z3682⟩,⟨⟨Z812,Z5807,Z812,Z812⟩,⟨Z1962,(R (R Z7422 u64 64) u128 128),Z1962,Z1962⟩,(R u49 Z2688 49),(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z5078 u14 14) u78 78),Z164,Z164⟩,⟨(R u88 Z1124 88),(R (R Z6763 u64 64) u128 128),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 (R u122 Z2991 122) 126)⟩,⟨⟨Z335,(R (R Z5182 u14 14) u78 78),Z335,Z335⟩,⟨Z1414,Z6984,Z1414,Z1414⟩,(R u109 Z2314 109),Z3433⟩,⟨⟨(R u107 Z547 107),(R (R Z5544 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1780 u97 97),(R Z7301 u16 16),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2551 113),Z3761⟩,⟨⟨(R Z906 u17 17),(R (R Z6098 u64 64) u128 128),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1992,Z7474,Z1992,Z1992⟩,Z2757,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4921,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z983 u81 81) u87 87),(R Z6266 u16 16),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z2052,(R (R Z7556 u64 64) u128 128),Z2052,Z2052⟩,Z2816⟩,⟨⟨Z192,(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87),Z192,Z192⟩,⟨(R u88 (R Z1248 u87 87) 88),(R Z6840 u92 92),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,(R u107 Z2227 107),(R Z3077 u64 64)⟩,⟨⟨Z383,Z5257,Z383,Z383⟩,⟨Z1434,(R (R Z7035 u64 64) u128 128),Z1434,Z1434⟩,(R u126 (R u109 Z2358 109) 126),Z3521⟩,⟨⟨Z613,(R (R Z5573 u23 23) u87 87),Z613,Z613⟩,⟨Z1862,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1862,Z1862⟩,Z2628,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4975 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1016 88),(R Z6412 u92 92),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2068,(R (R Z7611 u64 64) u128 128),Z2068,Z2068⟩,(R Z2861 u64 64)⟩,⟨⟨Z247,(R (R Z5133 u14 14) u78 78),Z247,Z247⟩,⟨Z1307,Z6893,Z1307,Z1307⟩,(R u43 Z2245 43),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z434 65),Z5342,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1582,(R Z7177 u16 16),Z1582,Z1582⟩,(R (R Z2459 u16 16) u64 64),Z3635⟩,⟨⟨Z756,Z5647,Z756,Z756⟩,⟨Z1888,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1888,Z1888⟩,Z2671,(R (R Z4737 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z6705 u64 64) u128 128),Z1095,Z1095⟩,⟨Z2090,(R (R Z7711 u64 64) u128 128),Z2090,Z2090⟩,(R u113 Z2930 113)⟩,⟨⟨Z296,(R (R Z5164 u14 14) u78 78),Z296,Z296⟩,⟨Z1368,Z6935,Z1368,Z1368⟩,(R u107 Z2277 107),Z3357⟩,⟨⟨Z505,(R (R Z5516 u23 23) u87 87),Z505,Z505⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2512 113),Z3708⟩,⟨⟨Z822,Z5843,Z822,Z822⟩,⟨Z1972,(R (R Z7443 u64 64) u128 128),Z1972,Z1972⟩,(R u113 Z2713 113),(R (R Z4816 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,(R (R Z5085 u14 14) u78 78),Z172,Z172⟩,⟨Z1131,(R Z6774 u16 16),Z1131,Z1131⟩,⟨Z2155,Z7803,Z2155,Z2155⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z349 u87 87),(R (R Z5191 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1418,(R Z6993 u92 92),Z1418,Z1418⟩,(R u109 Z2319 109),Z3460⟩,⟨⟨(R u107 Z556 107),(R (R Z5550 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u43 Z1789 43),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2555 113),Z3794⟩,⟨⟨Z921,Z6120,Z921,Z921⟩,⟨Z1996,(R (R Z7482 u64 64) u128 128),Z1996,Z1996⟩,(R u126 Z2762 126),Z4885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4939,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z6278 u16 16),Z989,Z989⟩,⟨Z2056,Z7580,Z2056,Z2056⟩,Z2827⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1252 u87 87) 88),Z6857,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,(R u107 Z2232 107),Z3105⟩,⟨⟨(R u88 Z389 88),Z5307,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u29 Z1477 29),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 (R u43 Z2383 43) 45),Z3579⟩,⟨⟨(R Z617 u92 92),(R (R Z5578 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1867,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z1867,Z1867⟩,Z2648,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4981,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1027 88),Z6440,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2078,Z7619,Z2078,Z2078⟩,Z2867⟩,⟨⟨(R Z271 u14 14),(R (R Z5149 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u30 Z1313 30),(R Z6917 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u43 Z2249 43),(R Z3258 u128 128)⟩,⟨⟨(R u65 Z449 65),Z5353,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1591,(R Z7184 u16 16),Z1591,Z1591⟩,(R Z2482 u128 128),Z3654⟩,⟨⟨Z773,Z5753,Z773,Z773⟩,⟨(R u109 Z1918 109),Z7405,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2675,(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5067 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1103 30),Z6723,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2094,(R (R Z7729 u64 64) u128 128),Z2094,Z2094⟩,(R u126 (R u122 Z2978 122) 126)⟩,⟨⟨Z300,(R (R Z5168 u14 14) u78 78),Z300,Z300⟩,⟨Z1403,(R (R Z6945 u64 64) u128 128),Z1403,Z1403⟩,(R u45 Z2301 45),Z3382⟩,⟨⟨(R Z510 u78 78),(R (R Z5524 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1742,Z7284,Z1742,Z1742⟩,(R u49 Z2523 49),Z3719⟩,⟨⟨(R Z826 u78 78),Z5980,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1981,(R Z7450 u92 92),Z1981,Z1981⟩,(R u113 Z2720 113),(R (R Z4822 u23 23) u87 87)⟩⟩,⟨⟨⟨Z178,(R (R Z5090 u14 14) u78 78),Z178,Z178⟩,⟨Z1140,Z6779,Z1140,Z1140⟩,⟨(R u122 Z2195 122),(R (R Z7816 u64 64) u128 128),(R u122 Z2195 122),(R u122 Z2195 122)⟩,(R u107 Z3033 107)⟩,⟨⟨Z353,Z5199,Z353,Z353⟩,⟨Z1422,Z7012,Z1422,Z1422⟩,(R u109 Z2323 109),Z3488⟩,⟨⟨Z565,(R (R Z5555 u23 23) u87 87),Z565,Z565⟩,⟨(R u107 Z1827 107),(R Z7321 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2579 49),Z3813⟩,⟨⟨Z927,(R (R Z6166 u64 64) u128 128),Z927,Z927⟩,⟨Z2020,Z7493,Z2020,Z2020⟩,(R u126 Z2771 126),(R (R Z4906 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4966 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,Z6298,Z997,Z997⟩,⟨Z2060,(R (R Z7587 u64 64) u128 128),Z2060,Z2060⟩,(R Z2836 u87 87)⟩,⟨⟨(R u65 Z226 65),(R (R Z5117 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1278 u17 17),(R (R Z6868 u64 64) u128 128),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u107 Z2237 107),(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z394,(R (R Z5331 u23 23) u87 87),Z394,Z394⟩,⟨(R u30 Z1530 30),Z7152,(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u109 (R u107 Z2409 107) 109),Z3614⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5585 u23 23) u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1877,(R Z7374 u16 16),Z1877,Z1877⟩,Z2660,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4997,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u92 92),Z6518,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2082,(R (R Z7629 u64 64) u128 128),Z2082,Z2082⟩,(R u88 Z2876 88)⟩,⟨⟨Z277,(R (R Z5153 u14 14) u78 78),Z277,Z277⟩,⟨(R u30 Z1324 30),(R Z6924 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u107 Z2269 107),Z3263⟩,⟨⟨Z483,Z5379,Z483,Z483⟩,⟨Z1617,(R Z7205 u92 92),Z1617,Z1617⟩,(R Z2486 u128 128),Z3672⟩,⟨⟨Z808,Z5791,Z808,Z808⟩,⟨(R u109 Z1931 109),Z7412,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2679,(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z5072 u14 14) u78 78),Z158,Z158⟩,⟨(R u30 Z1113 30),Z6740,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2098,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2098,Z2098⟩,(R u126 (R u122 Z2985 122) 126)⟩,⟨⟨Z328,(R (R Z5173 u14 14) u78 78),Z328,Z328⟩,⟨(R Z1409 u92 92),Z6965,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2310 45),Z3399⟩,⟨⟨(R u43 Z522 43),(R (R Z5528 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1770,(R Z7294 u16 16),Z1770,Z1770⟩,(R u49 Z2529 49),Z3756⟩,⟨⟨Z883,(R Z6038 u16 16),Z883,Z883⟩,⟨Z1988,Z7464,Z1988,Z1988⟩,Z2734,Z4868⟩⟩,⟨⟨⟨Z184,(R (R Z5097 u14 14) u78 78),Z184,Z184⟩,⟨(R u88 Z1240 88),(R (R Z6792 u64 64) u128 128),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u43 Z2213 43),Z7833,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z366,(R (R Z5208 u23 23) u87 87),Z366,Z366⟩,⟨Z1426,Z7022,Z1426,Z1426⟩,(R u109 Z2327 109),Z3498⟩,⟨⟨(R Z590 u16 16),(R (R Z5561 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1837,(R Z7326 u16 16),Z1837,Z1837⟩,(R u113 Z2604 113),Z3826⟩,⟨⟨(R Z933 u81 81),(R (R Z6232 u64 64) u128 128),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z2043,Z7514,Z2043,Z2043⟩,Z2776,(R (R Z4912 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4917 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,(R (R Z6256 u16 16) u92 92),Z971,Z971⟩,⟨Z2049,Z7540,Z2049,Z2049⟩,Z2787⟩,⟨⟨Z189,(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87),Z189,Z189⟩,⟨(R u88 Z1245 88),Z6811,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u43 Z2224 43),Z7843,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z380,(R (R Z5231 u23 23) u87 87),Z380,Z380⟩,⟨Z1431,Z7028,Z1431,Z1431⟩,(R u45 Z2334 45),Z3515⟩,⟨⟨Z606,(R (R Z5569 u23 23) u87 87),Z606,Z606⟩,⟨Z1856,(R (R Z7343 u16 16) u92 92),Z1856,Z1856⟩,(R u113 Z2616 113),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4972 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z6340,Z1005,Z1005⟩,⟨Z2065,Z7606,Z2065,Z2065⟩,Z2843⟩,⟨⟨(R u65 Z237 65),(R (R Z5128 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1304 u81 81),(R (R Z6877 u64 64) u128 128),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2242,(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩,⟨⟨(R u88 Z399 88),(R (R Z5337 u23 23) u87 87),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u29 Z1576 29),(R (R Z7171 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R Z2456 u64 64),Z3620⟩,⟨⟨Z752,Z5614,Z752,Z752⟩,⟨Z1885,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1885,Z1885⟩,Z2666,Z3885⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5048,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z6620,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2087,Z7706,Z2087,Z2087⟩,(R u122 (R u113 Z2921 113) 122)⟩,⟨⟨Z292,(R (R Z5160 u14 14) u78 78),Z292,Z292⟩,⟨Z1360,(R Z6929 u16 16),Z1360,Z1360⟩,(R u107 Z2274 107),Z3339⟩,⟨⟨Z499,(R (R Z5430 u23 23) u87 87),Z499,Z499⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z7247 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u113 Z2506 113),Z3683⟩,⟨⟨Z813,Z5818,Z813,Z813⟩,⟨Z1964,Z7436,Z1964,Z1964⟩,(R u49 Z2694 49),(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨Z165,(R (R Z5079 u14 14) u78 78),Z165,Z165⟩,⟨(R u88 Z1125 88),(R Z6764 u16 16),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7797,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u122 Z2996 122)⟩,⟨⟨Z341,(R (R Z5186 u14 14) u78 78),Z341,Z341⟩,⟨Z1415,Z6986,Z1415,Z1415⟩,(R u109 Z2315 109),Z3434⟩,⟨⟨(R u107 Z548 107),(R (R Z5546 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1781 u97 97),(R Z7302 u16 16),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2552 113),Z3762⟩,⟨⟨(R Z907 u17 17),(R (R Z6100 u64 64) u128 128),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1993,Z7475,Z1993,Z1993⟩,(R Z2758 u62 62),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4923 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z984 u81 81) u87 87),(R Z6270 u16 16),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z2053,Z7558,Z2053,Z2053⟩,Z2818⟩,⟨⟨Z193,(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),Z193,Z193⟩,⟨(R u88 (R Z1249 u87 87) 88),(R Z6843 u92 92),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,(R u107 Z2228 107),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u88 Z385 88),Z5276,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u30 (R u29 Z1467 29) 30),(R (R Z7052 u64 64) u128 128),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,(R u109 Z2360 109),Z3524⟩,⟨⟨(R Z614 u92 92),(R (R Z5574 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1863,(R (R Z7354 u16 16) u92 92),Z1863,Z1863⟩,Z2645,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4976 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1021 88),Z6432,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2069,Z7612,Z2069,Z2069⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z263,(R (R Z5135 u14 14) u78 78),Z263,Z263⟩,⟨(R u30 Z1308 30),(R Z6901 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u43 Z2246 43),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z437 65),Z5343,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1584 29),(R (R Z7178 u16 16) u92 92),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R (R Z2460 u16 16) u64 64),Z3639⟩,⟨⟨Z758,Z5666,Z758,Z758⟩,⟨Z1889,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1889,Z1889⟩,Z2672,(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5060 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1100 30),(R (R Z6708 u64 64) u128 128),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2091,Z7719,Z2091,Z2091⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z5165 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1369,(R Z6936 u92 92),Z1369,Z1369⟩,(R u107 Z2278 107),Z3359⟩,⟨⟨(R Z506 u78 78),(R (R Z5517 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u88 Z1659 88),(R (R Z7271 u64 64) u128 128),(R u88 Z1659 88),(R u88 Z1659 88)⟩,(R u113 Z2515 113),Z3710⟩,⟨⟨Z823,Z5854,Z823,Z823⟩,⟨Z1976,(R Z7447 u92 92),Z1976,Z1976⟩,(R u113 Z2714 113),(R (R Z4817 u23 23) u87 87)⟩⟩,⟨⟨⟨Z175,(R (R Z5087 u14 14) u78 78),Z175,Z175⟩,⟨(R u88 Z1133 88),(R Z6775 u16 16),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2176 u58 58),(R (R Z7807 u64 64) u128 128),(R Z2176 u58 58),(R Z2176 u58 58)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z350 u87 87),(R (R Z5194 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1419,(R Z6995 u92 92),Z1419,Z1419⟩,(R u109 Z2320 109),Z3462⟩,⟨⟨(R u107 Z557 107),(R (R Z5551 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1815 107),(R Z7307 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u122 (R u113 Z2556 113) 122),Z3799⟩,⟨⟨Z923,Z6140,Z923,Z923⟩,⟨Z2006,(R (R Z7485 u64 64) u128 128),Z2006,Z2006⟩,Z2764,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4940,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R Z6280 u16 16),Z991,Z991⟩,⟨Z2057,Z7582,Z2057,Z2057⟩,Z2830⟩,⟨⟨(R u1 Z206 1),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1253 88),Z6858,(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R u107 Z2233 107),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z390,(R (R Z5313 u23 23) u87 87),Z390,Z390⟩,⟨(R u30 (R u29 Z1520 29) 30),(R (R Z7127 u64 64) u128 128),(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3585⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5580 u23 23) u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1874,(R Z7371 u16 16),Z1874,Z1874⟩,Z2651,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1028 88),(R (R Z6446 u64 64) u128 128),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2079,(R (R Z7622 u64 64) u128 128),Z2079,Z2079⟩,Z2869⟩,⟨⟨(R Z272 u14 14),(R (R Z5150 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 Z1318 30),(R Z6918 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u43 Z2250 43),(R Z3260 u128 128)⟩,⟨⟨Z455,Z5354,Z455,Z455⟩,⟨Z1604,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1604,Z1604⟩,Z2483,Z3656⟩,⟨⟨Z774,Z5756,Z774,Z774⟩,⟨(R u109 Z1924 109),Z7406,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2676,(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5068 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1104 30),Z6724,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2095,(R (R Z7731 u64 64) u128 128),Z2095,Z2095⟩,(R u126 (R u122 Z2979 122) 126)⟩,⟨⟨Z309,(R (R Z5169 u14 14) u78 78),Z309,Z309⟩,⟨Z1404,(R (R Z6958 u64 64) u128 128),Z1404,Z1404⟩,(R u45 Z2306 45),Z3388⟩,⟨⟨(R Z511 u78 78),(R (R Z5525 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1754 u33 33),(R (R Z7286 u64 64) u128 128),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2525 49),Z3721⟩,⟨⟨(R Z827 u78 78),(R Z5992 u92 92),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1982,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1982,Z1982⟩,(R u113 Z2725 113),(R (R Z4823 u23 23) u87 87)⟩⟩,⟨⟨⟨Z180,(R (R Z5093 u14 14) u78 78),Z180,Z180⟩,⟨(R Z1146 u94 94),(R Z6783 u92 92),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u122 Z2201 122),Z7819,(R u122 Z2201 122),(R u122 Z2201 122)⟩,(R u107 Z3035 107)⟩,⟨⟨Z354,Z5204,Z354,Z354⟩,⟨Z1423,(R (R Z7015 u64 64) u128 128),Z1423,Z1423⟩,(R u109 Z2324 109),Z3491⟩,⟨⟨Z567,(R (R Z5556 u23 23) u87 87),Z567,Z567⟩,⟨(R u107 Z1828 107),(R (R Z7322 u16 16) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2588 49),Z3816⟩,⟨⟨(R Z930 u81 81),(R (R Z6168 u64 64) u128 128),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z2021,Z7495,Z2021,Z2021⟩,Z2773,(R (R (R (R Z4907 u14 14) u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4967 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,Z6300,Z998,Z998⟩,⟨Z2061,(R Z7589 u92 92),Z2061,Z2061⟩,(R Z2837 u87 87)⟩,⟨⟨(R u65 Z227 65),(R (R Z5119 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,Z6869,Z1283,Z1283⟩,(R u107 Z2238 107),(R u109 Z3143 109)⟩,⟨⟨(R u88 Z395 88),(R (R Z5332 u23 23) u87 87),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R u30 (R Z1545 u14 14) 30) u62 62),Z7158,(R (R u30 (R Z1545 u14 14) 30) u62 62),(R (R u30 (R Z1545 u14 14) 30) u62 62)⟩,(R u109 (R u107 Z2419 107) 109),Z3616⟩,⟨⟨Z724,Z5588,Z724,Z724⟩,⟨Z1878,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1878,Z1878⟩,Z2661,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4999,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,(R Z6552 u92 92),Z1042,Z1042⟩,⟨Z2083,(R (R Z7631 u64 64) u128 128),Z2083,Z2083⟩,(R u88 Z2879 88)⟩,⟨⟨Z283,(R (R Z5154 u14 14) u78 78),Z283,Z283⟩,⟨(R u122 Z1342 122),(R Z6925 u16 16),(R u122 Z1342 122),(R u122 Z1342 122)⟩,(R u107 Z2270 107),Z3317⟩,⟨⟨(R Z484 u14 14),Z5381,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z7214 u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u49 Z2490 49),Z3674⟩,⟨⟨Z809,Z5792,Z809,Z809⟩,⟨Z1943,Z7415,Z1943,Z1943⟩,Z2680,(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87),Z159,Z159⟩,⟨Z1114,Z6742,Z1114,Z1114⟩,⟨Z2099,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2099,Z2099⟩,(R u122 Z2988 122)⟩,⟨⟨Z330,(R (R Z5175 u14 14) u78 78),Z330,Z330⟩,⟨(R Z1410 u92 92),Z6966,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2311 45),Z3412⟩,⟨⟨(R u43 Z531 43),(R (R Z5529 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1775,(R Z7296 u16 16),Z1775,Z1775⟩,(R u49 Z2532 49),Z3758⟩,⟨⟨Z894,Z6058,Z894,Z894⟩,⟨Z1989,(R (R Z7467 u64 64) u128 128),Z1989,Z1989⟩,Z2746,Z4869⟩⟩,⟨⟨⟨Z185,(R (R Z5098 u14 14) u78 78),Z185,Z185⟩,⟨(R u88 Z1241 88),(R Z6796 u92 92),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u43 Z2214 43),Z7834,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z376 u24 24),(R (R Z5223 u23 23) u87 87),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1427,Z7023,Z1427,Z1427⟩,(R u109 Z2328 109),Z3500⟩,⟨⟨Z592,(R (R Z5562 u23 23) u87 87),Z592,Z592⟩,⟨Z1841,(R Z7327 u16 16),Z1841,Z1841⟩,(R u113 Z2605 113),Z3828⟩,⟨⟨(R Z934 u81 81),(R Z6234 u16 16),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z2044,(R (R Z7521 u64 64) u128 128),Z2044,Z2044⟩,(R u126 Z2777 126),(R (R Z4913 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4918 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R Z6262 u16 16),Z972,Z972⟩,⟨Z2050,(R (R Z7545 u64 64) u128 128),Z2050,Z2050⟩,Z2795⟩,⟨⟨Z190,(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87),Z190,Z190⟩,⟨(R u88 Z1246 88),Z6812,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u43 Z2225 43),(R (R Z7845 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z381,(R (R Z5234 u23 23) u87 87),Z381,Z381⟩,⟨Z1432,(R (R Z7030 u64 64) u128 128),Z1432,Z1432⟩,(R u109 Z2356 109),Z3517⟩,⟨⟨Z609,(R (R Z5571 u23 23) u87 87),Z609,Z609⟩,⟨Z1858,(R Z7345 u16 16),Z1858,Z1858⟩,(R u113 Z2617 113),Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4973 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,(R (R Z6346 u64 64) u128 128),Z1009,Z1009⟩,⟨Z2066,Z7607,Z2066,Z2066⟩,Z2846⟩,⟨⟨(R u65 Z239 65),(R (R Z5130 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z6880 u64 64) u128 128),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u43 Z2243 43),Z3211⟩,⟨⟨Z401,(R (R Z5339 u23 23) u87 87),Z401,Z401⟩,⟨Z1578,(R Z7173 u16 16),Z1578,Z1578⟩,(R Z2457 u16 16),Z3632⟩,⟨⟨Z753,Z5621,Z753,Z753⟩,⟨Z1886,(R Z7388 u16 16),Z1886,Z1886⟩,Z2669,Z3886⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5057 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R Z6626 u64 64) u128 128),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2088,Z7707,Z2088,Z2088⟩,(R u122 (R u113 Z2924 113) 122)⟩,⟨⟨(R Z294 u78 78),(R (R Z5161 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1362,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1362,Z1362⟩,(R u107 Z2275 107),Z3351⟩,⟨⟨Z500,(R (R Z5509 u23 23) u87 87),Z500,Z500⟩,⟨Z1625,(R Z7251 u92 92),Z1625,Z1625⟩,(R u113 Z2507 113),Z3684⟩,⟨⟨Z820,Z5819,Z820,Z820⟩,⟨Z1965,Z7440,Z1965,Z1965⟩,(R u113 Z2708 113),(R (R Z4785 u23 23) u87 87)⟩⟩,⟨⟨⟨Z166,(R (R Z5082 u14 14) u78 78),Z166,Z166⟩,⟨Z1127,(R Z6766 u16 16),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7798,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2999⟩,⟨⟨Z344,(R (R Z5187 u14 14) u78 78),Z344,Z344⟩,⟨Z1416,Z6988,Z1416,Z1416⟩,(R u109 Z2316 109),Z3437⟩,⟨⟨(R u107 Z551 107),(R (R Z5547 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1782 u97 97),(R Z7303 u16 16),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u122 (R u113 Z2553 113) 122),Z3763⟩,⟨⟨(R Z908 u17 17),(R Z6106 u16 16),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1994,(R (R Z7478 u64 64) u128 128),Z1994,Z1994⟩,(R Z2759 u62 62),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4928,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z985 u81 81) u87 87),(R Z6272 u16 16),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z2054,(R (R Z7563 u64 64) u128 128),Z2054,Z2054⟩,Z2819⟩,⟨⟨Z194,(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),Z194,Z194⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,(R u107 Z2229 107),(R u122 Z3092 122)⟩,⟨⟨Z386,Z5281,Z386,Z386⟩,⟨(R u30 (R u29 Z1468 29) 30),(R Z7053 u16 16),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,(R u126 (R u109 Z2361 109) 126),Z3553⟩,⟨⟨(R Z615 u92 92),(R (R Z5576 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1864,(R (R Z7357 u16 16) u92 92),Z1864,Z1864⟩,Z2646,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4978 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1022 88),Z6434,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2076,(R (R Z7617 u64 64) u128 128),Z2076,Z2076⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z268 u14 14),(R (R Z5137 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1310,Z6911,Z1310,Z1310⟩,(R u43 Z2247 43),(R Z3236 u64 64)⟩,⟨⟨(R u65 Z440 65),Z5348,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1585 29),(R Z7180 u16 16),(R u29 Z1585 29),(R u29 Z1585 29)⟩,Z2476,Z3641⟩,⟨⟨Z767,Z5669,Z767,Z767⟩,⟨Z1890,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1890,Z1890⟩,Z2673,(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5065 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,Z6714,Z1101,Z1101⟩,⟨Z2092,(R (R Z7722 u64 64) u128 128),Z2092,Z2092⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z5166 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1383,Z6940,Z1383,Z1383⟩,(R u45 Z2299 45),Z3372⟩,⟨⟨(R Z507 u78 78),(R (R Z5522 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z7277 u64 64) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3712⟩,⟨⟨(R Z824 u78 78),(R Z5966 u16 16),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1979,(R Z7448 u92 92),Z1979,Z1979⟩,(R u113 Z2718 113),(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨Z176,(R (R (R (R Z5088 u14 14) u23 23) u78 78) u87 87),Z176,Z176⟩,⟨(R u88 Z1134 88),(R Z6776 u16 16),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2177,(R (R Z7811 u64 64) u128 128),Z2177,Z2177⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z351 u87 87),Z5196,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1420,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1420,Z1420⟩,(R u109 Z2321 109),Z3464⟩,⟨⟨(R u107 Z558 107),(R (R Z5552 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1818 107),(R Z7316 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u122 (R u113 Z2557 113) 122),Z3800⟩,⟨⟨Z924,Z6145,Z924,Z924⟩,⟨Z2017,(R (R Z7487 u64 64) u128 128),Z2017,Z2017⟩,(R u126 Z2768 126),(R (R Z4904 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4942,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z992,(R (R (R Z6290 u16 16) u64 64) u128 128),Z992,Z992⟩,⟨Z2058,Z7583,Z2058,Z2058⟩,Z2834⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z6862 u64 64) u128 128),Z1254,Z1254⟩,(R u107 Z2234 107),(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u88 Z391 88),(R (R Z5327 u23 23) u87 87),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u30 (R u29 Z1521 29) 30),Z7146,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3601⟩,⟨⟨(R u109 Z657 109),(R (R Z5581 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1875,(R Z7372 u16 16),Z1875,Z1875⟩,Z2652,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4988,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1031,(R (R Z6448 u64 64) u128 128),Z1031,Z1031⟩,⟨Z2080,Z7623,Z2080,Z2080⟩,(R u88 Z2870 88)⟩,⟨⟨(R Z273 u14 14),(R (R Z5151 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u30 Z1319 30),(R Z6919 u16 16),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u43 Z2251 43),(R Z3261 u128 128)⟩,⟨⟨Z459,Z5359,Z459,Z459⟩,⟨Z1605,(R Z7192 u92 92),Z1605,Z1605⟩,(R Z2484 u128 128),Z3660⟩,⟨⟨Z775,Z5763,Z775,Z775⟩,⟨(R u109 Z1925 109),Z7408,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2677,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z5069 u14 14) u78 78),Z139,Z139⟩,⟨Z1105,Z6725,Z1105,Z1105⟩,⟨Z2096,(R Z7742 u92 92),Z2096,Z2096⟩,(R u126 (R u122 Z2983 122) 126)⟩,⟨⟨Z322,(R (R Z5171 u14 14) u78 78),Z322,Z322⟩,⟨(R Z1407 u92 92),Z6960,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2307 45),Z3392⟩,⟨⟨Z512,(R (R Z5526 u23 23) u87 87),Z512,Z512⟩,⟨Z1768,(R (R Z7289 u64 64) u128 128),Z1768,Z1768⟩,(R u49 Z2526 49),Z3722⟩,⟨⟨Z828,Z6012,Z828,Z828⟩,⟨Z1985,Z7462,Z1985,Z1985⟩,(R u113 Z2726 113),(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨Z181,(R (R Z5094 u14 14) u78 78),Z181,Z181⟩,⟨(R u88 Z1238 88),Z6788,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2203,(R (R Z7822 u64 64) u128 128),Z2203,Z2203⟩,(R u107 Z3037 107)⟩,⟨⟨Z357,Z5205,Z357,Z357⟩,⟨Z1424,Z7016,Z1424,Z1424⟩,(R u109 Z2325 109),Z3495⟩,⟨⟨Z579,(R (R Z5558 u23 23) u87 87),Z579,Z579⟩,⟨(R u107 Z1830 107),(R Z7324 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2602 113),Z3817⟩,⟨⟨(R Z931 u81 81),(R Z6170 u16 16),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z2029,(R (R Z7500 u64 64) u128 128),Z2029,Z2029⟩,(R u126 Z2774 126),(R (R Z4908 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4969 u23 23) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z6312 u92 92),Z999,Z999⟩,⟨Z2062,(R Z7591 u92 92),Z2062,Z2062⟩,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z231 65),(R (R Z5122 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1284,Z6870,Z1284,Z1284⟩,(R u107 Z2239 107),(R u109 Z3145 109)⟩,⟨⟨(R u88 Z396 88),(R (R Z5333 u23 23) u87 87),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1572,(R (R Z7162 u64 64) u128 128),Z1572,Z1572⟩,(R u109 (R u107 Z2420 107) 109),Z3617⟩,⟨⟨(R Z747 u16 16),Z5593,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1879,(R Z7379 u16 16),Z1879,Z1879⟩,Z2662,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5018,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R (R Z6566 u64 64) u92 92) u128 128),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z2084,(R Z7692 u92 92),Z2084,Z2084⟩,(R u88 Z2882 88)⟩,⟨⟨Z285,(R (R Z5156 u14 14) u78 78),Z285,Z285⟩,⟨(R u122 Z1343 122),(R Z6926 u16 16),(R u122 Z1343 122),(R u122 Z1343 122)⟩,(R u107 Z2271 107),Z3318⟩,⟨⟨Z488,Z5385,Z488,Z488⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z7226 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u49 Z2491 49),Z3675⟩,⟨⟨Z810,Z5797,Z810,Z810⟩,⟨Z1955,Z7417,Z1955,Z1955⟩,Z2681,(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z5075 u14 14) u78 78),Z160,Z160⟩,⟨(R u30 Z1115 30),Z6757,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2100,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2100,Z2100⟩,(R u126 (R u122 Z2989 122) 126)⟩,⟨⟨Z331,(R (R Z5177 u14 14) u78 78),Z331,Z331⟩,⟨(R Z1411 u92 92),Z6967,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2312 45),Z3415⟩,⟨⟨(R u107 Z542 107),(R (R Z5531 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1778 u97 97),(R (R Z7297 u16 16) u92 92),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2549 113),Z3759⟩,⟨⟨(R Z904 u17 17),Z6072,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1990,Z7468,Z1990,Z1990⟩,Z2750,Z4871⟩⟩,⟨⟨⟨Z186,(R (R Z5099 u14 14) u78 78),Z186,Z186⟩,⟨(R u88 Z1242 88),Z6801,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u43 Z2221 43),(R (R Z7836 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5225 u23 23) u87 87),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1428,Z7024,Z1428,Z1428⟩,Z2329,Z3501⟩,⟨⟨Z596,(R (R Z5565 u23 23) u87 87),Z596,Z596⟩,⟨Z1849,(R Z7328 u16 16),Z1849,Z1849⟩,(R u113 Z2612 113),Z3829⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z6236 u16 16),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z2046,(R Z7525 u92 92),Z2046,Z2046⟩,(R u126 Z2778 126),(R (R Z4914 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4920 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z982,(R Z6264 u16 16),Z982,Z982⟩,⟨Z2051,Z7552,Z2051,Z2051⟩,Z2815⟩,⟨⟨Z191,(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),Z191,Z191⟩,⟨(R u88 Z1247 88),(R (R Z6817 u64 64) u128 128),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u107 Z2226 107),(R (R Z7850 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u88 Z382 88),Z5248,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1433,(R (R Z7033 u64 64) u128 128),Z1433,Z1433⟩,(R u109 Z2357 109),Z3519⟩,⟨⟨(R Z612 u92 92),(R (R Z5572 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1859,(R Z7349 u16 16),Z1859,Z1859⟩,Z2626,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4974 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1015 u24 24),(R (R Z6348 u64 64) u128 128),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2067,Z7608,Z2067,Z2067⟩,Z2852⟩,⟨⟨Z244,(R (R Z5132 u14 14) u78 78),Z244,Z244⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z6882 u64 64) u128 128),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u43 Z2244 43),(R Z3232 u64 64)⟩,⟨⟨(R u1 Z414 1),Z5340,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1579,(R Z7175 u16 16),Z1579,Z1579⟩,(R (R Z2458 u16 16) u64 64),Z3633⟩,⟨⟨Z755,Z5622,Z755,Z755⟩,⟨Z1887,(R Z7389 u16 16),Z1887,Z1887⟩,Z2670,(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5058 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z6628 u64 64) u128 128),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2089,Z7708,Z2089,Z2089⟩,(R u122 (R u113 Z2928 113) 122)⟩,⟨⟨(R Z295 u78 78),(R (R Z5162 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1365,Z6933,Z1365,Z1365⟩,(R u107 Z2276 107),Z3352⟩,⟨⟨Z501,(R (R Z5514 u23 23) u87 87),Z501,Z501⟩,⟨(R u30 Z1626 30),(R Z7252 u92 92),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u113 Z2511 113),Z3707⟩,⟨⟨Z821,Z5828,Z821,Z821⟩,⟨Z1970,Z7441,Z1970,Z1970⟩,(R u113 Z2712 113),(R (R Z4814 u23 23) u87 87)⟩⟩,⟨⟨⟨Z167,(R (R Z5084 u14 14) u78 78),Z167,Z167⟩,⟨Z1128,(R Z6771 u16 16),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7802 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z347 u87 87),(R (R Z5189 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1417,(R (R Z6991 u64 64) u128 128),Z1417,Z1417⟩,(R u109 Z2317 109),Z3439⟩,⟨⟨(R u107 Z554 107),(R (R Z5548 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1784,(R Z7304 u16 16),Z1784,Z1784⟩,(R u113 Z2554 113),Z3764⟩,⟨⟨Z920,Z6112,Z920,Z920⟩,⟨Z1995,Z7480,Z1995,Z1995⟩,(R Z2760 u62 62),Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4938 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R Z6274 u16 16),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z2055,(R Z7578 u92 92),Z2055,Z2055⟩,Z2821⟩,⟨⟨(R u1 Z195 1),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),Z6856,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,(R u107 Z2230 107),(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u88 Z387 88),Z5282,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u30 (R u29 Z1471 29) 30),(R Z7060 u16 16),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,(R u126 (R u109 Z2363 109) 126),Z3572⟩,⟨⟨(R Z616 u92 92),(R (R Z5577 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1866,(R (R Z7358 u16 16) u92 92),Z1866,Z1866⟩,Z2647,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4979,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,Z6436,Z1025,Z1025⟩,⟨Z2077,Z7618,Z2077,Z2077⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z269 u14 14),(R (R Z5148 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1312 30),(R (R Z6916 u64 64) u128 128),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u43 Z2248 43),Z3255⟩,⟨⟨(R u65 Z446 65),Z5349,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1588 29),(R Z7183 u16 16),(R u29 Z1588 29),(R u29 Z1588 29)⟩,Z2479,Z3653⟩,⟨⟨Z772,Z5671,Z772,Z772⟩,⟨(R u45 Z1892 45),(R Z7401 u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2674,(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5066 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R Z6715 u16 16),Z1102,Z1102⟩,⟨Z2093,(R (R Z7726 u64 64) u128 128),Z2093,Z2093⟩,(R u126 (R u122 Z2973 122) 126)⟩,⟨⟨(R Z299 u78 78),(R (R Z5167 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1397,Z6942,Z1397,Z1397⟩,(R u45 Z2300 45),Z3375⟩,⟨⟨(R Z508 u78 78),(R (R Z5523 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1731,(R (R Z7282 u64 64) u128 128),Z1731,Z1731⟩,Z2522,Z3716⟩,⟨⟨(R Z825 u78 78),Z5972,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1980,(R Z7449 u92 92),Z1980,Z1980⟩,(R u113 Z2719 113),(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨Z177,(R (R Z5089 u14 14) u78 78),Z177,Z177⟩,⟨(R u88 Z1137 88),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z2178 u58 58),(R (R Z7814 u64 64) u128 128),(R Z2178 u58 58),(R Z2178 u58 58)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z352 u87 87),Z5198,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1421,Z7010,Z1421,Z1421⟩,(R u109 Z2322 109),Z3465⟩,⟨⟨Z559,(R (R Z5554 u23 23) u87 87),Z559,Z559⟩,⟨(R u107 Z1819 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2558 113),Z3810⟩,⟨⟨Z926,Z6156,Z926,Z926⟩,⟨Z2018,Z7490,Z2018,Z2018⟩,(R u126 Z2769 126),(R (R Z4905 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4949,Z35,Z35⟩,⟨Z993,(R (R (R Z6292 u16 16) u64 64) u128 128),Z993,Z993⟩,⟨Z2059,Z7584,Z2059,Z2059⟩,(R Z2835 u87 87)⟩,⟨⟨(R u65 Z225 65),(R (R Z5115 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1255 29),Z6865,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u107 Z2236 107),(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u88 Z393 88),(R (R Z5328 u23 23) u87 87),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u30 (R u29 Z1524 29) 30),(R (R Z7151 u64 64) u128 128),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3613⟩,⟨⟨(R u109 Z659 109),(R (R Z5583 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1876,(R Z7373 u16 16),Z1876,Z1876⟩,Z2659,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4992,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1034 88),Z6506,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2081,(R (R Z7626 u64 64) u128 128),Z2081,Z2081⟩,(R u88 Z2873 88)⟩,⟨⟨Z276,(R (R Z5152 u14 14) u78 78),Z276,Z276⟩,⟨Z1321,(R (R Z6922 u16 16) u92 92),Z1321,Z1321⟩,(R u43 Z2252 43),(R Z3262 u128 128)⟩,⟨⟨Z475,Z5360,Z475,Z475⟩,⟨Z1608,(R (R Z7201 u64 64) u128 128),Z1608,Z1608⟩,(R Z2485 u128 128),Z3671⟩,⟨⟨Z776,Z5789,Z776,Z776⟩,⟨(R u109 Z1930 109),(R (R Z7410 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2678,(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5070 u14 14) u78 78),Z141,Z141⟩,⟨(R u30 Z1112 30),(R (R Z6730 u64 64) u128 128),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2097,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2097,Z2097⟩,(R u126 (R u122 Z2984 122) 126)⟩,⟨⟨(R Z323 u23 23),(R (R Z5172 u14 14) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1408 u92 92),Z6963,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2309 45),Z3395⟩,⟨⟨(R u43 Z519 43),(R (R Z5527 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1769,(R (R Z7291 u64 64) u128 128),Z1769,Z1769⟩,(R u49 Z2528 49),Z3735⟩,⟨⟨(R Z829 u78 78),(R (R Z6026 u64 64) u128 128),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1987,Z7463,Z1987,Z1987⟩,Z2731,Z4863⟩⟩,⟨⟨⟨Z182,(R (R Z5096 u14 14) u78 78),Z182,Z182⟩,⟨(R u88 Z1239 88),Z6790,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u43 Z2212 43),(R (R Z7829 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z360,Z5207,Z360,Z360⟩,⟨Z1425,(R (R Z7021 u64 64) u128 128),Z1425,Z1425⟩,(R u109 Z2326 109),Z3496⟩,⟨⟨(R Z588 u16 16),(R (R Z5559 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1833 u97 97),(R Z7325 u16 16),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2603 113),Z3823⟩,⟨⟨(R Z932 u81 81),(R (R Z6230 u64 64) u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z2032,(R Z7512 u92 92),Z2032,Z2032⟩,(R u126 Z2775 126),(R (R Z4911 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4970 u23 23) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,Z6332,Z1003,Z1003⟩,⟨Z2063,(R Z7592 u92 92),Z2063,Z2063⟩,Z2840⟩,⟨⟨(R u65 Z232 65),(R (R Z5123 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1290,(R (R Z6873 u64 64) u128 128),Z1290,Z1290⟩,(R u107 Z2240 107),(R u126 (R u122 Z3189 122) 126)⟩,⟨⟨Z397,(R (R Z5335 u23 23) u87 87),Z397,Z397⟩,⟨(R u29 Z1573 29),Z7164,(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u109 (R u107 Z2421 107) 109),Z3618⟩,⟨⟨(R Z748 u16 16),Z5594,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1883,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1883,Z1883⟩,Z2663,Z3883⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5042,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z6605,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z2085,(R Z7694 u92 92),Z2085,Z2085⟩,(R u88 Z2885 88)⟩,⟨⟨Z286,(R (R Z5158 u14 14) u78 78),Z286,Z286⟩,⟨(R u122 Z1353 122),(R Z6927 u16 16),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u107 Z2272 107),Z3322⟩,⟨⟨Z489,(R (R Z5421 u23 23) u87 87),Z489,Z489⟩,⟨(R Z1621 u93 93),(R Z7238 u92 92),(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u49 Z2495 49),Z3680⟩,⟨⟨Z811,Z5798,Z811,Z811⟩,⟨Z1959,Z7419,Z1959,Z1959⟩,(R u49 Z2682 49),(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z5076 u14 14) u78 78),Z161,Z161⟩,⟨(R u88 Z1122 88),Z6760,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2101,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2101,Z2101⟩,(R u126 (R u122 Z2990 122) 126)⟩,⟨⟨Z333,(R (R Z5180 u14 14) u78 78),Z333,Z333⟩,⟨Z1412,(R (R Z6970 u64 64) u128 128),Z1412,Z1412⟩,(R u109 Z2313 109),Z3432⟩,⟨⟨(R u107 Z545 107),(R (R Z5543 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1779 u97 97),(R Z7299 u16 16),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u122 (R u113 Z2550 113) 122),Z3760⟩,⟨⟨(R Z905 u17 17),Z6092,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1991,(R (R Z7473 u64 64) u128 128),Z1991,Z1991⟩,(R Z2756 u62 62),Z4872⟩⟩,⟨⟨⟨Z187,(R (R Z5101 u14 14) u78 78),Z187,Z187⟩,⟨(R u88 Z1243 88),Z6803,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u43 Z2222 43),(R (R Z7839 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3047⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5228 u23 23) u87 87),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1429,(R (R Z7026 u64 64) u128 128),Z1429,Z1429⟩,(R u45 Z2330 45),Z3503⟩,⟨⟨Z602,(R (R Z5567 u23 23) u87 87),Z602,Z602⟩,⟨Z1850,(R Z7329 u16 16),Z1850,Z1850⟩,(R u113 Z2613 113),Z3830⟩,⟨⟨(R Z960 u17 17),(R Z6238 u16 16),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z2047,(R Z7526 u92 92),Z2047,Z2047⟩,(R u126 Z2780 126),(R (R Z4915 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21340 ok21340)
