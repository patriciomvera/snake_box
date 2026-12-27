import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s38975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249067261) (lf 9002812825677532119052) (lf 57349)) (node (lf 125906229502117) (lf 16107724972) (lf 1153029269497610302) (lf 125906229502117)) (node (lf 125908377247941) (lf 1144052852273938460) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 1004417077119418404) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 1098959680723943444) (lf 79791760605864921497911300)) (node (lf 103915460059301) (lf 9371702673355143708688) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 131953476337716) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 130856849883184) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113809185431691) (lf 3424597) (lf 140750643003460) (lf 113809185431691)) (node (lf 64324987297813) (lf 13691617356) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724066449) (lf 950357387037261832) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438324303) (lf 1044957722250641476) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546503) (lf 10940039198) (lf 140748897321002) (lf 10671546503)) (node (lf 139101174472877) (lf 918821190502694940) (lf 139101174472877) (lf 139101174472877)) (node (lf 14564368585) (lf 1004396185324437524) (lf 14564368585) (lf 14564368585)) (node (lf 16443416757) (lf 747672308155727880) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1335431) (lf 17248952513) (lf 6567779558648170446862) (lf 1335431)) (node (lf 1892519) (lf 954875282128011340) (lf 1892519) (lf 1892519)) (node (lf 1646665) (lf 7379562407478526738462) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 116011094556710) (lf 1876131) (lf 1876131))) (node (node (lf 900812294115631236) (lf 3178801) (lf 90170691354660) (lf 900812294115631236)) (node (lf 11476983951) (lf 9371810759746200797200) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629901) (lf 9371900854828492554298) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145129) (lf 140751649783858) (lf 16175145129) (lf 16175145129))) (node (node (lf 44533509398543) (lf 3228003) (lf 6567806592340562624548) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 139650057355316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745107) (lf 1004384090159480844) (lf 1745107) (lf 1745107)) (node (lf 16040943823) (lf 140753059340392) (lf 16040943823) (lf 16040943823))) (node (node (lf 1279072873654468628) (lf 13691805772) (lf 129754989428784) (lf 1279072873654468628)) (node (lf 106115691405471) (lf 98967589650460) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810587) (lf 1071972719723921428) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 936823494652919816) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 103364831641620) (lf 2483200005)) (node (lf 31338833158153) (lf 102264245534736) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 7600896320263237877800) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 116009885630506) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 1098971778305130538) (lf 7453250302387237781643)) (node (lf 167130062790696) (lf 13825064988) (lf 167130062790696) (lf 167130062790696)) (node (lf 131405532717199) (lf 8265096213702441074752) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846282987) (lf 17181597752) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817677) (lf 3342703) (lf 8707664933691781955620) (lf 114909770817677)) (node (lf 34638576115755) (lf 138551351017536) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470204565) (lf 1071979316256817164) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837160) (lf 7674476113383164837896) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 8191210140627843072142) (lf 17046683715) (lf 1153055656971763762) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 927843783054671900) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 14966816928) (lf 6241820749) (lf 6241820749)) (node (lf 68727732084845) (lf 8707800026287440527368) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2617319431) (lf 3227925) (lf 9002776801278559600660) (lf 2617319431)) (node (lf 127554691563656) (lf 927820693310242832) (lf 127554691563656) (lf 127554691563656)) (node (lf 5167996939) (lf 8265042157312772997160) (lf 5167996939) (lf 5167996939)) (node (lf 9003074085041038983332) (lf 1062972119015325738) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 3408201) (lf 114359947362360) (lf 112711552868493)) (node (lf 133603213615283) (lf 16107421726) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 9371954912317672259668) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 17181409363) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190509587) (lf 3383707) (lf 1153035864822644772) (lf 46731190509587)) (node (lf 138001528610987) (lf 138552290541646) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 950363984509779982) (lf 974871) (lf 974871)) (node (lf 68727329300533) (lf 87970057420808) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351843) (lf 878304192522305566) (lf 140750240579646) (lf 1351843)) (node (lf 1597507) (lf 1144024264971190300) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 950350791846445092) (lf 1040479) (lf 1040479)) (node (lf 9445872510601273245884) (lf 738678309214519308) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 155655) (lf 17249067249) (lf 1062952875548573708) (lf 155655)) (node (lf 8412526037914533249156) (lf 918841538850160698) (lf 1153055658179723332) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 7600815249972386922526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 1062972118612672548) (lf 843877) (lf 843877))) (node (node (lf 92918464454791) (lf 3162407) (lf 1098981673104474132) (lf 92918464454791)) (node (lf 130304812884139) (lf 927836090902626320) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947084) (lf 131955086950476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145191) (lf 116010422566962) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892722831) (lf 3391835) (lf 140751448309840) (lf 13892722831)) (node (lf 134702859460787) (lf 1966252) (lf 134702859460787) (lf 134702859460787)) (node (lf 132506252353737) (lf 122608164077576) (lf 132506252353737) (lf 132506252353737)) (node (lf 1648386740300070990) (lf 1099000917779185732) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 2080612379) (lf 1409059) (lf 97860293378096) (lf 2080612379)) (node (lf 1135012671898730676) (lf 131951998779420) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1777865) (lf 116008409301012) (lf 1777865) (lf 1777865)) (node (lf 9298262528114529304756) (lf 8560036922513145774088) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1597579) (lf 3162371) (lf 9002812826777043746830) (lf 1597579)) (node (lf 31338833174565) (lf 1135019269370642508) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 8265006123018195828766) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892515) (lf 1004410480183771174) (lf 1892515) (lf 1892515))) (node (node (lf 5033271307) (lf 3326257) (lf 1044925284241702948) (lf 5033271307)) (node (lf 16040419471) (lf 1080977169930895376) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132620) (lf 8265042170506912530496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 116011227922488) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398537) (lf 3211625) (lf 801730896981262372) (lf 44533509398537)) (node (lf 12013854871) (lf 113262180548666) (lf 12013854871) (lf 12013854871)) (node (lf 1744981) (lf 1004393985764278284) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 140753327775852) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302559) (lf 15033172003) (lf 103366038847538) (lf 1302559)) (node (lf 17114341567) (lf 123156845821980) (lf 17114341567) (lf 17114341567)) (node (lf 1728715) (lf 116009483894820) (lf 1728715) (lf 1728715)) (node (lf 8523833403) (lf 855787292420718600) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 1062937482922655764) (lf 10000343173)) (node (lf 57728186064937) (lf 116557896908816) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 9297996775047603634216) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 122606955462698) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3350935) (lf 127554087092272) (lf 42333143965709)) (node (lf 1369129474381381648) (lf 16912449564) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8781650092566125297806) (lf 1135039060378615872) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15772246187) (lf 116011631607876) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155233932) (lf 3277173) (lf 103365099323428) (lf 936836693155233932)) (node (lf 11585104751532957909018) (lf 116561655005256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9002984002601856041108) (lf 122606285078542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153054011597586640) (lf 639585917098639368) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 123708011454623) (lf 107214866432028) (lf 134153036005432) (lf 123708011454623)) (node (lf 1441187619047669808) (lf 1135009369000722460) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 116012436684880) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 1153051256106614792) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 936830091722620948) (lf 11208302727)) (node (lf 1342130966965346338) (lf 1143993478645252112) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 13758980235) (lf 7822338313941447966760) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 140751649718314) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 17181179960) (lf 7527046280383705464964)) (node (lf 133603213598867) (lf 98967321215016) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858317001) (lf 950337595827666952) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057627309) (lf 950367286265937982) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117110136283283) (lf 3539327) (lf 1044926379994775590) (lf 117110136283283)) (node (lf 9224227824150620029082) (lf 138552693194836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777815) (lf 1044957718626762766) (lf 1777815) (lf 1777815)) (node (lf 13724936101521842143284) (lf 936836692550746120) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1351717) (lf 954870333990141982) (lf 1071964476071067716) (lf 1351717)) (node (lf 1630403) (lf 131955086163996) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 122606552743972) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 882793497290637324) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358904001) (lf 1153035863212032012) (lf 77978150488493595035746308)) (node (lf 1324114368224616482) (lf 1144021520219095098) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1630279) (lf 131952939352094) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1099000915631702052) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 3309863) (lf 1153029266679037972) (lf 110510650499205)) (node (lf 130303739076749) (lf 1144008873016803344) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1080966177230372916) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257833) (lf 1004410480989077554) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892837519) (lf 3408225) (lf 140753461575790) (lf 13892837519)) (node (lf 103915996881045) (lf 105565196386356) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906966728) (lf 1004417075240370184) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203907735783) (lf 1071972723750453328) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671579275) (lf 13087703092) (lf 12616925232) (lf 10671579275)) (node (lf 1564735) (lf 900812289282998300) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 122608164175892) (lf 1007691) (lf 1007691)) (node (lf 17248985305) (lf 103363220209672) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1089541) (lf 3227907) (lf 140750105985038) (lf 1089541)) (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 1080977170870419486) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990851) (lf 1044957720237375526) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3277107) (lf 140748495519780) (lf 9597722763)) (node (lf 16040583311) (lf 10603446300) (lf 16040583311) (lf 16040583311)) (node (lf 61028331806735) (lf 1080976073640476736) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960523) (lf 127557509644344) (lf 7449960523) (lf 7449960523))) (node (node (lf 79724190736521) (lf 3178861) (lf 1098968476816900132) (lf 79724190736521)) (node (lf 11946737814) (lf 138550948364346) (lf 11946737814) (lf 11946737814)) (node (lf 102762089264516544363790356) (lf 1004400582834143244) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 140753864646772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960982613777367054) (lf 1966115) (lf 140749434191922) (lf 10551960982613777367054)) (node (lf 1564859) (lf 900818886352863260) (lf 1564859) (lf 1564859)) (node (lf 1663131) (lf 116009886548010) (lf 1663131) (lf 1663131)) (node (lf 16980598971) (lf 1062952875280138248) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074117765) (lf 3326221) (lf 6567779561946705330196) (lf 11074117765)) (node (lf 128104447402149) (lf 139647641436176) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 7600923341861002149928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 1004407181917274154) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797112474236461066) (lf 3547567) (lf 103366039699506) (lf 9887797112474236461066)) (node (lf 11289920815357093109794) (lf 98966650126366) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 44535523156041) (lf 8265069196502723313736) (lf 44535523156041) (lf 44535523156041)) (node (lf 1639378441399517284) (lf 127557510332520) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3422724115) (lf 3219847) (lf 140748494667812) (lf 3422724115)) (node (lf 105016045559987) (lf 139651399532616) (lf 105016045559987) (lf 105016045559987)) (node (lf 974937) (lf 1004393985898496014) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 6567707497755597504520) (lf 16846332147) (lf 16846332147))) (node (node (lf 123158188531870) (lf 116561319460892) (lf 1098992666072973368) (lf 123158188531870)) (node (lf 106115691421857) (lf 954868679756480540) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980386013) (lf 129756533358700) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 846754804666581004) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355835527) (lf 3522845) (lf 846774596413046804) (lf 13355835527)) (node (lf 12550774955) (lf 7526983229984559317008) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 8265069178910537269288) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 14966816816) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3359055) (lf 127555966599272) (lf 1171471)) (node (lf 31339638579221) (lf 123156577386536) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573321) (lf 116009215262728) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127393965) (lf 1044957721847988286) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116560313360530) (lf 878307490117713936) (lf 1044926379994841126) (lf 116560313360530)) (node (lf 106115557187765) (lf 139653010145376) (lf 106115557187765) (lf 106115557187765)) (node (lf 1826967) (lf 140751649488910) (lf 1826967) (lf 1826967)) (node (lf 139104664576213) (lf 140748226887688) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414891845003001860) (lf 1144003926154002462) (lf 140751448539216) (lf 88255274414891845003001860)) (node (lf 42336097181701) (lf 131955220398108) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457348696) (lf 122606552809508) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358985919) (lf 6567779557548658819084) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1335429) (lf 141304224686305) (lf 87970460073998) (lf 1335429)) (node (lf 15503532199) (lf 918844288233209928) (lf 15503532199) (lf 15503532199)) (node (lf 13490512007) (lf 9371756724247253647390) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 122606686961702) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3244331) (lf 1153055654958497812) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 7527136352371890192400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301325) (lf 9372080995515052818484) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 1062972119552196658) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175854093) (lf 3514795) (lf 747687701855387684) (lf 26939175854093)) (node (lf 846776247694688404) (lf 116560312827956) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8855446076609906933904) (lf 1098994316682887176) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114734831) (lf 1062977070374420584) (lf 17114734831) (lf 17114734831))) (node (node (lf 837756402512576650) (lf 13087752250) (lf 104466221613104) (lf 837756402512576650)) (node (lf 69823216705567) (lf 1008898681950502940) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 1044951121959649300) (lf 1827037) (lf 1827037)) (node (lf 17181868264) (lf 801715504221143048) (lf 17181868264) (lf 17181868264)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 765699907515662356) (lf 4630585349)) (node (lf 57727112241161) (lf 86871082516496) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 9372080983420424912926) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315726437) (lf 1098994318696153126) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403045515) (lf 3211577) (lf 93469226237994) (lf 10403045515)) (node (lf 130854635782286) (lf 12482723868) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644900102929432590) (lf 8265069192104676802624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 130856044576824) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 3342701) (lf 7010564478907416199204) (lf 114908697059465)) (node (lf 1405158271937314856) (lf 113262583201856) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 119311307415701) (lf 950363984375562252) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 720652915320127496) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105014166282383) (lf 16912769148) (lf 140750106279986) (lf 105014166282383)) (node (lf 17114325179) (lf 1135006070465789980) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 116010423418930) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 1153025967338799112) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221798021) (lf 3375377) (lf 1153011674492731412) (lf 13221798021)) (node (lf 127554691580068) (lf 837748699420655632) (lf 127554691580068) (lf 127554691580068)) (node (lf 8560262142083443769480) (lf 9298023796645367906344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 1004417077522071594) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787531) (lf 3260741) (lf 140749435043890) (lf 112709673787531)) (node (lf 12550840499) (lf 112160789856286) (lf 12550840499) (lf 12550840499)) (node (lf 44535523123217) (lf 1080977173957427276) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057873069) (lf 130856045215854) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 3441021) (lf 1098981674178215972) (lf 12013723795)) (node (lf 103916399648939) (lf 138552156323916) (lf 103916399648939) (lf 103916399648939)) (node (lf 679959) (lf 116008006647822) (lf 679959) (lf 679959)) (node (lf 2007157) (lf 9002677715489687502856) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 138551552344092) (lf 140753863868472) (lf 303139)) (node (lf 106115624304800) (lf 918844280247222300) (lf 106115624304800) (lf 106115624304800)) (node (lf 1135030266232471756) (lf 134154579869812) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9445872513900345131196) (lf 6567707499954620760076) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122313) (lf 3490079) (lf 103364025581588) (lf 1122313)) (node (lf 129205167038635) (lf 7600815242275805528080) (lf 129205167038635) (lf 129205167038635)) (node (lf 42336231399437) (lf 9371900844932887904296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071984270166769830) (lf 122609505796144) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9961593089371192508422) (lf 3211601) (lf 17181409440) (lf 9961593089371192508422)) (node (lf 64324987412501) (lf 12081004596) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573265) (lf 950350789967396872) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368015970476) (lf 1099000917376532542) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 1335324) (lf 140750106181670) (lf 1237015)) (node (lf 139100906021045) (lf 756691601501437980) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288981) (lf 950349691261059092) (lf 6510288981) (lf 6510288981)) (node (lf 16980549845) (lf 846766899026231304) (lf 16980549845) (lf 16980549845))) (node (node (lf 125905692598437) (lf 1135014319756378152) (lf 1071986466303623276) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 1135030259721961500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345441489) (lf 1004407181514620964) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153061709118423230) (lf 103363488645132) (lf 1153061709118423230) (lf 1153061709118423230)))))) (node (node (node (node (node (lf 90117) (lf 141304359002353) (lf 1098955282677432332) (lf 90117)) (node (lf 6641602578041397330052) (lf 139651064365182) (lf 1153035866567475262) (lf 6641602578041397330052)) (node (lf 117111747289221) (lf 6862945487022662680606) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005191840) (lf 1044951123033391140) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9740205152082650513412) (lf 3260709) (lf 140747420925972) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 810742500590780432) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 918836590108311610) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 134155384815664) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731956871) (lf 3473749) (lf 1044949473497514064) (lf 9731956871)) (node (lf 11363446580124630417428) (lf 13825835086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 132506252353741) (lf 116007603994632) (lf 132506252353741) (lf 132506252353741)) (node (lf 1648386740300103782) (lf 1062972120760156228) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1302679) (lf 10603749406) (lf 1062952877561839658) (lf 1302679)) (node (lf 139100905971885) (lf 927828389891653660) (lf 139100905971885) (lf 139100905971885)) (node (lf 1777877) (lf 116008409235476) (lf 1777877) (lf 1777877)) (node (lf 139104664461525) (lf 747672308692598792) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597575) (lf 17248821441) (lf 103363622862862) (lf 1597575)) (node (lf 15503515783) (lf 954875284275494988) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 7527136360068471586846) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 122608164323366) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3211569) (lf 103365100175396) (lf 1138699)) (node (lf 16040419495) (lf 1080973871395962896) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898132676) (lf 1144046259230720058) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 140752455090226) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175837705) (lf 3260771) (lf 765702100364902436) (lf 26939175837705)) (node (lf 1098981675319459988) (lf 105565599039546) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728707) (lf 116009215295500) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 1071986467847127148) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1279072873654468620) (lf 13826023502) (lf 17181409328) (lf 1279072873654468620)) (node (lf 140200686117051) (lf 109962706092060) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827019) (lf 1098994317488193556) (lf 1827019) (lf 1827019)) (node (lf 8523849851) (lf 1044909887320424456) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 855771900063236116) (lf 4630683653)) (node (lf 57728185999397) (lf 105562780467216) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 7822257249148155150376) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 122606955397162) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3506491) (lf 10737877040) (lf 1155085)) (node (lf 167129056083984) (lf 14227767324) (lf 167129056083984) (lf 167129056083984)) (node (lf 131405532684431) (lf 1080980471687053376) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943819) (lf 17181696056) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817673) (lf 3482023) (lf 8781451909986754379812) (lf 114909770817673)) (node (lf 34638576050203) (lf 139650862661696) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002018649834406084) (lf 1099000914021089292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 9002641686692668473352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8191210140077751713934) (lf 17047249022) (lf 104466221613112) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 954865381221548060) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 122608298491966) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 8781587002582412951560) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 801722100888240148) (lf 2617368583)) (node (lf 1400875) (lf 1008885487810871312) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 1080973873006575656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 1071972721200316458) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3424585) (lf 127554087092280) (lf 112711552835717)) (node (lf 12550824083) (lf 138549069316126) (lf 12550824083) (lf 12550824083)) (node (lf 53331750363153) (lf 9372081013107238862932) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823917) (lf 17181597884) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190509573) (lf 3408255) (lf 1153049058962374692) (lf 46731190509573)) (node (lf 138001260109995) (lf 139651802185806) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 950367283044712462) (lf 1777875) (lf 1777875)) (node (lf 68727329169461) (lf 87970057486344) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 878307491057238046) (lf 936856487249707076) (lf 1368227)) (node (lf 565315) (lf 927853678659469340) (lf 565315) (lf 565315)) (node (lf 778271) (lf 1004393987374891044) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 87970325856268) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 155659) (lf 17249067233) (lf 140750105968652) (lf 155659)) (node (lf 8412526040113556504708) (lf 954870335869190202) (lf 1153055658985029712) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 8264898036627138740254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1071972720797663268) (lf 876645) (lf 876645))) (node (node (lf 110510650499207) (lf 3211559) (lf 140750106034196) (lf 110510650499207)) (node (lf 130303739125901) (lf 954857688666898448) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 1144026467081896012) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 122607492333618) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480971) (lf 3490139) (lf 140753058922600) (lf 10671480971)) (node (lf 99517816152213) (lf 16912842876) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 1004407179635572744) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203907735787) (lf 140751649931332) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3959660571) (lf 1409187) (lf 103366038798384) (lf 3959660571)) (node (lf 1135012671898730668) (lf 1134993975837704220) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 761931) (lf 122605479067668) (lf 761931) (lf 761931)) (node (lf 8523800691) (lf 1153012773199069192) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1335443) (lf 3187075) (lf 882808890587643918) (lf 1335443)) (node (lf 22542605918217) (lf 1144026468625399884) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 1080969474288910366) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 950373881725190182) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3162419) (lf 1062939682751217700) (lf 2885804043)) (node (lf 12819161231) (lf 1080987065535692816) (lf 12819161231) (lf 12819161231)) (node (lf 8707854107422429315212) (lf 1080973874617188416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 122608297689144) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 3228009) (lf 90163711967268) (lf 10035389073414974177288)) (node (lf 12819161239) (lf 116560715481146) (lf 12819161239) (lf 12819161239)) (node (lf 64327403610133) (lf 950352989259120652) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 1099009165123027054) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960965571011592206) (lf 15033720928) (lf 882803388063350834) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 16107536412) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 122606553661476) (lf 2056403) (lf 2056403)) (node (lf 17114833147) (lf 882808890184990728) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 1098966279941685268) (lf 11074084997)) (node (lf 57727649128457) (lf 123154966773776) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 9371783751342576058408) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 116011094589482) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887580933094851559428) (lf 3375425) (lf 134151156957232) (lf 9887580933094851559428)) (node (lf 1466419) (lf 17046683676) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1144046259633373248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224444023324234301610) (lf 122608701374532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936836693155233928) (lf 3252619) (lf 936838887815708708) (lf 936836693155233928)) (node (lf 11585104751532957843482) (lf 123158724870216) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9003002017000365523092) (lf 950349690858405902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1990771) (lf 846754804398145544) (lf 1990771) (lf 1990771))) (node (node (lf 123708011454609) (lf 109964249595932) (lf 17181409336) (lf 123708011454609)) (node (lf 175926223028280) (lf 1144016568389681180) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369885) (lf 122609506451536) (lf 8389369885) (lf 8389369885)) (node (lf 141304224768189) (lf 1153055654153191432) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355786375) (lf 3440925) (lf 1098959680723877908) (lf 13355786375)) (node (lf 1342130965958639626) (lf 6198817656675055681552) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15772278987) (lf 8265060171711282511912) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 122607492284464) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401546) (lf 3391821) (lf 104466222415934) (lf 918828891648401546)) (node (lf 8929061900174174208146) (lf 105564391079976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573325) (lf 1004380791356112904) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104127590605) (lf 1004410481794383934) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283269) (lf 1597475) (lf 140748628820006) (lf 117110136283269)) (node (lf 9224227824150619963546) (lf 139652204838996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728711) (lf 1062965520066510862) (lf 1728711) (lf 1728711)) (node (lf 16980549875) (lf 1044923083607834632) (lf 16980549875) (lf 16980549875))) (node (node (lf 10773132748219717271556) (lf 131954482855966) (lf 140750643232836) (lf 10773132748219717271556)) (node (lf 1663171) (lf 1144026463994478620) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 950357388916310052) (lf 1826975) (lf 1826975)) (node (lf 14093884494345342271550) (lf 936836692819181580) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1106053) (lf 17249050865) (lf 1153055654421626892) (lf 1106053)) (node (lf 10847144904496058220550) (lf 918841539252813888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302198343) (lf 7084360459103108497438) (lf 5302198343) (lf 5302198343)) (node (lf 942183) (lf 140751649669156) (lf 942183) (lf 942183))) (node (node (lf 110512261111941) (lf 3326247) (lf 9002947938064399990804) (lf 110512261111941)) (node (lf 130304812884109) (lf 8264952072126085890064) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 9297996781644673400884) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 950373882530496562) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600770206283894702214) (lf 3440993) (lf 140753864228980) (lf 7600770206283894702214)) (node (lf 134702859460773) (lf 109963242962996) (lf 134702859460773) (lf 134702859460773)) (node (lf 8265082710607389065360) (lf 1044951121154342920) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192058063) (lf 1071979320820219984) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12550660251) (lf 12482723875) (lf 127550328602672) (lf 12550660251)) (node (lf 35738356244511) (lf 918826688060915740) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 950363984912433172) (lf 614427) (lf 614427)) (node (lf 16443580633) (lf 936823494652854280) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 872488965) (lf 3252619) (lf 1153025967741452302) (lf 872488965)) (node (lf 57727649128487) (lf 1135030264486920288) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 8265096195010743402526) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990819) (lf 1062965521677123622) (lf 1990819) (lf 1990819))) (node (node (lf 10403029131) (lf 3309875) (lf 91270202916902) (lf 10403029131)) (node (lf 104465014505614) (lf 11274616860) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644900102929465414) (lf 9298077853035035983936) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 127558314950712) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992845) (lf 3195245) (lf 140748494602276) (lf 88520417992845)) (node (lf 12752044182) (lf 139650460008506) (lf 12752044182) (lf 12752044182)) (node (lf 102762974726248130400632852) (lf 122604942196748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 140753864745076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572064459407374) (lf 1966243) (lf 855787295239290930) (lf 86441664369572064459407374)) (node (lf 12819325087) (lf 927840484519739420) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 122606956314666) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 1071960074534895624) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 738671706507608084) (lf 13221601413)) (node (lf 128104447402121) (lf 711647907975233552) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 7822284270745919422504) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 950367284923760682) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797112474035109892) (lf 3178821) (lf 855781796473192498) (lf 9887797112474035109892)) (node (lf 11289920812058490978322) (lf 102265185058846) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 53331750412365) (lf 1080977173688991816) (lf 53331750412365) (lf 53331750412365)) (node (lf 1639370194860933196) (lf 127558315638888) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10134659219) (lf 3375485) (lf 855787294299766820) (lf 10134659219)) (node (lf 105016045559979) (lf 116561923440716) (lf 105016045559979) (lf 105016045559979)) (node (lf 729111) (lf 950352989393338382) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 666607515399782408) (lf 16443662515) (lf 16443662515))) (node (node (lf 1008911880453079184) (lf 123156241842204) (lf 140751447654456) (lf 1008911880453079184)) (node (lf 141300197744829) (lf 1008911876090232860) (lf 141300197744829) (lf 141300197744829)) (node (lf 14832804045) (lf 129757338665068) (lf 14832804045) (lf 14832804045)) (node (lf 141304224522429) (lf 7674485122781442850828) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 8707664924895688933396) (lf 11208417415)) (node (lf 11611234443) (lf 1080950781651435536) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921925) (lf 1080977171541508136) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 122608297689136) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789811215) (lf 3408207) (lf 129754989854828) (lf 43432789811215)) (node (lf 64325255864371) (lf 16107503656) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178595529) (lf 122606285029384) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007368016167116) (lf 1062965523287736382) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087049461892) (lf 1008885487810928656) (lf 882808892198256678) (lf 954862087049461892)) (node (lf 106115557187757) (lf 16913399932) (lf 106115557187757) (lf 106115557187757)) (node (lf 1630359) (lf 140752454795278) (lf 1630359) (lf 1630359)) (node (lf 139104664576181) (lf 6125057697579801018376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348927598900822020) (lf 1144021518340046878) (lf 1062977068025610344) (lf 10773348927598900822020)) (node (lf 55531042054213) (lf 1135020364117164060) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348688) (lf 116011094540324) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358887615) (lf 8781388846397831544844) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 103364831592462) (lf 1597573)) (node (lf 11342766215) (lf 927851487487967304) (lf 11342766215) (lf 11342766215)) (node (lf 15503843527) (lf 7822257243650597011486) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 950357389050527782) (lf 1925349) (lf 1925349))) (node (node (lf 7379454313395251101828) (lf 3260715) (lf 765702107344224292) (lf 7379454313395251101828)) (node (lf 1062952877763674252) (lf 7600923328666862616592) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 1080969476167958586) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 1071972721737187378) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361898509) (lf 3539297) (lf 846768000416923684) (lf 44531361898509)) (node (lf 1098981675319574692) (lf 123157382692916) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8855446076609772716176) (lf 1099000913752653832) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194319) (lf 1071984268823871592) (lf 16175194319) (lf 16175194319))) (node (node (lf 51129237020685) (lf 12886237248) (lf 107764756545584) (lf 51129237020685)) (node (lf 1432179870104240158) (lf 131952669949980) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1810643) (lf 1044957719029415956) (lf 1810643) (lf 1810643)) (node (lf 17181868248) (lf 7674647250169005228040) (lf 17181868248) (lf 17181868248)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 87970862727188) (lf 1409392645)) (node (lf 31339370061861) (lf 92368640737296) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035271) (lf 918828893258481704) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3227961) (lf 103365502828586) (lf 11476787339)) (node (lf 130854635749518) (lf 12885426204) (lf 130854635749518) (lf 130854635749518)) (node (lf 131405666967755) (lf 1080977173152120896) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 130856849883192) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817679) (lf 3162479) (lf 7231925407792333471780) (lf 114909770817679)) (node (lf 171527639564328) (lf 116561118134336) (lf 171527639564328) (lf 171527639564328)) (node (lf 134705007206597) (lf 1004407179904008204) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347153) (lf 630578717843881992) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191075032088930599054) (lf 16913031292) (lf 9002893911361545863218) (lf 8191075032088930599054)) (node (lf 140200551866527) (lf 1144013269854748700) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 14161281080) (lf 6510321741) (lf 6510321741)) (node (lf 16846250171) (lf 7674728314962298044424) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7231862348606289805445) (lf 3408145) (lf 1153012774004375572) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 864770297587531792) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443753096) (lf 9371810772940340330536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 1044951123436044330) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3293509) (lf 12617777208) (lf 112711552835723)) (node (lf 12148170899) (lf 113260301500446) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412305) (lf 1080987069562224716) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 130856850522222) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013756563) (lf 3506557) (lf 140750106165284) (lf 12013756563)) (node (lf 103916399648923) (lf 139651667968076) (lf 103916399648923) (lf 103916399648923)) (node (lf 778263) (lf 122605076414478) (lf 778263) (lf 778263)) (node (lf 68727329415253) (lf 1153002877594271752) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 139651063988252) (lf 1044939579771912254) (lf 319523)) (node (lf 140750441922748) (lf 927851479636181020) (lf 140750441922748) (lf 140750441922748)) (node (lf 1826911) (lf 134155385176180) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 666609714423037964) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40133315338247) (lf 3522847) (lf 882786895388934164) (lf 40133315338247)) (node (lf 12550758539) (lf 8264898028930557345808) (lf 12550758539) (lf 12550758539)) (node (lf 59928551710733) (lf 1080987067146305576) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908841) (lf 127558314950704) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067841052682) (lf 3342673) (lf 1098982773421408318) (lf 9961593097067841052682)) (node (lf 31339638464533) (lf 12483657786) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595473) (lf 950352988990685192) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298226494919463764140) (lf 140751649882174) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080563207) (lf 548892) (lf 801734195918815274) (lf 2080563207)) (node (lf 139100906021037) (lf 810734797835190300) (lf 139100906021037) (lf 139100906021037)) (node (lf 5973385289) (lf 1004392886789505044) (lf 5973385289) (lf 5973385289)) (node (lf 16980549813) (lf 7674584199774221926408) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517145063557) (lf 1144021519011135528) (lf 140753327587436) (lf 99517145063557)) (node (lf 117111747322053) (lf 1144037459110920220) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709622460577) (lf 950367284521107492) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445881521099197104318) (lf 936825693676109836) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 155653) (lf 141304359002337) (lf 140746884055052) (lf 155653)) (node (lf 8412526040113757855906) (lf 878307492936286266) (lf 1153051259730493502) (lf 8412526040113757855906)) (node (lf 125907840311429) (lf 7084306415907579953182) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 1044957720103157796) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9740205152083120300038) (lf 3309861) (lf 855787293226024980) (lf 9740205152083120300038)) (node (lf 130303739125925) (lf 837764098355052560) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 131953878990906) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059530792) (lf 17181597744) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10671497359) (lf 3490133) (lf 1062963872007028816) (lf 10671497359)) (node (lf 103915996995749) (lf 14228488276) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709085556881) (lf 122604673761288) (lf 123709085556881) (lf 123709085556881)) (node (lf 1648378493627318350) (lf 1071972722945146948) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1237127) (lf 13087522846) (lf 140750106214442) (lf 1237127)) (node (lf 864795044787683500) (lf 954849988058529820) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15101272265) (lf 122605479002132) (lf 15101272265) (lf 15101272265)) (node (lf 139104664461493) (lf 846767998537875464) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1204363) (lf 141303419248833) (lf 936826793187737614) (lf 1204363)) (node (lf 1384489) (lf 1008918479804039244) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 7600923336363444011038) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 950363986120392742) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3244337) (lf 855774099891798052) (lf 1006739467)) (node (lf 12819193999) (lf 8265060158517142978576) (lf 12819193999) (lf 12819193999)) (node (lf 8117504253868195217548) (lf 7527172407557188288576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638012073) (lf 14161510456) (lf 15638012073) (lf 15638012073))) (node (node (lf 44531361882121) (lf 3342691) (lf 9002776810074652622884) (lf 44531361882121)) (node (lf 12819259559) (lf 109963645616186) (lf 12819259559) (lf 12819259559)) (node (lf 1990867) (lf 122606285062156) (lf 1990867) (lf 1990867)) (node (lf 17114718439) (lf 1071986468652433516) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164980977407000588) (lf 14228414548) (lf 140751447654448) (lf 10478164980977407000588)) (node (lf 1581247) (lf 112161729380380) (lf 1581247) (lf 1581247)) (node (lf 2056415) (lf 140751649538068) (lf 2056415) (lf 2056415)) (node (lf 8389615723) (lf 1098953083654176776) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 882793497827508244) (lf 4630814725)) (node (lf 57727112224777) (lf 109960827043856) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 8264979106917989695528) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 950357389318963242) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559947) (lf 3522875) (lf 12617777200) (lf 15944059559947)) (node (lf 167130062790672) (lf 15033171996) (lf 167130062790672) (lf 167130062790672)) (node (lf 8781650092566125297862) (lf 9371900858127027437632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 116011228954686) (lf 16040943787) (lf 16040943787))) (node (node (lf 720655664502898824) (lf 3178869) (lf 9002812838871671652388) (lf 720655664502898824)) (node (lf 32439015923739) (lf 112163608428616) (lf 32439015923739) (lf 32439015923739)) (node (lf 8117540287063797563540) (lf 950340894765252622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837136) (lf 1152998479547695112) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 106113677910161) (lf 107212987154460) (lf 127555966140472) (lf 106113677910161)) (node (lf 1581121) (lf 1008908577555300380) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 116011631378500) (lf 6241820701) (lf 6241820701)) (node (lf 1711436586065756252) (lf 9002947931467330224136) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 9597689991) (lf 3293461) (lf 81367618945044) (lf 9597689991)) (node (lf 58827831861259) (lf 131951059238928) (lf 58827831861259) (lf 58827831861259)) (node (lf 13893214411) (lf 9371846801737359360040) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 1098994318964588586) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 3162443) (lf 129753110380600) (lf 774698310208405636)) (node (lf 16308986035) (lf 139648580960286) (lf 16308986035) (lf 16308986035)) (node (lf 12396644407632502259728) (lf 116009483362340) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 139104396091597) (lf 17181409375) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801187861) (lf 3473791) (lf 1153055656032239652) (lf 46732801187861)) (node (lf 7010609527555859234970) (lf 123159530176596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827033) (lf 950373880114577422) (lf 1827033) (lf 1827033)) (node (lf 13724904574675183108148) (lf 103364831543304) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1400995) (lf 900827138461597726) (lf 1044942878306795588) (lf 1400995)) (node (lf 614467) (lf 954875276826345500) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 950352990869733412) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529118) (lf 87970325921804) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 548875) (lf 17249067201) (lf 7674728317161321299980) (lf 548875)) (node (lf 1368103) (lf 131954483085370) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 918828892587393054) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 1071979317867429924) (lf 942181) (lf 942181))) (node (node (lf 110512261111943) (lf 3227943) (lf 1153025968144105492) (lf 110512261111943)) (node (lf 103915460010125) (lf 1008900884195442704) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 131955623821396) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404841) (lf 116011094655026) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480967) (lf 3318163) (lf 1099008062188847212) (lf 10671480967)) (node (lf 134702322573477) (lf 17047060606) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178546321) (lf 950367282642059272) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192090831) (lf 1044951125986181200) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3959676955) (lf 1409091) (lf 1098976173398310960) (lf 3959676955)) (node (lf 1135011022429913260) (lf 837761893560287260) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1007709) (lf 116011094409236) (lf 1007709) (lf 1007709)) (node (lf 8523800679) (lf 7674611221371986198536) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597587) (lf 3195139) (lf 936852086116188174) (lf 1597587)) (node (lf 57727112241189) (lf 1008922871206674467) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 1080973872335487006) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 1004417077253636134) (lf 1925315) (lf 1925315))) (node (node (lf 2885902347) (lf 3195187) (lf 1071946882005975076) (lf 2885902347)) (node (lf 16040583335) (lf 9298167898639304491024) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898083468) (lf 7600977398250670227520) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742795) (lf 116011630624824) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 103365099257892) (lf 10035389090457605750796)) (node (lf 12752142502) (lf 123157785346106) (lf 12752142502) (lf 12752142502)) (node (lf 64327135043605) (lf 1004396184787566604) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 140753461993582) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960982613777399830) (lf 15033172035) (lf 1062947375842525234) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 139649520484380) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 116009618112550) (lf 1728667) (lf 1728667)) (node (lf 16980599027) (lf 936852085713534984) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 140748226986004) (lf 13221568645)) (node (lf 57728185999369) (lf 16107307024) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 7379562412976084877352) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 122608164356138) (lf 15906709733) (lf 15906709733))) (node (node (lf 81000833945388945089052676) (lf 3408193) (lf 17181179952) (lf 81000833945388945089052676)) (node (lf 32439150206995) (lf 92369580261406) (lf 32439150206995) (lf 32439150206995)) (node (lf 8781650092016033906830) (lf 1080976074177347656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941613) (lf 116012436914256) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155217544) (lf 3449251) (lf 1044925280483213348) (lf 936836693155217544)) (node (lf 11585104749883086422042) (lf 16107765832) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 729171) (lf 1004392886386851854) (lf 729171) (lf 729171)) (node (lf 7852679219) (lf 7674485120582419595272) (lf 7852679219) (lf 7852679219))) (node (node (lf 105563922088080) (lf 112163272884252) (lf 1098986069003108408) (lf 105563922088080)) (node (lf 175926223028272) (lf 918839882200645660) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 127557510103144) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719085) (lf 720654015100207116) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134610055) (lf 3473693) (lf 140747420860436) (lf 10134610055)) (node (lf 10994736881380117200906) (lf 774706006990241808) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893197963) (lf 1080976072029863976) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 14965735472) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3457357) (lf 107764757299268) (lf 918828891447050372)) (node (lf 1482805) (lf 112161460944936) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 950340894362599432) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590573) (lf 950373883335802942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 98966046916740) (lf 10939924496) (lf 9002812839971183280166) (lf 98966046916740)) (node (lf 9224218816401005428890) (lf 16107962464) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728663) (lf 1062972117136277518) (lf 1728663) (lf 1728663)) (node (lf 16443662549) (lf 1062937482117349384) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773348927599102173218) (lf 1134996726899245086) (lf 1044949475376562256) (lf 10773348927599102173218)) (node (lf 1613893) (lf 954876376337989660) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1004400584444756004) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 1098966279404814348) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 17249050849) (lf 720657313769357326) (lf 1138821)) (node (lf 10847144904496058220550) (lf 1008913531800387648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 8264952079822667284510) (lf 13893181639) (lf 13893181639)) (node (lf 942187) (lf 140752454975524) (lf 942187) (lf 942187))) (node (node (lf 110512261177481) (lf 3162411) (lf 9003074038853966594068) (lf 110512261177481)) (node (lf 846771849111306380) (lf 7084387473004291375120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 8265006135112823734324) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 1044951123972915250) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 3473761) (lf 747687701318516772) (lf 1187857)) (node (lf 134702859460757) (lf 112162266251316) (lf 134702859460757) (lf 134702859460757)) (node (lf 8855378520966094717072) (lf 1062965519663857672) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194343) (lf 140751650029648) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 12483584058) (lf 134148203675696) (lf 12550627475)) (node (lf 69823350956091) (lf 927833887449874460) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 950367283447365652) (lf 1007643) (lf 1007643)) (node (lf 17248887001) (lf 1044909887320358920) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7674728318260832927758) (lf 1409359877)) (node (lf 31338833174537) (lf 138554572824700) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 9298167906335885885470) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 1062972118746890278) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3391797) (lf 103365234393126) (lf 11476770955)) (node (lf 130854635782310) (lf 1409052) (lf 130854635782310) (lf 130854635782310)) (node (lf 100948774286038799349235726) (lf 9371864829330008408128) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255266859) (lf 129756532932664) (lf 8255266859) (lf 8255266859))) (node (node (lf 114908697059469) (lf 3244397) (lf 801730897383931940) (lf 114908697059469)) (node (lf 104465551376534) (lf 109964048269376) (lf 104465551376534) (lf 104465551376534)) (node (lf 102762974726246480931749908) (lf 116011094343692) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363537) (lf 5239505895649074839560) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88521357615247) (lf 1966147) (lf 1062952878098710578) (lf 88521357615247)) (node (lf 17114325179) (lf 954862082686615580) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956932425629850) (lf 14161281072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816747) (lf 140750105935880) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3211535) (lf 846766899831537684) (lf 11074183301)) (node (lf 128104447385737) (lf 756683904920027152) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 8265006128515753967656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 1004410480452206634) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797112474236461060) (lf 3195205) (lf 936846589766008882) (lf 9887797112474236461060)) (node (lf 92487031319405306755432466) (lf 105563719991326) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523155985) (lf 1080987069293789256) (lf 44535523155985) (lf 44535523155985)) (node (lf 13429788191944845590604) (lf 129756533588076) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10403094675) (lf 3391869) (lf 1044938478649671716) (lf 10403094675)) (node (lf 105016045559963) (lf 123158993305676) (lf 105016045559963) (lf 105016045559963)) (node (lf 680007) (lf 122605076348942) (lf 680007) (lf 680007)) (node (lf 16846315699) (lf 846758102933078024) (lf 16846315699) (lf 16846315699))) (node (node (lf 1008911880453079184) (lf 123158389325852) (lf 140753058463800) (lf 1008911880453079184)) (node (lf 141300197744801) (lf 131954280759324) (lf 141300197744801) (lf 141300197744801)) (node (lf 16980353237) (lf 130856044986478) (lf 16980353237) (lf 16980353237)) (node (lf 139104664527037) (lf 1152999579327774732) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 9002812830075578630164) (lf 13356032135)) (node (lf 15772000427) (lf 6862945479326081286160) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162635) (lf 9371873823335123632168) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911015) (lf 116011630624816) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794823) (lf 3457359) (lf 130854501482606) (lf 43432789794823)) (node (lf 29140480991253) (lf 138549740404776) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858284177) (lf 950349690455752712) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167084) (lf 1062972120357503038) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087049461892) (lf 1008885487811190800) (lf 1044938478783889446) (lf 954862087049461892)) (node (lf 139101174472891) (lf 17047617662) (lf 139101174472891) (lf 139101174472891)) (node (lf 999917878626533526) (lf 116009215361044) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 134706483601589) (lf 738665108900970504) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413531813) (lf 878304193193394216) (lf 1071984267280367720) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 1144027563506122780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 122608164306980) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204578824383) (lf 9002749775282748817420) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 936836692953399310) (lf 1138823)) (node (lf 15503532199) (lf 1135017070347386952) (lf 15503532199) (lf 15503532199)) (node (lf 13893165191) (lf 1080966175753977886) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 116009617260582) (lf 1990885) (lf 1990885))) (node (node (lf 900812293645844612) (lf 3309867) (lf 90170691289124) (lf 900812293645844612)) (node (lf 1062952877763625100) (lf 8265006115321614434320) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 1080973874214535226) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 1098994319501459506) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175854089) (lf 3162467) (lf 8560036937906308562980) (lf 26939175854089)) (node (lf 1098981675319574676) (lf 16107601972) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1728595) (lf 140751649439752) (lf 1728595) (lf 1728595)) (node (lf 140203773485263) (lf 1099005866588143720) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1279038238836817932) (lf 13087801408) (lf 114361826410544) (lf 1279038238836817932)) (node (lf 12953575611) (lf 1134999473395925020) (lf 12953575611) (lf 12953575611)) (node (lf 1810635) (lf 1062965520469164052) (lf 1810635) (lf 1810635)) (node (lf 16376463576) (lf 9002812823478508863496) (lf 16376463576) (lf 16376463576)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 801728704534691860) (lf 2483134469)) (node (lf 26940786647049) (lf 11543904272) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 954857690277511208) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 140751649685542) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3277113) (lf 882798996190953514) (lf 13624270987)) (node (lf 35737416572945) (lf 13422362652) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405666967751) (lf 9298086860234290741312) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726091) (lf 134154579509304) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417976457) (lf 3244399) (lf 7674647265562168016932) (lf 88520417976457)) (node (lf 1405158271937314856) (lf 123158187999296) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 121510330671253) (lf 1004410478438940684) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314385) (lf 630578718380752904) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 8191210140627843104918) (lf 17046683683) (lf 9002947954557074407474) (lf 8191210140627843104918)) (node (lf 1564831) (lf 864793387331960860) (lf 1564831) (lf 1564831)) (node (lf 8389402717) (lf 14966587448) (lf 8389402717) (lf 8389402717)) (node (lf 9372081034555501134010) (lf 1153029265873731592) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1105927) (lf 3457297) (lf 6567806583544469602324) (lf 1105927)) (node (lf 1044928033423917192) (lf 900799095143366672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 7527172394363048755240) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1044957720505810986) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3342661) (lf 104464342564920) (lf 95117487743109)) (node (lf 16308936883) (lf 116558836432926) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 1080987069696442446) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127639725) (lf 134154580099188) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 1153029267752779812) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 116562057658446) (lf 138001394393267) (lf 138001394393267)) (node (lf 974919) (lf 116011094360078) (lf 974919) (lf 974919)) (node (lf 68727329415221) (lf 738678308946083848) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 352291) (lf 878294296917508126) (lf 1062953978281427006) (lf 352291)) (node (lf 1153027620231151776) (lf 1008916274136809500) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 794719) (lf 17181597856) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 9002677717688710758412) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40134926016521) (lf 3178789) (lf 936830091722686484) (lf 40134926016521)) (node (lf 15772115115) (lf 1080956279209656336) (lf 15772115115) (lf 15772115115)) (node (lf 59928820162629) (lf 864790096044884020) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621353597059760200) (lf 129756532932656) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9961593097067841052678) (lf 3375445) (lf 140750240350270) (lf 9961593097067841052678)) (node (lf 64325255864357) (lf 12886310976) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 1004396184519131144) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007367613317292) (lf 1004417079266902084) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546515) (lf 1597468) (lf 9002812842170206535722) (lf 10671546515)) (node (lf 106115557138605) (lf 864777994168942620) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510288969) (lf 950350790772703252) (lf 6510288969) (lf 6510288969)) (node (lf 16443547861) (lf 8560027915313891016712) (lf 16443547861) (lf 16443547861))) (node (node (lf 125906229469349) (lf 109964250415176) (lf 140753461805166) (lf 125906229469349)) (node (lf 112713432342661) (lf 138554572242972) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345375905) (lf 1004410480049553444) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153061708313116862) (lf 140746883989516) (lf 1153061708313116862) (lf 1153061708313116862)))))) (node (node (node (node (node (lf 90119) (lf 141304359002305) (lf 936852085981970444) (lf 90119)) (node (lf 8412490009117514285188) (lf 900827140340645946) (lf 1153035866970128452) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 7527028273677414498334) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397715736690848) (lf 1062965521542905892) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9740205152083120300036) (lf 3326245) (lf 1044938477575929876) (lf 9740205152083120300036)) (node (lf 103915460059277) (lf 918828891647868944) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 954875282731991116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353596925313064) (lf 17181696048) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 113810124972175) (lf 3359067) (lf 1098992669026058320) (lf 113810124972175)) (node (lf 103915996995733) (lf 15033794656) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579089) (lf 116011094310920) (lf 132505178579089) (lf 132505178579089)) (node (lf 1648386740300103758) (lf 1071979320014913604) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 1269787) (lf 13087604776) (lf 1153055656434892842) (lf 1269787)) (node (lf 9298023808194401697964) (lf 1008893184392282140) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843417) (lf 950357387842568212) (lf 1843417) (lf 1843417)) (node (lf 139104664330421) (lf 7674593206973476683784) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1335435) (lf 9482770506746634698944) (lf 140747018207246) (lf 1335435)) (node (lf 26940786663461) (lf 131955087138892) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 7822284265248361283614) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892547) (lf 950367284655325222) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3309873) (lf 936838893184614436) (lf 2885787659)) (node (lf 16040583339) (lf 1080976070419251216) (lf 16040583339) (lf 16040583339)) (node (lf 8707800064226900869260) (lf 7600959383852160712768) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 14966816824) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44533509398541) (lf 3178857) (lf 1153014974101405732) (lf 44533509398541)) (node (lf 12819259543) (lf 112162668904506) (lf 12819259543) (lf 12819259543)) (node (lf 1728659) (lf 1004392886252634124) (lf 1728659) (lf 1728659)) (node (lf 17114718415) (lf 1099008066416705644) (lf 17114718415) (lf 17114718415))) (node (node (lf 1279072873654419468) (lf 14228676692) (lf 140753058463792) (lf 1279072873654419468)) (node (lf 12953575583) (lf 116559775957020) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 140752454844436) (lf 1826971) (lf 1826971)) (node (lf 8389615675) (lf 140746615619592) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 936836693356052500) (lf 9463472261)) (node (lf 31339370061833) (lf 112159850332176) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 1080966176425066536) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 116009885696042) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932939) (lf 3162431) (lf 114359947362352) (lf 42333143932939)) (node (lf 1369129474381381648) (lf 1966108) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8191291231262545068174) (lf 1080987068756918336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250155) (lf 122608298721342) (lf 16846250155) (lf 16846250155))) (node (node (lf 936828446616682632) (lf 3228021) (lf 1153019372147982372) (lf 936828446616682632)) (node (lf 67623924949035) (lf 113263120072776) (lf 67623924949035) (lf 67623924949035)) (node (lf 9003002018649834406036) (lf 116009215311886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153054011731804368) (lf 720654014831771656) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 123705863954577) (lf 13087637532) (lf 129754989428792) (lf 123705863954577)) (node (lf 35738356228145) (lf 131953878056988) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 114359947386960) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065690716) (lf 1153035862943596552) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 10134560903) (lf 3375389) (lf 103364025516052) (lf 10134560903)) (node (lf 1342104577679573002) (lf 1134986279256293392) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 15772262603) (lf 7600977385056530694184) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1099000916034355242) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3342667) (lf 134151156957240) (lf 918813498284261508)) (node (lf 16308920467) (lf 11544100904) (lf 16308920467) (lf 16308920467)) (node (lf 12396644407632368042000) (lf 1004379691844468744) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104396091565) (lf 17181696188) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 91263223595046) (lf 10182981059645083369476)) (node (lf 9224227824150620029098) (lf 16107864148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777863) (lf 1004417075643023374) (lf 1777863) (lf 1777863)) (node (lf 112434676543674628493180980) (lf 882793497022201864) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1466531) (lf 918841536971112478) (lf 1062957276816310340) (lf 1466531)) (node (lf 1614019) (lf 1008918473160097820) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 1004396186398179364) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 103364831576076) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548883) (lf 141304358904033) (lf 9002947933666353479692) (lf 548883)) (node (lf 1324080283297005574) (lf 1135014320964337722) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8412670172895966150788) (lf 954857689606422558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827459) (lf 1098994318561935396) (lf 827459) (lf 827459))) (node (node (lf 92918464454789) (lf 3260711) (lf 9002893894868871446548) (lf 92918464454789)) (node (lf 130304812884133) (lf 1135001673762045968) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 139654084264062) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 950367285460631602) (lf 15638257865) (lf 15638257865))) (node (node (lf 13892706439) (lf 3375457) (lf 140753327358060) (lf 13892706439)) (node (lf 134702322573461) (lf 102266661453876) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353681) (lf 950373879711924232) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194347) (lf 1044957723055947856) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671579283) (lf 1597612) (lf 140749434142768) (lf 10671579283)) (node (lf 1135012671898681516) (lf 864783491727163420) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 761883) (lf 103364025901076) (lf 761883) (lf 761883)) (node (lf 17248985321) (lf 74770549178376) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 1062952875682791438) (lf 7158066364012550996100)) (node (lf 31339370061863) (lf 1008922871206674499) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527523827993837576) (lf 1080976071358775326) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1925283) (lf 1044951123167608870) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3227955) (lf 1098968479770247204) (lf 5033517067)) (node (lf 16040386703) (lf 9371954874934276915216) (lf 16040386703) (lf 16040386703)) (node (lf 1695823) (lf 8265060184905422045248) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 116012436029496) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 3342697) (lf 1044925280483147812) (lf 10035389090457605734408)) (node (lf 12752142486) (lf 16107651130) (lf 12752142486) (lf 12752142486)) (node (lf 102762974726248130400632900) (lf 122604942131212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 140753462091886) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960982613777399822) (lf 15033983072) (lf 1098976173398360114) (lf 10551960982613777399822)) (node (lf 140200686117023) (lf 837768490630152220) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 122606687879206) (lf 2056395) (lf 2056395)) (node (lf 16980599019) (lf 1044938476770623496) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 738671705970737172) (lf 10000375941)) (node (lf 92919941079177) (lf 138548129792016) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 7527136365566029725736) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 950363986388828202) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797105876965343236) (lf 3506497) (lf 97867272749106) (lf 9887797105876965343236)) (node (lf 11289668610479358230546) (lf 11544018974) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1712209) (lf 9371864833728054919240) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590604) (lf 122609506680912) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1204243) (lf 3187075) (lf 1098968476816965668) (lf 1204243)) (node (lf 94905178124557991190806554) (lf 138551887888456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 729159) (lf 950350790370050062) (lf 729159) (lf 729159)) (node (lf 7986896947) (lf 1152999579059339272) (lf 7986896947) (lf 7986896947))) (node (node (lf 123156108132496) (lf 116559171977244) (lf 140750642249784) (lf 123156108132496)) (node (lf 175926222979120) (lf 927847081589604380) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305037) (lf 127558315409512) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719037) (lf 639588116121894924) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208351879) (lf 3490077) (lf 801722101290909716) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 7084261372214724771856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634004080183119200394) (lf 9371864816135868874792) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 14161510448) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891648401540) (lf 3490125) (lf 114361827065936) (lf 918828891648401540)) (node (lf 31339638579237) (lf 116559507521576) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858316945) (lf 1004384089891045384) (lf 114912858316945) (lf 114912858316945)) (node (lf 130307497500845) (lf 1044951124778221630) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 116558232961156) (lf 13087408144) (lf 103365233541158) (lf 116558232961156)) (node (lf 9224227823600260169882) (lf 138553498501216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827015) (lf 1071972719321268238) (lf 1827015) (lf 1827015)) (node (lf 16443662517) (lf 1098966279136378888) (lf 16443662517) (lf 16443662517))) (node (node (lf 10773348921001831055364) (lf 1135014319085289502) (lf 1062963873886077008) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 1008919572671741980) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 116009483042852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358985967) (lf 140748226920460) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1204357) (lf 17249050817) (lf 1153002877996924942) (lf 1204357)) (node (lf 1384615) (lf 131954483134528) (lf 1384615) (lf 1384615)) (node (lf 15503794375) (lf 1080962877219045406) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 950352991003951142) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 756683911430455428) (lf 3195179) (lf 1153051256911921172) (lf 756683911430455428)) (node (lf 1062952877763674276) (lf 7379562399781945344016) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960662733) (lf 8265096207105371308084) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 1062965522482430002) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 3490145) (lf 6567788577942053109796) (lf 9346855575561)) (node (lf 134702322458773) (lf 113261777895476) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609906966672) (lf 1062972116733624328) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735759) (lf 1062977069569114216) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12550627467) (lf 12482797626) (lf 17180327984) (lf 12550627467)) (node (lf 69823350956063) (lf 954855485616750620) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 1004410478975811604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753864818904) (lf 140746615554056) (lf 140753864818904) (lf 140753864818904)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 738678309751390228) (lf 2483101701)) (node (lf 57728185999399) (lf 9663905808) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 1144046257351671838) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876069) (lf 1071972720931880998) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3178809) (lf 140748629737510) (lf 13624254603)) (node (lf 130853293572238) (lf 12080021532) (lf 130853293572238) (lf 130853293572238)) (node (lf 100949364644900102929465358) (lf 7822347334334842257472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 129757338239032) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417992841) (lf 3309933) (lf 846774597486788644) (lf 88520417992841)) (node (lf 35737953542185) (lf 112163071557696) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704738771141) (lf 122608164110348) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 5460866824533992112136) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88521357582479) (lf 1966275) (lf 1098981675117740082) (lf 88521357582479)) (node (lf 12819325087) (lf 1008905279020367900) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 14966587440) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 7674701293364533772296) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3293455) (lf 9002749779680795328532) (lf 13221666949)) (node (lf 92919873962120) (lf 94567663894544) (lf 92919873962120) (lf 92919873962120)) (node (lf 8560262138234951729288) (lf 1080969474959999016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 950373881993625642) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743115) (lf 3227973) (lf 1098976176351641650) (lf 95117487743115)) (node (lf 11289920815357025861650) (lf 109961766567966) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412361) (lf 8265069198701746569292) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 129757338894444) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013707411) (lf 3416479) (lf 1062952877159186468) (lf 12013707411)) (node (lf 138001528627387) (lf 16107798604) (lf 138001528627387) (lf 138001528627387)) (node (lf 974931) (lf 950357387439915022) (lf 974931) (lf 974931)) (node (lf 1126034063570387122) (lf 7674512142180183867400) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 123158188531856) (lf 16107724828) (lf 1099008059235991608) (lf 123158188531856)) (node (lf 141300197728417) (lf 1144019866924613660) (lf 141300197728417) (lf 141300197728417)) (node (lf 16980353229) (lf 130856850292846) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 720657313635139596) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7305658333200028598407) (lf 3473695) (lf 1153019371074240532) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 7527028265980833103888) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388921869) (lf 1080980470076440616) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 122608700391472) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 3539279) (lf 134153036365940) (lf 9961376916589078724614)) (node (lf 64324987412517) (lf 139649252048936) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353743) (lf 1004392885984198664) (lf 132506252353743) (lf 132506252353743)) (node (lf 8855504637150434525356) (lf 1071972722542493758) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116560313360516) (lf 286748) (lf 1062952877293404198) (lf 116560313360516)) (node (lf 103916399665325) (lf 139654889193596) (lf 103916399665325) (lf 103916399665325)) (node (lf 1777753) (lf 122606285127700) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 6567779555349635563528) (lf 16980549861) (lf 16980549861))) (node (node (lf 95119098552453) (lf 1008913530189774888) (lf 140753059151976) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 131956428505116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 950363985986175012) (lf 123709890896033) (lf 123709890896033)) (node (lf 1153061709118554334) (lf 1153011673955860492) (lf 1153061709118554334) (lf 1153061709118554334))))) (node (node (node (node (lf 1204359) (lf 17248952545) (lf 140748226936846) (lf 1204359)) (node (lf 1368199) (lf 927853686511222860) (lf 1368199) (lf 1368199)) (node (lf 8486430125394151096454) (lf 9371783745845017919518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 122606687027238) (lf 1876163) (lf 1876163))) (node (node (lf 900812294115631238) (lf 3326251) (lf 801730904363253796) (lf 900812294115631238)) (node (lf 12819194023) (lf 1080969473349386256) (lf 12819194023) (lf 12819194023)) (node (lf 130305886822541) (lf 1080980471284400186) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145161) (lf 1099000916571226162) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361898505) (lf 3195235) (lf 1153012775078117412) (lf 44531361898505)) (node (lf 1098977826827436180) (lf 138550545711156) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 1004380791624548364) (lf 696403) (lf 696403)) (node (lf 17114718443) (lf 1099005867393450088) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164980977407000588) (lf 13423370312) (lf 127555966140464) (lf 10478164980977407000588)) (node (lf 12953575611) (lf 1144006672784883740) (lf 12953575611) (lf 12953575611)) (node (lf 2056413) (lf 1062972117538930708) (lf 2056413) (lf 2056413)) (node (lf 17181769944) (lf 103363220275208) (lf 17181769944) (lf 17181769944)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 87970862792724) (lf 4630618117)) (node (lf 57727649128485) (lf 98965710602256) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 7084387486198430908456) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 140752454991910) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 3359035) (lf 936842191719497770) (lf 13624500363)) (node (lf 1369129474381381648) (lf 13690830876) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 131405666967695) (lf 9371873836529263165504) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 134155384815672) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 3285391) (lf 8560090981101837107236) (lf 114908697043081)) (node (lf 1531963) (lf 16107700288) (lf 1531963) (lf 1531963)) (node (lf 134705007206549) (lf 1044957718492545036) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445818464107210014928) (lf 846753704886501384) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8191210140627843104910) (lf 17046986878) (lf 9003074055346641010738) (lf 8191210140627843104910)) (node (lf 2089151) (lf 900822184887795740) (lf 2089151) (lf 2089151)) (node (lf 6510321693) (lf 14161510560) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 8560226073697495678984) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 765693304271880212) (lf 1006706695)) (node (lf 127554691580040) (lf 918813493921284112) (lf 127554691580040) (lf 127554691580040)) (node (lf 5302231115) (lf 7600959370658021179432) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 1062965521945559082) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787525) (lf 3375433) (lf 107762877497400) (lf 112709673787525)) (node (lf 102816485367955) (lf 123155906297886) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535388905489) (lf 9298167936022699835476) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307900154029) (lf 134155385405556) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1220629) (lf 3359103) (lf 9002947946860493013028) (lf 1220629)) (node (lf 105015911211163) (lf 16107814990) (lf 105015911211163) (lf 105015911211163)) (node (lf 581655) (lf 122608164126734) (lf 581655) (lf 581655)) (node (lf 68727329300565) (lf 765699906710355976) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 417827) (lf 107213927727134) (lf 1098982775300456510) (lf 417827)) (node (lf 140750441922720) (lf 131954817695772) (lf 140750441922720) (lf 140750441922720)) (node (lf 778319) (lf 17181696160) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 1153002877862707212) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 9740061023700435124228) (lf 3195173) (lf 1062930883168108564) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 9297915697060171284496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388872717) (lf 918833291573428276) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760168) (lf 129757338239024) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 9731956875) (lf 3391829) (lf 936856485370658884) (lf 9731956875)) (node (lf 64325255864341) (lf 13423181896) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 122604673695752) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 1044951125180874820) (lf 1957999) (lf 1957999))) (node (node (lf 1237139) (lf 10603487262) (lf 1098971775351849002) (lf 1237139)) (node (lf 139101174472885) (lf 900806791724777500) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101272277) (lf 950352989795991572) (lf 15101272277) (lf 15101272277)) (node (lf 16443547829) (lf 1153011673687425032) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517413499013) (lf 112163273670732) (lf 140753864458356) (lf 99517413499013)) (node (lf 125908377215173) (lf 139654083887132) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191888) (lf 950373881590972452) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1148555359906676926) (lf 801717703244398604) (lf 1148555359906676926) (lf 1148555359906676926)))))))
set_option maxRecDepth 524288 in
private def p38975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5444278fc50e9a077c41c8281051e3e347e086af24c7029c1358899106622bc1694c7f909e3f1441c92c31f76191c93186591f824a8c7a084a7090631fc140929d1f194a8e0f08051051a080a94ec6af03ba4a72931c84f1f8a4b0c7dd864707c60784102820905020a34147803100aa3e347a08fc11eae077405386af090614b413583f9112a253c469484f83c219744278fad06260a041024c3b909622c64a888a2909f19740f088b11f5a3e349528fc10d5e0774189828d25863d047dd80a70906190c96a4839a4c630ec4278fc5254a20e2427c2ed24c60784951820900aa3d5c0288f41006230ec9618fbb07c64aa43238fad05020a3c7c68fc1109e029c241826b250e4982951cc3b259a498c32c92cf1f1a3f04427863705da4b0c7dd92a9253b029c24192d49877498c17681e1040a196461d5263a5524a7419f82ed03c24a8c7d092c11f36498c7e282ff256d498e0f09262a56f3d5c02a81570416187417552a39f424a8c959d2a51f814a8e9628f9b05da4a8c7e282ff256e3d5a951d2ab1f1a4b147cd8fad051a3d0405386af044a4aa47c9826b112a20ac45092b325454b167d082f31f8a0bc47ab92a925564a747c68fad051a3d04053828f1f821abc1a08fb703ee4b1496982511f7e18e496ac6d3126220ac44a826aa5a73e3435782251f0e09ac44b882f11160844107866b00c63f0c49cc2b11e9920f641e8938a5a3253c44452a983ba3e3495581df1f3607749548f8ca59f4aac61d529d85da4a740f092cf0cb24a9410252cfa53a20e47e28c3b25563e344278fc10c820bb49618fbb04da4b367a0828d1f5909b6053848324ba09b2961c1e100b2197c10452598c820f8c01f848307f21d8c36a4c3b9f820bb47c981e124e208141018fbb0ca601447df8f41094e120c644925918760abc3a1484f9f820bb47c981e10d561abc7e18f8d255649c41018fbb00a23d0425382a90906496241ccfc105da078432e8205041200c4028805900aa3d047dd8f5710721abc96148399f82190c24183e30da624d449b88331072235c42783f902ca034c05392c3a5563e3294ec225253a3e6c7d082f105e64b0c9608fad1eae3f147c681f7051a0a3c9538f411f82225444b86af105620bc498888b258a1b4c304863904223efc1288f86a59724c436952c9911220ac493867e911b20cc44649258c2e20f449252c780a2082a960c2ed03c20bc41798f5725823f12962c471090649147dd52c385da078417882f31f5a3d5c7e282812583015432e820a89870fa403884c30ce6107a932d2651f194afe3578268a57b0f1c7d052bb8de64ae635d86bd0b694a7694e8f5705da4ade0ab92b580aa05b2959c3251f6e4ac61e382c0a55f0b04956c889129e2282111c635005e088c017818506654a7694e8f8d25524aae1408faca5530bb40f092a90c3618747d6835905d6009413f52a985da07841058015002e4994175862b04fd4a961478faca53b4a749528fa0a54f4a841348f410d5e0a447e052a5844a0bfc7d68fc5051a0a3c7a08fc1014e1abc13688951056249c49892a304a23efc31c86d308e2120c7dd929108421a12951c25f0f1e3f1a94ecfa105fe4a747e252a1814e099a94ec22505da078432e87530416006c018805100b23d047dd80a704ce225444b882b105e222c94e929f842e3e1a94ec3e304221824331866b24c218d47e184830d723f0294dc88b2533254444b5297905625143b248b1840a0c4c7d642cf82a20b3a41ac83511614a56455894f116d4a4e9438848a5230f9c02c865f08154a3e294852d1f764a361f380590cbe1032945c5830a914a260ed821090cb059c41c8864a50f253c44a528591162544456528383be4a0600482d2a4ff0cc42b4879c895b15a419944a7895a1674253527d8daa034c93dc93724f324344275277909a49d64a588d6a4e71d4c175527183c2016432f8206a4df14b4582526d926a49ae4a58880a4d3191402081f2a4cf055c3a9835905d549961ac8faca4c719743a982eb002e082a61dcf870cf608cc12f8c3aa4c3212446980d302ca0fe2490c8331242185a92fc6590e854976369925b912a253c49852599e823d340a38119150d1bf62e6857f0c011be637c861b0df9495e0ee8063042549564b08872a4a749549298aa709a22aa292acaa3199a1354669525389be136466c445b80c2116a928c5e50a4215fc2ba4e758bce48c2222c445086e15d269dce771cea15d269ccd391a7615d2927c6c10e5149361b6924b8f761ee431a52498dd6070c923c191005d116e333821488ab116c2b38454a48b0f9c2a0865b081d1b0636186c10b69490e488868792ae23fa342c6870c121a12920c191018148fe480894d10d548f62df819f0bde48ee434923992ae244291bc45f090d156e2b0855b0fcd48d62f3841508ca13a426352338f6209c41bd836aa4631054265522f882a179427884c6a45b1edc3fd522b8bca13f42e785fea45317a43db87ff05520daa913c7b70eaa0baa912cf811f1e08dc7ca52238bc606343d481af24431f9c90fc8791232259a90ec18b06910d9e36485b486cb0d9c2d98364a4371abc36852198cca1acc38246eb82fa063c0e146db8db61bac31a46ed8dba1bb431a5217832606f290ac5dd0af216e42f852138b7613842435211816602dc2da520f83b207ba906c04f01cd) (ReplayFast.packedGroup 6 0x3e4c1e380ef25f200347bd823b25fe21fc4a888b90671343e15f88b1916221fa077d2651f5a03bc7db8f93001a3dec7d083c7067e08ec0ec8d0f1a220d741ad8fbf25fe21f443f894f12a2225445192a1257e0afc7a08fc1022a4aa414980ea9f7f3e4c0068f7b1f4208ec0ec8d0f1a220bb417d82fd1eae3f147df930103de21f44a7889525424afc1348f411f821aa495482930faa195437d5301801a3dec6878d1126054bfe7d68fa1001a3dec7c9823b25fe4c02077c3511f5903ae075801501dd4c162c48574a607192c3228fbb1f82015c24e9244a60300347bd81d903da07ac3248fbf1f894bfe0068f7b03b20c241838fc51eae192402081f0a5fb1f441c552fb90fe254445c833aa5f33e840068f7b05f60bf47ab8fc525e3079c97852f79f863d3444bc6b325dd084e03181d9112e084c304861103da4b14977489783b22224445894f12a221f444b81ed0c164bba978c157061e49ca977c0ab04d54ba62e68546a59b1624352879ca58f0f8c24183f8a58b4a1c43e48db921a236a95bd2d110f94aa624884a10b694a9e0ab929f809e05b236ac6af0da94a3e20c802ea50b0f8c29683f6928b02ac4a2525f90fe22c41604fbf801a3dec018804500823eec7ab854102ae05d2207c655001a3dec0188045008200f47dd8f571e820f9c2a0840e99033f0c33586b3259931f60528119019525160ec8266927316042ba492b9f2622de11d8fa0909f193c353482b80ae15040ba46838e561a9a0fec2ef1f4107ee02b9244801b3eb4427800d03f63e840fe8f8d03ba08947c9828f051a3f047a086af014e09ac44a882b11420b0416183c702324aa47db400d83f607f47c681e1001a1abc3598fc11f861964341820b00a20abc9784683801a18447d683050d063e6a006c84f03f609447df800d0cca3f0c7d081fd1f1a07741128f93055a0abc7db8f4d078e02ac1358839a5de2252006cfad10720c140068f9a90733e847c988b71f6e0f1c7d68839253e31f2341c1fd1f1a077441c831106263d5c7e281510e9a4adc34148b783f63eb41928f9b109e094441c81e1001a0aac15692f100a2082c92f8c80801b213c0fd82511f7e07f47c681dd06220c4c7ab8fc50e9a18ec341882b112a2474135800d0c2d1a0e42781fb04a23efc31d82251072249c4a286830eca108494748ad914a20be4a5892a84cb065c0ca802e83f707f47c38f8d03ba213c112825f0ca607ec1328f9b0422222c4178897115a3eb445b81fd1f1a077441c81e125a63d5c0a882d30c2a1d341358fc5014e0c4c9638f40916f07f47c688b72589099642782251f423e1c1328fb710723e4c1e381fd1f1a07740fd8211250a2222132c265109e097c329883912724a9c7d652cd83ba222444a82132567001c13552a7860a0e9463e493983fa3e340f083c51f5a3f1c182835104160e1c02880590fa23d047dd8fc11067190c94e426583f607f47c38f8d03ba213c1128265042207f47c68fc30d660774445882f112e22dc135426583fa3e340ee8939254e4acc1328832a56707f47c681dd12724aca425c951109524e642781fb03fa3e1c7c68225112e20bc4459257127120ce0fe8f8d03ba4ba20fdc1fb03fa3e3441988b7814e4b32419c84f1f0e19ac7e1861103fa3e340ee822504d6225c417888b041e018c7a682b11f6e07f47c681dd109e0894308826b112a20ac45b8fa110724aac7c947218e4218d20fdcf870cd63f0c308884f1f4207f47c681dd044a20e47c9883300a207ec7a092f1014e0ac41358fb7112a0f1c942c82b116e0ce2419c613109e097c32981fd1f0e3e340ee8225107207841058fad060a4b4c7cd8f57106605440039284a5d309ac0558938a503175c3ed483383fa3e1c7c681dd109e089441c86110c2609ac44b8899105e20cc44588af2502083a962c1fd1f1a0774959c26b0d5e4aca955c3c706714a7e7b483d71f8d4a161699285041d20a6414801083fb213c11288391f263e8495592e903fa4a7c1e38fad1f6e4b4c18983051eae3f147cd81510e9a077c97b8f8705a622b4417888b258a084297bcfa11f264a7c1e3829f1f6d4bbe41588a105814a7e977882b1112213c11292e1253d4bd60ed866b04214bce08c82bea5df2284427822505823e4a974d2ab03c24bbc329820b00a24bc415292e91f6d4bc67a088391f263d340a3811915054ba642792ef04a23e1c7d082251f260f1c97452ef909e4bb610b825ea5d7076c16852e985824ab497052e791420afa972c82d00214b8e32c86f4a58b19ac96252e183b60844107866b00c63f0c1548f4ca5bf199433f52dd83be1d3416852db929624d296cd2ad058d4b5e1f3840f893e103a96ac3e30c8e14b41fc52d383c20154188820aa59f16042a3449d893a123c2da484f909e3eb2455c94f11554b161538fc28fc322bc4a588988fb31f642cf87e0a5530aac7a652a580e215d294bc3e7081d236633686a68ecf0f8c1fc876711b2252649f894898ff1b441608c3d916224ca427c84f1f8a3e4c0f08d0f18fe0c447ab8fa1252e0144146820724e2194c7dd8fbf0a5a09249458c3ca52f3d0495292711f76213c7e2864718fe0c447ab852d10720c147cd874d252e31fc1888f57060a3e6c0a8884f1f8a1d340ef883925514b060a8874d03be234c95bc82b255322ac16952a598fe0c447ab83051f36)) (q (ReplayFast.packedGroup 6 0x1e6a2a3c7790a8d4efe0c985eb242e4ef69c181c2a44b45a41269224a7770dac9da818305420cca7c9c5e31f254ee698488cca443178491053158bc24c529dbc16b02d200ba9dac5eb0306064c0e153b390360f6a9d8c5b109554ebe3b88634a64b17742de87a326494e8e437891912b5488691081ac900f17a440393a2a75b167c2d08368859b0ed41664f8d9f1a0f32998c5a10b324cc2460c95711814eae28f83ef0a5d4ea6058802ea74f179428485850bfd23d64a188f4a74b484c2c981a2a7471eac3fc53a18f0e17543ed53258fce4c942f8539f8a1e18129cdc81d27354e762f583bb242d4e6e2e88602a733492c1d8836906d60b9498e53978ce21a9a9cac4fb09954e4e2e785030bfd4e4634a938b0c694e3e45e8617127e248a9c6c58710461e6a9c5c6d70f5e1f5a959c65304093d060c487a3073206847a092b2a71306847a0895ea70f15f427185ee8a8f17542a3538585960cba9c1c10503ad4d2e46588cf12c224644398917269606b29c0c58725d31484974487b91a221ea9bfc2d926fb0ec4197537b921e258445f834905964c2a9bcd0db21ee0bf485153778b9e141430053758b0e1e6a9b9c3cb0f520634465896125654dc646588cf12c224644398917035a163c2f84f939f2606b27c6cf8d12bd251e4a58946a6674ccc439536f8f6a1ecc31a536d804a03b29b5c5250f661d5a9b4c64d0d4d4a2e290928aa6cf17a43db83bb0ffd4d9629085d30a8d4d8e2908546a6c30fec2a1535f89de1194252535d8a42150a9adc919122d4d6635c872b0c1d4d5e0c581a0814317a41e187190ff9027e04f801301414d562f483c30ff13f0634a8fc0a6a721cc4b0935191960f32341c66d0c9a1a0a9a7c8010f354d361df91e0a697154c2f853498eda1df49a3c71f0e4a18d29a2c3bf0ff14d0e3b7877f0c694d0638c87f6a66b20242f4876b0eee1eac99a52a98a3e4aa299fc2d906c94cf686d933b878e431299cc7a70f894cde16c8368a66b1fdc385c70b0e2218d2997c5e1265d4cce4b0890ea56717849595331830606f2997c5f1121e2584959c87312be4aca988c5e126214af62e592bca6071794981532da42a4cae1e59329922e246446753278b121a7c3cf5325921e4c8e4b0895ea6430ecc0c1931f85b20cba97cc16525f14c6e1d985eb26354c7613e8634a637060c90b52bd872e4af298cc22106694c5e1d2832ea607160c2e69302a62b1f9c4af896111960f2a989c3970bc64c462de8f8725c225542a88957122217c2987c5e51f354c360c1930b877a0cba984c95712a94c1e2f18393031a06b24acc959120214ca981c8230c054c06482891912b61f1247fc8ff11c3255c47052ff8f8a3f0c90a4901929a240297cc5c525ef147c2bc853324864852970c5e10f463e1c3f3895512ae258a95ec5e10f463e1c4aa895710ea258c959c1ad0ac21f9a1d1c7b70bd220341d187f89f37161c7cd52a98a664916480894d10d6068291cc66d0fed3f163e285f11f8748e44aa4fc18bd21a2431a87b50e161fda7dfc5210efa1b0431a4fbb8ed61ddc31a4879923221e27dbd23b03413e864ab88689f37174440a86029f270f2c4398f8d92c2232a7c3c7a30f893dee0d08f4d90e63d064b088668dfb179437e4c818f02231e2c1879a83df01140f748958ba60fec2a24889810222244a7883e873719dc2ba42cd8f6e1fe2108c04f01d907f613a863481df3eb407782cd022a08447c98c811f6e00347bd8fa104760f1c44a887d129e231c1cd81a91ed23f1c1eb81cc81df00347bd80ef03fa3e6a166cf9319023edc95e82cc916f22ac43e42cd9f423e4c0778f9b001a3dec177823b057e22c444a4211801a3dec7c988b701de3e6c0068f7b1f7e3e4c6408fb701de3e6c1a08f8d04220a847a682cd1e8224ae08c888190fe2544416c8a30585183e32686f6859b32047db80ef1f360d047c681e51f5a0cfc7c9800d1ef649941438fc51f821aa432282cd10fe22044a8894b114624d436887bf12560b041e2838a881f003445b8f7a859b3e4c0068f7b116e3e4c0068f7b19023edc0778f9b06823e340f2833f24ca3f043228fad1f8a1aa414381d9081e07b449982ed12a2228c16083c5070908466408fb701de3e6c1a08f8d1f2600347bd81d91f0e089c1668f4d05523f0c33582111112253c43e8fbb1f410b367c9800d1ef63e1c11380ef1f3632047db8fad06823e3419f81d901e2018c15d820f0d8a2224445894f12a221f44168895059a3f147a0803d014a07bc30780109f8b079405a828704fd3eee0778f9b001a3dec177822911293d5e2b9832e99033204495c00d12563dea640c0ef1f3600347bd81d919023e1c14f82ad05563e347e18f4d112e22644a588811f7d103e0778f9b001a3dec44a82f71f8a0bd47ab81d903de00c4022840f1f763f0492284710da532060778f9b001a3dec0fe92a91f1a00347bd8895042621f47a6894f05623202954c2a71f8619ac9448889129e21f40778f9b001a3dec7dfc1fd112b00347bd81d903d607b40188045008200f432286491f763d5c7a08fc11f8a127c92240ef9f7e3e1c07792f925fe21f44a7889511123e840068f7b1f2608ec0ec92e10422083c7c6861125653efe7df8fb701de4be497f887d129e22540068f7b03b20a7c15682ab25ee3e32932c6bf016a0a2c13f4fbf9f42) (q (ReplayFast.packedGroup 6 0x147c29745358a3e14d22f9c5dd0be51f9e2f087e68367178c0d941ab8bc606aa0d8c5e303611fa62f087e88fcb17843f247ed8bc21fb225cc5df097112ce2ef84b2896f177c25b41f183b207c20f5c1d903d5231646888c48b2f24642cb486f923221ba418c94b106121864a588609087252c42148bb929622ea483c951120d247e4a892e491ab254446a487f92a221fa476c951126523ae4a188ec90bb250c42e48e592ae2392473c95711d522d64ab88b49193258447348bf92c222fa41dc8c9107524764648940921b232449748fb919223ea46ec8c911b9215e4868856908b243442248bd927e22f2431c93f10c524264a7890888c7253c2314829929e20a2485c94f1275214e4a788528c2f248c30b4909923a185a483c91f0c2d165e485859691cf241c2cb48e59212165a231c8e508c520ee4738462802320ec008483190620042a1ac667042b076c10a41ad8bc606b22f7c5dd0bdd4d862c085d326c11fae2f087eaa47317a491c53778bca4dda931c4f324c54e6e2f2939aa5ab010c96a489783ba225a939c1e724e548b62f4922ca44f079c913420b83c2082a104c1e10411101e1f38406881b0f9c20647578a4a1d5a0aec52702b908160f08204840f0784103420383c2080a302c5e50c09180e2f286028c03179430045ff8bca17fa2a5c5210a95151629085448a9314842a4446f87d611ba204c3e70811102e1f3840a898f179c26346078bca181a20fc3e9083d09fe0f2827e8993179c26444c58bce1312265c5e7099513362f384cc8fff17a43ff47f78bd21fda3fdc5e90ff50bae0f382ea838317ac0e041bb8bd606ea90bc5eb242d06f62f581bc837f17ac0df47f98bd21fe23fec5e90ff950762c2941ca76b0ecc9da53c38f564f0a403c3a9100d49960f29264a457161491546eb8bd61baaa19c04d012d50c62c4869f0f391c463da87b30e223f049a18798838717ac0e1542f882e15d2a16c01f02e550ae2c4881328531a7c3cb54278bce10542ba541b8fc61e8c41387c50d3e506aa12c2ff06024522a11c43f0ae950861d98183065d25663b18958a83f207c993541d8bca173c27e8600a6031e8c2e59300a5b717942c4881f0a12181a46bc6d325b6235aa0dc7590f3950662e593569f531d8c7d448ef92b6246447749598a3e172c4ac5417920a256a9c9c5e5272523862099237085a2384475541583120682a09c6530d4d504640482cca81f1e8c2e587c4a81319ec3ce4fc58bba3f124acc7c502ca25629fdc79b0f3e1dbc7e0539f8eb21e6a9a0c8ff08554ace40782cc9f53172c9f545f18bba17c24aac95712aa1f127cdc4d727b525360f092b287930f245844873887a027a3d7c7af0f5a18d2434c5a10b661f7a1e4cafd10e62b9c40983c90aca15dc2c38b0710d21eac9a048e3929a238a434cafb10d22c321e4c81328120f2434f88130f3d0f264098afd10e62b9c7cd940f28222c3457e8813072a2c1c9fd85d115fa062c573881310e617ac2ff939f0a06027c9e0838528260f249ec83bd1f51504e15e8a3ca82321cc57d540fa81e2bea7cdd3c11f35503e58683950f5221a42a89314a81b246c9ab887191a221c29ebc5d127ad4ef61de81830bd616849de9330a7f71744543539f8ba24e7a931c71b1515257e4b085e112be1f9a48bc5e90e324fea434c18b0b7e17743d483950be2243c488891712c2255c48c88bf12be21a4467834906961f9c3f4935703464f9c0ef81510e9e1acc93148af929622baa05c7ab077e4f0aa04c7ab0bd24d02a03c5bf0f5250160c58399265f4cbc910c5530aa248829cfc5e5038e4e7aa01c5e90dfe0efc3ff53458f5617a49a254018bd21c5c3fb52318bd648c29ffc7ab26a94ff60618488a7f70f0c3fd5231878606f2742c8f111bd2a2e2f58111246114c628f853090e73a1443988150ba206a42c38a871611150e2a1936107fe1bda543c5e50c0617fc541c50f0399151e03e8f9687932a0c54383370a8e17249fd83c88a8f057c0b2854715154fee0d093f19f4223329edc413086121ce4398b06a78b160c2a348739d0a2bf457393f110e615e45828af90baa4f6c4098b0890e73a1457e93c5161a2b9c9f885bf0312178c1cb85f1121e2be44b082d910e606b40bc937ca7e34fc49e28b0ca553171495453f983c20c6a9fbc79f27eb19bc2ba53f390261e6a9f8c5bf0312178c1cb934b27cd4fbe02a816ea7db05940d053dd86364f7418e53eb82ca4aa29f4c8b3106f00444868836a7cf0cdc1e553e58c9a18d29f1c39707950b362f482cca7c3147c0af8532a7bf24444ab886903454f7602a8206a7ab0de487c4e85a7aa3a14567485b9f42216a8d3c109245d241648c890490bf234442f4f9b866e2be2742c5d1102a4f6c2f285871f36071c57e81930f620ecc9da8183147a2b9c15e85e50bfe042c0888e850b6a15d41f593dd245610ec21e846f234e3e5c30d862f048a081489953dd95ce027c9ec8f9691e3258447853db8f620de43bd87daa66f1ec41bc9336a7b301f457f53d790324e9a9ead3bf159d4f4e2ca858d03414f4617c81a08a8f14842a353618a424d82096c0c909aa04b244ac52111294f3e2b4879aa79b175c37287d6a7971a243cb53c98aea1e5c34f841ea78f175c3eb53c58f620ed49e1c5e910021fe2967c5210baa1e1c96753bf8766060c9df53c18ef6) (ReplayFast.packedGroup 6 0x62c3d48165249206843ac886710d63e84464890112221e6429885ef0d121a5423987af279a2c02299c95f121d122e24587592a0a2c1c2e2877b15f20594299448baa0a2c1c2e287d90d9a1b9458092151222239c36b81c5147a03ac27080c9091612241f7859308be2bfc41489568daf171458387d90dc21b5c90a89111f422b3ca0a898f1316057c0b28af9063a0b7431a86890f3120a6581852d09e6403a0bbc5d70dca128a0b8c177002e05c2231c111246901eeaae9505156a171428f8afd2abe17844c4898d160e2c2c58487a3242a2564487891112262be47d0930911c654fc57d818b280e5064a2988c903462b3c3e3816302c21d643af852d01520714356847b0da628f449895390f32118c4148aff0cf6136c03d8432aac3162434f8450aabf5574a828ab515fa2c2c5848b0d131e262c1d18afb03163ea457c83a90e231fe438887fcaa9b1714aa69214aabb2bf44108b08aab70b9416c8788aab31d649ba555788be2324433555580a20392aa9c0bb005d55461d38371276a0b6419682a106c9553e3d18958aa4b0e741b89524a5c71afc9715525aa4a0b643ce832d063a0c6c02a865304a2081aaa6c9111f425052aa5c4f72a931c6c3a35547a93212e23fdc7190ff555162ce85feaa87206ca99554187d616d2a9fc39d06e20f6aa9ec7190ff954ee4109508aa73208499355378b7217baa9ac717098954ce1ba9516aa631d8c99c552f875a1c9c3fe552d8cda4dbaa95c21f005d54a63fc87fd2a32549e3cf87b50f6619b43278634aa4b15a41ce931ea7df205c9e0533785b24cdc18e831b02aa4fbaa91c18d07321ea4997552180a2082a34ec21704b11a4e349869d0c69547e32a951d8d7218d2a8dc3ad0ff15466406879aaa2f0e741ed5515a4ee0fd2a5bc0f3296e12daa89c0f30255544607981aaaa1f4dbc3fc550da612170c3e2550ba4ea0fd2a84c3a507b5541e11e9196aa0b2c142bc8b068e472374443471d8e461c7431a55038cae102a9a0c165268154060c481aca9ff107c2ba54fd82ca422aa7dc0f3290d53e6433925511e252eea5d81aaa9ef196c20348c5869223144ae54f590161e6aa79c469095553c6a0a94efa47617c2a76d35b0be153ae079901ca9d3194413054e78dca1b8420554e581620392a71c7b70ffd097610b825ca9c3105426253d39f424c249e954df8d4a1e7aa6ec45f1191536e0298408a9b316c425454d78cb61032a6ac0f3035d534e2099446a8db16e42bc84dd07de51b2a68c5791f6e17baa37c6a10f3114cea378532a99f070c086c10b021a00baa66c4ed08ca51caa65c7b106f21f7aa64c6a10f3d4b2e48492ca92ab1e8c4aa54c78d5a2322a62c8090f3d530e38d8940a8932004a24500d85ca1d5a41dc0c92019004641d8010a9831a6c31a54bf8cbe4a5aa5ec813264d245647a8914a977157c25a54b989a6511aa5bc593035552d635c86f6a967014c20554b18ef24d72a57c18307820cbaa56c21d0cf152ae0268098a95316043be83ff26b9529e1e087fe91d723ac43654a58d4a1a6c20554a380ca0262a50c01f02d9527e1e1949d8f6e1fe2a4dc7f90fee0e4437f81b1096e526647a8876a92f1ebc2da53e18eb24f82a25c3bd2895525616e8756a92716543f3534584f60daa402c80526894b1e2bf92c6a9231aac31c86810da623b4494548f8326070aa46c02502d923fe219852f91fe14ba260c6c1098211baa45d3cb29131ebc3ed5487882612d2a42c04d0811520e32a86f4a903119c2da547f816203b2a3ec587103e181aa3bc5d128ed4b060c292c0a8f7259c43c81b0a8f3161c40f85fea8ef161c40a85fea8eb042426454738e361322921d2430a5d51c67a681aaa8df1a1c48885f0920723ac481546d8a621a1ca35c9110bdd4d062e083ef268214c2a34c17d005d519e3d187e6a7a74f4c3e2546587864f0aa31c65b0815518623284c4a8bf343c907545d88be12d2a2dc5930969516631f920ea8af152c9488322a8ab194420554538b964ce2a28c33f0715513e09b808f12c1513610b82baa897085c19954498f561fdaa23c45f0965511616c832ca88704dc2635441a6ba4d8c0b5840a890b12142c887c6a87f4d74a1ec057081550ee2c1879ca8731de43ce48319062033aa1bc1052769506e10b832ca7f7202c16653eb891a16d29cac6a508a94e463288406906320c44265387910a49e406a5371882a11429a5c09d009201342a452ff809201342a252f7830a01ac2ba52ef88024d72972c75902be1522963c5cd0bfd4b060bf802ea57f160c3c7844926b94a863df941aa4d31a249c84fbf8eda3efa930c3e324c1499e40493fa8a8714842a1426d8c8609b2924c5c527d548f62de92fe9e83172c7a052298bba4dc2911c5dd26951d9e32387669f830bcc96049618bd649224abc5dd247925464048fc0929f16e497b494b876248a24a1c399244525062f39394927f17749c341ef8c9607ba49dc1db25dd24ce32192c6925f0c1c93342cf83be0b3a22dc23908b5248e0ee92a09233077495f48d183b249a20d7c5e3035d083e0ed820e8beb17742fa42d783be0b5a169c1df05a50b460ef82d085ab077c16a426b83ba09aa133c1dd04cd09a60ee826884df077413743f587c60fd21fbc3e307ed0fe61f183f883db07640f641f383b207ca25ac5df096914ce28f85328a5f)))) (q (q (ReplayFast.packedGroup 6 0xa342d385a50bca17ac2b28a79128603840e98a5527de06242df8a7f0f46548c9978a7507220daa4a1c5e70b4e16942f28565128629dcb1985bb1d9e144c28b869f0f3a0c34a91836d14e929e62f38a790266357a4a1c56f0aca04f40a081331ace135c2698c5d128631b253dc5e70bd231d4540814101c204cc53d8c6e9807179c2f58c0914d605040708133180e29ee2698d6692d314ccb1e962f03ea179c2b785e50aca31c453d813d028203840998c6b1ace13446308c7b12871a7c22c4533ac7a0a44b1781f503c216942d185e50bd604546018533031a31141cc87a9035e21ec4b4894313ee1fa437f86cb18f6312c41081d298971594605c79f0f361a249a14943831a0e640d79255121e04542f385e50bd6250c2a88c0b0bea138c6398c5f2a72074a622c5e915ed31062bc95368a670a340fa85a70b4a17a429993df189514ce14681f50b4e16942f2853327be3112299c115051a0a440fa820103fe07842f385a70b4a168c2f285710a660e441b58c4113ea136c197833305b60b74110821f0c6a00bc36580b101b61c3c28b8d668a67179c2d385a50a6615840d89255121e302c9ef8c409817154426d85f48a67179c6058c4109b6590462485bd0f4614cc2f956418b4a16643bd87de9817169c2d293de98070a340fa85a70b4a17ac6058c0327bf0b641b64c0b8bd607d42f28c0b0bce302426d8b790bd61794605818b0b7e4f7c2f9563dac7a02ac14682912c5e58fc1e29645022a5902b22d62f2c8717942f581ceac8358443578ed6ac7f17942f581d0ac7b0a347264c5198aa31442698c4eac770204b1cc843114958de4868892ac6b019408956338bce179453d8a7909a629da71acf25055a38d2b18c0ab2c23584415f562f9a4a0a346e0562d8d660bb42f385e50bd6586c05381150232048c13581d31a9233cc44c806524d6044c00a962b1b5607d404b562b807a07aab14d2c504d558962f285eb022a074c6eb4eb3ac4a3acc736823f1be1589e17d9158ac4b589473d82431bd1589611d82491c09588e2c4809c819b00fc1fa92770199588601b920eac3f1914b0b926da4da1b4ab0ec6652c31586e0539612ac3318fcad09617807a483ab0ac4432521584e35982c32c23403c135560d80c65832b07c2c31876033ab06c6672c170b0c9568214ac13182430886d2ac0f0204b02c8dd108d580e053826aac03104c26b84b49443288c510802eabff04449da55fd808e04c4ae34cd399a6333426b8cd8abf70bec178912899a7134c26e8cd2abf31ae437955f78272146aafad04d21620bec87455f380ce5782a58c5830baa52c2a4bc5d7292d57c62248651009a1032a89c4d52a2557be2be84d70bdd56ee2be95baabdb15f42fa55eb89f61d0aaf4c54f0abe17bc99981acabcf25944b388f526b612cc2a785eea65716fc99585f08d371a6c3ce52eb8e9a4baaaf2c04d0ca2112420555e38d7e196414286f6aba30a0c02880eca0eb0a14ae84f7da0ea453488e82351ef941d683a822904823e2283acfa3045645c27c0c5d50bae4a5a7bac6570cb61f627b9cf75047e08cc1258f729eeb3dd4122822d1f013dd683a8f74abc3012404e55df8026007c0b755dd8052006c07655db8cb2081aaecc3412309575e064812e89d713ac2ff42058cba0812aeacfa10339574e0c59248a8d74f7c2f751af9f4251aa86ec2ef216141d611c9114a0df437417790a4a0a341bc83a914505fe414283ac2fd05f641d2837d1af20de0c0489a55d18cb208120d3c5cd0afe180a0cec19d0b1e069aae7ca4d09c22d5a3c1c5d50dc21e0c3eb55cd896e162c2f755cb8b7617baae4c0532b8f02c407353a59222239c7d085bf27495716150825aab8702d407355c18e9212fc3a055bf80aa01642a255bd8e2e13ec3a35567aace2442addc5bd0bdd56d69ae95b526c556e637687dcab6f4d8c9ae81572b6b015c0b655b38b3e16841b555b184e20a5aad7c46d005d56b626584c90ae656ae2d881c2912b160444a55a98b021162ad3c04f00a61512923c089020605120dfd59d038206fc0c09246ab4b03fc081802eab47023c044802eaabf0144aaf5011a34a048c80855a18d02567e4868886aaeb0254aba559d831e05f40de559b8ec6253aaccc72307e9565e138829aab2b1a040409593908a24b2ac8c4bf0a2d563e02380e6ab1b117c25b558b82ca4132ac4c6e70fb9561e1388364a8d30604a3455858b0a142c303558386e65052ac0c6e70fb155fe06485c9034555f61f79100aaf718ac37b554788de16d20d9d547036555e61d687fcaaef1ed43ff55758d46143422a55738dce0a72a16c013285955c632e820aaadf1b9c14b556d80ae4a5aab5c58d0be1112e225843b0ae955a62bc857b1695559e4738488aacb07740f755638a6617baaafc6590522082aaaec3ef0a6154160558266a82b0e7c9ecc27106d54eb61388294a53309e431a525b8b0a180a807d299114526360c585cb0345262e7e68f47024640624c4c5bf282901ee03d8b0492af1e143ec4829907a1b4a36bc6d324b609aa239c18b034501ee55a8afd0b8a01ec0e58b0908e628f2245c39d06e20b649d64473904a161c9ba93930eb24c9c3cf8b0115fe19ec35083ef09be15ec57393d911fd01ee55a85c50a3e2bf4a82955d00f6262c4c78b07161217744038b0d09160dd41bf8afb15f2) (q (ReplayFast.packedGroup 6 0x33bc53c84710902120c73c8d3b0886144c0a18db694f317942f58a79019d33be00380a51aaa0aa4150962f1d0133aeb158ce790fa4a1c668c6af2c050b461a082d08a6714cc1be8c758bca17ac0e88db694f304540e98db68cd339fc1448e428a670bb4056962b10fe228c1be85e50bd614cc3348881022a074c6e94669851233ba299c2ed015a58ac43f88a303d20e0c1be80c30bd217942f58263053258b41618115024e58940e98dcb0e5e209c6ef40ad85da29e4056837d0cd214cc149828719ce21f4968928718ea33ac6688d171cc23bd42ed8d6d0426225c71a4ceb9c8658cc7394cd18526339c43f88a3110e20f443e9287050e33bc357826b0156028c32282c30da6045423880e70026011c6688cea99df17942f58d1098eb0bb4673887f114617942f58c7519de3446161811503a636ca677c2ed19ce21fc451887d250e33bc2ed92b11a0933be67792b11ab5339e0ec81ef03d607b4020863f0c92339a677c2ed18e2182c35781ed10fe228c9588eb698eb33fc73f8e430bb619143578d5503da4b14638453398ea21fc45185331a5d33462f385eb0146000c08981eb022a2202638c0ab04d519a66388d2f18e229e40568293050e39fc72186af0c8a0bb401b81eb110e20f4442884510fa4a1c2f385e504d6001c3698471010601fc21081150cd2144c73c4c7185da29e401b81eb10fe228c056837d0a660bb401b81eb10fe228c43e92d10586179c2f285eb022a04740e98d490162044c02e806f041e36ba299c2c30bca17ac08a81d31a4902b62998a791ce202b463882ed006e07ac43e92d110fe228c6778cd099fb018410a4cef858604746af82a91db533460ec8297052a334476d8c0919de0b0c08e8d6908b63542677c2c3022a04a4677872f1d9d33be2f585e70162044c02e86b90bd217943948663042a38b424d959099a333441578eda99a33b6c2f385e90d7219d4394872f058604740948d6698e302b47388a790a660bb46388297052a334476d45db8bce17ac2ed4cd199a230247694cd19a12179c2f58cef19a2176e05885da99df179c2f2849b0e5e04fc28b4cd18c7e07b443f88a319de0b0a638c0ad14f20bb4638828b1a82302469f863f03da21f49688cd1054634a2668c667042a018c1548d1e98e302b47388a7905da334443f88a318e133460f686451dad31c61608cd11db60a9c76340ad9ce229e417685e70bd634dc69e80ad016a31c46fa8cfd022601946844cfd85da29e47388d371a7a02b414582c119fa3344711829f1d8d339e3228ce699fb3b5c6af86452a6e4adc0f64cef9abe04847674cd1878e3a9a638c2ed016a34f46fa82ed006e07ac43e92d10bce17ac161811d1abe044c150805d18e1250e2f385e51bea144a056c2ed14f239c469b8d3d0a660a5c677887d110a4b44943890b11b6211467e8ecb008a02b44a185e70bd633441618115023a04a46b380b1022601740378c6f1c59335e359826a99a337d4688494380f2179c2b785e50aca1084229845709361ce428b8115028204d4040805f1a9102b676580450c961b3469e80ad19a20fd466885e70bca0b0c08a8d11128613642718cdd0dd2335a688c5e70bca126c28949438bce17ac4a14cd18bce17942f584710586045428986691287396468886b3112e09ac6b380a32c6919a62f385e509c2135426f8cd08bb704c4b1a40ad9d9610841fb83f50a3e17042388e4d0d66225c134826b015e02b42ed856f0aca0b0c33484cf12861142334c48911d223c446487a90e0e1c0c33484b49287179c2f284e109aa250c3518cdc99fb33bc1768053093e195c20584211e3e33f2677c2ed03d633bc0f64cfd8cae014c24f840b19fa1acc43e928704d6028c0738df5822a0b0a67ece5d1bea33f278fc63f0cca56840f64f198cca1a026fac4411cb204a41614d9b822a039a67eccfd0892397268dc1d11b8133be324863f0c9618dc018803700823b2c24f840b19de07ec78f95e51a3533be67784491b3534f60ec88a5114249ac94381ef03d607b40018037008218dc305863f0c921914673828b04d639546c08e67093e1504ab64ce79bea3c6263ac1eb03da19246a1863f1a7e192c69e80370082339c63a8d20ac6758cc74082ad056238641098d54ac671acc44b826b1aaa001c155962f98de3862a9bc06318dd086e10d93b6a86b01a401753df85aa003c4924f0380c6083a6facd171b3e3c9c7818c758a8257c2638cc6f1c45312e0318214980721f453dd2d1041d29e62998d271806312c53c8e0d18120a5c1be838314f631862f485e518e1302633685e70bd21ae4395872894f3318460486ff0bce17ac15c82b5016201bc53c81129813379c6f48c750556353405585e50bd63024b094c759bd217942f58de30cd64a2496888a10586302608a8c0898e3209c70a4c6f8cd60852635c0ab2c25312e2998d27189636aa630c37d1be9312e2f285eb1896073c09e826098bf1b7c31a4c4b9c0a179c2b785e50bd615946d581cf01c2050409e8e0108b233dc2148c6118be134c62e4c0983a636aa603c5e50bd607446d54c038a66349c1438df494ff018ca1a4a7b8e62385253cc1331b5514ce2998281050634da4b4c66b2c15067e0c485bf033d250e2f385e518e213546354533ac5e17942f5853306fa0742299cd37051a39c4b17963d0a6625a40fa8a7b1806) (ReplayFast.packedGroup 6 0xa1c73f8e430c8a273451582ab055a0c946aa8e81000a39aa4e6c6691a5e0a1c72182931cfe05746f480ad05da289474182ab055a0c546aa8e811b0a277444b474f9a1619a405682ed0e9e08ec4e68a2505560a7c1568e491d7e34cc6ad8ebb062a0a4c44b8d8b1d6e277644c926b11a12736056823b02ba0bb44fd864905560a7c15683251c923a2c6ad8ebb000b1d3444b889924d622bc0f9800505a51d3e685866902ba0df41c180ad1a4e0a4c1438e091bce3184357874f0c8227ec15582ad1a9a38347598df1112e091c44f8cf7107a1b4c2388e152bca1cf46fe847d1c011d3e685815d0cd2349c1498e09050e379c35780ad05da289470882ab055a0c9418a8d4d1c1a37b46bd889702a2226444f88af107a2474169860d0c261d3c90d86d30e06171c970466982ba17ac1be80ad0bca27346228a2505560a7c15683251d6619a468f8df11c2235346f38e0d048e0c54055889719ee35ec44e803b24f233bc23895e51b5637f40e9847f13b9347e05682ed007a08ec7458ebf1ab63aec7248315112e347c6c5466985da37a47358e830cd23554740803d062a225c6c28d1f91320544675d26b115e07cc30682d2988b05741be80ad05da030c2f385e51d6628ac155829f055a0c9414c8c4519d6347c6a68e0d1bda37c46f380ab0e9a091c44b8cf711322274457927910ae4a0c16980f9000a12c46778e0108e21ce422685109a3f00f4324823b03e639246ad8ebb18b721f49438896988b37a47218d551d0200f43248897258a07ca515c9fb1cda37a41148e1893f727ec6f1823b1c3d27ee11782271be12736061815d06ee17a41be8383015a168c2f285710b321594366829903ca09d414f89fb144a1d643cd8331104e0c1c39e869f0d2a4d8c2548407139a12042418efc944b15c4198830918b63a0a4e6c9fb0b4a17a42f285eb0aca1d64a4a879b104e1a2434a86351456279c50489cd280e28920aec37d05da169c2d185710b3215940f081ff05020a3c182831306220a341988c4502ba4d8c156821f018200bc1f384ab1a3e39fc6c28e831a5e288473b4d1f8b3215949b18d1f1a86399c79388331e11347e2cc85a30956169c060857102ba347c6c08e611a5a3954510c52d0906288268fcd511a7634c46908d411a7e347a6a8ce991e4a367c6b68d3f8e9a054444b87e18fc20b4a69dc0a70d5e09ac44c889d115e49e469d803f090633ba69dce911b2e34e63a6815105a5342e056856f0ae216642b28d3b1bf20a04147831306220a347398e511dea3aac77c93631a72092412386411de2342c94e95f11dd534ee0568d3b1d5534f6357826a9a7708ec7394d1b807a07ca684cdaf045e36f262dcebf045e38ea540cdcf049236f253ac6ab0da527ee4fd8a751bc608fc7184a758466089c70249fb9bd239ec1168e1893bb050c7004533822e017c03f40ad950214cc05680c318b6277414a81f5040207fc0f085a50b4e50541e28e711d8e393405389fb022a04640918d5f1a1229ae032809693f7169c2d1961114d61aa44fd8a74950314cc62d8a8107aa3702540c5331dcd27ee07f80c093bb27742998c5b078a02b476382a5053e0a9c4fd83d51b6e35246d78dd7023225a6031896893f73a1c7978d731c7e54dc95692f293eb16642b2830b061a4d8a4eec27304ea16942d3853318b6505405680c31a362774540829c93bb0e4468d827503ca15c42f5856513ea277469d49f593ea0e4468d827503ca17a42b88565073227ec69d49f598b60e4429985a50b4e505468d827503ca15c42b289f51a770cbc19982dd044218d432a864d0f392a060f281ff040229d61c885710bd62a0469d89dd14e934ee1c885e90ae20e644fd8a7495030e442b889f514eb0cbc16d82dd044529ae2f485eb14d62a041cc8a749a370e44139853318b607d41ec8d1b0bce17ac1508257026e58d268dc0ad0a6607d4061829d042e346a694c4210a21346e12c8c090575345e10c82589a2349e40654c758f464cba62dc53318b317942f58d1a989316e4a9149438732316a299c571128614cc182832f188b15c41558330980f0b044528a79911a4a224a1c9430a6527de3a688af05a5250e1c1837706fa02b406185a70b4607840ff81f505020c1418880c1128615c42d3815d0bd217ac4fb8a7916f22e345cf8b9d031a0e4c3d485bd265d27de2f2857113ee301a53cc5710b4e05742f58a7913ba301e017821f066129e62b88a7907220cba53cc1890b7e311499794070f4631224a1c5e90bca17ac62c8c0518b6315461f8b8f0b961e9ca0245338a660df4603453386fa14cc63a488180c231ba299c53305da02b4b158123110114ce17680ad2c5621fc451837d0bce17ac53c89430a66028c16181152c6a33aa4a1c8810bca17ac08a81d319e514ce05680c303d214cc366837d053229e4139894299d717942f58cea99df17942f580cf19d7045408c81d31a91250e176962b110a49e401e85e70bca17ac4a180cf022a04640e996351a91250e0f282ed2c5621fc45185990aca11c4240848312863bf41f395e5009a3c3c67584210812102c32d9363276e0b0c03281191acd33aeb0e96191e26199c1518e2c9287120c2388943084211342218f012c3a58647838667054638a253cc0ad06fa00f4176962b110a49e42998ceb10fa4b442f3856f0bca15c42b28cff1c86))) (q (ReplayFast.packedGroup 6 0x3bf432b85b50f761bca784c44128a93c1e10f833486d3055c1b44f0182ae0cba77ec6570d7a1bca77cc65904113bd635f86f29de3188c3794eeb8ad20cba76fc419011a115a76dc0f309693b4e5b583ef16a13b3e14886f89d97085c763c32d066605fc1754ebb843e0cca75bc65b1d67014c94b4eab8f4e1e8c6514327864e15d2753c21705653a6630e862b0de53a4620c84589d0f134cae5447588ea2322741c0b501d10dae13b836a9d031b3414d421d843a097a73fc65d041139ee20e84cc9cf309c415c4e77874a4782739c665124139c627d871b28e939b613882b49cd702ec15d4e679f864ce2730c6d90c6939761d283d88cd30aec33482b89cb30ea4408953c9cab134c65d446d882a11b2728c4dd07de490c2f74e4dabf255dc3794e49a6c61604a2b4e4389ba2a8a2a1c5810a8538fe2b48d0a9c774ee41e64e3588be03cc0d59499096938c687991fb0bfa47ba716c3b1288938a610b92c104e60aca711c1f504ad387e13f861b041538661f485230ae938366fa84d317b5382606b80dd005d37d626884dd17dd040e081821f1be938160f381e30661380629282eb066137f60a48735057137e629691fe9beb106403b4de988b2114c32892969bcf0194023809a8a5f147c2e088e48857273c4e8802e810f14bc2154085810a000404349ed93da27bc0174de383060ef40e04ddb82121c9c2654dd78b8255726e9c23f1e3d373e119960c9b871d8c91e4dbd86fa0f6a6dbc2f325d536ce11e96209b5f0bfcb134dab83124af26b3c37f1acd13ae2e784ea9b3f02d4ae84d978b0e53d20f7c183246107660ec81ee926700fc499492f83ce24ba68dc57f1a353646170936a9b170b2c1a6826305360c1414c4d8582ca55326c0c7a3072e4cba6a1c3491186230443c89631a8535ee26584c9083a56ba49cc5211271130692a85e30f4e4c1c0c68559119102f62da80bd098135de0358439083d35ce7d4859512b135b60c985eb0f62175c2da4d6988be58026b3c8171abf1dec3ec4d5b8afe17349ae4d559046161c2e786029aa31ef42da4d4da0a2420417790569a933dcc7be4d43831a35061cc8d3f8fce34ee2b081ac9a6f141c0bb435f86be16d2699c39929a9287e27681769437133c69681771433286426984dd1435286650f84d7143105de1f383eb02ed34c62dd84d308be559c6204d2f89f60fac1f495349a5b0f9c1f495609a4f160c2a24d2583060cca690c1f5063511b6080846d098d347e40487f689e713cc9b84d1b8b9a1512685c21707620cca684c691298134162c3880b29ea1ff4a9387f899e706249974c458be64ccc0d74a6d80a6195c96b49dd8e2a1c3c31a48b783ce07941b646378d9618d2002c0050ae24dfa2edc0632c15116e0ed845a8acb22dc16a421180d2025a002c005078a31620aec0512bb500164ee815d078a0bb42cc8565042200141828309060e4d8cb1f8dc3064a35dc6d58daf008218dc0f8887d25a2083c030806319e6176c6a446378c6e192c32486451e123c9c02992d6800b084400285710662085c573421182ba0f1400285a50b4616642b2822514da0c4418a8307009e1d5c1c58a2b188a3acc0f1821f04425784224844d26ba05bc012802d04221b6c2514a6d844a05741e280050bca17ac1c581d114da00142b2877b0f3a0c7c67fc65300a2081a536c9dd060a370c6d58dbd04520c946d749dd8bd227741cb8393166527d61cb8b7093bb17a42f58ad3072a2b920aec9f502ba29b46a48d251b8633fc15589dc99ff0a9415882ab1b66375c6d786b30cd6580c53cca7911310576536815c99ef1acc1344c618e9a0b52604c23f15cd2a464218898951f0c4c3ce4a858d42209a540c653150127d653689f495030954025820694db0f14b1f4a21908a22124fdc85301f127d66ef80f113ea05240a28db7022a34941e280051b7a37041e38dc313f61f3c6ed87d11ba619043df8d2505da179c2d185e50b321594409879d089a144425595f10a524f143b48311129236ac4418d1a93f717a42f2838b104e0d4c39a873d1b66375c540961a93eb34946e08db7023200142f485e50bd629b45488a57151a06241cb85bf280e4cbc54287a306f22a3a3a7c6750e5102b6139802e800b27ec2b28c61000a1e741868571262d00164fd83a50ae20ccc3a780ad044a27ec00283db1042318410086710d4e1e3c1ec81ff03c216942b785e50ae217ac2b2821f065e525416d89f50616288467b829b1812073c15c80ff027600bc1f3845299ef15bc2b28cf708a60f9c94b80db005d33de2f285eb0282073a3a7c0ad044a27ec00283db1042318410086710d4e1e3c1ec81ff0aca4fbc2d285710b3201a495f832f292a0b6c1858a21012e1a9c224813d026e1d3c14d8cefabf20ae2630c9fb000a02b411285710b323acc5158c4500d20e9419783db05b61e3c1918049013a4afc0b74c45988a31846f4824119fd3186123823b19ed31167368df1047a3412512c44d013528860f0827504e60a0c142822307ce16642d184ab1b2234dc76f8ed714423b2a4fdc00518b127766848db6939b01a403282b68cd309cca9540058bd20df41bb80050cd227744e68b4293bb17ac56a49cd87322c8a3a7c5a30b32038425284ab089a141c9b446698bca17ac0e8815d9b6e0f1c6de40059a1602b4176815d0cd21d3c6f48d2f0526) (q (ReplayFast.packedGroup 6 0xa0413f862b05d54986321848324c15b5621383f4ad1b5a3466356d38a1e51f2b68c5871016180ab67c57b12b15b362a892e0ad9716fc2f856c9831a0e4c0d756c7872e59f2b5fd36f2b41488634c868f26dd17d60c687a9244217d2b3ed32324aa5afa39fc4ff0d3e1b9439f5675836206bc2a99674ab9b23c492a967c8b1721dcae688f50a9e12e225bc5f30bea162c25b53df8b7a17ca76dc55f121e3b6a977c77d0b064bba3fdc3ad0ff5375e2bd8dd69bcf04c46f353c9a7964f220efc1df27bd49a64099268a4c300fc9304d818b7a3602388c8090e214d062bd934091ff15ec47f48e189a22382136c1dd04d91fb637f87ecad8b119c3654e678b7a399cab656338b0658cab5dc30d2cef1d4c3c45633902e1de43cd54998ace1e7a6a0c18d264649543d48d409db703cc26d96bb0bea163c2c5854f035e526476d44b78aa612daa5bc58f0be512de0799633096d526e07984db2d7617cc1c8890f0ffe495447886ff296d06ce3fc839101e6136cb3b85530a9e526c2c981b2ad871a543ce56c189b6157ab5fc1af036216542ad56bd866e0f3ab5dc4db0be6157c48756b9882e11424afc95f11951fae92a93230fd21fac2ca8d3aaad719743c45229872e232c467922926464d6cab5855aad6f0a6c77c8294ad6b046c2f956b39a120982b58c68f0f3d5abe1a88332ad5b19543c456ab8d9a565ab54c3eb07ce12aa111c2e5044540963d187c69fa73f4c0919024ad4f012cab856a58e4e5a22b51d3c316d15a8635092ec9cf709ec060481188ca39ea3fdc8110ff54a869938589254138fe3508e3f0f395a7e2c19364ad3b1a7c22a545b9042545a2afc8f124aa03cc0d881af0abe516ab4dc82107b55a661d8967b2731376e27a8dda88db13d423656938d2e5a4ab4bc3b12b4a09c49d6829b1d4e3be2b4ac8a905855a4e3458634aa83148caa05691a4d6585ab46d68d19555a3e25584a708ca1462b46c4e3153d5a2e2de8f86ad130424277968788ca1322b42c6f10fbd5a0e2de956d1f861f1ab40c221056952ee27f87428b23136c07988f124aa16542c894baacff100c2a2472185660ae41108720acf7088415d54b7acf6136ca5b567d81e652dcb3dc55f097159e60fb8256a9c3119427494e0acef1fdc3fc86ff072257340d7858f0b2617bc48a84b6aceb163c2f7567388be03cca5d55cd90ee495447a890f2b9959c63519270acdf106c4a0566d882a530aa77c5bf29de067aa78c5bf29e14d161329345005d4c661d89318acd70064015816ca6d756dc9b5533786f24cdab34d3630a96160494854018cae4a5a401c8030f565002b33d0b1044e42dab32c0370c8a07c2b31c05502e907b632281ecacc30b0c956d2ad041d597e48e8892acbb1514a319362a973104caf6890f11e252e2b2dc6ff1cf30ec473c5659a9da233a5e5c393072e2f2ab2bd4950db61f7a91ed23d164d595613882b2a6534ca490a565383ce078c19a5403a80652e2b28d2230795593e3e790faab970b64ae5564d8eb24e02b25c3b121d53c1e1188880830b06147835649a4aa4c1a6edc4151bb5040e04581850205591e0f381e506c9530e08494c2ac8b167c3fc550d8f4e5432b20c6e9053958fe3ac963526c910b620984d1085948b61dc922cac7b195c32a935cac6b057c4c4563391ee21ec0d54e2983ea09c41bb8296811f23ac711808f1c5158be032802ea7e30f349f881a2ac5b00dc0f85627892a536ab12c04902dd58662ce922eac1b06346a1560b8a0e129a432c15110c953a61bb94e88eeb1dd43ab55e18b2e230aaedc63f03e5574616a860d03e5219643288b29a67063469955cb8762572a908d21108dd572e1bb9586ab5f569c0735353a6a606b2a69c4d129a556869a3932e91d7085c1df8332890f117c4758486ab132234637557b8b864ce271dc7a71c761f12200c4011ab555de233827d0d9555b62de85f0aacf247444355618e324cbaaaec47b0f8d55361e2838921f112162e38484aa7b4e8c0d155358e361d02a95c50d0e91549e8668f71047a42c2a7cc0f308be53e40d154fb87260efc87554f5872e0ec487e54e984e256ca9dcc4d328b9409e22f93b89ffb3ff47cb8117204d51361d8944ca7df03cc22f93eea9ab0a0c74154c1876a538aa5fc657080d51d63c287730c69515e27b92c6a8ab223442654158b0a13c42ff5405824615629fec297052a1b349fe5369a5224da420553ef836252649dc480f877e203a364c6c908dd156626a92368aab03cc22f85c70bc606341c987a7035e155443a855911c94ee626a84b4a6e3137c22f94faa51f0fa49474819903256229b4c657052d3c9e2bf95a71e4d4cce4258840a65f0efc3ff5317877e54f2407c80f2a7938d638d87428aab178c22f80f309aa38d40d5855511ca21d2975c3bf0ff94ba622f852e9c47085c7114e7589ea39d253dca7b107d4b5e0288e7ea57f45248d482f520f123164629338a57b0a6439d814c9de318647784d518c6218b41f58d50a56f133439a84c6a5632bbc03e8a48a53b110c220826124870164a5f44098812101c948804d29d148f61f78b2aa46301f47de50579eea101a7bec05504110d3e0ee81df069d3dce0fa83229e5f055c1754f278afe4ba4a318d1a9e4b1874abd4f1f8d7e09fa789c1e103ca0a52111c1e705c6088a787c1f505293bf60fa829c8f77) (ReplayFast.packedGroup 6 0x1fa041c0350105495e33386812c6e495abe2c2ff16311da63df8768af87242c382528580864a12b83c1512e0d4b263338063259131860a88c60af8314b47e08932af7f0134a8157bd890614b45a957bb85fe430abdcc42101315ede4178898af6b0d74182875505d555c61899570adcb087cb7257b3838e5ea2bd8c10d12c15ebe93c80ceaf5b071c98d47eb872e1faa2adc96310ea1ea42ad9306a70b062c9c2532b872a4caaa6fc58929bd5eae32583f70e471c8c0ec54a783de16cca5357a9820a378abd3d4690ae94d461cb8d4126a14d4e0c693528973104c26c84b8af4b1eb4a4a57438bae1bc4ba157a38baa14849e2877929621f5c02b849d2a055e860e59798ad57030cb55579f832616d2b39c5830f025462a89c82324552166064967310b2544abcec7812d3d5e6e0238099003a039abc5c6a52f154e6e0e4939a8ab317240648558a93f202ca4f57999046161c3015797a76e4d8abcac1891b014e8e9d1940e9ef7172c1cb818912be5dac6d5978d02320bfc7bd81aeaf27154c2f85791a4aa5402bc7c8671f424c8c48887e70aa217c2bc6c189072e068c4339255264654042b09466aeaf54f47c354f98312032426a94f8a6534ca4bab46c38d8611baa13c6510f2d0ff62c4942681bf16c42d0850107fa037c252578b8b121162bc4c4952b913df632e8f7cac8b5914b68578783ce078c19656d58c7a5b52b8ac66b0d665c5249dd2d1250e495c308893aa5934b2410a57858c9a1bcabc1c3c302221ffc2d785b3099a15cc0e1529585e64a52542c8c7150a1e72bc0c29515f95dfe08682a52b395df61e2963300f55dee3bd946eaef31d6446340b38166039abbbc2ef237d5dd629282ea9fc73f8c08b8f60aee749dc0695771884e0332908d2110b695dbe357962911a158b6324962caedb078c0f282b6aed70e5c0c487a3262a15847c9576981923f52a12d3f5088a4c162c1840ca3934c14353511b832206ea83cc241046a446a4abc95720f146a68d482f305fa44da8d4d14905ee46a24abd42523910dae017826506d523fe26f83ef11fd1b863708956ac9306247d493ed0aa6592443353ed8b8a4fb2bb3c63524961dbcbb2c2e10ead4a5619d92952e415d8e3229616a88f23c499194470aba1f92bb0c7890f395d7e4119508aebb0eb41ed575b8b0e208c9e057598d9a362a6a1c7a9031a0e646a153b387024eca90ec7a7243948ce0c99232ad4f085c34e96a704bd357e37388131abd5966b2c83cca9db1544a765757872a0f2abaac759281d5d4e4879255031a0e4c983817927095d2638c9748aea307d46848258ae9f0ec48f05481a90218d2919c3b724655d3614d831105315d2e0788de2ae932024975574792a21ecc68f5493855e4ed2462c7a7118948a6465922924464c8c2a894928beb17d46a0890eae8b054c0b957438f620dec3ee574181b6038c017573f83065cf60de938303854cf699e90eaae770b04452888d2a6d159630586150aca07ca31bc5230a4a16a42d58636ae73410487b82ff21b54ac69588b48ae6f19442064c718d5e31c2b9ac47d084a0fd2b99c441080d5cc69438918ae5f43ac1a090baaba3226493588af2ba13ace3288eb2ae5b1abc137572b8dd2129ab94c30111a15c9e33582270bb55c9600e8015013546de1428a80a16b428c8628227216945668db905522b20be489b51b7a36e41c417b9088a36f0c0417a91b6a03f046c7f14fefa19a407c08c8feeae4705440b357218e9a0b4ab8fc649060201040f84a2180722884040571d81f2215c44e571b802a09cc10357198c7e07c2b8bc22903e1224e449889f2e2b0854003826aae27060c3ff85b303855c4628585850bfd5c3e0c781baae1b04440eb8de2ace723c492a81892ce5121e2e493811ab6057c1f6848703395c2e1468cfe8ecf14b43a68766a0ef41dc17d82f5236141de84182ef20ed45ae115823d22d55b867da842723d553be32d94b2954710a4551415582aa0662a38c39f2dc12f962dc85bb0b7e2f920cfd4ef0aa6067a510ca2103b1067e0c49471033d5c267d089110be55ba696182090ca6115a622c18918895b9eb7396e8ae0f4b444558cfd0c260b4ab02c63d084e0214b0283f484073be414d8202ae0b48eca0c570392b64d6c620570180965bfe3298208adfb149c2908174a75f0eac1ef51af8b8e03248d7898c8f0717543c193af0fad3df618b8f7cadf7017c019811701015be626d93deadef4edc9c04e6b9cd609fab7ac22f2511372e8db915905de47226e4cdc91b9616d29c2c90f117e4e141a4495f8f460e5c0c49353079a15844af564d8b963e8498494192c9a4ce2b79c86712a65064a29964d82be59327e1d2151f86514aa94c3a9101a160ca9456f1a34a474c11d9160adaf349c3c44e1f860a0a041ac96d705d6009470f56ef847e585ab76c0a5019d5bae034824f01394536895914d04664462b74d09d214209248545053a0a60be48a756e7adce08fc11d90e2adcf432412190c2adcb0e6ca7f56e393ba1d02acbc37b2b2d5b861b983d89abf0e0c6af56df8b7613842f956dd8bbe16eca6e56db8baa1eac3eb4ed39da62d6a84cd09923b20bec8b256d982aa05b2b44c5210a4a1e22b3ac4ff07fa128c2528737008e1152a5bc71b2d1112de26d95cd121e52dc25b458b89b65b042c5890f2ce95b5e00b801506b2))))) (q (q (q (ReplayFast.packedGroup 6 0x548c4c289d70b7a268c4e1937b0a061ea44be818b1212263c4878911117e3e8498483a70306068c3e38fc3865e030cbac498787c226744db8471134623ac4eb84db02ee045400d802310423f0ca378799012e1a7c2898987133e01f47e34fc38a06275c3ac87812a7216ec4d3899f1ca315e472849d782ee26ba281c9a302ee23ac4e189d7135e136c4c8897d2a62501c4d385031309275e0bb89af1376268c47584db07ce52c44c889a70b7225f40c5816529a123ae9a989c312fa4dec4eb833f0c6200b447582eb20a123ae9bd880d02ee25bc4eb83a907be201c2f4833f0c5a00a472c83db06fa09fc47590530eb226bc4d38fc3137523ae75388eb042e04dc9e7832d061a095a829c52307d2189c30f93cf23921e624ebc80d003600b44eb8c8102d9414640686310c3e0ea4403982d065d275e40683e70b0615142cf951a9397135c4e58a3313ad35366a6905105e60bdc829537b87c226729a9c3e126a626729bbc90f1d0d4d4e4b797a9130a05dc4d7940712f948164069578a353048cb0d4dcba352372a6c0c82107bd27b617d90ce93d30f9c00d802d0052008c4f494b113d9354641097ea87e70fcc4ea85cb0b8a28c21f9c5bd07e505de0bb8587305226122fac1c726ed05de1f089a302ee17d44ce930f0ba20f9ca5881a90bca0cfc0e595410f421eac22f818d0bbe269c4b789c30a5e21d469945f5933a60d42fa89a712de26ec4be85c329f117d60e596d3136d05de0d483e1067e00a401181770bea045408989a1133a60f42e785870bca18b43188523005a00a4313861f104648ac0cc98351aa20ea49c6879f0f121a9c6de821704fe0aca2fac9a10352161c2f2833f0a4600b401485cf1b0217d44b84d818b9e25aebcc81cb12dd05de4d08177136d0f861f3896b130a06341f085871b0226eca588815305e269c9e0817913224c1c43a8fa127da25f26c0c3e112d626144d18d8113423e4ec1e89b68beb14140cc85f50bfd36064db855512de0e4c0c6982f02f2006c011881f30826014287899f130e027426893531f26091c7e34a1d8f4e172c4c694190f8e00ec0538a1b819e4a4c69e43e187c226ba4b5c3e1306226ba2fac80b1aa10f861f089a3130a06342fa87a70b7a36044e1896b121357bc48485f292d70efcba945f587c226141c989bb143617d4a0589c287c30f84c1b89b69213267c2678d2d136d1b3e26996dd121e4f7a1f0c3e1138625f40c583950f4e060cc14857726f655b21f0c3e113750fce2df85b930750f864d183e707c252c44b589c3134e1ea41ca85790b72286c6209563121e1e343c5932330521fa42c489b70e02267c40983bd24020fbc1f989a112121b9449886cf2409286e4db89a309ae133c50d8d2d143961062848d2cb07f17442c38a86b07b161c40f9392946714346964a3187ce28cca588a30b0770f9c00d802d0052008c21594b113b160e628c80eeb06f2024050583587ce006c0168d1b1ab660ce3c0816cb063161cc14514f8b063862281c583305105de28181769a9b41446a682f105ea453ac17c5e50b0e3862b80c2552e0160b63c493ceaf530714bd4582b901a5d72c14c5eb03063862c13c57b1f513e6e2d585a50ae91c262be8f9a8e0f1c1c308870899470e4c65158258b9e17fac11c14101d539863718e60b04317442ff581f923a227ab16c2fd2c5960762c3880b0f2d5aee32e96baae070a941ed55318b7a5c0ca984f39852e1cac6a44e8582323ce225ac41307de117c2168e8509694f769ee83e72961606e4888fa11319522eab6855128cd4f762c1948a924b4fe49ee41db83b619ac49258198096027257fcaff16155df640a85872781533697b92ff012d2c0e08894cc95ff2ad4bbe83c9303228f455a881528ee161c9e094df099e141427c8af925021e7c57f8b0116062c1433d934188264d02c0ccab52efa0f2408a930f28960732bbed77d261d605e1149192af4b1dccbd258158f525832c09c57b2ba53e363d48f8cb023320403d580fa76e5e72beec3a9101a5f743fc580d85ca0cbac05c80d0ff95fcebf996deb0130324b6f923b03395af615e96bcb00f015c78452678be2154c98347f78d422024933946f0ace1dbc3bf87f70e1652b2c02c587103e5322869c82307bd216626a8858a0df41bc86952dba5b62bfac01c727294d3e367c687e8a6db013c9b6816ea5b74b6c584580190464ebabffc0eb1fd1240e29889030ab15ff60e396d2a897060ca2557fb8f3251bcbfa57f987821ff2bfbc1e303c20962043c57b07de13442098086afeb4b1c9c08d5b0ca2015c78484410a061a9a7a6c18913123d340d657f3a47655fabf8c44d0a350d9e1b3836eafdf0e7c1ef57ed8b3e1b2abf5c3a507bd5fa6344879eafcf1d24a8f8746a63b4c7415c57e584fa0dba940c779118d3c963d692811e495f8e058920ca7e7160c3bc93f2afc32e8c1f78ba4adab00e4b6a57df8b061e7abeec58924421e7abedd171047e459a3fbc77f0ede4dbc38587f6afb341e47c257d78a0212a2a96c7fd2a5a1fe2beac4c303855f4e7df879691c30fbc470548ba9621de42ea8f7529155506014802d0332550247fc07d0b8223fabe8c5c929f12a0e0d38a83258d5f3e326872b0de95f36179972085af07741378899115e248400782d6af97125478457c98ca252cabe3c0ab09625c741375637907e) (ReplayFast.packedGroup 6 0x272e86690e9045e42da4e4c6ed138f088419949c5808e53924d1c7b92019268614380ea933f192cacc81d89323014c536849f2b52540a4c7c645241d08de2e9967e846b08d411b92250492091c7c44237846a3e0c8b3824b22e108d611a8237046208cc7d14237846a3e3c11c9192846b08bc11b82351f2925ae4c7896b229a08bc11b912e931f263cbed823b048645a24c7d119222a092488e496b844e08b4c0b495d89a62aa24acd1bd21260bc48e849559f4a3d641788f9c92373f6c7ee82f31fb123ae322962090bf205c1ef4859911a083a418c2f513d9187e9078609189515162df8c44896f1c9cbc140f5814a03d4418448b8af22562215c5d10f620dec40c412ba6ba0c5c2a24023896e008c4c240e583965b4a011c42b0256008c07285cd0ba218c430f938d09161e2241dc1cb2b09008e01180e581ca2672011c97d025625ac00d812b1046008c25b80292f42044c4d180f31076039cbb489a090773e4c09540e581ca266442c883b138521660728999025621641cb83b107ce006c01189b7103e6104c02850f240202749018fb9084a267a42cc397025612dc4d180290046044c4b780f3076240cc40f89b690774fec09547e5831206ba316c1d121e517d61e289088b17202c1e19644896f60c4095c12b135d0ee62c385f4825703944cc812b286e26dc09583b901ca268c51984b70b16279c4f089e50afa3a1c48788f11ad203c4316458b934603941dc812b1466286425b858b1332267442f8a33133e270caf68397121e59f40788e79131d162e519899f133215f44d08e87121e23c46b480f1073e0ae4138898e896f12dc4d04559abda1fac48744b78dfe28cc50c89a32972267a1f9c57d29a623c49bb412b877203944d18029004625bc1f981130ab204ac3f2883b0dfe162c25b89e08b171bfc4d184db10b22024a4e83910b16279c4f7958d122a5be242cc6ff1346136c25b89e713de27cc3d18626907720ec4f78a290b7653e44ec483b9076216242fc8092459216642c974914212166a088e79140520ee26d883b1db64f7c1c88397121e23c442c937110be0ae41388a072a72281242cc8591411217e9b889fd2a722bf242cc4db1db60e5c2f68955142520ee31689e08fcb136c07989e713c227bca0889f30f46189c37f862d9cf2277a313c5bb08be579ca2387e5121e15442f7412b8ab2008c014811312de17b407289a307ce0fa431385130b121a7c22b8079025603cc4f087bf13d2279c00d802901ce27140648d310d9a565c4ef412b8f7e136c31689e713d216ec2bc89c50bde032448d885f025518b640983e729621efc26d883b188218b448795cd0dfe23ac4ff483bb0762164511462d90b2136c620890f2b9a1bfc47589c68c4f0f9ca5884db1a5a189c0799035203a18b45048a0b07de281a316c8130bda54cc0e946278f7e0f9c00d802913ce27a44f283ef01ce20ec4e245598ab217b428b80230052044c4d1896f0bda27ac51381d312b915660118029022603943168627141a0e8c3948e7914010fce1dc83f3085615644c88a3506eb1ec40c983a106ea4eea4c8c42b07e6550c4dd4559932210aa1f9c9a301ca25bc1f985bd09b617cc48788f1134660a49da858901e226846b4899e87e716f450483f312223e84473930913920f9c06485592afe06742ca815f0f8a1d64296928b141526462f6890983ae4c6a1dcc909077125560e7895487730ee44b7495590425fba484c42b07d6148c6b3897d134e15e44848d6d137635cc99089909213268c26d8d67134e31044879255003600b40b7897d08560ee42f680290046044c4c281cf01e65b040c49015072254440b28179263e2642215c0e513310fce26d83e72df20fca1dcc0e5077226621f9cc41141e52c450543b98bda50dc4d18d67077207444be83f3136e0f9c00d86310c3e06cc69b8507104254fc1058789142a5bc471f89f887e7135c4db8a33133d0ee61dc8507136d0ee61dc8909134626dc00d802d1ace05bc2f683f307ce00a40118d3713a2272c4ed842b13b217cc82390ff122214b44aa49d19466270c4dd899f2f2a135c4ce882122112426a1b8984877350dc4c282cd101220042f683f30f6e268c1dc94c11ace26ec70c89d1121248ec68d4e19937648544888fa10bda0fcc68d897c9acf0f9c00d802d0b06174c9ae983313c5346e0c483e70c5a187c4c481a302be030c4f18a1505b2572ca2286f505465aa42d0836e942b269c2bc8d731321278e2e98d2693af529c15781c0930f057c3ac887087c317541f3801b005a0f842a2495d89aa53aa475c6e70e8121c62e5941910e2257499c43e187c24d72281d50d122112e61f3801b005a346c6ad83e18f0e05b20d9c50701c25caa0bbc3c12e2503961f0899d0a0617a425c8e190b0623ac08a801b0046278c04c880d1346275c26d81b302ee00a472c83ad130e146450a8dbd01ca404225cc17711d6140c0d989d713c62034abc85690f3e1bfc08a801b0046026440689a309b626ec4cf8d670d42146407791a52b76047448788f10971359e313861f1cb21a9a50ac9bb132254c44d349e3aa7226da4c3ce59307106ce281817707c206cc4038a148367140c47583e11346512437f88010f56201c0d993ff13c5140e7e3850326f6261c4dd89a11ace1bc44c7505386fe205c828c3a707b53f1e4eb89c30b7a)) (q (ReplayFast.packedGroup 6 0x490c946927108821b7c254494d9a56392c0048de50b52166c4a692c3051e394c2558e5f09062bb272bc5210a4e015418881749c2f385c03080331c82048c1238e4b00fe20fc72b8e631c8a0bc4b834e638a4a149c2b696af05d5395e72082471c9600246f282ed060a5c1c722420b801237943298e4b0ada0144146970b04160944727c305066136c615686369aa711c49214c09a5a23c1a523c5210ad6158c22b8459092a490a504c5210a4e598a4a4c4212519220632e879c90c70134a0047658c7e08b433386808e3b108404f44098e66564219ec64d0e721a9a020c66d00810c56290840880130024723430f8a5a120c643420d80c2083a0b3c123058500260048e4a80831494291864d2a3900266d88e410012059c7938d7f008204f41068e17008e01a411d830f0a4207ac443890d062a0cf472d82532be22b9c04d8e53052611344cf8e5f08fa395a19ec23b0d090c567938d7f00820c3c11d81eb110e243441e820d1c2e078c0348047027a3944210809b04a6396c31f8e691812394c2118e57062a220472f84711055059e0048e410a4233ec0b38e5b067a102621084270852394cb138e56867b00dc187823b03d62214422820d1c2e374c0f88e63055e354a0b3ccfb006e08ec187820d1c2e07ac44288db108a059c0f88d531db6148c29381e300de02c4017804f1afe19c418a8e5f0c8a28241578e530c6e0fdc327852d1cc907c602f811d0101059e67d8037061e08ec0f58887107a2214422820d1c2e07c40f185211eb2394c32584251cae059c08e8d53055e398c18a8e5f0d561b4c1f78e690e7a2d9a18ac2930936608a0b3c4251cae050429185210a4e01fc5248a3d00be0fbc1be8d53148e0734071810c8013390411d830f041a385c2908d2b007a07ac4429279108a0cf42048cfb02461c7421080091ca6194420384710017033c003807e801300f418781eb110a211493c88831292218c43e88ab03e2192c005807f000e002406783ef02cd002e6bf8315060e3994722874d0eca0fbc067800b2e411c760918084881319c469581e303d21494291852104a657c45738e530532193473086a7084211344cf847f1cad0cf6695803d061e390411d81eb110a211446d927903e2083470b81e303d216b42d585a90b36396c73483d708123c9c6bf833d1ca6393c7c192d5133e399421183090f9e395c0a185fd03a61c7414c84ab071622040dc836e8e3b17f42d585a90a4a148c2b5873b0caa1464413871d099a06e43ff4f8388e211fc2418e571cbe050c2fe873b0a35393e7298e5b007a07ac44288db0ad6158c21084511ba6267c5038e6308e2120c73287351cbe1f5432a95f8867b083470b80690c7e34ac01e830f047607ac443890d107a078c2d685a90a46149c026802f01820cf4604c04d0a42521420684710cae397c415d6090cfd102672d8e411a5600f40f4852119f609840918c0900fe021414c80070842109c0678e5308e252fa19ec4211ba60abc73141f1881233ec4158d7f00820c3c2908e4104760cf4af88e530c964bec0f8433d9056390411d8d7f00820c3c1068e171cb618fcb8c8883110e22f44868e411cb60cf433f83c70cca393c1568e62910316a42b585fd0a264adc28d4409905635fc187820d1c2e078c29285230a4209045748b1911023994b8f852d110a394c4228e3f0ce219447208f590c6a3e0c6958123010a2be421086df08113e0e0f4829915f13d6629080532e6e5f2c2108edb9cae04a40424e3f8ac61e72440c30f105635fc1208ae90082083470b81e91a6e397cb328885108a22046a9805f00fe0474720488180f2078c2d585a9055e1b2c29285232d6520ae2908170861f0bb417d82fd05de392c6bf8e651c8a3b6c72d82431c7e34ac293882b061e394c4408cfa9c7f013cb7e48819a6e397c76d8e5b084e220269bc7d51a6d08361068f591c7e0bb417789e51c960d447224e3f9c7e21f49688f5904524a24107866b00c6398c1588d52861f14842938049061e05d2793c5210a4e589271fcf271c7d3d66106856d06653c9e324863f1cca396c76dc78f1cd138feb8b8031008238fc6bf4e51808e148c29380b12c5d38fe290852702dd386633595372cbe1c12706c89110ae03e2700c891108a01fa6d7d2911efa4d726b6c2fd2eed35a69808d2e9a6f1954b444ccd89c63332698c95706a23532697c57b2755255e4ab8daf20aa0bf48444d2dad1e146a440c483133d0d863598881253609aa1afc36106bd346e0198125010131860ab816e988b108c4cf4aa9a14a42741e390a09547101ca7b9426946b0e5c9144a3382522a8a514c0392c091d9e17c8766944f13848d7499f808a267a299c0330a65288e2e59024943f204c9ee40878b82021a50cc0452f55285632197348dab191436a473f90261cfa509c5bb1ca1279629389e487f3192c1fc4a11850a4b8a507c2412c59283617c8c6094171ae4be74a09826a5e22503c6472509281602596ea8d930efc0c2415d8522057205fc0bf0d91280e2e992ee940334bc01149fd943e008a4fcd5cb2d2d27cea9c92a093df008c9e449edaeda5a624f5c5d72cad19a6bb6866893d34a7420449e78bda38324f2c56d1c0109b6357826c93c30384b2048198ba220624efc5cd1e4d276e18892b482e7055c183817287f301141fc49d18c32189434897df0f11) (q (ReplayFast.packedGroup 6 0x182c30882d5055a3c8c32a86350ce219fc78d42d583c63bdc779867503bb1494291951e8337029c66b826b0c225bd471b8e25058604641588d4e801f0bb468a800f1af205440cd8de103ba20d416986150c26580c94d96f48337003c6bc803b1a2a0b2c18f81df068237dc05382ed0a420ab47058cd711322274421886124f2066c67a8123048e02140679723084211c41f794f71bf5066e01d80a719ae227493c8da903c61d641a08df719ca37cc1a2834704c6030c2d685a90a4614742938069055603046a5802f023231f402680cf033637ec241847908fe381c2cb8dff0faa256c0a187c9149d003e0ef8341001e0b54506800f05aa077c16582ed0ada0c4c67d8341067e029c6d08ef71e5605441f1826b13ee22621f1c6af1e460a3c79683d325f90776447889b00bb5bd43089602801f345405382ed19ae2264457888d001e01746be8d39128d017611792f4801f029c66b889d0dfe077c1a082cb001e08040ff805d0ce225340538cd7250e228413180c3063a3b4414d8249126615946df961b078a1f8c0938ee31d9a1f342fe873b104d01760f080a704c6077406185ad0b52149429185210a4e18d431b86df051e50046c68ec51d9200ec0a883e3106e0174723802e801f003c0538cd7113a22641318ae724e20924123874d1502341c68683130ed234623a6c0a703ba0bb46cc8ed11dfe00ec0a88313190e3c72007c22504a2093c00783132352341a007c0a719ae226435981dd001e46a468c400f915e1d34be6800f02a2366431d8e729a2b029c17682d51bde22ac66b8899115e3624752815106265c8475e4c878e9a22bc1f19283106d283676282ad1db122ae0ef83411d520ab475c45658d66335c332889f123a1c0a16ac2cb05a315b419841df814e077c1688def1b123a941898a0d1d790b460ef80a705da00f416881511b110b462b295d104dd0b3e16a887c83bf029c17681df190e0b3a0efc2ed014e077c16a887d143636346bc8313190e368c3a682ed1b6e0b446be82ad1b250b56943826683bf077c05382ed1b423b640a88d151c16286c43e9287115609bc30a82d49a2b029c1898f2b141b2834643c8351136099a50dc03d047607aa4a3ce211c720c4c6f0493384920b020efc0a719ae2264457926b113e1acc17689331b1a251c6cc82490cca58ac6bc83131b4618ec3a681de928f369445782ed0f1e4b746d14933814e335c44c88af05da0b3a3b4c1db0ed209442b68e4f1cdd1da60ed865312661da41478e6e9267076c061859b07da16a425585211266360cbde8e7c9267076c49980c32e9924ce3298769840e01546c183118a4249ba105c0c30b360fb42d484ab0a4234541878cec83b71da41f680c30ca616a4290859b062212ac0ed89331a2a120c1058207190e01542968cec8417345424180c30012029c14d974d060a33b41058d009267030c0048521024624cc14d974d060a251c1238a1b1b3a14b45774a1b807e029c2418a1a928f029c75a8d891d12120c10549338186166c1f685a9095614841038ae700aa091c6c4830f1d69076e3b4831103ea148493780090ca609440fa8933044a191c1f181e10a4a148c0ed866d0c6a1aa44a38d7d25a638824a3c0612c06216642c88989267030c2cd83ed0b5212ac2908d150906321c2968ced25a6341a188c7690c8e0f8c0f08521008224cc0fa926f03b709441128009014e076c1888da119da0d846be41db84a2089400480a71db21acc66b889f128e33b467c830b03b61d346804947814e0d8471049338ed224cc4a38ea50ed224cc4a38d2b06163632695c76903c201040048933128e35fc683812315ce00fc05382ed1db234ac7468cd706c211fc3a688991c423b3445788430ce24a0c19e8421010135fe1238d06928f0c441478d8919da091c57349338a4214b4499828f160924ce2908ea51a0e091c57747698c8e002405382ed03c209546bf8933008239042968e4508e211fc76c8ecd19ae113439c833d11323bc44a387689c8b029c96a88d3250e335c76c4e41926635fc32383e31c8211fc12a8009014e077472286b319ae22646c68ecd06161134746833d0e9a198c4904e4785560302722c1e100823b62720c933150235fc12a803f0012029c6954e178232351a695c1e10082191c1f1865303ba14942918d8d1db20c2c3598e8d04d61d3444c927512420fd433184211cc21a9a499cd7f001215b44998d8d061634aa499ced50a5a029c49988d31bcb4a1c69e4d7f95020c14147856d1a570cc432981e10ada19c431b8cfb855a0cba105d2d511a63f049438d3d1d69002629080091bca392c1058cfb15025c04af8828d051e0c4c18883051ca634ac72f8e651c8e35fcbe08e4499f700246f28e4b1c7e28a629285210ac6197418987890f9e1e7a105c20b1c8d0c5646d8937125a5824340420b99f6392c0048de51cae35fc1058e5b1c2e28a46958051051a291c18a957116260bfc7324a29841633ec0048de50ac63904290856b024628a4921928d08b213fc2808a4c9453390467d81231c2e082c72d80091bca392c72b8d7f0ac6091c2b58e5308ae28a421384831626397c17f8d371cc9385e10580091bca392c4a6c563151d082e67d80091bca392c72b8d7f1c82091c0f085a90a4a148c290859b0ca6082c6958e1704a219c45778635129a0c4c732852d1ca6) (ReplayFast.packedGroup 6 0x91c75243e38a46149c025943486c316a4290859b24864a3422084a883e7079429285230d7e196431a40ad8ce202b4123824b1d6102b633880ad1a26092468140ad8c320894007800903ca148c293804b00d202b4103419b85da003c00481f300ba08940cd8ced048e36220cdc1e5018616b42d585a90a46149c2b6859b009601a401782a1053e09ec139971b0ffe070c6c992710cb2066c2558c83181a0e6464541f383ca149429185210aca35e411f823d1b3233b415086712be235146ca80a50232192c0f9888524f2033c0cd83458d7e4f921a0c23314fd0b5604089491d91077693c88b283b708cca2a8a7e833736742418d9480bb003c004856d05460a9c199400f83b6079c0cd83410cea0d84007805d064607741768df30a3a3b5202ec19b068219d400782d503b6079c13180c30a4a148c186805d07c50d06061800f05aa076c0f3819b04c6158c1a0830d07c60d1414d43e38ac61e743998b088683030c007836103b6079c0cd826305da0c8c14a874d00821e3c299400f86c20b540ed81e70336003c06182ed060a0d0430a86610e9a010439983e30a660d443f98c85191e0ef43d4960d18211d3612c896b15cd1986184830503ce098c2b18345053118562b6839106650d060f38615078e0d0408c8661143608ec92f4661855e352a1a0c3c7014e0b1445288a124d64a1c50d8d3d1c0e01047018249068118561928df70c2a286c11d892a8c2b0abc1928d6087c7029c6fb8ef307c6286a299ce131e5214766738a1a86c3076c1b08ea5060a37ba1b0c1db03ce066c2b183611d4a0c241a28eb486c300f405382ed0c8a0f8c0f942d583b6066c13180c305da16a42cd82d5060a0c241b084a90532159428e86610a660ce430a8ec08cc3166c06185a90952381c6ff8e13090218563988c888a67286c43e928719a23ca43988b088a3b147478b8e031d623c3435784810476587a28ec26301860a640f380a70a4a148c29982490a3a2b9c33082590cea0c9431a86a90c2a58a4aed46158492029c6ff8df7024e0d022b2c03d007635e2299c3391d6a37bc357823f2c3d14760f38263018616b42d485230a4e0924573825904c201a4026802f055e03021b0c1db05aa0c240f3819b0ac60d16020879c86830f1cb0886110c160b24452882f0cfd0b566c6819b014e098c06185a90b3600ec16a829b09523b3476a8ee3024e1abc24080cf19122144398883d1da218e436943399d6a120475742d59d9a076c0cd80c304c6049c16a82951dc61cb458442d583ce010476886b90a4a148c32c83390c6a3a9431d8663049219fc486969483b7066c0078d871d1a00ec053826303b637ac28e888524f20b5463e80d3019636e46ab8471022a049c749834506c2564216ac03b04c6029c0ed8deb0a3a221493c85210ad6158c16a83411d26049c067847109023a5ca0094bf0032013402084588a3b0bb450d8e8886830b5413180a703b60bb41a283410a3a1ae432b95f907061bda28ecdeb2ede3a5a1f1cde510f90d066f5847109263a5c32286af24da234216acdb904c6029c0ed8deb00760bb4747864b03e6221493c88db108a0b5474e8e8904760d044cf80cf0842045409381191d26355c25f83450a320d862fe8ea0868b1cd4750434188e211fc2418e971d2619543ea872f2bf10b566dc85210a5a4b54064847f14923a4c0a1813b1a02355c11e853283b7158c1898e891d3a076c74787690f39076e01d852124864a34238842103b6033c426882f10860b54680824701090b5621085212be23a54124868483b7049c0918e93088634020cdc00f014e066c16a81db060a3a6c70d83451d11076e0078e8d05aa066c18680a704c614847108ed91dba3a94117834106c23b4468381db2be23b2216ac19b014e0bb416a8e0b1bde37841a2ccd7045e19ac53c42d5807a0b5443e8a1b068a07aa16ac0a725a24a1c66b8eb91c6e08ecb0186112511066e00780a705da066c6c68d871b4236241828cd707c635e20cdc00f05aa029c176819b067215941848f2b1d7a14747074565814e3b647528df30a3b335c1f1d2c514350ce618683051db9066e00782d503c6098c29285230a420f8c0cd83051da219c4128865303b618dc31a8ec924861b7c938419b801e0f8c3ac803b05aa029c17683230a3a335c44c926b117649d419c819b1bdd0ce619281e304c6030c1768a1b1b52380c3388df7078e159419c82988acb2bf41eb8e128673193429285230a420ce4112824719ea01ecaf88e611bf61a9c2108a068a3b078c05385250a463ae47058f1b143619c443e928704d61aa435786350c9a3c8a1f1c7590ac650221a3c61104d50d0631d8ed91d4a335cbdb821285ab029c13182ed1d363a3466b889924d620bc7448a1b1bd60c4c74e82d51d2a077e332863b03bd0b561898e9d03c619c4128865303b618dc747828f24e1084e33281df849219fa0cdc64903e50176100951d0535003e0cd800f03d20b2c05382ed1b120c7c50d887d25a24a1c66b8da100ba35f40f1867503ba34f46ce419b801e00f405382ed02a2066c66b8ceb1131066e0cd800f03be0b5475c834104263aa41588d588427084c1a2c2271c39084e17682131c390b56455819b801e07a40ef83410596029c17685250a4608ec50d831f10fa221c43f92d1250e24344518cd70336078c69e826b0d52)))) (q (q (ReplayFast.packedGroup 6 0x14a4176949f10160e1c55a800f82e253f2005c3e3041607cc19c83d3068a0bb4056800b0aca07a40f5887f1146221c41e805d0a42003c2fe851d0586048c08c8ce91ad635bc32286ab0336587c6b18471062114760dc813b03a5003e02e80ad05da002c2b281e903d621fc451800f0012221c41e83450586079429185270246385c6788dd11baa02ec0328645005e066c0268dc487c7003c0048339054a0bb4056800b0aca07a40f5887f11460b0c09381191ac90ce61a282ed015a002c2b281e903d6221c486883d00ba148419c8ef31dee0f8c32286ab2c3e11c42408eed0a3a4b7c77743398c1e01741a282ed015a002c2b281e903d621fc4518887107a220c45e92ab058216ac3ff83391d6a3ae4355961f058603245c68395173d0ce62908eb51d721914355819b2c3e3ab423889e90671183e105800f00120d64299c56d065d0f8e7798ef71dd219140cd4345841607cc17680ad001615940f481eb10fe228c43e92d100ba003c00485630d7e1f441448ae7068a0a841f1860f0d361bd21f1c73b0586049c78892f51c550d16007800904160a241f18359001602b40f9834515ce1afc02e81e50a4a148c15d82190c6a195418f43e380ba003c00480ad03e6082c1a2828915ce1afc10b8e6a868b0a243e8835307a60e2a105c3450442002c105800f00121afc0f285250a4618d432a8322868b38841a282ed015a002c2b281e903d621f4968805d25ea4a243338f1a868b003c004800b04160d14338866305da02b42b281e903d621f496892891c41082e05681e900ba082c76a853307c618562418ec88a6714841f184710902147476643e3ac3e1aac76c420b9daa02b400580c3053a0bb42b281e903d621fc4518887107a0174007800904160bb43228ae70a423b647688d5d0d56066c6e9961f1d92108423894852b8907ce77180ad001615940f4800f001207cc1f18da50a660a2435f82ed03d621fc451888511b6183c798861506f23c7c05d820b1ae1185637c86f508e2195c96a8f0a8c1f1f54a4145338d3a1a341a243e380ba0bb4056800b0aca07a40f5887f1146221c41e8f2907c6191417685211e423cb46e986ab03361084b0f8f0b08e252140b38d1c83e70bb4056800b0aca07a40f58887121a20f402e800f00122b9c14483e303e51476328973287c714847968f290c8a1aac0cd86d31e1611c424086512e663c520f9cf211e5a18fc96f41e9801601740f48e03015a003c00481f31be6382c33285210512381c31c86ab0cfe24a448688ed1152066c36982c31bf611c424081231bfe33d4188c443290907ce056800b03d207ca105c119058507ce34e8ae683d3002c0f4805d1c16381c05681f31c261e3c39e8e0f1bfe19040938481041629d20f9c00b1c26002c6f981f307062c220f9c00b1be61e3c6d483d7015a003c004831f15e60d641c5800f00120794292852304ea34220f4c00b015a003c0048df3068a193435f828915ce1a3437a87d11c25002e1f181e9001602b402e800f001215ac0f9831087c707a400580ad00ba003c0048ae7050a0c462908ed51db23b4435586650c7219fc49488ed03361b4c6a98ec885a330ec16141f3a95a07ca0f4c563151e002e056800f0012149400582811c3e2b9c12882d08017030c2cd81e90b520d8425580ad0a42002c12a8ed51b1a3b242418c690a5a3b74187c78f1dc5002e06181e906c202b402e800a85ab190c0cd420b907a5a52005ced51a0e3b6476481230066190c241819b126a24dc4219279001507a632980ad001e00240f280c30b521494291859b0d7e07cc14291b703d21a34b49873924e2081c25280150df63c7c1bc8d071d923b34212847f18b907a60f4800f0012578c2388a110f7e0a1435f865303ca149429185211dc6387c18983791e3e00541038693251a369401d8f0b1e621d9c75041e9801e0024af18471142207cc33891b7015a017429087d10f9a38846838d8d1db23b7409180331e0e0184445889111aa211496a82d4815b02b4113822f1bde02b41198231045e003c0048d031d4a0a045408eb0815b082c05680c30b5214842cd830f03d2490c9468361095238bc221824b19f107a6056830f1c66082c0f48d7d00ba38dc71386430906066c49a927525aa251a187c20b015a089402e800f001215ac35f82850cb207cc10386791c7a005439b827f14220de4710420b815a378411d8e1c83371aac24186d2815b0174007800905da14840cd803b015a082c18782a10ce20d14188823b047a340caf88eb511a20f8c4428d6f1e0a49e405281190906033a1f1c5212be20bb432288d10d56221c41e86d309063ab2188c671068a0a842908e0b1a960c4449b8e070d560f8c6fd95f119ea091c6f743e387c6190c369434583ca1494291834486230464052803b24f20c446fd80cf07c711c423f84831bfe381c39c86bf0512183a188c85724f2046405285212be2194467a805f01f212c40678dff08e25cca187c0ad061e380c1248dee861f08ec11f8eb0841702b46f9823b1d4902b60cd8225001e00240f280c30b5214842cd80ad03e6082c1f1829f04e65c6c938865d09560c4476a8edd061e3b22188c5250ada387c197420b801e002405681f3044a14741888d071a320a04938820b1a190c4628e800f0012066c11282471d4a0a049388ebd06223ab228ec3131a0e) (q (ReplayFast.packedGroup 6 0x358e5c3944b17313586094811d1fa50f764068d3b06fa0f726acd0db1eca093487849d78306275c199461d9aae18749bc92f11aa5187630e8d57a1b6434417782f305e243dc8518f7d2081354e86d90a305f641026a7c7b11a97175cb424a7d94fa13846364d45a14e438417790d48c3b1874b9c9273002e0c3230ec0551e5e18741044d3b80361fe20c2c2d9030934e62e9858326b9155e32092ca83e70e5ca33878b0f1a155c3d185e10b9606246d581f32f1a21d498488e514461ab4320847b259507ce0c481f29a5711ec50e4d19901a345600d951a9a27071c9874ce5a66a33923d2c7a5298e1f1a686c7b706dd340e19b8ad09a030f3446588cf19f34c8c9ad948a99eb16fca06921499db0bbc179916499d705c4630831a99d333a4675918d05de44c2675c2fd05e644a2674d19522560bdc8c44ce7831a0e4cb284ce58b122024a144c9183060ef4a674c8b90421e7a644c5cb27a5321e6ad943d2701321627b947c99074c2447287c508ba1d64255928d064531a60b293ed187748fc6eb430d861a39fa608c643007e0fd2606cc0d024204a47a34c0d9ec2047c80c4a8fa18e3da40918fea94f312fc28a4a1b8c7e09149074a0d8bae12a24fbc5830ae927a67b8910121622656212899e911f162422947f38046543c394474d80c2116c21480351111159608e8c71097b403c161443d8b7e5c240ce43adabfa3ed200dc01b075a2654406952f0046602c25e856513d2223c3a6843d0fe6062cbee88ab16cd15962b2801a93d3223c58e47b38f664d1c3fe499580360eb4bc3494d8316172ca9e94529293255c7978dca928f15fcada492bae5e4342468d1e12bb246e245dc1e303ca0ad2455d5691f51226e43385532f212246022945e911f396400d4883802652823d5c0e109511bd68a882f1228d198e3ac857d1ccd01767be86628037006c58887ab0f6e0e2400d805d10ca1bd487c486590122cfa430c5791f511f260b8908a80bb167c2c3880b0bfe1eac3db83890e9a10f43f9818b00361ecc3da87a10b5617a44ce899b10c21f2402e8635244e05649fb48618b9605c459d851f02ca609c9f68d8f166a219c91584f111922cdc22f8b3880bb202c00d805d106f2a0c59f405d8b3e5b440c1805c906b059459d47f5802a52323f9c01b0f6e2c8c3db8e59165d1fc62c187c98a3a1df43cb474d8f6e1d3455c476789c654c23a6c74d087a2adc3b38ac512f225f4bee9529157a2b0c2be87631ccd1d9e2b2874d80362aea37ac5b303a20f04b9f456587525e1c40687b30f564e346828769306a1e2225ec5830e4a008c3d985b30b3e17a49a38fbf097a4d8a21ec7ab087a2b22291c7670f351476328864f26b910f63d5801b1682481421e87ab0a3a2dbc29187ab0f6e2cc40c589b913761fbc3fa87b30f6a54a47638b690cea059431a857925521d643cc869516e5148e00d87ab168114763fa87ab137626e468244bd8c3216ac2cf95b526ba007c0a983ff29fd10f63d58b1e82a3054401d88652e410f4e0e890f880370f4c3db801b087a5d2460b8393192110f61e983910b66060cb29843d305e341221ec39108790f4e3db87ab078a0e249a687ab0f6e0f141c487f121d6202c3f883c50b665cfc0e8405d877e14740e885230399006e3d587b7078a0e2402e83d30f661ed42d585e90036079c9138f2f005a056425e91e107820744307874d0b0e4fd431a44bd8f661ed43db85ab0bd21fc42b28ec7210a0bfc17d91df22a61e4432e84bc80371eac3db83c50712017400d87f10aca46cc17882ef210a454c02a816d02a60cba00dc3c507a6006ca57874c8037006c3d587b7078a0e2402e86f502e259ac2c1879f077e54b200dc7ab0f6e0f141c4805d005a006c0b686f48ed3161c6cb87678c9e1e7a3a6c1d10c1e193c6cb46f5a372159434dc2f1211512f61cd863487a701743d587b7078a0e241e990ea80bb16cc02e81ef097a5d2457044bd8f6e0e4cba48b2e87c718d41108ec680bb01741c887b30f6e3b2a02ec3910f561edc1e283890b3e0f8c294817100ba14740e8858710161a6c5438165158d01761c883c50b3e489c00f815900ba07440e6858710163e6c3fe85ff2e2212f4339841e80bb0f8c9138159002e00943db87ab07220f141c485b30dd65cfc1a2858710163e6c3fe82a9098648ac07396b700b9148e364859f066a08842c3880b1f361ff42ff9711097a107a28ec5b30306070c291973e87c70f141f181a9072607443b383910f6e26544cc851d16550f8e1f186f50e9a1d9e1e281d1072205c4b35880b1b2e60d49a487fc8e9b0f140e887ab0f6e0e2434d46f587221eac3db83c507121ecc2d9818303861bd42918f2f0d351bd61c885b3087b0f14b9f43e387220f142d9815f0dea5cfc1c885b30306070cb2987b30f6a167c2c3880b30523e6c3fe85ff09860abc3399221087a18d4c0e83e30cba352457746f587220f144c081d115ba261428ed3812692147234dc80b21151a4e15791788d1b5c440e64663a5861974b6b466180aa5bfa307c79f0b0e07422b2d1c30fe2472a291c3c103060cd4157851d90161ff21f1c5830b66167c2f487ef0ce65f4a1e9c7f121f10e1e45f88ca868b060c08281c28673149cbba4311871e4dfc1c5420badca0cca0f9c3971a76519a0f4c7a9072a02b61e5931529da233a02ecaff0f7e) (ReplayFast.packedGroup 6 0x24447d0818908362c2cae584cda7da2c7a20dc5791ae62c24ae58b1c862314a4238857917ca244448788f10b8a0c442698b2f03162b846c983930f4257a4a0143118a5211c42bc8be512223e844879255022a1714188935708e605840b180c715c25b24983817b01f221544da89b1123d0c461e285ed03a22ca429485790e4e042499783110b5e133c26443118212376c393847117ca244c47183c5077e4cbc2d787b5003613342b3857307d2104420d841d1c0a0cbc9a182db0f3a19ec346831126791a36704814500f210c464e45fd88e257f22fcc68d24b5130e81d906d0bfa41a2081c1112b5648ba06fc183068a041408180df12c10546460815083df0f040c185e909fa1da40f794a7038216b42d984c326aa17e42ba47698782060c27e85fd0bf64d54bfc85b32faa3e6a235c46b0d95103eae18296875f492cbf2863481cb039456141bd874a434a072c3af103a2d9c41280e503260e840e481bd0ad2180c2cf840e81cb0ebc5b3882515ba03949d385a10b3e2074207d583160903963b48b53075e2d9c0728189169236f45ae84f71492137c06485c9034621b4c02885d15de4ac404f840e9c7b1b8c34b87488c0f13c4303485f86e60f6a40ec81d10bd36f6be88a48903b20741d7440f881e575a42fc3af10be306e0e4980090bf0ebc3b48b5316562da456e8b6701ca2924064898d10ce39646a08b6a8e2306240c58c1a875f391c5618b2b16ca0ebc40b871110be0e9c735471195ba501c71e43af875e1c4472989a7901a3902388cadd280e2c146de8b6a875f269c4d28711075e394e7298b66875f0ebc5b3471195ba501c5828b6b06fa60aa1d7c3af0e213a3e0e28e8e9d3b3a9ca0d8e2304e60b6cad14e9b8eb20c8a74bc5af0b62560a74ac3732a113a36336879e8ed33a34c1e8b668c53161c6828769004218a40f1801903c21e7c353809904ad216e00d880d0ff104be0ce885b025d3a4e1cc83a523313a3e1d583d89d03098c7404e77873239da746c4711d1a2d9234dd1cb21161a6c17f927323fd3a365818ac29b7b0ea44068dbc870f0e1c1a44545831616fc1c99223079a3a240d1812702321512744c8671f4249544889266998b0aa40a347fba80e3312364c01b0ff5023e1df808f1b1603fc197831f03fe4b02047c3bf011e362c0a481450d920c7c28098189ccb362c18f4e4b8f520e549c24b0396ce392c7328b532e922cec4d389a50b7e17b45b587a9280e0e5456e83bd1606060cb9f8b5d06664e142d085b1031e064410f95ef005e2d24b3a93269ccb39945b348b3af5e22ca73ec123218539ce40b8e729ccb39647324e7b8d56155a732ce4b1036394e41083a52a7239940c585bf16d62da45a494070afa2b742f897a928962444958809f1f424c245828fa703421f1472997c49ce70e94bf58e6b9af20f6a734c90f122222fc7d08151a6120542732c7a90f4e338a6decdbd1a7527f62eb89fd10264f04bd2877b0ad2381472b4197aaee18d206cc0d908d2065c07f8e7a9a9f0dec6a748818ca62202731c69f0e8506ce0d992c313c1397e0e990f89cb713340114e4b9c962b0a72bc81324d21e62729c37d2d351b7e36f82750535393e48896ca9c9717b45958e4b1c9e2da49df8b3b15ba5e545b582cd10122d9a727c5ed277e1efc59d85ed03a22b741d88e4f2d462daa727c3b10b7e28d41cb8e4f06f243aa727d0fd02e22c6482183cb21d60bfcb274e4b9c8e2caa4a5c3d71295391e5b388212a2e0dcc5824e45892a0a72720c3af1a7538f64038b6a99171a846454da38b0e1e7a40ec81d1b464c3a71cd21f03e505460c5921d0b96514ca0c898d27a205426d7c557204904ae0958dae9c6f072c9814e3386565b92095d291025538be10f8d489b5f56fc6d78e7f2cd11c8e003820e87f31c8c1fc47138e2659ba715c0512dfd389e25e95049c4b0cdc5594835906a2aea70fc4dd2bd938767dd87d897cb2f942f84e1b820e13ec1de871b2b59385e2d0836c99db33b48d8914705fa4702707c3f316b91a6e34d91b899db33b48a882f723b11b9637294b100ae50aca814e038466380a705c99108a9381e03086672b29380e96c8a7e9b070db42d88d8304c937fe1f58d829bf7277415a4df79bee454489982471efd37de6fb8fa704763e5a6fbc2412a0d13161f483eb098a008a6f9cb27165634bc59247738ee218d2170c7b105c21dcc3ab4def838a4eba6f5d2f915a137962e08d2e9bc327743a04dd5a47a2c923b8c5d50f5a1dc43ed4dd38d665f1a6c1c3e91b06008a2a5c7f5004a00542ea95b50a961604a814db78e8a04ec15c49dd8e36008c4ee4da988be062c3d488c89b27177c974481b9b26206c6d1cd792a1136868c8906705e2462a6cec14705521d126c9c3a51b253666012801701d91e0e0b8966b0f05365617f90ae9b27206c1ef4d898c6636240174d8f85ce0cd26c4c2e70ead361eb3390cc9b0713ec26347838f5e1e0a0dfd36115ad043608681be90bf0eac42f454b8baa152a6bfc16516d535f66be905f22fe0be48bd4d7d9afa4184178917c9afb0bfc179905c9af30f5c1c083c51af13596a3787d51ac91bd683b86f520b10bd66be8d7f20ca0bd48c44d7f85f60bbc8314d7da25657ec8274d79a50201ea6b8c04902d935be84c8d6b9ad60bf417f90589ad7420c18091509acb1dac3bb86a12dc5))) (q (ReplayFast.packedGroup 6 0x130ca158eab1abe2c32261c18b16e215e41c5840590260f149e685b310f10e2e3ac877b1a564aa2182c5d7138626fc40993cd0f5a395a109c8132e862be20c3c08f1e16061c1098ee9060a15e4ab6891f1db62c3a182cb1b165a0e54356421389862dda0c3c08f00223c2c57985c51182485448893091dd2060c4f98e411dd2485448893090b8a3e1c3af875b14461e8c48988e3121e4c8c2bc82ed164a264c4cb8187264a4cb4b2c87e90f1a1aac4908617120e24f445e89290676084c12387090e09061e4cc81831c0a4c247748a230d9a1e8c7d085e10b8a14a428f83c507220cbc19982dd044221e471d85a1030e16c447281a10346057c061847b164e320c255838b060a10140fe82989183023c0088f0b15e62dbc59683950316060c4d489ad0f4617842e2851f077a0cbc16588c5243a1d6c46188c1117e21bc2cb896312a62634a3387e9144611ec3c68e7a95e72ddc2e285290a3e0f145998b7103161e9c2ee85792ada243c48888bf11923e84984898d28324ce43e380c308f6057c3ac8b5b28621e9c98487c70d9a060c43c83bd0b420cbc6418d8b07151b6e1e2887889872c8448f8b7085c30b843bd85d729961b6c348879c86230af4579401180220c44a3b84cf261e17442c388150bca023c29483c51dda05c47828da51e1a07342fc8b75022a16bc0a084f9028604ec7ef84c31eb6405c02f80331546424460b8397211a38cc82d8c31846238041074c17982e30b46178c31084e4d02786cf050a5205c440a8b750aae0ef48468395165d3c160b28b1c9ddb0044bbe8311811e2dd47768f051e162db41888ae09e170f149df4eed811e00445ba8eed1e0b3c145978b6d280e2b82782c3bd03062cbc725921516d93bce0c5957f16b50e1e0c587a9072a0e1a60fd357183d3bb629483e587620f92755cb2116b631a45a84e3b877a0cbc19982db043e5ec2690c3831a411ac62eb935e8aaf1efc9198afe87cb1dec99b401180222dca1a7c3951dd900460478ef31d5600442e2851f165e062c5ba85e1072a293478282bd1f1a0f349f88e3b11962334064875b117e4c8c4649309069e519c1f286b114461e342ab4f05811e3bcc5978b75072a3aac7828ae11ddb36acbb58eed1e813c16a258af2885f14b4471842e9dff5864a0a4ef7a7c20c62779c011011e2dcc5ba8a4d1de62c747bd8c8915c22334a2596bd15e53bceae58b08991305946444eef83260edc9ec4ebd8a5205c48268d2b82ca2c82008cebd1a5600445b985e1022a171428f87a3165e062c1ca86ad2f662b84bc68f411a82156c0b1816112a62394459847b14453bb6b068161252934ae0088ebd1a563ba65b78b31242a501c5718edb830639061de8e4a9a57178408a85c50a3e1e8c5b69215121e244445f8fa12612288c597818b072a11cc1a58d2b1191259e0c38879877a5cfa427c79b109e1e7a356c5c50ec65b34aa7401180222dca266c189099903d69228dd68023390408a85c50a3e3af42f087a31db606241cb978d136a26c40f9896312ce3e8498488e510f2068451180a90d5a06bc0d6816302c211ec07a817b00213b6ebd68ae09d7b023c5ba4d0b87620f1410b8d0b28364cf4bc3817f071e0d6475380ff2b4a568cb3c4eb9ab962c3275ad1c7078e4772720c08f286e0f140e88827076239048744eb183260edcb9e4eaf80365582756c01b26a93aa61bd95809d43104c26888f128b939ae2eb87a1070a1f6a732c6a32a5532263b18c88870f0e1c1e648b38f4e06242f185c50a3e230498488e5243a4ce405488b32e41317e3778c5e9ca747841e391ca9c8f195c22a4e41a19a0f1c87e4d25878234926edc3c330065674011810c87770eec0c9836e9b7b011cb9280e69b270a5c715829a9a3f0a5c96b829a811f5d240474d05a0723f5c419904496ab2c6c5968b4b16aa25460c58c688e172024350879f2fee159c38594ad26de347a18fc31f10121e64344869512a24dbca4a4503993a2b7c5718ad30a0655b218fc1e7003200ac0f0816f063d32762bc8ade913706249f6889b24912d763938023268d2ca60af80c30d9a399250ec16513af1d8c43849618bd21c7c15793472686070c3ce85ad0d325b9248fc1652b35023e20d808e8b17161c0c183c13052594c682408f811e162c1df93c316da15e45708b73149a35cc2a28b1d1612572c59748558f6a2b422c5c08f078a14be0eb83c313ad023e047852f038e162a40ec5890f2d1e8637893c68a5f023c08a85c503060f049e194370a5e2db42bc85f1121e244445f8fa126122dcc597818b0f4e0cbc1658a1d069914bea1b83c1278617145b685dd0af217c44888fa126122dcc59787a7131a062caae852e811f502c04743119b0a2c72047c41b078a074418885c50f422b8c4c0898515b22b7c2bc85f11ae6243c4888ad1117e3e8498487b515a6062c3d3935708e655ec3e3815f01861d6456786cd011d1ed6ae58ace8f4304542e2818916e62db443085792d962c744878911117e3e8498481a301861e8459783930f4e28741a547a18af25b2c4888fa11312057c4d983b529824c7c16c94450ad20abc33a87270e3e008c9a18149028a1e7418f8769889a2812346d5cb160d106e405841a8b5f1414c12441b877e1ff439380232f0e3412188d40b06220efc4d989b71a0a2db2188c31115c214a4238857917ca) (q (ReplayFast.packedGroup 6 0x12d41a744c18b061de49a744b5a8ca2dd223dc1831c7511a62df85f10afa2d42217c15f0eb25a7a1a7d437069e2dd21c5c6632b690d3e2388011069e10bc08285d30b060f0c37596a500461b6c2d981910ffe1c7c13f838b2b6a5e1c9a4438b8b0614841c5442f8ba6160c070810507861bacb528023078a11a42d981910ffe12d41e187ff1406160c29080e12d4a008c08285eb2f3a1e04217847b1a7207940c093470aea1dd403583070616051c249829c88d35a9401183c3020a0f14b9e818108d21ffc45d82b9003609ccc07446987860f14b9e8181020a10cc2e985830a42038437596a5004617ac3f785b508d211ec25ac3892b6a3c4c9a4447bad4a008cbce842f03ca4eda219c3c3190234ea217c5830a420f0cb52838b820a5e743c0816b26c20acc01185eb03c651a4b72434f96062d92182cb0319c103d62e280f4842715ec26884b4835b0e5cbc6895f023238e43f24197804656920bcc5df29b904b677b831a81533614649408f8d2a1a24398924b2eca065a008c011025a023c2e28529078a05e40548813099a07441098305072e52f40d69523242a2444343853113fa05c4ac58b0e835b52f4294834f15e206b40b88b1b02ca0cdc81f41ad878a06b21a7cb2d10265deca378b550aa22c6a182c21303120f14266881316e215e41c5946f0f320c1434f81ad1d55084e1e284cd03a2204c2e28ae5130a26045698adf03161ea41ca978f21f24fb45688d65035b357c1e440a982f2004409685c5078a06b41098397069e161cc1e881f283e601454397e901521e7c3cd859d0a1e19ec3ac889b1b562c7c59889bb13722d3c5ac93431a5e021c47e8b6124aa1c343d696c8869f05e4008812d035a084c1cb81890bc6171428f842f165a2dbc30b834f0f5259244af8759057a5e34bb58f411a82156ca188249048e058c0b0852b0a5a237c4728b4b086611dc459442faf2a3ba21a7cb2d16de1ea41a74213835a05e4008812d011e0f145bb89bf13862cccb248b210426161cc1e881f283e2a1c6058b5b0f3e1e6c5a8859d0cf61d64043873e84272ddcb2487a7072617145b892151d121514487891128322634260930902c605843e3847b116506b60bc8011025a023c5728ad3072a084c0d68acd15a60e5457187a30b8a140c64e8adf0eb24854995978f1a024c94a1889132832091c124855d085e2b5a109c12d15c61ab40088225300a1c2456f41ad8b0e60f440f941f273e1d7a0bcc011025a023c1e28179102606b426681d10c1e52f434686e1072e226c58d8b131426084c58a468d90260f1426681d10c1e1a34370c75928de3aa41e4468d9bd62b7a307c81327a91336409983e835b1ec440981ad297a2b940c484cd1d562d449e6857b07151336409877b1abe0de416c86e1124906b640983c50d425dec3078ebc82f30044096808f0eb61a3490a890f122249547d087e103125e541cb81ad02f24dfc26647e195c6247c42a468d811e0044096875b0b8a0f143468587307a207ca0f8a872fd21e7c3cd859d0cf61d643af8189072e36ac4dd8b4f13722d646978c69010e23f458f8b6124aa4d0c27b87e50e1a1eb607884c88ebf17145718ad91ad22b5a346c6170eb250c4ab48b6f2a9e1a3458d475b8eb62dc42bc8b771ae63ae4590475b878a161cc1e881f283e2a1c3cf879b0b3a19ec3ac8ae5031226fc4e18b5b1d562d440438c0b0e7f2d8c38684f7190a132408481cc8e1348544889309121e4c8c2bc85c515c6260c4bf932d264a1e8c7c390250eb61d7c19d878d0fd21aac9c7461795be10ae6d58b6e880b5b9408886ea830f57fcb72412f8d0a564c042412d8bd6004404785c50a3e061c2c3983d2ffa207c09693d728ee174427b842b2efa060c01087590e121cfc064812f0bc2185c0b2819d080a219c5928da9168d1cfe5208a4512a228fa384cb27168a604c58a46178bc2171428f8b0f162e062c3d4955708e510ae3df842b15fd04be2e2852916a23b4c5b18d2b0af6240a010c02327961e5c34a87390fae16ac3d7802113dd04b60088187011e04b430b941f2ffa601440f983d0b0e02a609782ed0f361e7c3ac867b0152293c5ac8b4f11fe2bd2054c5e10b8a14a428f87a3281e254c4ad88bf264624146f9818b072a21c44a688c90fce23141a587e902c202a43c587e119ad185ebfe983d16662d6c5288ef310da2174c028af7057a185ca0f8b508c2f137c03e95d6825b00440c3881f2ffa60f42c385eb011e060c99083b3305e4ed4c0280f1025a04bc28493a70d3e166c3cb942f2ca61d1cbf382af05ca0cd2097c52915461c24097809f0e7e03243d681650ec6185a3d6cb1315d20fbc918473f947e13cc522470996b22c545a284f38f465b3a096c5c516ee2d6c5288d2b16422bdc064819d0ec60af4435886d120221746eb8535025a2d441f68b630d3e13ca097ca4f169e2bd458f80c909be0af403e8165025d185e9d1819c89870594202cc3b0339061e008808f030e3c2c2618617242a060c20287590ef6253c0b28e41161d10160c1921512221a1ca1584051c8214c62bc85c50a5237542988165161e357c57d46178c2e1c243bd94bd16a91c26a1589ab135e0f145aa97a5277a395a30bc4c3165a0e544fe8b1b080a15463ac81650f52062c2e2924926ae1544ab488670e7e4c8c3f644c396662dc40c585790716) (ReplayFast.packedGroup 6 0x209caa694f516e10fce05f83c503a20d3c0818b6d15c20fcc21983c5071253ec5984433869e02fc0818b6d15c20fcc0c485bf163a2cbc1c98ce71d124d5c17f86ea87ff0efc237932e87e726dc4d994c1269253044d186ff136626dc2df858308661c9c9a38b5716be134c1f985f3169a24441ff8fa12c6a152221ac3b5086911bebc38b5c8867006c99787270046160c2e9936b086510d6bc383108867006c501969f2cd656821c3c76d0efa0c421a7c103078a14c45b98103002202fc5b685830f021e74570831f078a07442df8b2f07263a24734898d26ae5b2c2f980c302be15f4267814d0a9211245a6431f8f02160c3ce82d9076a53041969787063e0a8c28e85a11a190c7e6c8831196ba5302081c0bf0022040c1dc8311063e2b741e283890b7e07440b88b2b163255348209523101235fa18fc0df06210c4e4c48f4d1f42154c72740dfa822037a188cc97145a28bc66f8c33078a086c670941110120744aa6421b8b960624bb58dab03e60bfc9c44103817e00441dc8b65078a07445b48add2f2a2dac5008809063e43e4874876f0efe0c4c38590b1219a08ec57740df96d22b74bca8b6a817f00441e280df043602fc0818305860a52c43bc881509721744a3b85eb2efa060c92887f1062210d464343118ef2280c2814305902a0d3a081c55728ca2054a3b85eb0306512c1de8b6b16560e542c38efb0aea21cc7dc92b108961e7a05fc01101be086c05f810306220f14182983528960ef41c3838916ee2cc457a8709163d0cd629094cc8623086c08198350b9a148400880df017e161c2f58433066a0c1405f944b16ea2cbc1ca964d119a0c441e64433843660d42e685210b0e17ac2198335b07a207c9d3820b03060ef41c387f12dca321c19a876d25e20bac00b965c8867037c526438783060ef4b29878108f605ac9c04305901610ca081c01101be086c081881f017e161c2f583c5306e082c0c19805077a0c141c48a4923c2468c15e8c79072a310a182d805103e161ca0f879b065e0ccc958809f0612341cb72420b89ee0444aa294728207004406f8a49043602fc081818328960ef419782cb193e0e1c63b41038022086c2c58b6a817f11cc2e685210b0e17ac05f881f28f24e9c27b81830766082a05fc4732642060c1d99653276a60d42e685210326161c2f583c52bfe512c08583050a861544a54942f24964e642da838f017e11bc081836f0c560b8c02e8c912b4e0a622a8c5210b0e082a182d5ff03060eccb2998350a42064c2c385eb060a082a239cb671492207cc02941f15de027c95882bd1f2d040e2e694a9076e60d42908193293e161c2f59381128e56dc0a9836f0206185c92593f5082e0e6c33c43058b0e48ac27e83fb26c21db43c796b90ce5086e06f80110bea0c141e286db043616fc5248b0301925b7c4888fa108e62caa10dc21b078a075c5b285830baa1de4ada83bd2b39086e3df8a3104362d92182c5f5060a037c008870d0b2a160c1e281d703060ef4ace93310aa11c362ca87e3078a1e042c185210bd6060c1de970d19020cccb729431104d101620292728e130e5419b91c28dd70bc446246e58b061e04bcb4595878a29245b28b0312ce5fca1c3c2bd070d0c1eb6f861d301224441f6815f26125d542a4430581be00442fa8595060e0c12281c5031cd51b6e9e294b100ae0f9c10d8176860b2924a32830519c232840c597f28c3b03249d296de8b2b037c2fa86e50db61bac52883c503ae16541e283891642512c30e4595830617ac8a7859516b63814bce816b1c751bae36d8b708dcb17d406f801114921b6c1828ce119c6328406484e130364f7a370cb03019216fcb6f89111f4211cc64f46db878a037c29745f581be17d2356c39b0ce7148450185d3249652022cac0c90b92160cb6f98091222057c7d088e7261255fc2c9859524260fb42a487590f8a2dda30bd24f0ce615d206fd7b301bd183e1ca85bf0f525e3c9ab43498f4616fc1ca81519cd25e3ca45815112c5037e00880df286e0d243078307860e4f14a5880572db21b6a183c58307c2086ea5893c50ef217542c185210bd6060cbd293c10f3a4fd44098e050ca211143d786350d4e51044f58467060e525c19881910435183e1a486170c1d1a362c18a848c2f0d242c185210fc60f143c0879d1902209ca1887310e7a060c2f58105077a0aecad696e4869350dc5b28b2b1606060c1de85c9072a1ea4bc7847308e2062c2f08e4b065e2f942f982cb0a9a11dcaf083488a871484b1e92ba81bf5ecc06f434fa78a1de42ea85210bd6064c3d8834f0fb61f5c1bd92b90dca150a0bbd6d910f1037e0bb801101be50dc5b5860f878a060c2c18105077a21e437585a10aa356d4939832e81bf037c0bb855100222dac3c08583078a1e74a188695277a51022efc23122f115460bb8b748a63209c64043c39006512437f8e0f134a33945a44177b06e0f141dc81770782006c3ff81832ca617ac8a78583020a21e49a486eb0b4256d20bbc583020a0f0c25b80230306594c0bb8d25065e1c9416e89608a57131c01143b980222d9a06fc3b901bd140e9e287790b061484ada966b02a61ebc9fa8796869f17ac0c987b12f45037e008834f08e260dc06f8304896b22544c3936081bf0414a5b8dff0b0614842f583bd0306594c06f820a8567078c0f282b2869f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61622f81ae817f0fa41f58e5a80231ecc3fc4005802202fc00281ad030907ce40f946f103e161c9e597f50f3106fe3d78818835b0f142c3881f150613340d68add0f361d646d58b68835b161c40f83c5150e167cab08a8316d5061605f800507722b840c287590ef206b46d58b72835b106c5ba418595c20f146cb808f102a4e040af8b7516e606242e581a110ce26c44da932303e5023e9c08d5b00ae161c047410393460ec498c8102815b0ec4bc380ac8207492c1b38634815b268c1d88e2d030a088413283ae811f069c96381cd0b5e3c243cc4005800a023c40980ad0b0617543bc93c529624e2c9e583e700ae4f041f9942b29ce1e0a056c005011e02fc0088add16ca16fc0568813078a07440b8810316322dac1cb9523146a43e487e904d16560f2c1a882f121b1040e581880300460f0a056c813078a357cbbd83c8811f001405f8011011e02b45b685bf09824f140af810313123e844888b75072e5e4c7a64103a78a59aca5883e700ae1fd496087790baa160cadb84c102be4df408140ad95ba2d94a0580ac81bf03c4b2d40ad8b7e0f140e88b6b072e548c5958b0506f6592a047c77b16da502c06f85830baa4f14a58879d07c214740af816b011e02b40818b2f0b7e3a249ab4103837e2b92056c77b06f20b640568924811f4f140b5815f0b061dec3ce85d50a3a0f84a5885bf259a5294348808f035a040c0c4821b2a462bea10dc5bf1f6e11a2081c58307c24f140af8103037f183c56941ad8ef60de416c93f905c1040e2df846913e224441708fa1183d037e5b6940b0b7e2b745b5952307ca2caa056c77b05b2532c6a7831b0dba540c0f0868f2ecd023e1c18d211a96079c3d74005817e0044002831f011e06b405680df043606fc18385bf078a2ddc4dc8545072e28d459883cd02060af457a430781be0624bf985452f2a160c599830716422d6c57b8473066e0af45b183cf0e3613b4a308415119e4d6c2344307878a26fc081c3b1020506fe05f8ae3017e0044002831f011e086c0d680ad01be160c2df834915ca0c1c56c8acd1a060af41e788cd119e4c249ad940f127e1d640df4349878a1a343ac8ae526220e441ca978702062b4a10dc08f035a037c51c84b9149d037e1e281d3043502b60d680ad01be1c4210dc809282255320d6c08f15be5d240d68b6f16e23dec58d41ad955e25cc4ba8a9304362ab2081c68d0d42085cb53876d0efa2774736408f878a074c0d6808f0692160c3c08c810f3a50c440486a1013e040c5278af5169e0af403e8f6082070624bca846912223e844c4815f2f3a040a1a4c1890159023e0d6846f08f62b9451c8ae31902160c3c0879d0e621cf42628737060e26041a48ad9011e2b4a1d7c2d91c5a0ec40f183ae88f702b460795cb0e2111be4048c8115b906b656f8b6f2e92172c52589ad135206b45b8431f817e001418f8b6d08f62b842378b7289735e54528447b95c2293423d8545165d11eea6085bf0036526c3938b5e863f02fc002801116da0f140e9831f104e320487c8a490dc20ddc646431f95c206240568a4d0a8a0c7c59740ad815a2922239c5bf2df2243c48885911f424c24b1f87c4869f1db4188410394a25fcc5ad40adafe62c0a002c0bf0022040c1a78005015906760ce858313461e74a1886890e621cdc925863504f20c0a219d7011ee110ae01184fb09890fce2c1877d0d2a1e5a181c6cb2d8a1674a1f936285af008c2f3914e833f15f42f8419d8b061df4b6140c793ba4c72056c3f3078a074405680c7033a16fc0cf9795072e28d457a93e7163d067e0ce8b2115ee0cdc5bb819f21d21e3c86190e32dce092c73f804b1ec5067e5908af7066e06242c182d7033e43a216bc50d0d3e59b49b08b6316b6134c87790c7220e371c8818b0d0d9e08fc3e090a7051e44120cfc5bf16422bdc19b8ce71666062423489111f4226240d1815f01864d8c2a48b0d0b324b0c1388433257906765b88b1b15e22dbc19b976a818f0f143468759018e16fc0ce97952a4626ec6858b30833b16fc350819d13862ddc1e28d0b042e0e24599825f267639a404a8468833b270c6738d0b1665031e2158b70815b0fcc1e281d1033e2b7c5728ae30b7e1e8c4c08acd06922b4c4c28d03015a0e4406387590eda1df4a0789dd12b64d6c2f885f30afa133c56b8acf0d3e39b42398742818f160c3d185bf159a340c0568391130a2b4c4c08ad1018e057c9b1854926ca16642cf85a125862b3c138836f05c650c4219952708664af4be48e2f1c11031e5698acd018e2b5c0ce90e8818f1e8c2df8ad30a1a1a7c9b0966d15b22b6c2698acf0be6431c883843d2206189c13889110eba1d84063823f0cca1c0485f88b505ae0c0a0cec7a30b7e02b41c8857d2ada243c48888f11f4206840ce859301862b3c1388dfd01e20424b008ada88e7088473041af89a2521a0cfc3f3078a0744346875915be2b9457183c526220e4499e8389130a342a002c0bf02060d3c1f98583078a00143c08c810f3a1a34a1881d10d2a1cf4219814b029a03c4061847b02be11cc0cf81af2baa21d20d7c18913ea06ba239cadf08e62b9223dc7810b065e74a59854888e7183c3da8ad28867148497b934a87e73abc4048c80869f0d3c05f83c503a20fcc413954d08662b8423794f516ed11bebca8b7488670f140e88adf078a) (ReplayFast.packedGroup 6 0x43e40e493a70a12167c8f88917075a29a452c81af14b5178e08e81190bc513e603e8ab2816702cc5e28673011e43e40e28bd3014213e2059c08f234602cc87c81b907b6394c5e940b3a346298c4e989d5011e40c408e81191f6a402c02380e70166009464846db9b9e45e2367c04714d519ce047867317ed1b1e0e390f88ce743e40e483bd23c2106c5e38bd5072a2ffa303d6e123ed17e62c286068bc73ed42e5d79b201513e65fd81af872a06ba047cee11dca023ca8485e30bf2172c287947928ee60142db880f0c4e468c27c8b8f17262e345ca8b9d173e063422f87a311ca0de2313ce7102121c6c4a0859d0ace2a1a30bd35117e917e6a8483d28bc7023c5c3980516f213e48d1459194862cd403e8aea89f3472c9938247045e08ec2c843ad824e048409483ac89e747dc11f915a811f3b8c77385e309e60f4c2e885f9100a161c9879477011e073427c813b0286050482b8115234640c47da900b23d6017c01f86170ce647847198c3122f1185e5c08b7f07de2e12279c5e30c2e189c5588ab91596350cbad8399156e0f5417884f28d5b2fac1f78be08c4f185c5e28627170d19ce5e58bbd07322f5a313ce7717f5185e40385e38c2e5d742f14617a1f2178c20d81d08a2b494c28a91f08bc7178c5fb460fa3f652fc8f545e397122f1c5f48bfd17fe35042e389532ab23e1a2e5c1cd21f116562e390248b2716542c98ca3199516566158c37072a30722c9c3970732326a2c8cfb522b628148bc43ada0620eb48054535abc619648c295f9014e47f40658523a526335a282c6c70f790da600285c90b9632ca182c5cb2ead06960b696d906d10686118911e832b2b44aa78ae2820756dcada817f065d03d607a8b07020603d40ca8b7116360c1459681a516dd065608180f5032a2dc41b9839d2c8e06244d78b1b060a2dbc2e585050b2203942c182712b660d9417195b70eb2503c4ad886f0342068c0af80c31a4e4eb402c89f8834b0e640d243d5a1b6472c1ea91c28a0b06a40e79470832b03d40ca41a59e823504c0a895305f2503a07ac103034a39cc9879477102a17440c481a9000a2c4404785f9039a2cec41a8b350a0a03d459b41a5820614d40d280050a462c2c57c859301ca01ecaa7857b25b5164e4118587031238dc51e879b0eb2503c4ad886f2afe2c04c1e8b088a47208c2c3859301ca05c42ca8b1f001e05941b98b310f36148c1cc8789211a1d4c1e886f51aaa0a34147924316b23f7c84b84832121165607288230b0e06242c8879b0eb2503c4a98d411d2a2c3a2c9c823031238dc2c98a4f1d2a2cc46a088672afe2d64c1e8b728b2738dc41185930b2a3a5452045958b26208c2c381890b2a1e6c3cf87590eda503c4ad886f2afe0e945938ec71d96544cc1e85e28b2b208c74a45359642040c0d28b0d16ee208c29a80e51afe003c3b188710b2914d629a8b748bc719c4427459586e62cca29ace3714a215fc41292c7272613dc5ad97d116c506960028b110b2a06242f181a9000a2d042e587a30c1e185c59d88350a3e553c3b1857b281e2cd44a9895b245623244378905166e069423c85348c2f001441b460f800a17d640f8b3e8b2b00145a145939a825bca2c8c76327464fb22c5c18f10f1023e40a8779011d156e3bc817089e7205494087c88703030c74043358a421ab210dc2e52841040e081821b060b001459e8b1b160e205c1c0830484371efc57f88150b0e086c1c0939b15a20c16b19800e843751dc40a85870bca00145888b4315aa344c52192331646060c182818b0f522cec0b8883527da147c2e28da510ce15d4a258aeb10e63d6c03e8b3509e213f459c8179166d040e0818b0702062c2c0028afd161a2b3c57c81c926064b6c27980e48207040c10d8195165a2dbc58d8adf066a287407243358756060c19783390666512c57885eb135626bc2c183350b42070c08896e52a722db219ac5830756060c1998221065e0ce4bd4944b0bd60cd4adb877d0eda49cc31a805d031e567413a92b91bee0f5c68f421b820606541b9945b16d906560028b3c8207040c0ca8823271a5fac3ac81cb039228e45698ae3129a032456c983d15c106560028ad5071200145918b411622065459d883513ad06561de85cb0f4e062c00296f3032a60f440f821b166e3b840bc8b38832b001459f41038762040c1b9882307b5040e0028ad50b0e0014bd693b52bfe060cc148b4116222d0c52180f11672040c59d954f1912153c479855a8207001459c8a4313364944208858b12a6503c3ac8103032a2cda2c5c0051672290c478855ba04e2cdcc1e8b3e801f003c072455782fa063cb9e45519f22045c81145458dd252ea298d5030539140e73086e3043308646fd44cd836e15d2260c66b0e0912e62628d7a890f18e453a43bb8f6e0eea23dc037143511ce2418c1088df1ee4bb24469826227121a2c3bd0689100601c8a1487cb18fcb7743e181ca2f421e7c0532f950f2e159872087931864a1243c3ac8e4d121dccf250fb10de61cc855a86cf0794bbf43498cca524218fc98b1fc6047474243078b9a15fc14e8297046f02d4ad74195819208da063c9dd2cf6031a081c5cd128e06540bf810285c304647a7423789aa121a0b5c16b046d040e2e6857f0a42179420095b70205086e088871b09ee56b20d7c3bd23c106b6ad395bf0531)) (q (ReplayFast.packedGroup 6 0x1bec1458e0905d20db22e5cb9902ba08f48ad45359f6a09e404c8267234600d47328b990973091c8e5426784f2028401a89d317ce275404c808f17ba099c09f8131008e47c46fa871309ce540c8f5842323ee1934395924b128212e40358d99051639841748d8289cf47c48fd874908fa139a28ac6572965099e7da8099014200d45ee82670a1710a421291f709cf5f248f54279806a2fda13bd031026643e2133c50323e1028601a8be70132023c8058267014202543858b9923f6468c5fb850d23e211fc8f595e523ee1d1c11f823322b645e493892c3055a0a1499f4267a01600d40508ba9013200d45f380bd23e20454133808e817b120423f91fb2f7e47aa050c035201602640478ba91f6a00cc08a871e806b026408a808f067e00d428792c723e20284b889585017a04f409991a31f6a40c402f827726da422c13c91852b66374c8fe82ad22f208c43a6856523ee1cac8fd427981320284ac280bd027a3ed401a8277234602d46cf80ed22b6014c11e9575156509de05080992b0a02f409980351bfe04f47da91a3011e5c442cf85a1116e161428792c71c7a037406b92971bd247acaba8455082e4a3c3758279249a0b7c6c940bd81320284ac28421006a143c8f892c7022a402c05e81370a2a40c427380a511f2212c06840bda0160264050803527ae143c08a808f067e3ed401980bd028e1c4415487450e8e09f432686fa817b1c8480540a1813202f47da84f1013200d4287900b01422e9404c80350a1e4b1c05e8fb5290a47ac805803f04ed02f604c80350a1e47c496380bd2016536c8f58425157909e628791f1084a00e408a833f05160a448c2915b047a1cfc5109031000e0184099961322f218148fe82ad2b6502f604c80350a1e02f201ac099006a2eac13c97112b0a142c2e6813d23e2402c28a8be884f300d404c8279201613c609e90f884f300d404c8115011e099c0508be8806b468c04c8115011e0cfc7da84f108421614b8895850a1660842cf85a10b9a47c45d5827902660374818805f04e24614ad9836d2a0a374c630889923fa422c42182ad006a177c0f84279a3e23ed404c8115011e402c01984f323f6172c29a82790529172e37997851c8d13ce2408be889e33ed4278900b013213cc281c14121f113ce96391f129b647ac2128bde89e31c845d54277822a1c7c04740bd81422afa04ccac5017a295c05e80eb2016140c8d183ad023247c487c90310bf617dc0328bab0a120264a5592ff23d65f845d340bd8a06468c047833f017a297c2788277274e14242e691f11c7a145480595fd008e1ab48188eff252e461453091eb2a0a12c423e928723fa47ec450872b052213cc16145158e1611fc8fd886323d509de05e85032346023c19f8515201657f40238dbd2062039c11282771c4e461228ac0bd14be140c0478267014113c605e8a6484cf09c4061871f052a00fcb0a91ea817b140c8d183ad23e202f428485cb23460eb48f880bd0a12140c04780c3023240c40328271230a0a6c14a80a70e5e012c8fe809b19ae0894127889922f2223497a40bda3460eb48f88503011e0cfc28a8443089a47ac8fb80bd201657f4023903101ce028c13b918504ce2264935888d068245e4278829122b608fc0ec44f1a3ee468c14b824f239609245cd40bd8a06468c1d691f10a2a110c8f5844d23ee18f427880230842023c19f8ee31dce030c08c8f1321f240c42fb806504e2461414d8295014e099c32c804b113209948e5882f2576092478c87b1017a47f228ac5030b96145425791a3075a47c4281808f01860464818806514f247f41389185052a029c66b804b113e026c48e8255243247da281d1a31f6a140c075900b0246295a281cfb52346023c390900b0a061c949d3850923e20eb452f87010d5b09dc14580e723f6014c35647259f6a1c84805872514c91cfe0f88a912a091c9628184212346023c7718ee7075a04748f890f9206213c42fb80b12b92039c8f582710026013c02881132116456c14b8193246608f495c86f3143219546fc4503a346023c19f873f0a0640c408e805f256609c453491852a0a02ac44e928710ae228407b82c5072e5d3a281c73f23461c9427b8023011e02c4073801300320144089915b04e23bbc1db823d052e1ee42818ab28e7f023c19f8515095e1cfc52f8a5d04e246143ad90310162572407391eb009e0fbc4ef8a488eb7017ca8280ab2e391cfe8d18725011e0cfc08e90310162572453c80e723d647f4028915b047a076443e928704e233dc8c24725a58e47c4a6d83ad23d6297c52e83ef14911c867da91a3011e048c019871f867e09c4388d185014e099c94980ca8e1b030c8fd829d0906183a385c481090647c4384c44323d51c061d895b28dd709c404740a1a58e02848f846c789021b1a370c2a920611b76052811701951b1e0928a5e8d5b11f48f540b3816647da339c6712825183e94891ea8bc740c449d91788393116c7da41afa3fa45e43558e188217108428940b3868245e2050c48108fe183a047c08f0ce602cc36390f90392468c36e80a10372478498b810b14d229641ca8a5a821743e40e491a30dba02840dc91e1262e042c1d691f10bee17eca25809f1f6a048c80595c901ce56bc8f580512562456c356823d171e0e545c640a1a062178c52c8a5b014206bc53446dda346) (q (ReplayFast.packedGroup 6 0x9e46cf918500a2102428191f1022a159481886b5055e45e403087e50586108445288a110864a1c04080031a791ad68f880350e8a2fa4269810917e1102601a85ed01ce028c0589031023a017c638889d250e215c45080f703520b141e28e5e84f33ed48d191fb22b600dc11e88eb110a236c42282790a06468c35a842104ef07c413b42799f6a47ec8d1915b047a23ac443890d110a211446d8037006a17b40758297016a039c02991eb080247c413c91fd081247dcb70876503e21a4a204c7330812146c818842103e109e67da823d11d621fc451887d25a209e237cd1a318d6461235bc28b230a57948f586b723fa1cac38082670842579437c91ea8d6f1adc21087010df355944cf887f09c220b235bc04709120894113809b00d245e2244d56510fa4b449439715112e45e481882531bcd03a68ad91a3008e1b3406185ed099e04fc40c91f7047e1adc74180e9230a028c41b91fd0e5e52d428d86f91eea108424446b78bda04fc40c91f7047e133c36680c30516461441b91fd0e5e564428d90310842110c0558489a3d6559450c899f10fa16e46209287122209ac47386b7091120de40c91f70c7e08fc41b842108863c648f5892910fe559241bc81923ee08fc28997bf095e47ac90c95672ac9206639c97f0902b3ed48f596e11015203e39794b4901700e431e880783e2564c78c4805847a288402f82769007456c7da805f234608f48f596e114411bde8ad91a30c9a1ce41e786f7296a47ac35f91fd0c96461462d8db28ff3108411e80370e561a8c8fe8ae705164614b0982c3000e58ea392c87d000e0a2c94387248fe318fc11e8037110a221c422890d03e23c6481887b323f91f168ad863f1f6a468c11e851b0e5e47f428a91eb2dc23c64494887f03b111868ad91a3079e47ac32585ed0e72146c21084cf047a00dc36680c32c4228644cf887d110a16e462092d1250e211448881f111ce40c424487b308c247f466b8f070f8a46123edc225008e04fca6a91850fb647dc3f7c24923951f6e357813f089a1fb428d85131bce01a439984af206245e48fe8c71303e13022fbd1fb0bda06bc8f8804729aa461435785f708421f6c8fb87490c721f5c53e824f22f11f6e8f891fb2bca09548f58a7d08fa1d1453b84db0e36319a2fbc5ed035e47c4133874909ce095462e84e314ed06be8d1804723f604fcb0a91eb0c8653548c281af084211343ed91f7206231c492b8899250e45e441788a11e320b048fe82ad1ca506be09f91fb0a36144c25785f7206254d412a87ed0e6601a40d747ed808e04fc512426784ce1f9e2708ccc8fcb4a4428591eb0072581c20047e192ba2a9a3edd1fb23ee18e402880b1026a03a414191850d5e1f5c8bc82af23fa1d0478c86650a2e249c25797c28faf199c340890d11251f26783965f09811f16150917884f33c1c8bc82790f83047416146b5a34647ec8f8850b080207c48f590312f9243e48fb8749026628ca33ec2c3114a2284417928704d6182c3088680883300cc93c88450832032a23cc0330dba4ccc0f843f7908a032c0038080868746140538343206204e43d991fd0cca335c44c882f0cf90d0e31e80a70f0611e42dd803f1dc23b9463e884d1092223493a928706820fdc1358cd72a0a45e462086b523fa243c15688c9068647823ded1a3201647c43dcc47f024e00fc3d680d50c1618f442491f7250e46dcb0191848eeb1084385864308e61d6c46d87ad0f06046449b91f1014e40c43ba91848133029404c47b7a3fa1b848c247b587ca08fc442888724f2243463e8f19206247f409c87b38e5e56423d6c03f024e11fca8a80d48133046c04c4783807e5dcc1fa4775889a0aa48fb848723f91d86125882f10863c6404081f123fa1d7e03086938d2640c23aec4211f6a048c3ad91fb0cb2078401f83ed23e2115423f80d5109a212493a928707ea182c32391ff2c06461435f95e3050a1bec34586a313fe51d483a475b807e120c239927701a91d3680591a3024600fc8ad823d03b2288444280071a211cfe15491fc8e4b335c8c240cd824a11fc0664721814a0d040318e0c8e3f04e404d4605807e02f4302884d109249d4943871f23ee18f421183f48e3f1cac8db91fd0e2746140538cd68e23456c0ec87018476472a375c5df0a351ab6053803f024e181404c884923ee4a1c2e5869799ae47f22fdd00b007e468c01a85ed22b617ec442927918fa40c430295f723e1181609380bd01a917ee0ec83e5044a089c8fb91790c9a4e5a0cdd1fb0c86468c01f80350bda144c2fb903118fa214441e819b0e3647f22fbc04b00ca570412a809a8bbf050c87c45cb8cda0954a094535a3e200cc09180350bda190c24180d5109a2124428927510a620f4b6a819b23ee47f43998511095e12fc818805f014a03e220cc0071a350db61cb91e085d3092c091961b230a00cc213863d1e32381c4969179108a5bec13cc2a12061099e7218aa68133108c04c40a181aa49ec53a409988fe18f4066408f8c72120cbb84035811e026401a89d517ce274c05091a304f2099c1748095011602440988b9904ca0db40ae915b047e47dc34b872b13d90db628691f123f654ac23e95e523d50ba613c809904ce14348d180a1006a274c4ea808f1f6a14d42e586a32aea1d1c536865700a6264435c8417083218d492582650ee2) (ReplayFast.packedGroup 6 0x2dc2ef80e701d21964204880f23fa468c05b804b040e093c8bc827723ee08941fb900b006a17b428984af082e586c390918520625c0c1528e5314b5105e05b80e90096039c1fb900b23460464a519030881302dc01a85ed0dd6039c05b80e907ee402c1429185014e58548f5803f04ee47dc01a85ed0e5e47f466b889d113e49e448e840924320454257851287ef0a4409f80ea84ef03a48d180b701ce46dc54095e5230a0a448f5900b04ee47c43de84210c0a1ab213bc0e701d202dc5408291201657948f5803f006a17b440c844d022a0fda074d1a3016e039c8ad80e923e209dc805803d082e47acaf297bf23ee10841f2823f2c3a221444391fd24f2243463e87650d25105e8ad803d075a11fc06a8347909a49ac3884277a34603a48f883ad22b602dc07380352bfa011c818827723ee18fc11f82e908420d1c07580ed012a11b424243478516461405582c3114a22844179287068e1a02174d1f123ee02dc07380352f7e47ac2118bd917be55244f34277816e03a48f8915b2346039c01a84f10d6e03aa074d15b234602dc07380350bda03a4805803d04ee108422691f70c7e1ed213bd15b006a02dc07380e9201600f48d185ed2f7e47ac38885fb110a21fc39c872f24f2228c8fb91fd18fa08fc8188139106e46141528e53058102de7da91a304ee02dc80582e923e210648fb824b082e108409185ee88330ba48f891a308323ed413b80b72016105c3ae8bab2ce247aa20ccfb504ee02dc80582e923e2105c8d181230066039c32c81e1050a10243ae9185109247ac053928707ce490c66b91fd0e5619b4afc87710dd9105e94891eb08fe10945ec42e99f6a468c05b900b024600cc13b82e90842105c8fb824b0c1e1062230c1fb211510667da91a304ee02dc805803302460ba420b91f70496108452b81230066039c01a85ed050a102423c9185109240c405392870f661a5a20bd00b01ce19640f087392bc6461405380cb10924a1cb018cd70d5247f43368a6509ea1fcc1df872885d33ed48d180b72016048c01980e704ee196494891eb07ee47dcb70863d0ec22134204880f05d247f2204c2850196029c8c243f7a016039c01a85ed0e72578c2889185014e032c424928719ae47f434184bf044a09442f140b784ee468c7da80e71b3e0a44028955f02ba4614aee947f206202dc1fb91f1081211544c89243082e106435c86bb0e8e4e8476744198cb207843b986fa88134d6412891fd22f21acc25887c887ef09dc07382910a0603aa05bc27701ce0a4402880ed016e03ac7da80350a0647c42858bd913ce39c45ef4277a3463ed48ad823d08c20454204842107ee47c413b900b0e9a10648f588852c2e1454b1542779f6a11842048277234512165c984d3172909de210915b047a00dc24291eb04ee58840f585158c9247fc0fd853484ef22144228276890b045440243f7884204548d1915b047a00dc242900b0e9a47ac22091f70c7e0f943b08885109a0fda242d1a322b608f401b8135206207c4420887f090a11ec8fb4485a346456c11e83cf03b247aa204c461022a3ed48d1915b047a10248f88485201614548fb842907ca10644424515a01604548d1915b047a14542f7c419114e0b0a28ac23d006a13745c986a117d1121620491f11f6a00d42858bd913ce2f7caa4840923e23ed42858bdf2346456c230811501ce1cac8fe80e70a2a47ac11e8ba303b21c94510440988c23ed48d1915b006e039c01a85ed090a402c2f791f708120f922f7c0350bda039c230848520163ed48d1915b047a00dc326840903b207ac8f5943d0a6b422c17d91ca890b04547da8515026a40c4242880323ed121602f851523d6468c8ad823d0e721bdc288828b095e07648c2887d015627ea230cfb52346456c11e80e7006a17b4230900b0246295c52a848508421d348f5853523e210644428a6507ca1a8c8fb45358842110435a4485806a297c2dd80e70d9a17b452e84dd0afa47c42f7851b12221ce437388e7261247dc5338427090911868ad91a31f6a039c01a8535084211848f883ad14be134c5308a65082a1fe47054461a2b6468c2f684610d6b47dc3f8847a8a6b468c7da80e7006a14d48f883ad0a16297229acfb50bda11843e291f689e7120c8f5819b88824a42073c0e7201647ec01a91a30a6a47c424084f30e8a1d240cd95e523d6190c3d684d70e362f8a0cdc0e7201647ec8d1853523e212045d2829d09e61d243298745033604547da814700660abc06a9179109a08c493a8b93080207dc351840b23d514d60cd85350bbe3ed22fbc7330b9514d6267819b022a039c80591fb234617dc29a84210eb647ac22091f70496183e13c8479206114d6073900b23f614d430745f7a01600cc8fd91a322b608f4bb18409910a49e436e903104f304ec87c419ba346039c80591fb033647c41d6848114bd066e13c8fb52346039c80591fb006a17b4204829d2c2a47ac3ba819b0a35102613c8fb501ce402c8fd91a3006a17b452b8ba50232120c385903123d6146c28995e52b8109e6073900b23f6468c01981230d8e297c52b91f109061c3414d91eb084211048fb86390496381c532917905461d02073c27909e209e4afe8047234647ec01a85ed01d6039c05a80b7052e17dc3ed91f1075a297c53284d328e6298213cd1a31f6a12e48fd91a31f6a)))) (q (q (ReplayFast.packedGroup 6 0x199c075918505060a9c0b34417809601a4127809687ef47ec8fb91a323fa105c8bc8233090e0fdc4984417827e012c8fd91a300d20f9e127809b08421fbc1a4436d808a078404180350ca62a041b6829b082e19b420486c5094e0f9caf8863508db1db4463441786da0114041970104aa194c02580351dc63b9c8fe84170e8a129caf884490d4e0f24af9979c882f468c1b6900b0106011412a8653009600d4226841722f219ac20c903102320eb42ed441980ca1c7a20bc44d00d219c404d85070d4d0db604180451502095402591a3006a03841089179075a47ec8d18083008a0db420491f11502012c12a803501c208448bc8471062a29ac8184409889a17da1b6d1a3008a020c54082830096095401a80e1042245e41b6874517360eb611791ca86db020c4e687ec8687049c01e938707c90cf681882a9230a03ae3578829112501168fd91a3008a47c401a915b0c8a11c40759179044e083c8fe831520620aa48c286af0da624c449a928724d634f4001898e862b04842ed82c3187a5822107c2270c8a29d4498893525a249ac6378001131d03ae8fd915b0c8a00d423880eb041b0abc1519031230a1abc92e8c7081d701143a280e705420a5c5d540e7a3fa47c401a90312d0e12c45f84045a3f6468c8ad803508e20114805829d01ce45e407591f7047e587c35586af23fa0a8c8c240e7807a468c322803508e2089c4c7887d110a221c9439279107a334407340eb8106456c8d182530e022b9a073cc7d14ea1eda022d1fb2346456c3228083006a11c424a91eb008a039c8fb823f131e221c41e890d1055039e8ad804523f6468c32280b722f2089c4c7887d110e4b44943883d14ea47f407391851a7a001c60140e785523c0c81840b780d2094c3f64083810602dc7da91a3006a11c407391f1025203ac805803301aa2134424888d10864a1c106820f23ee092c2148d1b08f21d7a107c035016e020c8d18fb501ce03ac805803308e247c409480d5109a22344249287041a083c8c296030c220c548bc80610462085218ac72b0cda1ae432c81e1055e094434182e9a46a09de15687f2841f020c01a80b723463ed407380eb201600cc23891f102520354426888d10924a1c106872b10a60a141548a112062051c15187bf00be02948bc8aff04622a3423c84d701f108368058fb5234647f478391790e2647f48d18fb523e204a414282a12062051cb4384b1151103ae7da80e723e204a401a8471093e0a440ae91eb084a03ac22a8ba281d700e4112825122f20184040883f10824b4446a83f50c120852073c03508e2124c24d91eb201600e409180d5109a21244469275250e5b548fb80e722f201841188f0723fa03ac8c296030c220852073c49b2016124c8f581e108e219c4128833d084213a41fa80230c16191cb0191ff230a1afc9a19074810702dc7da91a3006a11c48fd80e7201600cc09180d5109a212442888af111a210c943883d19a2461410684a70cbe0164041900b006600d4238812301aa214441e8849109a22349438cd1230a582415191790462312c3704083a3f6468c8fe874514ea3c1c243860d0c8245e48fb91ff0ce209447be8e7f061a1a9c8e5908b05da46e421082472506020a106c47101d247f4075c2a92062017c15191790462083a074ca751e0e121c321864122f247dc8f591ff04a201642208e7f0f02535a073d1fb01ce03a45d587450e9202dc7da80eb234503a68d18fb501ce47c409491fb016e00d4070828314ca46143a280e92062017c63880ab0aca2274943823110ae228438c917901ee0b1453482ad06d903a615880e881cf47ec05b8fb5234600d4238849523d6190c073820d23ee092cb7083152da908368d191fb017a47f4075c65319fe5484112825122f20184075918502ce0ac4818885918e1059e8d18e5307b62bf2075c0b50d8a09fc153953f1ca62bf2073c035092a47ac32180b71f6a11c414191850d5e039c8fb88d72da9039e05b8283230a00d407091a31f6a02f48fe849523d600e407384b9016e3ed452a825122f2018407482b1206224ecb1b40e9a346394c1ed8a5a81cf468c7da811d20620abc8bc86af04620184321803508e2083c44588ed0da502f624a91eb0072190c02881e108e229d4498893525a24a1c93a8f0707ea5b548bc842123ee19c412886531c5633fc35380db050613b48c2802318e240c448c806f055600bc16d88d0816f3ed48d1803508e2456c01b823d016e02f4805812301aa49e44538166817b468c8ad823d08e2126c24f91f1132a47aa05bc03508e2468c8fd915b0c8a3ed401b823d131e221c41e8a7523fa21f494392d1017a40c402f8c71016e461205ed15b23463ed411e8037131e21f496882af041a45e205bc2a3041e45e201ac0b701ce00d48d180e90cb2012c13b834323e20eb405e80eb040e025452f8a6509a61d1c38d8a6081d703a4075834301ce02f4210900b234609dc8fb91f1075a0a148c280a70fde19f205ec0eb20160d0c8f8827723ee03a405b9291017a47ac2118bd881d70d0c13b80e9016e039c148815d05d20254075434384ee47dc05b80e90096039c32c961523d618f420484210686203c10391fd044a093c332868122f2249c1fbd2d125e90d0e2048421016e03a4b0a91eb01ce0fdc805827723ee18f426791a3006a17b414283428813) (q (ReplayFast.packedGroup 6 0x7646258fb523d6582423895e4840f081c19e44f5827a563a273d2d91e0d131649d92e6883302d4141955484ff09fc8ce412f885204ba1d6c4210a3506be8bc81af234600041d680052a12315a200c11d2c6107260b391fc835f468c8fd840123ee1d243a086670c7208cc964867f2062249c96892870392131415481af230a33448054401a34647ec00080050d3e0eb457384011f6a106439991f109ce402c14d8481062a1b82273d1f1234647ec6f39031062a11c427344018d3e0eb40b391fd0e6647c409482c9114a228c935888d24ea23b4475840122b647ac94884712c1233f20d7c3f7035d13168d18233000200145738297055240c41a0d2af068110668d18ae7000200143a291fd089a5cec81884191bce012c14e44c1809639fa22dd2af08b512fe09e90f2841b018410644a1809610242268519013610644084491a5861e1c92144898b0616249464479800a2b1a211c5a129b10f9e62b8005173508ae32988d8845308a4bec916e845308a41159079229108a67bc82291f3d0db6a4c978a86bf0d7c8f284291f550d7e21184251f5d0936126913705e24152126c2ef05f641c2121c24322aa3de4126914884870d7c12082431f5d0d7e8e282451f3d0d1e333863f0cfe567cb0b43438a4227da047c0a5022e023a19ec5511ff109fe08f9022801b09fc00642e98bd65e9a168c2dd066109fe0948123200d02860508fad02423d2a132d2c106610356028805909550346068800301a901b6089806d2549094ea169622841b00cc040400b801634d2006cf3f024e0032103c2071e7e04647a54207823a048c7e8406d80da044a0edcedd1d9214b46c64167a55e3c1a0aec421081503ee213880a8147108421297c923cd0286094811d2059020e0a090f2808b22c43e0403580be047c07c4001a34602848f8816723ee03ec0518045010600d423880012016049c0ae9185014e034493c88a70fde0b0a0aec65900960a1415482072062093c36d400188e2127c0ae91eb044a093c31e842322f2199c340892712524b4446a821500020fd20b3c0fb014602848f880450106468c540825505221a0c805842108921ee48f540fba2b6468c0b391f7047e02848f88045006a11c407d4167a2b6468c01a8083008a028c0ed9179044e02848f8847102ce4614106900b007a049c06a884d109249ac943920f0c16580a106d1a303b645e41138471093e011c8f581d9133e21f4210893b206204c4a5141db8e5619b432686b903c6094c34182af05d1059e05180a123e201148d1803508e2059c805803d024e0354426926b111a0aa481882a322f2089c30f41679dc63b9c24884a124ca0a2c1af8166814702848f891a323fa0114041803508e2028c10691f704ca461435981db093e05748f58225049e108c31e87d722f1099605091fd014608343a38045050a2eaa106c0a123e2011404191a3006a11c48db8a81230a0a440edc6b32016580c09380a707ce2272051c0a123e201148d1803508e2456c05191f7047e03ee1a1900b093e31148f540a3a2b602848f891a323fa028c818812101f65c9c8bc40fb814247c48d1915b014640c409080450c9a47f407d87010df103ee041806903c647f48d19031014247c42588121098a011401a8471053e47840ed900b014a0344424927910a6242c45380fb0e0e0e5c16241db808e499413289ec814702848f891a323fa0114041803508e2028c8bc8227041a402c24f81db23d646144cf84210911083601e812705a203520edc28b054a059a051c0a1098a47f4041803508e23b8c77382a1230a028c805803d0419028e12981e3008e02c46f392c1087e113c2ba40a1808a028432c8083006a126c805849323d600fc8d18471014647f439786b9081247dc31e81db230a029c0698783109a2124210888d250e09ac308827f22f208cc944427f80960784034824f0cea026c15684ef0fe5076e04180a1014647f420491f7008a196402580350936402c24991eb007e468c14282a9040e40c41278c7d03b645e2051c04501421964041804b006a126c805849323d600fc24b848d234611c47718ee7041a461435f8285040e08940b3835f04fe0a9405190310232583a106c0a70a46034a050c045006a124c8f591a3068e02848fe8045006a126c805849323d600fc8d1847118fa034c81880a70691028602280350936456c805849323d600fc8d184710e2221f444292d124f231f40699031000e029c8c282a122f2089c6374045a34600d423891fb06da47dc31c847923e201148058127014247f410691790466199c6e7833c814318e424380a1126e000c1f3d27901a1011623c91f123f60db48fb8639234600d42388045041a45e41198667062a0cf21a4c2a92309083610691fa81cf11a48184045a3f647f4355847906da1d248f891a323ee020c022803508e2039c2438131126220f448588a907ce45e411984c10692136416143e780ca47f4025847107cd11e68fd836d23ee18e48d18045010600d423883f7201611e425f91fd140a45e4119866701d64614154903109e304646e744bfa3f600d4041804506da0fdc8058479234647dc2388487126224dc9689279097e45e411992f4897f012c01a847100d2093c20c809b2062045405280d088f3020c8d187750e110fde8fd91f708e20fdc09f8639234611c420b91790466) (ReplayFast.packedGroup 6 0x7bc2c385ae88eb2fcc0028cbc88e733240028bfc80230efc00841ef8b9e10049158587307a13ac30181ef07a210040118629158e17b407a845b86fa2c220f7c4010b9e161c30185ff039a07bc22d446994061de41a187a10f5e19bc3cb44618bda03d222dc45b0bda03d4c1e8ac688b710042c385cf0c06073413cc5870802060c13c879a888b0df407a44099c0a50d41324401903e1002075c76301d63e1a200c479104617d21edc00515610ee61bb8ab486f3001430b8bc086db309c0028b8486bf2a540028a58869329bc0028a52868330840028b7e857f2a5c0028a5c84f30c2498542459ec24324122909c84ef30144a18c3e842b3d8c73e8fe4821b567408641eb800a2b2a0e4d30906f104962e088e081d7505c6f240e99b5e3e1a073c121024e3cd205ec1251f9d00068d18fb5097202f4a848001000a315a05ed1a32a123ed405e80e701d204540918129201647c487c849b03a6044428b40e981d603a48f891f72a1200040028fb508520db465540eb81ce0894075825123960a848ad91a32a123ed400080052f02343c01b80bd03b207ac50791eb05f647fc24f846081d703a48f880e7044a468ca848fb5000200148bc835f23fa2bf41a480610002001405e82bf042a229445086090c2249ac9438db32c06456c148900a81d3039ca848001000a09e454f40e7a34654247da8001000a02f4818811d01ce47dc07491f10852331c54f8cab028e115424f89911962105472a40e981ce47dc8d18fb52062047402f82252a12000400280bd01d247f440a8665198e0b1c24988a5114249ac943885312160f6c8c286b3015609bc381940701ed03a60758fb520620a8c33a80bd0d72468c08e805f044a03a432c83b9095e09dc39440eb81ce47dc8d18fb52062047402f8225000200148bc86670429039e11280e7042e468c81891fd1f6a047402f8001000a45e4335821481cf3ed4818822501ce45e412882a301d3456c8d1811d000200148c29631057e182c07540e78cda02f435c864d23463ed4818811d00be089407381c906820794204863501d2282a1a0c3412345039e8d1866d017a1ae43268fb5023a017c11295090002001420081e50812282c9ac85d70936124c07380230d6225c2204c001000a02f41458285042a0afc805915b0c125a444524401a34608941a043f7850a49c21edc0bd2bc611ec8ad43b9a34600040029185015603e442992e6842b4b6410a435f8252139a1a0c001000a13148c2421186be084219ec7e115550b260b492ce81db03b426e84d3194d09de33a81e30e4e09da13fccd319aa336c2688cdc842347b47d6842723c5083e2c1876d0f2d05f60be970e83930fa41f5852a8017002c737400d801a3e447fc8125233906be2128a1881db32a42688cb881d31dac1dc40e79f76522205ec0e7042e02f4073829f01ce02f407683db054606bc141900b000200148fd91a323fa03a462b82a1053e09c48188119058a2294451927511da07248fb824b090e3ed4238870b0e1907268f08ee71dc619c432986a70ffa10842c98473030611148f541af8002001457e40e9a3f6468c8fe8001000a1d043a282a120622bf4141900b02320b1445288a3111a23b43b48fb501d211c427940ed81da085c07340eda2b647ec05e80e701da2b9c14e80c3035e31ec00085bf23462b9c32282a323fa1aac0028ee11dca0b0463f8271114a228c623926b11da062c3d3898d129a5ca453a886708ea10f20d7d1fb234619141518001000a06ba076c0ed22b506be3a0874505420f3c05b903123d63ed408e889081db1c048d140eb914a49ac6d940bdaa12039c10b9185000200148fd80e701da468c57e829b017a0abc8188c71250e228416082c5023a04847da91f108120fdc3ed40bd81da00040028afd053646148e580510002001457e91a31dce3b8c07381e3017a285c62b8249048e47dc7da86710ca61a9c0348211087e38240bf80ea817b47f402891a323f6039c3a08745016e3ed412380bd0aca140cae3903081db0004002829715f90286050827f1f2103ae32991c881cf06bc8bc820f01ce03b48d1900b01d60004002822502cf018c95692f281db468c000800522f2089407691f702ce40c412c841902620aa40e48fb482cf0004002834081db47ec8d1833d01d75c0c81840e7a346000400291fb035e08948c286af01ce402c41c960281cf46148d18001000a45e48fd81af044a039c8fb86670c7210041a080eb1f6a17f481840e781ce0a5c8bc91a3041e000400281af044a09547da83db0592059c81882b123f9039e8d18001000a45e40d7822501da47dc200834101ce3ed2076d185234645e48fd81af0d5e0004002822505820cf445288a1114640c4935888d250e23b423480b104d63ed400388eb042a456cb04805108e203b2107d179035e089410791f70cce468c0008005180d10068d18001000a116a164d1a3000200148fd91850d5e1002107d1a3035e00040029179044a083c8058afd053a09547da8061024600cc16488a5108601fa107d179044a083c12a8fb500c2468c0008005255a0b02107d1fb22f2468c19e903100020014112915b15fa0a5c2858fb52bfa11c4154820f23f9142e000800502ce1cfa19ec001000a0894031833d22b609547da811d255a0b1a19ec001000a191416088a5114649ac44688ed2c42))) (q (ReplayFast.packedGroup 6 0xd1c3ac815f0701058e0b1880d06750e06165831c868f062c4c687a70f8e0e041a6422d845a0d1a066c425019913ce0748e4889d7008471844e781d203d207dc24b01f513160748f72897303a4787448781d25a6a1b6c0e506d9118e09886ce88b703a499f432181d20c8218ec0e906390c8e0748322863703a418d431981d20c621c6c0e907190e3e074838e870b03a41c2438981d20e22218c0e91a6d108e07492a2856703a462c40c78566031a1edc8131ac90f66bc389c88607186c18143cd9c0a38ea1dcc2ed0d350ebe044944e870702fc33441bf804206fa096c0e9025908e611c8e0686ff18c46c4437d84664b221bbc0e903fe0c8c027829482c7414c0b18a4d16ea2dcc3d183ab0b7e060caa88b2f03165fcc5ab83770be6243c4888b09117e3e84984898d1f8640921bbc4e309b62d342318b5e86e3317c14e41c581d20c4c733815f1d35058e1d581c502c50cee074905082c70f64074c0e906760e0c0b1434b9a822ac219dc0e906fe0e0c57e4309872e116a074c309000a03a4564430981d2121c5a041618dd20384283842281d30584074817882c300140748021167a00841be8b0681d3058400283b901d205840d3c005157105860b0837706e22bf20b0c0e9075e2c8a074c16101d207ac0b0834b01d303a42de952307b616f424380e92a462b52074c0e902c207ac0d340e98f4e16f41e681a7072a07a4176800512ee25ec98885bd08f640943208d01004227cc55e857d2ada4c9448789130aba1e2c3c6932311c61fa435580e9120e137445c89290676077c1238430834f0f3424384b9157626744cd8183077a38ec19781ff061250c40d344b9a8a2121e24383d706fa0f14c0844af90423202243cd51079911ee4a98cf912b511866148005170d11762d093b088b7232c51a92552646163c2c68d3e87ff001456443dfa80e2b8a1e6c45b077f11e459f43af86fa2bea1b7ce0505ae1b921a5c34b06fa2c321a5c16116850c4eb82956c82f700140bcc02115890586ba4816082c7001455a416188f20dba057c18b0f4e177418996cb1cce243c4888e6924aa22fc0bc816302c254041a5921d015e5c840bd93e886df0dbc1d4880d19020df403d83de86f316f47e241ef877e5e1c0f7436fae922cfa0f7c699244207ba13cc5830f2d021e3c0943a80230044043802283df0ffc3b794948363008459641a783161e9c2df81a7121e244445f8fa126122634a0c8b290f8d069eab6857d166905e628f85c311c9032627184e11949008620d8020810f1c9c97540218bda05e407a802103de021c1be80c92da6323a064c08714a210040bc81ef0042069c072827903620fbc21080c9075d09e60bc85ed01ea008413c81ef88ba05e20d8c08703de2d6a0bccacb010f17b404380f5079a0dbc01081ef08020df40bc81b101ca0de4abe92da88bb17b407a837980420f141bc43cd879a021a222cea111d10ebe20081a7004207bc1be81b12ffd09e61be92da810f100401097eb010e00840e58a36810f100401097eb158e00841b78abd010e2ac40f78abf075e2b04200945704f10ebe9b888f710f634cc55a8373157109e601083af156e07bc55f836f157a09e407580e4875f00841be8ab486df0ebc1b78401004220ec2f6844514790ebe1b78401004220ec51b436f86de117420083af0bf2507c23097d116bd1186a0f808715c111761b783cd804207bc2f680f506fa2c021d7c02106de0f142f680f506f30df40bc807a86df507c5634279804235e456441c9956601f455e40879836008601080872efa11820bcc78102f20722043c021000a2d0c01085ed010e03d20f9d391297e1d220e4c7810b0e07bc20085cd288214743cc417988024b1c6ad84410f31021e2c384010f361d6464085e103de00841b4800504f2021c5a08ad516762cdc3d181890a3e3e1c4a9895b02f223244828b3908ba37948d38b34810f001459f81cd0b0e1e6c3ac879f0cf632040029327190a2cec59a8b37010e2ce2010c1c90042344c2c384010ba22a1c56341c995962aec23c840106de07cc2c38a870b6e1e6c3ac8ac915622ae40e48f8686df2b1c2c3840100420de41c781ef03e62afc5438a830b3e16841b78abd15922b0c0758ab686df143c2c384010d3e38f4a9587972ab60a241d8836e86f310040f984790b0e1e6c3b7877f150e5fa42d0897d075d07cebd98020824b15ec09240df82be4f1441a4021958e28dc06f8487261e07341bc977d03e60e14c0284f900410de69eb8abc80431b9ca3b84f727ae17442c381ef080217940c198050042027c3bb876b0ef253dc68e8fbd095e5b941f789a1139e0ef46fd41f38f7e0dec57f40df958e28dc06f8aba836353dc9c8879881bf037c64281cd080203ce2c3820a81bf2b2c2438ac90b8e1314a0f8ab501e60e24558839706f207cc3ac8f8725c2254c2b092550fd6037c0d84379872e2af423d8bed176603ae2e380ea81e7139c2c3840109720ddc558839709d603cc1bc82bd29922e52079c5c701e615542af8bc3119623a41f78213280a0f32275cbdb0aaa2efa273c4df09aa2f6a262c487080213142848401157a512c559809f057a151a262c587158213548d282bd29922aca25cc58708021e04bf497fa85c30b847a244af9f7a3d142418fc8890f07bc55f447b88264dc49f788f50ac22594a3341ef8802) (q (ReplayFast.packedGroup 6 0x916122832f1eba092c854422780ae06420d0c22705a645ac0d0422785a63dfc1138f8a85a73e5c8b591328053124c722401d8052007400a802505a50cbe122823f047a3daa189c373073e51c4138885f039e56cc1b285832b6e1db43be878f06263a9c09b92ec862709c4ad98d1f00ba4eb4070813319dd0b4eb23836a83bb5bb40ee82d284df03fc06b82731bf9067e03e81a3033e2cc40cf8b3304de067c189426f965e067e1379407033e2dda137c3cb033f09bc0cf94070f4e062c03e85830b7e177419788212a721e6c3ac9453129a399c4ad854d0afa4d6c2cb8ccf08ee17ca197d40716e909be0cf8375104201f42c1800f2a721e6c3ac945312b64d6c56c826f15ad0c160c485bf0f465a2c182837912a6256c2a9925526b65ad40d542d7a13e0bc4850419f833e01f40d1d6731a31067e0d182d7033e501c598940706271e8c410807d0b0654e43cd8b250eb215f41bc419f801e2b4c1e5807d1042160c00785bf2a721e6c3ac945312b64d6c0cf8ad68347068c16bcb3316ee01f425a8b510afa0c4c2178e6683fb280c2c187812f3a05ac0438e9d26c205a446c838283470dd4a038b2e8207160c0814195853a0a6c10081fc825b3984074820103fe277431a838304ea37ec14d821f275102a61d483dc80fb04b40728d851ce601f41d180e5025a48544888fa1015206546958988832b485448893091f4206242df8b1f15f20dcc0d196ab204904b609688172a6601f2096c07d074602a40728579001e06540078d2b1832566c61c40bf8096012419140a98b7e03942bc921512221a1c054807d015f0e7ca2295cb08b608841519525054209f405f93428153079c0f0812c80fb0f6407282d700fa0e2c40d80a901ca01f41c583d903122184587407d815e0b5c36482d7103602bc19780e50af2501c1a68d2b00f902be16b8e5905ae0cbc072881b05da121c1c88579280e2ddc4de89c1015d0cbe16b80e507b2208468a838510360cba1ecc2d7074303a4a9d42d78742346416b43cb801e2b8a1d0c2d7101a03a4bae433b85fa40da16bc33b05ae03941c58d85161d0e2e0078ad286770b5c072833b280e0d34590433b81ca0cec1c2c00f069a30621bac00f15c10cee0728e73065f15e4007819485af39cc0728b2f065e15e419d921505ae2c3219dc579001e501c90a8acf05af243c48888bf1f424c2416b433580f63972197cb77001e0f7a16bc0e90b7e0cec189416582ca51b2137c4dd2b75086e26d8cba8327079c0f0831a82c7103c14e4151a1ba4362007c1510bda13e4007852e82a317b427c800f03ae4c6c0c1826f032600142f5899b133a290c5a18b2303160d34bf98b3b166e160c0a88b411026086c50f4151801e00140c985ed09f20d3459d8a4303165fcc59b85d303ae058c0a884b507222cd4ace838a84df00140078b3e843711a41c24193801e144a0c3c6af24ba09ba03ec3131931003e007819300fa0b3498d894b276901f603e8375001d01f600783a1032617ac0c193b501e2086cbc38333065e0f2c0c389bb00fa160c1a1833508222d64b6f890f11e2409c16b407d865e0f2c0c3800f0742060c199816301ca05c42bc8165129e1d645b988212a7251bc6b583d9140a2bd403e8f5a85af57fc5b04187801e0e840c183330bd6247c07285210b06061c2f5800f0436060c16b858307425e1c0c98333066a13e4ae793df12224c245ba8b57281e602428a861c87970cbc00783a103060ccc27c85eb149e29443d1848b01ca14842c18a4d030f54e40c3432f801e0e840b18af906e65a6c58e400f801e058c4d340c583060e9c29085eb0b060cbca9c84050665003e062800f03060e9c29081630bd6160c19783330a362cba062c00f2c66062c06297f3001e160c29081630bd60e9c0c1832f06660f2c28dc8212a72101620288c687972dcc5ab85d3096a56dc3318b4c818b003c2c185210a5213e42f58a4f14a225bc4b681510722060c4e38333018a2084a9c83f308da5424b728635071a044413a83ca818b13e4526400f818a03940b2857902c605c428d8b332a9e2cc440b904d1af2003a28dc0c5069b059467a40c583060e9c0b180c501ca1484587818b09f228fc2f585832c660cbc1998b1f2fe62c542e984b5080a56da062c163074e216c0b18b2103060e9c27c8163147e2c7458785bf0af217c44888fa115f24c2448788bf0f52147c0c585dd065e4ecc1658b1f0f4a399c4c68a27204a0d3432080c50dad14561f692e489f313e4bd4800502c6006c43293548a2700140b18b108a1704141db82b88a071a7ca9544f983065ea42f68eb1000a5ea40b18b1109f217b4591850310f216c47388b39000a16fc06f93571f422444af79215166a2cec3bc942a8a070014bd48b4316461ea40b18b11030617ac2f68b4109162cec29085830aea05441c888790aae1684ada92731ead05463d485bf02a113e600297a9167d0f665898b512a9e2d3a1d5c50d0d3e083c730874882c713e40b1437181d23bf21b7c13703ad0646948853082c706443bd97a50756058c07485ed000a26740c183bd10f20f6443441c581c20dc20c8c18302c600145918b41133a266c1d585ed10f238ec2d08191002607fc1b781c50af22cea27cc19302c617b443c43ab800a058c57e438185ba0cba0b1c1630756121a19dc33b28a50d1e3ac83808677) (ReplayFast.packedGroup 6 0x11c462f867113a20ea40b595f30ae237dc2da81d1091a27a46a240cd8396008c1c494c1071e03a4165802105a6033462f867102d6060c0e840cd8396008c1c494c105a60084413864d071e0a3c07482cb1de21bcc92586bd019a1764b568ced06b606bc7608ec3257506be0d785b51e620bf470941af9c2a0bf479940cd8396193437986bd00460e2407482cb1de2492c01094c1104e0e3c14782890526148419e8ced05c635c46fb80cd03a1065e8b082fd2415033607483890042209c67682e31ae20d6c29085290bd60cbc9da85b50a7a0e9409d80cd074e473c8e981af1f4d0336413819722ca3fdc8ae91611efe029c32380cc874f0bf490490131f96482c8c3864b014e03321d2c02103ad0cf60e5864d0de61af4011838905963bc49258021067a0e8c2f5979e874700841d0c02303a10b4e0108023104e0e3c147838901d20b4c05483a12d5902a687480a921610e860108793067a0e7e0108023104e0e3c14783891bbe43a4858854305de0d6c86c42d383960a3c07482cb08e2317c338816b065a12b42b6857106b60d7424e81710a52174cadb910121620b4c1fc439d873a400c17b8ffe873b0bbc17e9000873303a40b8438d918e05c21c5c38b22fe0bbc8be438b85fa0bdc8bd438583965fa4730437585f2439a1a6c34d06ea46b417c91d686ef0b1c456868486eb0d3417f82f1237d0dce1508144869b425483982f320fd0d2e074802100fa2c6a19ec53f0bb10cee89e915f05e6452a19ac335067a135426d8cda866b33743f084e119b10b2e16583138046266a184c6e700f50c0eab7807a85bf42c486c82f722250b2e002897885373c4c03d4297852e01ea111c6c1060508160e581e52aa507f664a8005176d073e6af807a8397008c4ce800512f9008e011807a838b0a6c03d41bd8762116a0d8c30927c502b616c831b076202b4775888083470ec44e3939880f706c45838ab5000a2bf4411807b0bda068c64080f483472ad40028afd034601ee55a800500f606f457e41b1956a001403e8afc833f1e8c6e14197904e449a0c9ccaf000a2f9a0c6c00517c505e60f2929882d71894199833106a23cba0b4cc05000a2de206cc2210661031e4ee8678818b0cec81f40af85ee428203ece7300fa008c58540a985fa444a03ec7bf0152008c1e2807d071a0cd203ec0a900460f1403e80e9066901f61d18023015201f45d687a301ca370c5d040a98a42160c0548821095e54e4bf480af0bd60e9c0c180c50aea0ccc03a95ff083d02be0118ab50152208446384af0046160c645820508da0fcc3df85ed033e2b9c1ce9787104235444ee8df7039e10ac09b80c681532c24011c0a90742008a054c38501b22c6c01180d9070a206c5b78023104202bc06c838515be008c6a883a52f0e2084a8495391d2a02a406c8385165a063456281b111561a5434480e508da277421583dd1cc209d46db410381ea2eda06cc0231042206c74a819f1592008c41080af10363a540cf8d19079502be6f780a8804739cc06c80af0046139c06c8179004503660118373033e2b2406c97a9015103662de8023015e0dcc0cf81c4815f008c0748d18804702a47478023015239740e58b6c80bb1db44d14023958e01f42c1819f004602a402e878103260e7c138958729d20ddc16f84f326ba065c1859369057256c4a5495f880bb2b1c06c819e804702a472e81cb015e2dbc0548e5d00ba05a405781033056038436f83a502d60f7c71183e907d6008c0a1944282d702a40e59509074a2cb456f8b7115e23a4c6a18f4107320f5412482cb02be476c3c7831c815f05a402e80af033d05a60548e5d03962b1402e80a901c23c4c72e81cb3056040c1e589d906ea160cbce816b074a07f40b495a482070174057c0a901c23c4c057405d815239740e5982b081e60ac054805d069a038436f82231ace174c501810284470d2c072405d80ba60ac07a805d01b302a472e81cb06250176054805d01c21b7c1cf80d9275a561c4be822280bb02a40708e5d08d2359c2e98a0300ba10bc36f8103874a0f743b68102838b2ae41c58ab080bb174c2c180a901c23c4c406801b2a3211b43cf805d24720712234c0a91cba072c072982b085e0d34207834ba42a2b2c487834b157110be05480e10dbe0e7c9d682711d2e4b0cad984a5027613bcb2a874f057100b600b802d02ae09920cbc109032d0f8e2df8cf286eb03942dc819f17920dd4a918c0086270c4c03e426787c6099c555421d8d220872054ce730151104652f800f1549103e07a8ac4880b1ebcadc422383f207dc11143e38fce335426f8cda87bf5e1c10b941b05ba5d421eed78707c50f66179933885c33ff4170811d02463f521ebc08d1d2106c63cc879f0eb215dc2c180e50362574c58d43d18646055c18d43cb956216f455c838baa462b2a1c2c82300425422054c0a9070a0f5c1e8837301d2008469d834d146e073c55b8ab915922b145639539018a2af43b380e4870b5d7c1c24347868e514a1c2c38b074e0e14007969b16d90ea62c496b08717073c054437986f234921c2c3a52d362b1a1bcd493298102a61c280a928e2067c1bc4385837a02a45648acb158a16f4a388ab92a462ac41d38d81158d0de62738e5c86eb30d403e8b8a86d71384617434d833e03d2197c00f01e90b4e11290cd216e361c11884c11ee1))))) (q (q (q (ReplayFast.packedGroup 6 0x2b240cf851b159506760d38021033a0014562419d833a00141bd8ac8833b067428dd4110709067600283c50f7e0b2c0108acb2626146c3ac819d104d14c61e2838887270e4c9b9434b85960a24b4083a883fb14c401080e9069607f2298c07d0a6203a458843a58e2e0e94ade453580460e22298c53501d22c741e28543071203a40028baf0a623abc5dd95230b724fcc5da454381d200142a1837b1771150e0748b1d000a150c5dd8531072e16f43d1847b0f8e1b342a286ff0a8e243cb6380f108b5151eab693df0afa133c7318bb08a8b00140748543177614c49898759163a1fac487956d0afa50c45d8454381d23abc58e4535801e03a455b453181d214c4074802100fa3052298cc13000a2dea08bcd611fa6045c7fd452f872a4ed45e2452b800a148e0078b3c868b05841c241bb874e06ea0b0c1610689147e028804b028d147632987428a375de49894515844206da1c2c023077d0c7616c831d06360154056407b870a01ea289c7ab00f505e60bc807a84df09bc03d4227844e01ea27cd58700f50f6e1ed807a82c7058c03d4029805201ea00ec01d00f504b6096807a8323064403d437186e201ea1d5c3ab00f505860b0807a89e7151403d44c5898a01ea0dfc1bf00f50c1e183807a835b06b403d419d833a01ea25cc4b900f50eee1dd807a89df364c03d44b59a3e01ea257c6df00f506ce0d9807a891b3ce403d43a9875201ea245d3fd00f50e7e1cf807a890f5d3403d44779cda01ea234c9e100f5116e73c807a886b38a403d4383870601ea1aec35d00f510c6ab9807a851f0a3c03d4291852201ea0fbc1f700f507fe0ff807a85270a4c03d428d851a01ea1bdc37b00f50a0e141807a850f0a1c03d428b851601ea071c0e300f50a26144807a850b0a1403d4281850201ea13ac27500f509ce139807a81b7036c03d41f583ea01ea217c6d900f510ae374807a85330a6403d440f8dde01ea0fcc1f900f51026371807a8403080403d4295852a01ea06bc0d700f5037606e807a868f3d046a08d4302be254c1a344058de201ea1eec3dd00f50fce11082f481c3038403d4195832a01ea1f5d5cb00f50e661d8839907623aea1f4d11b005d0e2e1c59121224a0bcc89143df8d8a06da0e5c35b066502b60e580ac8347072c0d143dd839610120bcc1cb02f106560e5819487b7072cba043d583965afa096c1cb02590f360e58e3a83df072c0f743cb83961fda1d5c1cb07550f0e0e58408821b072c0864265839609920dfc1cb037d06760e5819c8777072c62f43b583960f321d9c1cb1c390ebe0e583da8753072c73043a7839651a21b3c1cb06cd0e960e59746873f072cba8439983960f0a1c7c1cb2ded0d760e58e0886b7072c9604357839634221a7c1cb0f5d0bd60e5934285d3072c7dd42d783964eda14ec1cb1f7d09c60e5924a836f072c31a402f839600ba0b5c18928d5059614e807a820f09c403d40cd984600145c0407188421a9a02dc1650b06072c16b865502ca008c1c482cb00421db402d86b90c6a0d3c746405b85ae05940668023071e0a3c1c4802100b60d4403888270de901c601183890eda195421a405b80460e24a7181650a420334011838f051e0e2401088270dea0d6c1ae805b13c612747618e1505f6369a02dc0210046209c0b282d70eda195429080cd071e0a3c1448293071203a477886f30d7a05acb6b859900b6008448482f480b70e2401088270dea0d6c07482f5065e4ed498d81370596016c6fb81b70ae6070c08380710276107c9ca8b9a836f072c2ba82e9036e490217ac1d12be905ae0118389004203341c7828f104e1bd41ad82d702ca148429d87bb0bd605aa16bc165019a008c1c7828f07120084698969f0b06152432b8e4d104e35ba062c0c505ae0bec6ca42d7a1ce0c0485042af85ea20c416b416587320334011838f051e0e24010816503a206bc17a8835076a0aba17ad03d207e0bbc81b42afa0de0bd455483c7106240fa0d7c38f051e0e24074802106a20d5c0d74165839605941cc8023071e0a241c480e905960eec1ab879d26ce193433686b9134618d20b2c1cb07320334011838f051e0e2416580210ad20e7c3c887951a62059413081af273a0ebc0eb41af83a2031441a8aa906020bec87340c5818a412a0b2c02307120e3c14780cd00420e7c3c88d4d06b60e64074801b1a621ffc3ca856902ca25ac15781c303a25b9a0b2c39900460e242c483791566008400281af18aa314c0b28c4c873f0e640668023071e0a3c1c4949d06a21bd21ccc0cd00460e3c14780e90042209c6b786f506af1954b3b40cd81d203340b841af804200140d78c54869f0c4441340cd8b0603340118389059600841ab88270f3a19541a743578b0603343cf42cfa3aa45448c0900507ca029c16742d3824e586a066c1cb00460b2c010864d019a19b435c863505a6209c236839885a7072c066866d0596193435c863500460e244d1802307121e3c16640cd80460e2416980cd0f1e48b2066c0e900460334010882708da05c21aad133232e0bbc8c7433d83a60542169c0cd0046268c1c441af800a2c0c6c28c0482d7008c01081d1073d0336011838f051e0e2407480212982209c066835706aa0d441d98ced2d5a1e4c29f816b0a863b0c70a82ef1d4505ae0e580e9071e0a3c67696ad0a7e150421882cb0042) (q (ReplayFast.packedGroup 6 0x44e41a9838882cf33a401e8167045e0a8c88b41678552408415382a32272445c1e38166807b061c0cb8dcb002235b417782fd231a008c01e802103ae435a01ec6450476585c4429279007a0454a2f800501a231f486b8481205204ec8de41879b96008c17782fd1a9a0bb41438ce9071608ec0c3826f07120cfc1498115055e40a409990d6855f12f44a242938fea4832137c2fd05de372c0088d6d19d20a1c1c5823b030e09bc35786450f7e1b42137c645126224d4943926b18e2588481495fd1f39061e6e580111ada0a1c1c586af19d208ec322802308e2061c1c487bf04de1b520c3cdcb08e200446b6828707161abc674823b0c8a0cfc3698187126a000c935898e851f0a3c17e82ef1d3d0a3e70882f31bd9065e1ce819685133afc17b8df084df24c449a928724d6483c001826a84d34954487887711ea3a1c2a793b884cf0e141d187590046099c0fb82690f9e074c55d880909ce0b2c0118ad516862d043d1830507c6290c1c8826f042e072a134c267051a0a0401183a3002207f407494c90b0612240b881d3106a3414824426784361a720d6c01101d20b2c0b887f5110624bc0ab853f035a00ba0a8c15121d1086e350838483b3074c41a904c83a700140bd8ab0835f36ec6dc82f11ae90676210809c832f3fc41798ff4831b0bbc86f411f824e00f4325847f03b2517c442800524f2034208dc12102363cea08bc11f022d02f67e98129017903b6010968d02f614bc23040d3855e07f2057d0e7015e433a066c03f00464b5429688dd10a2034c0028b0319810326166838881530b94188401180221014215819c80f7125c9f5405b8ea65b5a008c0a900b6004414781fd01d2032439c873700f6065c8e9407b88120c2416596770ea6160c03d40c98152016c18480c90046033439680ed0ea60e2402d80a906a20d2a076c1fd01d2008c3ce858302e206ba066c0a900b603a420483090f3e1e642c196768153033402d80a90e760a3c37a81fc819b016c054873b051e07f41aa805b0612008c1c480a90512008406480cd067e1cec39c828f052607f419e82ce819b016c20480a90a1a50f408a80cd0612008c1c4833f0e720324144828f0526008407681d1048a0b0c45288a124d64a1c0ec90bd12463fa2076c05b0e5e0c2401183890272116a066c05b00461cec064828f0042033407681430e760a3c85840ed83a642c2066c7390e5e1024144828f0526008401180ed0a1a50f406640ed83a63d74856909b1fc209148d440cd8612008c1c4833f0e761ce43978289051e0a4c08a850d224e033494388a1058a05ec1a0915d22c6109c7bf40cd924609a43598ff281530324010802303a20a3c0088d4503f9016e066805b051e07f401183890faa1f4405440cd81920e8a02dc1fd06f6016a064c0c9059607f41de8183138e0334c0683a900b5033629a80c9851e03a40fe87d50fa20e346b7405da18e3fac08c901c8023008401180ed0022064c008802108562db2008c0ed019205ec02e8011031a0334538842b14e5063600284db031a10ac5f8418d89b60632066c0ed00ba0084208805d085603240028a648023017400884cf0512008401180cd1516044415c9687076e099c1848388819b03b4064817b00ba0044066852f29c20dac53840cd81da004418480cc81db03240bd805d0022133c01180ed0436138415f8a8b06910afe10d84d309c20324002805d14c1086e064800500ba150c07680c902f6001401084d516da2fbc9318b8681db0324002805d004203b410d84df17b9086e02e80c9004203b40028a6281db008c27084dd057d032606480230042004402e80ed0612086c0108bd307125304273421b8046138452140c980460084008805d01da10ac1848caf1532032426d8cad24c60332076c21b01da5a3210dcb6d09c22a7a076cb6d01da538465840ed84362a7a02ec01101d20084011805d01da135c1d28bd30712530407a43a580ba03b426b80110512008c0bd83a481db01740108b6d01da05ec02e80110512008c18483a580420e24285846081db01740108023081e03b45b680e9059600841d28368881f01740108b6d00ba004426780e90042008c34f874710120da607a8bd280bb008c1df82890022008c20783890a16033426983b100460e24144850b03fa0ae4084847506d2001448f805d196d0da65e7817b170503362158023071253040fe80cd02f62f346598369031221845a98cb518ea0e4402ec05d069514be53984e31859135e0108023080a064a008c01107571c6c1c24011802209fc20786ff0d9a03a40108023070a1c5439683ab032603d45fd8bd317f22fbc2ca87a302f613544a9846114c64c8c082852f0fd10eae165802303fa151c26984d709b6152454c8bcd1966329448f83ab16a515261c4800502f6297ca1b8b808a8f008c1c484750a8e0634656454789c2151c002817b14c250dc5c1454789c20b2c0fe8021004603b45e78a9b123e0eac65b440f86120e121d7c17b17a509fe215838480231c6400887d1033b016c0fe40118e321c9c0108011081e1954326881d04fd0046165801082f705ec00281fd033a151c0f581b1066e0e141d78ab28a8f502c0ce4531800a28da0cec19d067e14c21d7c2cb075d0e9640483a48a870084531419d834e06741bd85428a8b00145614543800a2b0c0bd800503fa) (ReplayFast.packedGroup 6 0x490c221849503c24b0c257821c8183277427940a5814a148402185250a4e03041aa82eb02de098e536800a82df16ac2cd87df004650c423940d983ae3772060c04305b24b3496140a58a42010c92180a503c214941dd856d01b102962908043248607842b685330662029414f81c4814b15b41988527043e0f6a021c26b01d239bc13580e900860c2c0608ea50d9a08040f08525014a09241178ed11c4219c40db816f04ea18da0b7c2ad0a65029613581f50046010c18b80a52862315a052c42102de09ac074804301823a943668005078e3b24762864304c6121c1c68d350f0602941528d5c84c736fc141826305aa00242b28d5c84c73c9c68340c184d6010c185856d0a660cc4060829f0011030613580e91cde3a941358043061603a4131856d0662015421081e10ad6158c76a82910182115c22883a3082d0306131856d066214cc2d685a90a4e010415580c107863b2469a8d071db2357401f80a7048e335c54881f083b739bc7528d351c423b64766822f05a5010e021839104d5010e13580e90842078429381db061e00241c98e5105220e94166844d1b1a3b246ae8ed51d9a010c3218c7108fa542c44c42cd85223b4476a86390d5e0b3420b8e20861f09ac1da800a83b709ac0ed85630ad6115c074830e83b7076c13580e91db9076e13581db072303a473741db84d603a4764839304d603a42108d8d03b6281c469928707220e740a08dbe873b0784293856b0ac60e94229439184d603a40f085210ad6158c524839108a63b3472881211ab90e462908a49076a002413580e903c214842b5856300460a440fa82011daa0e7463883911aba394422b43b582de367a1d2c08b06b90e7663b82bd19850e4e135800b81d2002a1c6c6151a6909ae0f0838d0726012c2b585632e0211441ce8281074600240088a290042282413543a38b5a16a4293808b02720304017426b8046075c135439d87265c04025838d03c2149c2b1839d0cba5a24260879f1dbe1f34017827303890e761c997011c7d0e4e5048393071a0e74010801105020024135839d050200442b1856b08ae194c0f0968906f61a3c31b85270a4a0bac29982ad13c90e762b1856b08ae194c0f085250b360e94504839c87270e4c2b1856b08ae194c0f085250b360e8c1d2d6890f1e1a3c1ee43a394120e4c1cec52103b603921c9c023004216b443c81d087231ccc345863684d7348c6e88dc5090609aa1c6c0510ad6158c1c684570d4a5ba21c6d701071a07e471f9689297a0e121c6c0510412158c440426b8a42348c6e28dd91aea029c066416f8b52166c13584ab03c214941dd8023071a13f427f8501084215ac2b1868f02de115a135c28d00460e3427e850103ae36fa0b7c1d71b8a11c40f085210a4e012c135816f1b9a35d431e804307ea234c9438391052210647288dd1001231c46a343918b52166c25580111b7d0e362d4859b09460a4425240e581ca151459d438b86d60f440ab8dcb0205059e0b3913486df17242e38bf886430c848ac810286d70c8c4ab810286c70bb46e592a712ad0d561858f2e821f107408784c686a74bdc04b4307866a3722081c307020620940fe950882070c1c03e86c902050d2e39c8164860f0c1c588434185460a5a19ec10502f90cee00d932e862355b4a45855328f50c1e0028ab685ef4ed41b7931a855f0f4415741cbaf0e072a016c0250059080e101829485d31a4468b41178eaa045a16ac1332fc501be0f1806e84df079413742cf83ce1d4c0db42cd84661f5a162c021060d09ae12a84a0824b060c1da411d89aa0fbc0928123023a111491b40f3a83e07cc40f8005307a00840798abf2346601415e8005078a2e445ca81c9024a2e5a079c1f3022a207c1e28c8501e607320f9c531103e0f14c1e97fd0a1e4b1c31382c5000a2b0c002826b03e62afa135c005158107ce0f98005157a0fbc13542c5903e161cbfe850f078a2a1ca3b83ff0b6e1a7c28187470d9a1bfc3d180050f2e1d643e189530fd62ac2109c34f0fb9049610981190249046e10b811b1bf60ea40fc8296857f0ea40ca42198b3e385a102c3931a82350c4a983d8839304542c880050391046e31286190431045e1b1850481df0194102405d80ba03bc7e68127203103be090901e81cf3034863901d023a3da205ec0bd01de046c0738f48817b045c05e42af92920b9c6e540bb81760794102835b1b1d0a4e32c851c8163003c5c7406f816201bc017428780c22224783421d843a0ba2073cd6101cd09be33683de84d7134490341df953a003c52d419789761b0a0c3c2a90291059e6e58167032e0a1c1c58ce9007a451400891410c82008c0108187066e091c7bb82af0d5e2284451928711da31c436985fd2041061e6e58287071633a48a28011228219040ef9117002245040c38931107a4a1c4548c71058240841e382ab2271077e00891410d5e061c49892d1250e1c8c135418780224504011921b030e1efc08a838905860cfcb9888a0830f008c010829282cf372c00880c3053200f46e580112282008c8a2802119d2059c8a18187227e077c137883d11520abe16281150527075c84f426f8d5645143208d4d0da60b5423884812276601c19d41df9b9633a401183c7228e44e423c835310260e220c3c01122821aac320802303be24a448688ed11521b443df8933078e))) (q (ReplayFast.packedGroup 6 0x1d5c0db81790196013c14c403180460e1440983890e6e1e3c00980e906b20d4414c803b254e0b4c01892170266523a01dc15901d20b2c95382d3006206041ae403183fa00840eb80c48027010407480d92dfe004c961828d00220a04b80802305aa0b2c0108795006207442f5803b0e7a1cc4b4e86891c36051c31b841f099900ee2f58795007603a406c96ff002e5ed400a92c3051a0044b80802305aa00840c18167104e1f4c1bd833905d615d49fa862b0d4e10ec0a381b501d900c63c780e901b24b0cb7f80552516010408a8031051a0a04b808023002207f401080a9207e42e47f290e521be439c05380cc815302a48258f6f219620d41238005156502a617f8fd72072412482280a70d5e120c067884d10a249d441e9258808300ec01182d50596010440080a907110106010802303ae03a406c96ff00aa4b0c146801105025c040fe878f00821cf4b4e8813035e0e240dc8f5f1eda3d9c19f826c808303a406c92c32dfe1e5400b803b051a0044140970100460b5401088270fa60dec19c82eb0c4a1a9c06a85eb030602bc22583fd0082129c19a8a8e81ab005c07482eb0c56189419c97b5002a5c04010819901da10ec07f80d509d2168c394806d064e0ae207fc5170bce0ff419385b50652065c15a40ed894e223c2b784152a8d036601d828d00220a040749701004607f4010825103ee0364352878f0f2a1a8441387d328960744adb8171251a03fc0768d2d208e438417f910681ff008435088270fa61a940a6814501fe072c08094f30a2103fe01086a1104e1f2c3c782b1248e03fc1bf819a81b300ec01182d5058a19b4400838905960b941ea40cb81b2062a01dc0e900760154b7f82510195062eb7e96d9044605c2065c2cb005a276a01dc28d00220a040fe82630a6a1efc3e7824d069a35f4053818b000a4f141478d3d11322274943884324f200ec065428f83fa0a341268011069a0a046be80a70d5e0b6417c828f0d4a4a3216cc03f05b10be60fe8011069a0a046be86af051a093405380e925865bfc018828f05b3190c241927c851f473483d82f92355066e16580210d4a0d5cb62846b0a21062e98682630a6a1f3c0cd80e90046008440093c506d2062c5be8bd718920f820c5c1fd03160a3c613921524764fb2147c1fd1b0a1fea131c33f0f1e066e1468011050203a4b8081fd049a0d346be80a70d5e5cb444c889d113e4a1c93a884324f220f401d80cb1ea64204832803302464964067907b08e212040cd907c819707f4008834d050235f4357828d049a029c074970104c60a3c1798f51048e00cc09180ca851f25540198123019e11c4240848312b2066c847403b83fa0a046be828d049a029c008834d01d25c04930803b051e098c17f82f11f3a46ec1238123258601fc128806122d90a3e0fe828d049a00ec008834d050235f435780a701d25c041478955232a473409180cf08e212040cd8958851f00ec05380e92e0207f417c918923563e649618123044a032e06580052c210936126891a85130a3c14442d58d2a0e120b3c80106f20e22057c0e9065e0f041bc93c30a6900f60578167007a42ba166c0e9059a3cba169c1fd0042074406242cd86b24a9c14c42c581d20cea144c2891d15033624180cc84d7040c58e411d800a0af45c98b9d17222e5c5ca85c70239059e17e82f302cd098e13182ff05e24632131d06b05e6418a126c24d20020bc4801424d85fe0be47ff421d82ae276a0efc36702f901060208a6883b735bc0fe41c998aa00145cc41c383c2079414b41b99e7a3cdc17f8f42835f07240214175811e0c64081416f8a125a7206cc59d2fd902c60588c5481830104550800514d102962878748811f093495f407dae021e7a03bcf911ff246848cf9023011e466a037c6c50d720a5a021c5310046290a020c041008601f401081d726360d240bd8a428087010c1af8043008200842988a5b03be501c537404380fa010601087e309ce298a005c7390589002602185630016002422480c10086002c961852104c601ba004c00b008601bc1fb80090a42490c0f085250776124c53692c301d215ac2b18459008219c40ed406f8016010c0118521248616b42d585a90b36029424a80e101b257c403781d71b9233c46da8dbb0252091c51d406f8086148406c95f1014a0a0c92181e10a4e0f6c070802300b2197ca0e85ad0a4e15b40e6807700de19c46d881c280ef15ac2b6807703720cca06cc043014a148492181e10a4e0f6c0708495004611c45238e5100d203640eb983d077d03662d685ab0b52166c6e48dad1a8e36d46e88dbb045e0c52052c0430a42490c2d4859b06c212a422180a481833df43ce400b80161efc02185210cbe14940fa8789259902962908043248615ac2b1845909fe0e12005c04300b2148492185a90a4a149c2cd800b004203a40fe8023051a0044beb80a506f60bac0ba81d7035d02960218521001603a4146801106c2197c29285632ec1002e2908043248607842d485250b36158c052800b0882008c3c7868f304a0eec28980d88017029402180590a42490c0f085a90a4e15ac2b68563001611640608405141a0f6c06d83d7061a0f0a060c0430cbe1494290924303c2008c06084728017029429080430cbe14940b7800b0f1105be0b7800b862e010c2909243092a002a0b7c5210086) (q (ReplayFast.packedGroup 6 0x47cc8d082330cce04542ed812e8263004409f961502c900c60089177032e00448f980611f6246840cd902f026204dc09c80310389066e31e837c832f00440bc917700c23ec408a91a1032e12fc8044197802247bc23f803f02a21cc48fc8007031708bc8e34007ac1e0b0c003958911490186008806104624682030c11500c103060418164813300440ac92912f920592030c01100c259848d040218022008435091f2808b00448794021802200840b284bf00223ec40088099205e00848ab803723420894022945881330044010816702c900860088021018247ca010c01101323ec401081c5201246841128159022a1a8c128929122ee479c0bc91ef028e1094154820d23f2302441f417980221cf48fd40c1802202647d88021038a46840ac867b04be0a8481781470a1a47ec94880c102f102660088021038a40248d08159022a02541278255252245dc8f991e70132380c81782a902721d0a04cc011000a43cc09b8143205e02648f7412fa05e04dc8794021802246841128115030e3ec48798141004247bc09791f2830f004425f4181897e3ec20bdc01123e64684112837682f3479c07d91f882e70b1cb1c81f082cf04cc8794161853e4772086c011006e47bc8f98743085218fc11c810c82bf12fc0b2415982c260f40ac402180220894128802122ed056600880230c59055e15181c482a300448fd410d854645da080c809070903a6008933c81bf004410840cf950605c2066c01123e1032e00890f08193004487c40af80220592000c011000101561de810c8027012406640118022008c00980e91d5a032a010c0612cc10046011801300aa008400280108043008c05740118192008c01081d100aa004400981fd01d20dec06f904d019e5b6c0b840ff922a387a07ac2a9054e0702072c1d1068a075a065c01301960394940853481cb015401080e527064c6c02a40e5a76a0152065c0e5004203a40b880cb002641340eb8055065e537c5628ac3157a51b41a28abe81cb039406580e900aa0cbc0b8801303fa389484140e580aa008405440cb804207f441a80e900aa0cbc5628ac31596067c56480cb1566512c02a40cb83fa0cdc994837b1571015600981fd01d200840e8805502e2076202ac055015f074c55d40558b0614a401081d1002607f407480af02be015411280f501ca42c4065910100220fe450c910f09ba120c21e40e58042074400989db02ae4364133801303fa444c17990e880ab02bc00980e900aa19847be827880ab00840e880e5002214d4009858303fa03fc0d6805481ff00840e8801303fa0b7c17282cc81cb160c00981fd01d21de42ea94b12b6e4b0c16f40af81d207f407280af0042074400990e881cb4f1401082670d1902be07280ed0a5603cc00980ae81e707446a940e5815e0394076c5ed083603d2072c0050152004c00281d12e721e3c2608d5915d502be0728021015e03b40e890cd2bea092412384332215039607285ed001e0f4a072c00501ea106c59e40d985ea0b7418d40d5800a03cc56540d38042174410940d186d6004c0ed40cf81d2156c29a40cd8b06094a065c5410a7a56dc16f40a783ce0b8c1ad83988063061c3a140138046008406a81d101a203340188225002607f4008828d0502034c06580cf014e5eec86540a781b20bfc87190e50c763f9485c86af014e20cc69e90df113e4a1c41e88a10da60b0c2388481042a585487040cfa07641248218fd72072033c81f40d9a196443486090e71fda43ec067c0a7078e20e469e40cb819e03440fe80d301960d4429a40cb8196036482582f121ad036617982ff20790346066821d01a2034e01880d504cd03460188217002649fa066c0cd0062035400982610092099c0fe803d287605ca066c0cf0a6a041c066801103fa034482482fb21c9034606881fd20760bec86140d181a2033c29a833f0062089406a8919250e22840e982c081a300c406a81fd04ce03fa066c0110062089406a8013213a42a4855863901a6036419f8359070a426c35789191132227c943882f107a228436982c3058200140a884e1214e1cd496f90ac8063033c29a851b0061030639a8cc480770a840a3403181d200ec961802101aa00c40ea80132dce03b201dc02101aa00c40ea8011019e004c29a8107018203b40fe96e70846040419b943b00762d0455d891f01c90306067803101820354074875903a62aec07a8b4115aa0c145a140318022033c010882701aa03a416580130a6a03b408380d1258600c40af80cd2516349c3be876d098216742cf89dd046a1b2c28a40cd819a07f2068c0d501da00840e880132dcd00c60678535020e0354076802103a2004c413801101a200c414696e6806300840678827006203540e8810082a300841d7846080630354076802103a2033c29a801303fa03a419b96e707622aec56a8b390076108c9618dfd031253c4b0580f10aa600c413481aa820343947f290b91066437a01dc021007503b6076816881ff4304180903881db05ec57540d9819e14d206ac1830042033c758853481a31c6caf540cf90260e12066c1d31069032e8678375207d02a62918aba80ab07440a840418c86120c369927b01a100ee59e817b15bd00c65768337166d004e009802305aa03a416581fd0f1e1e541c287310e6e1a7c3448813071209c40188d4d0512) (ReplayFast.packedGroup 6 0x44079429380220f4a03bc01100ed070e00881c2851f00441c54175802205d2146c011064101be008806e851300441a540a180220282143c011055d0a0600883628237004408d427980220afa10cc011043109de008860684db004421841b3802206ca134c01108d1099e0088302834700440d1426380220a6a113c011044d0656008819484c3004427c4253802242d20b1c01102c500a60088028803b004400e419180220642006c0110019090e0088242840f004410341a580220692128c01109dd093600884b4849700441dc423980220eca11ac0111b4108ce0088cea845700449bc42298022355a101c0110405071600881c484470044246421d802224aa10ac0110915084e0089738842300444ab420d8022591a047c011011d07f600895b283f700448ba41f3802240aa0f8c01123d507be00890ec83db00448b941e780221f7a0eec0110fb1076e00891e883b300447d941d3802247d20e0c01121e906e60089054836b00448ad41b18022428a0d6c0111ef106ae00891488337004486841978022419a0c5c0112331061e008908a830300447aa417b802243aa0bcc0111b8105ce008829482cf00447d74165802244b20b0c0111fcd057e008908682b700447c24159802243120abc0111ec905460088f90829f00447e8412f80220d92094c01121750496008901a821b00448c840fd80223e7a07dc011201503de00891f6818300448bc40b3802247fa056c0112061028e00891ca813300448d14085802243ba041c011052a126c14b4081802247f203fc011230901d60088d5280c7004486d4061802236fa02fc00503e62e7a028c1d701910116008822518e2159444c8fb5111a093c12a80b28073004411440318d56191493681ec800f001c01840378f465a0a003c01121e6001c01b8011007246848f781272012048481781291f6257f401dd83d070900e600890f3000f008c00381d6806f133c275403380220a5a018c0070085008619f9272800f00440198165052e00c48fc91a1000e40bc01080511f6200dc02291ef0962008c01d805f197639d4b438039195500ee008803b044a00c48fc91a1000e40bc08a896922ed017e008829f1d6900de008803322ae00ec0288fb1006e08940b2803123f24684003902f23e618fc4038429010647ba028c01102bd00ee008803302ca455c01891f92342001c8178021007647cc11f804523de12c46398e7509961324b438c630ace1674636842909ba3ec45b6813d0c01011600880c0807700440198165006200ec0c38fb1010600448fc8007205e00848f784b118e639d4b43803918c500ee008803302ca455c8d0823d030100ce00891a1006645dc0c58011000e40bc01891f90cd6468408a85da806700cc10b802100460f9a019c011044a468401080330ce647cc12491c68067004401891a1000e39d4019803b029e3ec201dc01100c100ce008803123f2001c817802123de12c40118cbb000a2fc2018c0112342070c0108ed51dae00c48bb80330076094415182ad045607148ee858900a238ac01180d702a201148e3824706b6508c7d8404580221e3c8e383c703de02b40928276807700448d0803122ee0ab48ee803b078e471a01dc01123e600c48bb804500763ec415181c5028247bc21491a10496008c010811502f6315a01dc011027a055a019c01100620d048bb4031802243cc0088007205e4684031803102863ec41188a7b002200c40a0900902863ec401991a10462001c8178063022a01fa018c0110062070c00380211daa3b5c01d814702ca071402585cb087e113c2ba803f84e60d6a01dc01123de00c4003902f2342045409e8fb10462038401c803b22ae0a0c8c1893b107e021201dc23100c600dc040883f10824b4443f861e8073004405140358c9e0b3a018c011000e40bc8d081151b9e47ca003c011013200440228133038a04dc7d89009006605948d08115006a00c49488471054245dc11882a9000e47e2018c011201247bc8f384a7084a11fc0188bd8806b004402281371f6204cc8048033038a468408a842105420aa48bb91f904620a1a018c00500463292010c0112342004401f8fb100ea479c07d91ef084a00e40188021022a00ec817805f006a47ea02fc0111f62017c8f391ef084a00e48f984550e86092c0f882ad05461c6441f91dd2306319442980ab02e60e5c07b40358022017c39891f90962065c0f8883f108e2114429890b11f6229c07e80350e0e139416380ab03620f1c0b091828077004407d803f0062059c01d40fb802201d48f3803f1f6205e48fd91f30e6a46848fc80fb205e026609d90f280eb004401f8fb1013204bc018802102b2045476a8ed702b601d4039819b0356455c086829683574a4449c924283370044041812e82b7004402981e303360a5c05a802f06b60e2c0fd94ef1d6e05d428685810a76056c3a1839b0539066e02981e325224b0c06b835d0a1a0b6c1ad8cfb0e85026634f8098832f00440a7c247238d04be01f8031025e00ee008803b038904be00881590a1a4a440b2403f802200fc030c14321e500fe00880610062078c0ac811523de1d0c33895e523ce061c8048165038a11fc01f804b05265c0414f82a104ea06dc1c182ed05b640bc3a5814f03ba46d2030c01100620a8c25f81c4806300440ac917700c23ec401891e72bca)))) (q (q (ReplayFast.packedGroup 6 0x1f342a541cd8bca168c2d285a70bce590c183416d82de07320a9d29124861604af28095039d022e94892430cbe0784026816d02a60254045820905920d720e7c4910f3905b69489243009a197c7c081e1038a054c04a808b09220824b34827305ad054e948804d0cbe3e0492180090ef216040f081e72cd216941a781cd02da054ca1741cd83ea0d4a0dec15101a9033e71680cf0379047656480050239066610b81f501ea0e7c17480d8827303ac06440f584ea01aa068c04502721134a514025809600941738264819f0c7413e83f2814b204c052877b00050296409830903b900360f1800304421e64006877f0c5610bc6f0409d84021024019406f853e033a035c62b0c4618bc019803d87520e1200fc385039a02bc070813f006602d427a80dd038605bc350869f039e0274033806b003e1d143c780d1068608ca00fc01f0d121a5405a816f00de09bc07a82f50686149423785d92bbe02940cc803d24210736057813f006602d406e81cd0e85024612c8090839b0a8c15381ca81eb0e9c07a407d874201f20e4c0eb000104d609a800517dd06fe04780e88373090c06a81b5842e0152091c12302c106ce27f80748197055c065842703dd06b612f805483574b1c92141658292017402141458e7603aa086c145021905461b982a1021b0c7c02140fd81fa04340a8824102c90436123823b035903f607e81ab047a04320d7c0cb0492018a0cbc24700c5064e0ec81db084e074a0adc15b03da109c0fd418f8a1a01d20bec17d07d106360578ef502e50236046807482d3161403a415f82be00145c1411f957e001408f40e597ea00140b44023804603920c3c02305ed0606011819282ef008c346416f80460aca0b5c02303a905a60118cbe82bf008c6124135804632e2095c0231675047e0118b36823b008c5a0410380462cf207dc023168503de0118b2281e7008c58840eb8046209a074c02315a9037e0f181e101ab352412d805481a7070c24f8262819f0d6c16840cd86b60e02060c589260902ce38a86890e8500262908009251902c617a879c815b037c054c45500e9029620e94c2814707d402a409192d60152047c023015102064e3838104f101fe01181cc80eb01d40118b3480fb0ec40744075800a2af202fc02303ad01560118ab3000a2baa028c81f00050116023804b015d00f63aa87510519003617a8798801700f4083803300061cb40b9800b08b6008c001881f001a04cc0eb403d8046000c01e85eb0016207c081800d03ae041402280af0e761cb40a38879077a060c2d6818f1c360aec6b8838301225b943c88210808b008c0eb80dd02ee008c140808f0b1649ca006c03d0006040c00680750fea483419e929e807b008c001881f0206074402281b1001a4a9c0cd82ef00c500360d88159015e058439b872d0196070431f823f07ca567c96f400b8046000c40f810308e210ac13480af01c6002c0eb80cb02b206c411f800d008a05c49538529007a066c1fc85410319011601180f2801b0b2c02a400b8f1e0a02001c0a5000660f40d980508007000c34a82cb0d12003400580af02e61afc0db82890d3e040c04c805f01f603340da811f03e24e44113876d00fa061a005c003014a0034005804500bf02640da823b0145011601180050d3e5f240618103189a313c022858700be130c629405fa58e17346ad87390a1e08dc12640458046172400281c9016213742be816b02d1002e01180030d121a7c052800d1d5e040c165806d00fe2e445c98b9f001607242dd8e1f122201149848b9d1f0e06d43ac830119da4a9c0c3400b9d5e2e7c5c9869f17221a2434a8103059606fc02f8b9d022a137c07580cd00162e5a03fc06d02060cdc051406d80462aea022c30904ce09d411c40038046011421580a5001a02b404c80f7036a08fc0e4806d00fe000c040871b0e5e03346288005090902b601180a5001a3abc059850f2ffa02b496380cf0372065c0af80d5047e2baa059d54b008a10ac18486cd014a00347578043036a026407b80ed047e2e4c5cf8b9d172a01b426a85950b8e117c4778214808b003402240ad80463abc081850f258e035441a40a58d4208940068103059606d404c80f7008a10bc204806d00fe000c040871513ba083c0b886f5030e0b3c03ec3010165000e31f92df124e24a4943887f19ae000ca2c406d8c7e0a2c07d83e5045a221c060890d05464b7c040404581ee06d431f809900661d0415182a901820df4056400d8302003403687410e9201f40e280a50132001c03f8051008a04d405640a5830201b43a0807d049a1e6203ec28305460aa404c80f701f6030427880ac80db060408186a104a21984b7f8107002e092a006c181059660f42c3800d0b9a4e9c09586a103f2083c6f0400d8b0e01f40b89805307a490c0b785870302040c16581af04ea09cc14180a50d2a1a2406981b70a4a00342878043023a01b2006cd9d001a010a052c741014a0aa414b41af849a09443cb4181885e102414282930b0e040cc0297e90f3e1e6c77c82cf0e72198400b824b043251e2036c5e5022a003410384f700d9047601185872ffa082c02181af0302054408e8834852f081c0214293852e0a140118ef900a20a4c1de810505721cbc28f42978046512c149429584b20a8c019405180460142053c0230525004600880a681e7) (q (ReplayFast.packedGroup 6 0x4b0c02c804301e602540ae821501c2008c01340438cbe001c961825500b203043ce8043012a05740ea80e10ba61db413f80468087010c09184e1023d010e02f80070cbe016406092c304aa1e74021810f01cd010e00392c3049e09ac00881e1039e02340b8956b2d76009411a83db024e0582000c0072586016432f800104aa03043cf4001814a031c070804303d60002021c0230085031e00392c3014a016432f815d012a031c00081a70e920a440f740c7831e0002050c0a101c1011e05984a908ce054a003c05903ea078402a8007018e0102003c00724861004640404187420072003c03b004607d40234005800e053c0f986ab000a010203bc00500ed04ae0028d6282470014562406d800a01b2090c00517f5040e13d80f6817b02f404440fb82d215fc0ea40b381660e12073c4d901cd03ce02f808481db07ac1c240e980be02da052c05f0191013e0d98384802302941c2400f809e366a002c00501da003a002c005002203a400780f30206003c20d800501f5040e1f5812281fb207c09040f3aefa0472053c095008d009e08281488033009c00c8d9b04c500de08380f68023003c0088037070a601440f816b034a368a01bc13d001d00460c18e050022015407e81ff018d00460c18e050331003e00785c5000a040c0df9215031224447d08011028e548c07b83eb27da03ca008d40b070a001400781030af206fc08e8d7301e6023c1d083130b8a007402a8011028e00dca9186cd086a03da007c005020606fc047812b001e03dca0380fb0202029a096c0550253017c00e410f88ca043c08a40cf819e03da091c34701ed04860018587011606943a487470d721c5417a879681cf138c09a40cd8926057205bc1590246055a04bc033093e05ca023c055003b05640cb838502ae0894023801d0242032439b8731038a118c15b4047808e025c00e8252815702d46cd4097803a02ac04b8dad1b6a08bc6dd40ab803a04843ca89ca812f0484b80816f0096025c1128062812f0484025828302da059407791b703ca05fc090970102de00749fa80250261018e97b819c803b048400e804700c601aeb8086710096078c14191b7053e09cc066813080c70894090801d008e01840358063025101aeb80816f0ce2194c0f182dd05b60c94194812d00e206548e440478156056201ac04706b6025c06b401d82b20484338801d006619340f1822500d606dc05b8063006a0b74115826a816f42e411d909a803b04843388225054200740868165045a05b200ec385054202dc00e80e6816f0a8c14f828b02420a8405b8047070604843a2878f051d039e073814a825f079c1c2405d80ba1cec7f74121835e056207cc3b101ed02ae0cb815680c704bc15582ad02b20884114819b00c604940d781c1048e08ec05586b3112e055c0d88899113a227c32988af10ae247407c81c5046e058207cc1c1016e021425881210e0a03e43099282843b1d0c1c2412f843a04bc07b4237823205240b6873900e108b605782890c9a01c2113c1a50709077e0ef85691c0a004210cd6a1070908561d08084827b04f40fe409ba5ee15d404d81cc841f1cdcb8080ae841b00bc1ad8f0081bb3abc1c24081818e0ef40c180dd0101082e0c780a88413063c1c241fd820a378a0fdc385038e51f20f8c65b03a907be0448043020a0e8208ac1152f71026e08a809a8217045408541ed822a0eb20ecc11503b1025e08a809682270454089416b822a1c720a6c11502d5017e08a805e80ff045403f4043829a010a0a4c1490085052e0a58042831f063c0214095812a010a070c0e1008507ae283804283cf13ec021413b8276010a0a0c141008504ce0998042838f143c02141438286010a09fc13f008504260848042820b0414021413d838e010a06bc0d70085037606e8042826f04f402140d9826e010a016c63301b100ae015802c80230f2c757400f801e00420efc6a12989077600b81de83b716ec1b7409b8842026a0ecc4210a31075e210840683ab1084206407588b201d20e9c44100e907462218074839f0fec03a41cd887201d20e4c43700e9069e3518074834b1a7c03a4095812a01d2049c09300e9068e3478074832b10fc03a4191889201d20b6c44d00e9058e2c0807482a70b2c0db40f7834e03da0a3c1eb01f504c60e18194818f060c1e6401daa4e1cf412240118762083409885ed07d6041c13081fd05c6160cada8387002256fc97f800b039100461d88261018e007400840c787d6041c1d8826105c6160c0fe95b50efa08341c383a105ca09c411081470ae603243c780c701d5051e1d8820d0b66068a098c3b107d61ec4a5893c500ae0692062c4c500a9027e35280748117142403a4089828e010a00fc04d011605b400f8089252e196c0b8809f04e600ca04fc09f09ea02ba04fc0c504d5022604595e50112027c098813d2dce0152098c08b02da02ba04fc089003e50cc44193c4811305b4045804d02c60b2c045804d012a0224a31819106ba0a3c1c2401f82da022c02681530816518ca428621013e058c0198371011202d41c7801e813f0134a42809f0322007c098813d0df9054e02695e5088e054c94b87850f3905b6bdf886302a757942c09438811701340f0865f0012490c94896151f02160421c808b0612054c0b681cd1272060c1ad81cf00fe1bf20e7c16b0192) (ReplayFast.packedGroup 6 0x39a018c00701e600a200dc00d000e010a006c03b0052086c0964007800e006c02a400780760034018804f0022126407180070052017c032811500d202ec08a8067110601a402f826b03f2084c02d833080cb00a402f804f000e02e40654031801a126c0278225000e00a423882ed03ea017c05e803100be032a018c06500e6443c8588031222102f6006802900be038c0fa804f022a01a405dc259017301cc064401f803e0e12040c081070901460288384816f083c1c240b384160e1203ec07d01ed02ae71a8384813b02741c240a582ea0e12001c0030709002e00583848143046c1c2409f84f20e1204dc26101ed024e4ee83848117088c1c24089b00a0e12041d32101ed01fea2680f680f74ed407b4075885e0e12039c73d070901c639d838480cb1ccc1c240638e620e12030c72d07090176395838480b31c641c240578e1e0e12026c7150709011e3448384807f1d141c240398e6e0e12011c2e501ed006e014803b025100360088023005200e4026800d004600ec01480b702da076421580d0801b008c01d8029001a02dc00e8055007e01940bc80610192011c00d8113009b13b41c2401b84e602e425c81c5003601ea023c02901d6051427681c504e6044a01fc023005200e6092815902320582006c263004600ec0148039001a020c057842b009a076401f8ddb06ce011a026c4b70222011e0758fee807f024c096403984c6008c01d8007005200e4215845d038a09cc01f804b01d100fe1b381ba8073098c00e805503ee376c09c40238076008a006c00d01a900a60768028803f10ac00f402984fe00a201ac233002d00a6070801f814a129a00ac007000200a401c8015009a011c6a44015800e00e410e800100ae007c00a85e50bd205bc029800b01d500560148039000225ac1108007002a00a411280c100ae000407a81e3007e06dc292857500b200d201fc5730ad619dc01f4057807200a40008242803f101400f403f8aea026c0e68d7702ba0424b434035800e005494b815d02c600040f18039005208942b9807300ea0cac01a817f02e603bc1c14039807e0004014805700ba01c401c8007002a00a401f805700ba01c400080c1044a0644af885211456018a038c001012e089400382a100e201a40ce819080e302f409480e080bb015c003801502ba089a02bc029000e00040268057008e06843c78016807f00a40038001007e01340238038807f001c00080150052089416585e5007e05740ea8097307a1484139807106b60f2201fc587000e51dc00080f5002a0b2c2f281c9034603f40db85250aea017474c803f006501760e48587000203d40038015059617940d181b70a4a15d402cc03f012d00a60038015005222ec0da847700aa016400080f5056a0aec12b804d2be203bc02e83d1050e09aa02ec691036e1e3c2364059836a00a415a82bb1176001c00a800101ea087406a804d00ca0e14215815d039a19e405d81b680a71d1c1c24029877a00a2021c27f043900a60da8007002a00040218029054a0154029804d2be2075494b821d012a127c03f816480a7000401482a5000e035402980a11d65014e0038001015e01640b94043836a001c00080550086014c04b82a5014202f2029c00100860354003801500ba0a9402980bc80bb035400a817300a7014c0ae809e80b30a2c15280bc8087001c00a8001009a01640578173054a02240ae801f0086063403f805c8113000402c8173020e09cc13180af000e005407a8405091e174c0268521011602240aa80ab04ca00ac08b802f0b6a05bc44140ab8a4217a497b849d05ae006a044c08b0ba601349b1826505d20b3a02cc007002a000407a80590112022e29b8539002d022606d80e1093e034c0268521000e099404483db25ee01fc0bc408985ce02cc0db4059809a001c00a815d2bfa025405582b6808f014c0268173054202f2021c0950111005632b86510439001e00381d103a6000412e801500a900a60198a6d02e50056000800703a2074c121400d82a205ca003c001002a010c0a08143005202bc00382890e76003406a4007828202bc0458057000d010e0008029008601640f681d708120332021c04300b200540a6800101f6014c20181ed0216044425b80af04da05141704043809a03ea00bc211064609aa00ac001002a005c0298172802f022c0194007815e195c00393c503ad00561c28015002e031c02c800100160774021804101890056000801500a6013402382890379011e00a804d00a601640008029021a07b40848d28802b079400a8001011600bc0148047015e3c2409f821f01a9005600a808b000203ec06b80ae81f7022c06640c780ae022c06380cd800200a402340c78002031c1e7813f0371031e02b808b014b0004057408b8cae033202cc001070a60f40e3804708121ce40ae8053009a05cc06a82a1040d011e057803300a602aa021c78103e1009e15180d4800f0574029818c8003197c02c8001000e00ec0ae4007800e00040458384800f0004200800680131e743b68152800f197c02c80fb304a06aa000c0070022000400492c3004e5a840754027800e4b0c0ef83848013001c96180590cbe00240f08255049e009cb0a8493092a07440e281d5018250ec3b680430bd6061c0c192f71d8e008c152817c80870e840bc92f7022a03b2013c65f000e))) (q (ReplayFast.packedGroup 5 0x4c4481282bd0eb21b34057803300aa131405a800e801b17b4041807c801700140a3400781f2026a002c10100b24baa001c0050202000c0644005800a048c00181fa800b000408f8003000a04bc003814b003a021402a84dd0129001e084800580160014036815f01ca0e5c00380f12d8e243c1888008800f000c036801d00aa16eca91800709ba156437f807e8017000c0fe40078412000c053814a800b002c00380f1000600140a48209021a01e42be85ed1c3e244c471842d07e2134c9ed863d0826117c48788f10966199402080550cfe249c494890d25a221fc4548a7f241e0b0c84e824f2165001626985bb0bda000c0618005041204fc70f891111ce48dc1f6800b00820154001821b0195002e001974b000f134c001800704120212003c0ff0309001626980848007000c002800b000e000c3b79374800b000c200800a8007000c003800d01be0014049809d0402009a002c0130006003406f8007002e08740a0809f000608740a08015016608840024017802a02b4059807104ed004e001800d01be001c09d8133013e013400a80ac801b001c006813304c6011c04f400d8006001c02382d50436003402a81410026100400b803d012600fa009c003000e011c10d8055001a04cc009801783c607840f2808b2ed9004e02382d5012606dc13a82b9077a0e82006c263013d002e003863301020e82002c0770326056c0d680051b9e08c40b34007800e000c06e805100220e8408e808f0016048c2de81e9028d002e135833704320152004c0110239001e02883a1020a01ea001c143026e0364001801b000e0024110804d056e0874142800a8013001c09b80d90286098c001801b003e08740048173056e012c10b820280130a1435f869d00261e4432a82cf001202941398049285a5d14006829f0419004e3ce8013002d007e03081c5008a0a9c151833303960cb4256817f020600843ce4007828604dc001801f00c2001a00fc13701b2050c001801b043a007c11082b7050a024200fc13701b2098c0a180030036087400f8173056e273402582172c4601d4058401f826e036413181430006006c04382850d7e0bd405f80348037098c01c8063016e011c05781c5008a01ac139809f00de0aea001c2630036011c11382d50436007c01f807500060bd40db80bf005a067414289cc803f0174003c1c5008a001a00dc00300a61e6402b804d05e9001e15182a704e6072a000c0070002007a006c02b1c0a00ba000c03b00360034014827f038600c400083ab01ce04a402a808d07b60a5412781f9004a024a000c00d0036010c0008027012d010e018827f001a001c01480a90156) (q (ReplayFast.packedGroup 3 0x24001800d0002001c001800b000a04841ca817b0316053415e81a902550006001800f00020ef40a640018002003c3df800b0302076c0028121000e0074008826b040a04aa008c001003a015400180190331003e001800d801e0af40448054800f001c02a800d0006015415e800f88020262006c01d00be000a003c0010006006401b80f9000e008c050400b801e002c2f68011023a0034135819f0b7a0014a91839503d24c4419b875900aa512c0bb836c801f17b41658003006e001c07c8023014204b2006c00b001a07840678011023a000c1ca8d01057a028a006c0010016004408e85bd000600341ca847b1a02) (ReplayFast.packedGroup 0 0xda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38975 : (runProg 6 (evenMask 217) (s38975,get4 s38975 0) p38975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h30 h56 h64 h76 h78 h87 h88 h91 h92 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3291 124),Z6990,(R u1 Z3 1)⟩,⟨Z927,(R (R Z4356 u22 22) u56 56),(R Z7802 u64 64),Z927⟩,⟨Z1774,(R Z5192 u78 78),Z1774,Z1774⟩,⟨Z2483,Z6328,Z2483,Z2483⟩⟩,⟨⟨Z164,Z3491,(R Z7255 u92 92),Z164⟩,⟨Z1126,Z4798,Z1126,Z1126⟩,⟨Z1959,(R (R Z5439 u22 22) u56 56),Z1959,Z1959⟩,⟨(R Z2651 u56 56),(R Z6484 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z330,Z3710,(R (R Z7382 u16 16) u64 64),Z330⟩,⟨Z1327,(R (R (R Z4958 u12 12) u22 22) u76 76),Z1327,Z1327⟩,⟨Z2088,Z5986,Z2088,Z2088⟩,⟨Z2801,Z6636,Z2801,Z2801⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4054 u12 12) u76 76),(R (R Z7596 u64 64) u92 92),(R u107 Z556 107)⟩,⟨Z1560,(R Z5065 u78 78),Z1560,Z1560⟩,⟨(R u107 Z2270 107),Z6184,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2988 124),(R Z6794 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z3308 124),Z7071,(R u65 Z26 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4626,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1837,Z5268,Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R Z6366 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3545,(R (R Z7297 u16 16) u92 92),(R Z193 u76 76)⟩,⟨(R u87 Z1186 87),Z4867,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1989,Z5742,Z1989,Z1989⟩,⟨(R u124 Z2672 124),(R Z6530 u64 64),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z363,Z3769,Z7412,Z363⟩,⟨Z1358,(R (R Z4990 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6036,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2829 87),(R Z6686 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4092 u12 12) u76 76),(R (R Z7656 u30 30) u88 88),(R (R Z694 u16 16) u30 30)⟩,⟨Z1601,(R (R Z5089 u22 22) u78 78),Z1601,Z1601⟩,⟨(R u109 Z2317 109),Z6222,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R Z6842 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,(R (R Z7179 u16 16) u30 30),(R u1 Z43 1)⟩,⟨Z1003,(R (R Z4740 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1875,Z5366,Z1875,Z1875⟩,⟨(R u49 Z2527 49),(R Z6402 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3591,(R Z7330 u16 16),Z244⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z4914 u12 12) u76 76) u78 78),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2038,Z5774,Z2038,Z2038⟩,⟨(R u113 Z2718 113),(R (R Z6566 u64 64) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z394,Z3825,Z7440,Z394⟩,⟨Z1477,(R (R Z5019 u12 12) u76 76),Z1477,Z1477⟩,⟨Z2201,Z6092,Z2201,Z2201⟩,⟨(R Z2888 u88 88),Z6725,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z775,(R (R Z4119 u12 12) u76 76),(R Z7732 u64 64),Z775⟩,⟨(R u91 Z1617 91),(R Z5141 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2334 45),(R (R Z6260 u16 16) u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3163,Z6870,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3415,Z7225,(R u1 Z91 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4761 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u45 Z1899 45),Z5385,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2574,Z6436,Z2574,Z2574⟩⟩,⟨⟨Z289,Z3653,(R (R Z7356 u16 16) u92 92),Z289⟩,⟨Z1287,(R (R (R Z4933 u12 12) u56 56) u76 76),Z1287,Z1287⟩,⟨Z2064,Z5856,Z2064,Z2064⟩,⟨Z2771,(R (R Z6597 u30 30) u64 64),Z2771,Z2771⟩⟩,⟨⟨Z466,Z3881,(R Z7478 u64 64),Z466⟩,⟨Z1507,(R (R Z5040 u12 12) u76 76),Z1507,Z1507⟩,⟨(R u43 Z2224 43),Z6138,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2964,(R (R Z6767 u16 16) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4212,(R (R Z7775 u30 30) u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,(R Z5164 u78 78),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6294,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3210,(R Z6917 u16 16),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3295 124),(R Z7005 u30 30),(R u1 Z9 1)⟩,⟨Z933,Z4524,(R Z7832 u64 64),Z933⟩,⟨Z1779,Z5201,Z1779,Z1779⟩,⟨(R u49 Z2490 49),Z6336,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z173,Z3498,(R Z7263 u30 30),Z173⟩,⟨Z1130,(R Z4806 u22 22),Z1130,Z1130⟩,⟨Z1967,(R (R Z5484 u22 22) u56 56),Z1967,Z1967⟩,⟨(R u124 Z2659 124),(R Z6494 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3735,(R (R Z7387 u16 16) u64 64),(R u87 Z336 87)⟩,⟨Z1340,(R (R (R (R Z4962 u12 12) u22 22) u56 56) u76 76),Z1340,Z1340⟩,⟨Z2092,(R Z5996 u30 30),Z2092,Z2092⟩,⟨(R (R Z2812 u23 23) u56 56),Z6648,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4061 u12 12) u22 22) u76 76),(R (R Z7633 u88 88) u92 92),(R u45 Z622 45)⟩,⟨(R Z1568 u78 78),(R (R Z5069 u56 56) u78 78),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6194 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2997,Z6801,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z7126,(R u65 Z30 65)⟩,⟨Z991,Z4644,Z991,Z991⟩,⟨Z1856,Z5272,Z1856,Z1856⟩,⟨(R u113 Z2514 113),Z6376,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3551,(R Z7302 u16 16),(R u1 Z201 1)⟩,⟨(R u87 Z1190 87),(R Z4885 u56 56),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1993,Z5756,Z1993,Z1993⟩,⟨Z2681,(R Z6538 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z372,Z3794,(R Z7423 u88 88),Z372⟩,⟨(R u91 Z1400 91),(R (R Z5005 u12 12) u76 76),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2155,Z6048,Z2155,Z2155⟩,⟨Z2834,(R Z6698 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z724,(R (R Z4101 u12 12) u76 76),(R (R Z7688 u30 30) u92 92),Z724⟩,⟨(R u91 Z1605 91),(R (R Z5097 u22 22) u78 78),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2322 109),(R Z6234 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3121 45),(R Z6848 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,(R Z7184 u16 16),(R u65 Z63 65)⟩,⟨Z1007,(R (R Z4745 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1879,Z5371,Z1879,Z1879⟩,⟨(R u49 Z2531 49),(R Z6412 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z3613,(R (R Z7338 u16 16) u88 88),Z262⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (R Z4919 u12 12) u76 76) u78 78),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2046,(R Z5784 u56 56),Z2046,Z2046⟩,⟨(R u113 Z2726 113),(R Z6574 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3847,(R (R Z7444 u30 30) u92 92),(R Z403 u88 88)⟩,⟨(R Z1489 u30 30),(R (R Z5023 u12 12) u76 76),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2205,(R Z6108 u16 16),Z2205,Z2205⟩,⟨(R Z2892 u88 88),(R Z6736 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z813,(R Z4148 u78 78),(R (R Z7739 u30 30) u92 92),Z813⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5146 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2338 45),(R Z6270 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3183 u30 30),(R Z6880 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R Z7232 u88 88),(R u65 Z117 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4767 u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1925 109),Z5391,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2587 49),(R Z6446 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z296,Z3671,(R (R (R Z7361 u16 16) u64 64) u92 92),Z296⟩,⟨Z1299,(R (R Z4939 u12 12) u76 76),Z1299,Z1299⟩,⟨Z2076,Z5958,Z2076,Z2076⟩,⟨Z2776,Z6602,Z2776,Z2776⟩⟩,⟨⟨Z495,Z3886,(R Z7507 u88 88),Z495⟩,⟨Z1515,(R (R Z5045 u12 12) u76 76),Z1515,Z1515⟩,⟨(R u107 Z2230 107),Z6152,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2972 u60 60),(R Z6773 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z883,Z4232,(R Z7779 u30 30),Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5168 u56 56) u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6304 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),(R Z6925 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3299,(R Z7026 u64 64),(R u1 Z18 1)⟩,⟨(R (R Z958 u23 23) u27 27),Z4552,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1784,(R (R Z5218 u22 22) u56 56),Z1784,Z1784⟩,⟨(R u49 Z2495 49),Z6344,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z180,Z3505,(R Z7277 u64 64),Z180⟩,⟨Z1140,(R Z4812 u22 22),Z1140,Z1140⟩,⟨Z1979,(R Z5604 u56 56),Z1979,Z1979⟩,⟨(R u124 Z2663 124),Z6508,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u87 Z346 87),Z3759,(R (R Z7396 u16 16) u64 64),(R u87 Z346 87)⟩,⟨Z1350,(R (R Z4981 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2096,Z6008,Z2096,Z2096⟩,⟨Z2818,Z6662,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4072 u12 12) u76 76),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u109 Z659 109)⟩,⟨Z1572,(R Z5079 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R Z6200 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3090 124),(R (R Z6820 u30 30) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨Z35,Z3321,(R (R Z7144 u30 30) u64 64),Z35⟩,⟨Z995,Z4676,Z995,Z995⟩,⟨Z1862,(R Z5294 u56 56),Z1862,Z1862⟩,⟨(R u113 Z2518 113),Z6384,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3559,(R (R Z7306 u16 16) u64 64),(R u65 Z221 65)⟩,⟨(R u87 Z1194 87),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2006,(R Z5764 u56 56),Z2006,Z2006⟩,⟨(R u49 Z2693 49),(R Z6550 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z380,Z3810,(R Z7432 u88 88),Z380⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R Z5010 u12 12) u76 76),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨Z2177,Z6060,Z2177,Z2177⟩,⟨Z2871,(R Z6710 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4105 u12 12) u56 56) u76 76),(R (R Z7696 u64 64) u92 92),(R Z749 u16 16)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5118 u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2326 109),(R Z6242 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3141 109),(R Z6852 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3380,Z7191,(R u65 Z67 65)⟩,⟨Z1019,(R (R Z4750 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1884,Z5375,Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z6420,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3620,(R (R Z7344 u16 16) u30 30),(R Z271 u22 22)⟩,⟨(R Z1276 u27 27),(R (R Z4924 u12 12) u76 76),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2050,Z5797,Z2050,Z2050⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z6582 u30 30),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R (R Z7452 u64 64) u92 92),(R u1 Z414 1)⟩,⟨Z1493,(R (R Z5028 u12 12) u76 76),Z1493,Z1493⟩,⟨(R u43 Z2213 43),Z6116,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),Z6753,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4168 u78 78),(R Z7757 u92 92),(R (R Z826 u76 76) u78 78)⟩,⟨Z1654,(R Z5151 u78 78),Z1654,Z1654⟩,⟨(R u109 Z2358 109),(R Z6278 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3199,(R Z6892 u30 30),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3458,(R Z7239 u30 30),(R u65 Z127 65)⟩,⟨(R u87 Z1070 87),Z4776,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1943,Z5398,Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R (R Z6460 u30 30) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3680,(R (R Z7365 u16 16) u30 30),Z300⟩,⟨Z1310,(R (R Z4947 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2080,(R Z5966 u16 16),Z2080,Z2080⟩,⟨Z2780,Z6612,Z2780,Z2780⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4012,(R Z7526 u92 92),(R (R Z508 u76 76) u78 78)⟩,⟨Z1546,(R (R Z5050 u12 12) u76 76),Z1546,Z1546⟩,⟨(R u107 Z2237 107),(R Z6166 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2978,(R (R Z6778 u16 16) u64 64),Z2978,Z2978⟩⟩,⟨⟨Z907,Z4250,(R (R Z7786 u30 30) u64 64),Z907⟩,⟨Z1744,(R (R Z5174 u56 56) u78 78),Z1744,Z1744⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6312 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3241,Z6935,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3304,(R (R Z7056 u16 16) u88 88),(R u65 Z22 65)⟩,⟨(R u87 Z969 87),Z4592,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1819 107),Z5246,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),(R Z6356 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3521,(R Z7292 u64 64),(R Z189 u76 76)⟩,⟨(R Z1144 u88 88),Z4860,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1984,Z5652,Z1984,Z1984⟩,⟨(R u124 Z2668 124),Z6520,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z356,Z3763,(R Z7401 u92 92),Z356⟩,⟨(R Z1354 u92 92),(R (R Z4985 u12 12) u76 76),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2100,Z6022,Z2100,Z2100⟩,⟨(R u87 Z2822 87),Z6676,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4080 u12 12) u76 76),(R (R Z7652 u30 30) u88 88),(R Z665 u78 78)⟩,⟨Z1588,(R Z5083 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2313 109),Z6214,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R Z6829 u92 92),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,(R Z7175 u16 16),(R u1 Z39 1)⟩,⟨Z999,(R (R Z4734 u12 12) u76 76),Z999,Z999⟩,⟨Z1867,Z5312,Z1867,Z1867⟩,⟨(R u49 Z2523 49),Z6394,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3582,(R (R Z7322 u16 16) u92 92),(R u65 Z231 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z4910 u12 12) u76 76) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2021,Z5769,Z2021,Z2021⟩,⟨(R u113 Z2708 113),(R Z6558 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,Z3817,Z7436,Z386⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z5014 u12 12) u76 76),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨Z2196,Z6070,Z2196,Z2196⟩,⟨Z2878,(R Z6715 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z758,(R (R Z4114 u12 12) u76 76),(R (R Z7704 u30 30) u64 64),Z758⟩,⟨(R u87 Z1613 87),(R Z5125 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2330 45),(R Z6250 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3150 109),(R Z6862 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,(R Z7201 u64 64),(R u65 Z71 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4757 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1888,Z5380,Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z6428,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z277,Z3637,(R (R Z7352 u16 16) u64 64),Z277⟩,⟨(R u91 Z1281 91),(R (R Z4929 u12 12) u76 76),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2056,(R Z5819 u56 56),Z2056,Z2056⟩,⟨Z2764,(R Z6590 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7459 u30 30),(R u65 Z446 65)⟩,⟨Z1497,(R (R Z5034 u12 12) u76 76),Z1497,Z1497⟩,⟨(R u43 Z2218 43),(R Z6130 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2946,Z6762,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4184 u78 78),(R (R Z7768 u64 64) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5157 u78 78),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R Z2381 u78 78),(R Z6286 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3206,Z6906,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R (R Z7248 u30 30) u92 92),Z141⟩,⟨Z1077,Z4792,Z1077,Z1077⟩,⟨Z1950,Z5407,Z1950,Z1950⟩,⟨(R Z2626 u123 123),(R Z6472 u88 88),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R Z323 u23 23),Z3690,(R (R (R Z7369 u16 16) u30 30) u64 64),(R Z323 u23 23)⟩,⟨Z1317,(R (R (R Z4953 u12 12) u22 22) u76 76),Z1317,Z1317⟩,⟨Z2084,Z5974,Z2084,Z2084⟩,⟨Z2784,Z6624,Z2784,Z2784⟩⟩,⟨⟨Z512,(R (R (R Z4050 u12 12) u76 76) u78 78),(R (R Z7538 u30 30) u64 64),Z512⟩,⟨Z1552,(R Z5057 u78 78),Z1552,Z1552⟩,⟨(R u43 Z2243 43),Z6174,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2984 124),(R Z6784 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z922,Z4308,(R Z7791 u30 30),Z922⟩,⟨Z1756,(R Z5185 u78 78),Z1756,Z1756⟩,⟨Z2478,Z6320,Z2478,Z2478⟩,⟨(R Z3260 u123 123),(R (R Z6973 u30 30) u88 88),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3292,(R Z6999 u92 92),(R u1 Z4 1)⟩,⟨Z930,(R Z4368 u22 22),(R Z7807 u64 64),Z930⟩,⟨Z1775,Z5197,Z1775,Z1775⟩,⟨Z2484,Z6330,Z2484,Z2484⟩⟩,⟨⟨(R Z165 u12 12),Z3493,(R (R Z7256 u64 64) u92 92),(R Z165 u12 12)⟩,⟨Z1127,(R Z4800 u22 22),Z1127,Z1127⟩,⟨Z1962,(R Z5456 u22 22),Z1962,Z1962⟩,⟨(R Z2652 u60 60),(R Z6488 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z332 87),Z3712,(R Z7383 u16 16),(R u87 Z332 87)⟩,⟨(R Z1328 u30 30),(R (R (R Z4959 u12 12) u22 22) u76 76),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2089,(R Z5990 u92 92),Z2089,Z2089⟩,⟨(R (R Z2809 u23 23) u56 56),Z6640,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4055 u12 12) u76 76),(R Z7601 u30 30),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1563,(R Z5066 u78 78),Z1563,Z1563⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6186 u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2989,(R Z6796 u92 92),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3309 124),(R (R Z7109 u30 30) u88 88),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z4628,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1849,Z5269,Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R Z6368 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3546,(R (R Z7298 u16 16) u30 30),Z194⟩,⟨(R u87 Z1187 87),(R Z4872 u56 56),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1990,(R Z5749 u56 56),Z1990,Z1990⟩,⟨Z2673,(R Z6532 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z365,Z3771,(R Z7413 u92 92),Z365⟩,⟨(R Z1359 u92 92),(R (R Z5002 u12 12) u76 76),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,Z6690,Z2830,Z2830⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4096 u12 12) u76 76),(R (R (R Z7659 u30 30) u64 64) u88 88),(R (R Z695 u16 16) u30 30)⟩,⟨Z1602,(R (R Z5093 u22 22) u78 78),Z1602,Z1602⟩,⟨(R u109 Z2319 109),Z6226,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3108 45),(R Z6843 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,(R Z7180 u16 16),(R u1 Z44 1)⟩,⟨Z1004,(R (R Z4741 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1876,Z5367,Z1876,Z1876⟩,⟨(R u49 Z2528 49),(R Z6404 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3595,(R (R (R Z7333 u16 16) u88 88) u92 92),Z247⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z4915 u12 12) u76 76) u78 78),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2041,(R Z5775 u56 56),Z2041,Z2041⟩,⟨(R u113 Z2719 113),(R (R Z6568 u64 64) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z397,Z3830,Z7441,Z397⟩,⟨Z1480,(R (R Z5020 u12 12) u76 76),Z1480,Z1480⟩,⟨Z2202,Z6096,Z2202,Z2202⟩,⟨(R Z2889 u88 88),Z6729,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z776,(R (R Z4120 u12 12) u76 76),(R (R Z7733 u30 30) u92 92),Z776⟩,⟨(R u87 Z1618 87),(R Z5142 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2335 45),(R Z6264 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3179 u64 64),Z6871,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,(R Z7227 u88 88),(R u1 Z100 1)⟩,⟨Z1042,(R Z4763 u78 78),Z1042,Z1042⟩,⟨Z1913,(R Z5386 u56 56),Z1913,Z1913⟩,⟨Z2575,Z6438,Z2575,Z2575⟩⟩,⟨⟨Z292,Z3654,(R (R Z7357 u16 16) u92 92),Z292⟩,⟨(R u91 Z1292 91),(R (R Z4935 u12 12) u76 76),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2067,Z5862,Z2067,Z2067⟩,⟨Z2773,(R (R Z6598 u30 30) u64 64),Z2773,Z2773⟩⟩,⟨⟨Z477,Z3882,(R Z7482 u64 64),Z477⟩,⟨Z1510,(R (R Z5041 u12 12) u76 76),Z1510,Z1510⟩,⟨(R u107 Z2226 107),Z6142,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2965,(R (R Z6769 u16 16) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4216,(R Z7776 u30 30),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5165 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6296,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,(R (R Z6920 u16 16) u88 88),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3296 124),(R (R Z7008 u30 30) u64 64),(R u1 Z12 1)⟩,⟨Z934,Z4532,(R Z7842 u64 64),Z934⟩,⟨Z1780,Z5203,Z1780,Z1780⟩,⟨(R u49 Z2491 49),Z6338,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z174,Z3500,(R (R Z7264 u30 30) u64 64),Z174⟩,⟨Z1131,(R Z4807 u22 22),Z1131,Z1131⟩,⟨Z1969,(R Z5487 u22 22),Z1969,Z1969⟩,⟨Z2660,(R Z6496 u92 92),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z340 87),Z3739,(R (R Z7391 u16 16) u64 64),(R u87 Z340 87)⟩,⟨Z1341,(R (R (R Z4964 u12 12) u22 22) u76 76),Z1341,Z1341⟩,⟨Z2093,Z6000,Z2093,Z2093⟩,⟨Z2815,(R Z6650 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4062 u12 12) u22 22) u76 76),(R (R Z7634 u30 30) u88 88),(R u45 Z628 45)⟩,⟨(R Z1569 u78 78),(R Z5071 u78 78),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2299 45),(R Z6196 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3011 43),(R Z6805 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R Z7138 u30 30),(R u65 Z31 65)⟩,⟨Z992,Z4648,Z992,Z992⟩,⟨Z1858,(R Z5273 u56 56),Z1858,Z1858⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,(R Z7303 u16 16),(R u1 Z206 1)⟩,⟨(R u87 Z1191 87),(R Z4894 u56 56),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1994,(R Z5757 u56 56),Z1994,Z1994⟩,⟨(R u49 Z2682 49),(R Z6540 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3795,(R (R Z7424 u88 88) u92 92),(R Z375 u16 16)⟩,⟨(R u91 Z1403 91),(R (R Z5006 u12 12) u76 76),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨Z2867,Z6702,Z2867,Z2867⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4102 u12 12) u76 76),(R Z7690 u92 92),(R Z746 u16 16)⟩,⟨(R u87 Z1606 87),(R (R (R Z5098 u22 22) u56 56) u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2323 109),(R Z6236 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3134 109),(R Z6849 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,(R Z7186 u16 16),(R u65 Z64 65)⟩,⟨Z1008,(R (R Z4746 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1880,Z5372,Z1880,Z1880⟩,⟨(R u49 Z2532 49),(R Z6414 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3614,(R (R Z7341 u16 16) u88 88),(R Z268 u22 22)⟩,⟨Z1254,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1254,Z1254⟩,⟨Z2047,(R Z5785 u56 56),Z2047,Z2047⟩,⟨Z2731,(R Z6576 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R Z404 u88 88),Z3854,(R Z7447 u92 92),(R Z404 u88 88)⟩,⟨(R Z1490 u30 30),(R (R Z5024 u12 12) u76 76),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2206,Z6110,Z2206,Z2206⟩,⟨Z2893,(R Z6739 u30 30),Z2893,Z2893⟩⟩,⟨⟨Z823,(R Z4156 u78 78),(R (R (R Z7740 u30 30) u64 64) u92 92),Z823⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5147 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),(R Z6272 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3188,(R Z6883 u64 64),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3454,(R Z7236 u88 88),(R u65 Z118 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4768,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1930 109),Z5392,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),(R Z6452 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3672,(R (R Z7362 u16 16) u30 30),(R Z297 u78 78)⟩,⟨Z1305,(R (R Z4942 u12 12) u76 76),Z1305,Z1305⟩,⟨Z2077,Z5960,Z2077,Z2077⟩,⟨Z2777,Z6604,Z2777,Z2777⟩⟩,⟨⟨Z505,(R (R Z3898 u12 12) u76 76),(R (R Z7511 u64 64) u88 88),Z505⟩,⟨Z1516,(R (R Z5046 u12 12) u76 76),Z1516,Z1516⟩,⟨(R u107 Z2232 107),Z6154,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2973 124),(R Z6774 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z904 u22 22),(R Z4240 u56 56),(R (R Z7781 u30 30) u64 64),(R Z904 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5171 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6306,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3236 u64 64),(R Z6926 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3301 124),(R Z7036 u64 64),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),Z4560,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 Z1789 43),Z5237,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2496 49),(R Z6346 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z183,Z3506,Z7281,Z183⟩,⟨Z1141,Z4833,Z1141,Z1141⟩,⟨Z1981,Z5606,Z1981,Z1981⟩,⟨Z2664,Z6510,Z2664,Z2664⟩⟩,⟨⟨Z348,Z3760,(R (R Z7397 u16 16) u64 64),Z348⟩,⟨Z1351,(R (R Z4982 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2097,Z6010,Z2097,Z2097⟩,⟨Z2819,Z6664,Z2819,Z2819⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4077 u12 12) u76 76),(R (R Z7647 u88 88) u92 92),(R u109 Z660 109)⟩,⟨Z1575,(R Z5080 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z6202,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3092 124),(R Z6823 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3322,(R Z7151 u64 64),(R u1 Z36 1)⟩,⟨Z996,Z4704,Z996,Z996⟩,⟨Z1863,Z5298,Z1863,Z1863⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3560,(R (R Z7308 u16 16) u88 88),(R u65 Z225 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z4905 u12 12) u76 76) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2017,Z5766,Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R Z6552 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z381,Z3811,(R (R Z7433 u64 64) u88 88),Z381⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R Z5011 u12 12) u76 76),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨Z2178,(R Z6064 u92 92),Z2178,Z2178⟩,⟨Z2872,(R Z6712 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z750,(R (R (R Z4106 u12 12) u56 56) u76 76),(R Z7697 u30 30),Z750⟩,⟨(R u91 Z1610 91),(R Z5120 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2327 109),(R Z6244 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),(R Z6853 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,(R Z7192 u92 92),(R u65 Z68 65)⟩,⟨Z1025,(R Z4751 u78 78),Z1025,Z1025⟩,⟨Z1885,Z5376,Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z6422,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3632,(R Z7345 u16 16),(R Z272 u22 22)⟩,⟨(R Z1278 u27 27),(R (R Z4926 u12 12) u76 76),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2051,(R Z5798 u56 56),Z2051,Z2051⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z6584 u30 30),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z7453 u30 30),(R u65 Z434 65)⟩,⟨Z1494,(R (R Z5030 u12 12) u76 76),Z1494,Z1494⟩,⟨(R u43 Z2214 43),Z6118,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),(R Z6754 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z827 u78 78),(R Z4170 u78 78),(R (R Z7758 u64 64) u92 92),(R Z827 u78 78)⟩,⟨Z1655,(R Z5152 u78 78),Z1655,Z1655⟩,⟨(R u109 Z2360 109),(R Z6280 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3200,Z6895,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,Z7244,(R u65 Z128 65)⟩,⟨(R u87 Z1071 87),(R Z4780 u56 56),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1944,(R Z5399 u56 56),Z1944,Z1944⟩,⟨(R u113 Z2613 113),(R Z6464 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z309,Z3682,(R (R Z7366 u16 16) u30 30),Z309⟩,⟨Z1311,(R (R (R Z4948 u12 12) u56 56) u76 76),Z1311,Z1311⟩,⟨Z2081,(R Z5968 u16 16),Z2081,Z2081⟩,⟨Z2781,Z6614,Z2781,Z2781⟩⟩,⟨⟨(R Z509 u76 76),Z4029,(R Z7532 u30 30),(R Z509 u76 76)⟩,⟨Z1547,(R (R (R Z5052 u12 12) u56 56) u76 76),Z1547,Z1547⟩,⟨(R u107 Z2239 107),(R Z6168 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2979,Z6779,Z2979,Z2979⟩⟩,⟨⟨(R Z908 u22 22),Z4252,(R Z7787 u30 30),(R Z908 u22 22)⟩,⟨Z1745,(R Z5176 u78 78),Z1745,Z1745⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6314 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3246,Z6943,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,(R (R Z7059 u16 16) u30 30),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4596,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u107 Z1827 107),Z5262,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),Z6358,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z190,Z3522,(R Z7294 u16 16),Z190⟩,⟨(R Z1145 u88 88),Z4861,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1985,(R Z5713 u56 56),Z1985,Z1985⟩,⟨(R u124 Z2669 124),Z6522,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z357,Z3764,(R Z7402 u30 30),Z357⟩,⟨(R Z1355 u92 92),(R (R Z4986 u12 12) u76 76),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2101,Z6024,Z2101,Z2101⟩,⟨(R u87 Z2823 87),Z6678,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z689,(R (R Z4082 u12 12) u76 76),(R (R Z7653 u30 30) u88 88),Z689⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5084 u56 56) u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2314 109),Z6216,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),Z6833,(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,(R (R Z7176 u16 16) u88 88),(R u1 Z40 1)⟩,⟨Z1000,(R (R Z4735 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1869,(R Z5319 u22 22),Z1869,Z1869⟩,⟨(R u49 Z2524 49),Z6396,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3583,(R (R Z7323 u16 16) u30 30),(R u65 Z232 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z4911 u12 12) u76 76) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2025,(R Z5770 u56 56),Z2025,Z2025⟩,⟨(R u113 Z2712 113),(R Z6560 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z388,Z3818,Z7437,Z388⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R Z5015 u12 12) u76 76),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨Z2198,Z6072,Z2198,Z2198⟩,⟨Z2880,(R Z6719 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z772,(R (R Z4116 u12 12) u76 76),Z7716,Z772⟩,⟨Z1614,(R Z5126 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2331 45),(R (R Z6254 u16 16) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3151 109),Z6863,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z87,Z3393,(R Z7214 u64 64),Z87⟩,⟨(R Z1038 u88 88),(R Z4758 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1889,Z5381,Z1889,Z1889⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3639,(R (R (R Z7353 u16 16) u30 30) u92 92),Z283⟩,⟨(R u91 Z1283 91),(R (R Z4930 u12 12) u76 76),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2058,(R Z5828 u56 56),Z2058,Z2058⟩,⟨Z2768,(R Z6592 u30 30),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R (R Z7460 u30 30) u64 64),(R u65 Z449 65)⟩,⟨Z1498,(R (R Z5035 u12 12) u76 76),Z1498,Z1498⟩,⟨(R u43 Z2221 43),(R Z6132 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2952,(R Z6763 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4188 u78 78),(R Z7771 u30 30),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5158 u78 78),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨Z2382,(R Z6288 u16 16),Z2382,Z2382⟩,⟨Z3207,(R Z6907 u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z148,Z3467,(R Z7250 u92 92),Z148⟩,⟨(R u87 Z1082 87),Z4794,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1953,(R Z5408 u56 56),Z1953,Z1953⟩,⟨Z2628,(R Z6476 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z324 u23 23),Z3696,(R Z7375 u16 16),(R Z324 u23 23)⟩,⟨Z1321,(R (R (R Z4955 u12 12) u22 22) u76 76),Z1321,Z1321⟩,⟨Z2085,Z5978,Z2085,Z2085⟩,⟨Z2785,(R Z6626 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4051 u12 12) u76 76) u78 78),(R Z7578 u92 92),(R u43 Z530 43)⟩,⟨Z1554,(R Z5060 u78 78),Z1554,Z1554⟩,⟨(R u43 Z2244 43),Z6176,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2985 124),Z6787,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z923,Z4312,(R (R Z7793 u30 30) u64 64),Z923⟩,⟨Z1768,(R Z5186 u78 78),Z1768,Z1768⟩,⟨Z2479,Z6322,Z2479,Z2479⟩,⟨Z3261,(R Z6976 u88 88),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3293,(R (R Z7000 u64 64) u92 92),(R u1 Z5 1)⟩,⟨Z931,Z4516,(R Z7814 u64 64),Z931⟩,⟨Z1776,Z5198,Z1776,Z1776⟩,⟨Z2485,Z6332,Z2485,Z2485⟩⟩,⟨⟨(R Z166 u12 12),Z3495,(R Z7257 u30 30),(R Z166 u12 12)⟩,⟨Z1128,(R Z4802 u22 22),Z1128,Z1128⟩,⟨Z1964,(R (R Z5460 u22 22) u56 56),Z1964,Z1964⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6490 u64 64) u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u87 Z334 87),Z3713,(R Z7384 u16 16),(R u87 Z334 87)⟩,⟨Z1338,(R (R (R Z4960 u12 12) u22 22) u76 76),Z1338,Z1338⟩,⟨Z2090,(R Z5992 u92 92),Z2090,Z2090⟩,⟨(R (R Z2810 u23 23) u56 56),Z6642,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4056 u12 12) u76 76),(R (R Z7604 u30 30) u64 64),(R u107 (R u91 Z558 91) 107)⟩,⟨(R Z1566 u78 78),(R Z5067 u78 78),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u107 Z2273 107),(R Z6188 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2990,(R Z6797 u30 30),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3310,(R Z7112 u88 88),(R u65 Z28 65)⟩,⟨Z989,Z4632,Z989,Z989⟩,⟨Z1850,Z5270,Z1850,Z1850⟩,⟨(R u113 Z2512 113),Z6370,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3547,(R Z7299 u16 16),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),Z4878,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1991,Z5753,Z1991,Z1991⟩,⟨(R u124 Z2674 124),(R (R Z6534 u30 30) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z366,Z3774,Z7421,Z366⟩,⟨(R u91 Z1397 91),(R (R Z5003 u12 12) u76 76),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2831 87),Z6692,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4098 u12 12) u76 76),(R (R Z7677 u64 64) u88 88),(R Z696 u30 30)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z5094 u22 22) u78 78),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2320 109),(R Z6230 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3113 45),(R Z6846 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,(R Z7181 u16 16),(R u1 Z45 1)⟩,⟨Z1005,(R (R Z4742 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1877,Z5368,Z1877,Z1877⟩,⟨(R u49 Z2529 49),Z6406,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z249,Z3596,(R (R (R Z7334 u16 16) u30 30) u88 88),Z249⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z4916 u12 12) u76 76) u78 78),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2043,Z5778,Z2043,Z2043⟩,⟨(R u113 Z2720 113),(R Z6570 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3842,Z7442,(R Z400 u88 88)⟩,⟨Z1483,(R (R Z5021 u12 12) u76 76),Z1483,Z1483⟩,⟨Z2203,Z6102,Z2203,Z2203⟩,⟨(R Z2890 u88 88),(R Z6730 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z811,(R Z4124 u78 78),(R (R Z7736 u30 30) u92 92),Z811⟩,⟨Z1625,(R Z5143 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2336 45),(R Z6266 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6872,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3418,(R (R Z7228 u88 88) u92 92),(R u65 Z115 65)⟩,⟨Z1062,(R (R Z4764 u56 56) u78 78),Z1062,Z1062⟩,⟨(R u109 Z1918 109),Z5389,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),Z6442,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3661,(R (R Z7358 u16 16) u92 92),(R Z294 u78 78)⟩,⟨(R u91 Z1293 91),(R (R Z4936 u12 12) u76 76),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R Z2074 u56 56),Z5895,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2774,(R (R Z6599 u30 30) u64 64),Z2774,Z2774⟩⟩,⟨⟨Z478,Z3884,(R Z7488 u64 64),Z478⟩,⟨Z1513,(R (R Z5042 u12 12) u76 76),Z1513,Z1513⟩,⟨(R u107 Z2227 107),Z6146,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2970 u60 60),(R (R Z6770 u16 16) u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4220,(R Z7777 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5166 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6298,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3232 u64 64),(R (R Z6922 u16 16) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3297 124),Z7016,(R u1 Z14 1)⟩,⟨Z936,(R Z4540 u56 56),Z936,Z936⟩,⟨Z1781,(R Z5214 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2492 49),Z6340,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z177,Z3501,(R Z7271 u64 64),Z177⟩,⟨Z1138,(R Z4808 u22 22),Z1138,Z1138⟩,⟨Z1972,(R (R Z5495 u22 22) u56 56),Z1972,Z1972⟩,⟨Z2661,(R Z6498 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R u87 Z343 87),Z3756,(R Z7393 u16 16),(R u87 Z343 87)⟩,⟨Z1342,(R (R (R Z4965 u12 12) u22 22) u76 76),Z1342,Z1342⟩,⟨Z2094,Z6002,Z2094,Z2094⟩,⟨Z2816,Z6654,Z2816,Z2816⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4063 u12 12) u22 22) u76 76),(R Z7641 u88 88),(R u45 Z634 45)⟩,⟨(R Z1570 u78 78),(R Z5077 u78 78),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2300 45),(R Z6198 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3016 43),Z6812,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R Z7139 u30 30),(R u65 Z32 65)⟩,⟨Z993,Z4673,Z993,Z993⟩,⟨Z1859,(R Z5281 u56 56),Z1859,Z1859⟩,⟨(R u113 Z2516 113),Z6380,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3555,(R Z7304 u16 16),(R u1 Z211 1)⟩,⟨(R u87 Z1192 87),Z4896,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1995,Z5761,Z1995,Z1995⟩,⟨(R u49 Z2687 49),(R Z6542 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3799,(R (R Z7425 u30 30) u88 88),(R Z377 u16 16)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R Z5007 u12 12) u76 76),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨Z2175,Z6052,Z2175,Z2175⟩,⟨Z2868,(R Z6706 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4103 u12 12) u76 76),(R Z7693 u92 92),(R Z747 u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z5101 u22 22) u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2324 109),(R Z6238 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3137 109),(R Z6850 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,(R (R Z7187 u16 16) u64 64),(R u65 Z65 65)⟩,⟨Z1009,(R (R (R Z4747 u12 12) u56 56) u76 76),Z1009,Z1009⟩,⟨Z1882,Z5373,Z1882,Z1882⟩,⟨(R u113 Z2549 113),(R Z6416 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z269,Z3615,(R (R (R Z7342 u16 16) u64 64) u88 88),Z269⟩,⟨Z1260,(R (R Z4921 u12 12) u76 76),Z1260,Z1260⟩,⟨Z2048,(R Z5792 u56 56),Z2048,Z2048⟩,⟨Z2734,(R Z6578 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R Z405 u88 88),Z3861,(R Z7448 u92 92),(R Z405 u88 88)⟩,⟨(R Z1491 u30 30),(R (R (R Z5025 u12 12) u56 56) u76 76),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2210 43),Z6112,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u49 Z2902 49),Z6742,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4160 u78 78),(R Z7752 u92 92),(R (R Z824 u76 76) u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5149 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6274 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3195,(R Z6885 u16 16),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3455,(R (R Z7237 u64 64) u88 88),(R u65 Z125 65)⟩,⟨(R Z1067 u22 22),(R Z4769 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1931 109),(R Z5393 u56 56),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3675,(R (R Z7363 u16 16) u30 30),(R Z298 u78 78)⟩,⟨Z1307,(R (R Z4944 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2078,Z5962,Z2078,Z2078⟩,⟨Z2778,Z6606,Z2778,Z2778⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z3974 u12 12) u76 76),Z7520,(R (R Z506 u76 76) u78 78)⟩,⟨Z1517,(R (R (R Z5047 u12 12) u56 56) u76 76),Z1517,Z1517⟩,⟨(R u107 Z2234 107),Z6156,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2975 124),(R Z6775 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z905 u22 22),Z4246,(R Z7782 u30 30),(R Z905 u22 22)⟩,⟨Z1731,(R Z5172 u78 78),Z1731,Z1731⟩,⟨Z2435,Z6308,Z2435,Z2435⟩,⟨Z3237,(R Z6930 u16 16),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3302 124),(R Z7037 u16 16),(R u65 Z20 65)⟩,⟨(R Z960 u27 27),Z4572,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1815 107),Z5242,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2499 49),(R Z6348 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z186,Z3517,Z7288,Z186⟩,⟨(R Z1142 u88 88),Z4849,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1982,Z5612,Z1982,Z1982⟩,⟨(R u124 Z2665 124),Z6514,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z353,Z3761,(R Z7399 u88 88),Z353⟩,⟨Z1352,(R (R Z4983 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2098,Z6014,Z2098,Z2098⟩,⟨(R u87 Z2820 87),(R Z6670 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4078 u12 12) u76 76),(R (R Z7650 u88 88) u92 92),(R u109 Z663 109)⟩,⟨Z1576,(R Z5081 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2311 45),Z6206,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3095 124),(R Z6824 u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,Z7152,(R u1 Z37 1)⟩,⟨Z997,(R Z4716 u56 56),Z997,Z997⟩,⟨Z1864,Z5305,Z1864,Z1864⟩,⟨(R u113 Z2521 113),Z6388,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,(R (R Z7311 u16 16) u30 30),(R u65 Z226 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R (R Z4906 u12 12) u22 22) u76 76) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2018,Z5767,Z2018,Z2018⟩,⟨(R u49 Z2699 49),(R Z6554 u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z383,Z3813,(R Z7434 u92 92),Z383⟩,⟨(R (R u91 Z1412 91) u123 123),(R (R Z5012 u12 12) u76 76),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨Z2180,(R Z6066 u30 30),Z2180,Z2180⟩,⟨Z2874,Z6713,Z2874,Z2874⟩⟩,⟨⟨Z752,(R (R (R Z4107 u12 12) u56 56) u76 76),(R Z7701 u30 30),Z752⟩,⟨(R u91 Z1611 91),(R Z5121 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2328 109),(R (R Z6246 u16 16) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3145 109),(R (R Z6855 u30 30) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3384,(R Z7193 u30 30),(R u65 Z69 65)⟩,⟨Z1031,(R Z4752 u78 78),Z1031,Z1031⟩,⟨Z1886,Z5377,Z1886,Z1886⟩,⟨(R u113 Z2553 113),Z6424,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3633,(R Z7347 u16 16),(R Z273 u22 22)⟩,⟨Z1279,(R (R Z4927 u12 12) u76 76),Z1279,Z1279⟩,⟨Z2053,(R Z5807 u56 56),Z2053,Z2053⟩,⟨(R Z2759 u22 22),(R Z6586 u30 30),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R Z7456 u30 30),(R u65 Z437 65)⟩,⟨Z1495,(R (R Z5031 u12 12) u76 76),Z1495,Z1495⟩,⟨(R u43 Z2216 43),(R Z6124 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2937 113),(R Z6755 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z828 u76 76),(R Z4172 u78 78),(R (R Z7762 u64 64) u92 92),(R Z828 u76 76)⟩,⟨Z1661,(R (R Z5153 u56 56) u78 78),Z1661,Z1661⟩,⟨(R u109 Z2361 109),(R Z6282 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3202,(R Z6900 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,Z7246,(R u65 Z130 65)⟩,⟨(R u87 Z1072 87),Z4788,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1946,Z5402,Z1946,Z1946⟩,⟨(R u113 Z2614 113),(R Z6466 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z318,Z3684,(R (R Z7367 u16 16) u30 30),Z318⟩,⟨Z1315,(R (R Z4950 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2082,Z5970,Z2082,Z2082⟩,⟨Z2782,Z6616,Z2782,Z2782⟩⟩,⟨⟨(R Z510 u78 78),Z4031,(R Z7534 u30 30),(R Z510 u78 78)⟩,⟨Z1549,(R (R (R Z5053 u12 12) u56 56) u76 76),Z1549,Z1549⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6170 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z2982,(R Z6781 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z920,Z4272,(R Z7788 u30 30),Z920⟩,⟨Z1754,(R Z5177 u78 78),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6316 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3252,Z6944,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,(R Z7062 u16 16),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4616,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u107 Z1828 107),(R Z5264 u56 56),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),(R Z6362 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3524,(R (R Z7295 u16 16) u88 88),(R Z191 u76 76)⟩,⟨(R Z1147 u88 88),Z4863,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1986,(R Z5721 u56 56),Z1986,Z1986⟩,⟨Z2670,Z6526,Z2670,Z2670⟩⟩,⟨⟨Z359,Z3765,Z7406,Z359⟩,⟨(R Z1356 u92 92),(R (R (R Z4987 u12 12) u56 56) u76 76),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2102,(R Z6026 u64 64),Z2102,Z2102⟩,⟨Z2827,Z6682,Z2827,Z2827⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4084 u12 12) u76 76),(R (R Z7654 u30 30) u88 88),(R (R Z692 u16 16) u30 30)⟩,⟨(R u91 Z1599 91),(R Z5086 u78 78),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),Z6837,(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R Z7177 u16 16),(R u1 Z41 1)⟩,⟨Z1001,(R (R (R Z4736 u12 12) u22 22) u76 76),Z1001,Z1001⟩,⟨Z1870,(R Z5321 u22 22),Z1870,Z1870⟩,⟨(R u49 Z2525 49),(R Z6398 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3585,(R Z7325 u16 16),(R u65 Z233 65)⟩,⟨Z1218,(R (R (R Z4912 u12 12) u76 76) u78 78),Z1218,Z1218⟩,⟨Z2028,Z5772,Z2028,Z2028⟩,⟨(R u113 Z2713 113),(R Z6562 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z390,Z3821,Z7438,Z390⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5016 u12 12) u76 76),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2199,Z6076,Z2199,Z2199⟩,⟨Z2883,(R Z6721 u92 92),Z2883,Z2883⟩⟩,⟨⟨Z773,(R (R Z4117 u12 12) u76 76),Z7721,Z773⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5138 u78 78),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2332 45),(R (R Z6256 u16 16) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3153,(R Z6868 u64 64),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z88,Z3395,Z7216,Z88⟩,⟨(R Z1039 u92 92),(R Z4759 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1890,Z5382,Z1890,Z1890⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3641,(R (R Z7354 u16 16) u92 92),Z285⟩,⟨(R u91 Z1284 91),(R (R Z4931 u12 12) u76 76),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2060,(R Z5843 u56 56),Z2060,Z2060⟩,⟨Z2769,(R Z6594 u30 30),Z2769,Z2769⟩⟩,⟨⟨Z455,Z3879,(R Z7473 u64 64),Z455⟩,⟨Z1499,(R (R Z5036 u12 12) u76 76),Z1499,Z1499⟩,⟨(R u43 Z2222 43),(R Z6134 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2953,(R Z6764 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4192,(R Z7772 u30 30),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1674 u92 92),(R Z5160 u78 78),(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6290 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3208,Z6915,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z160,Z3488,(R Z7251 u92 92),Z160⟩,⟨(R u87 Z1083 87),(R Z4795 u56 56),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1955,(R Z5433 u22 22),Z1955,Z1955⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6478 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z325 u23 23),Z3707,(R (R Z7376 u16 16) u64 64),(R Z325 u23 23)⟩,⟨Z1322,(R (R (R Z4956 u12 12) u22 22) u76 76),Z1322,Z1322⟩,⟨Z2086,Z5980,Z2086,Z2086⟩,⟨Z2786,Z6632,Z2786,Z2786⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4052 u12 12) u76 76) u78 78),Z7586,(R u107 Z551 107)⟩,⟨Z1556,(R Z5063 u78 78),Z1556,Z1556⟩,⟨(R u43 Z2247 43),Z6178,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2986 124),Z6788,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z924,(R Z4336 u22 22),(R (R Z7795 u30 30) u64 64),Z924⟩,⟨Z1770,(R (R Z5188 u56 56) u78 78),Z1770,Z1770⟩,⟨Z2481,Z6324,Z2481,Z2481⟩,⟨(R Z3262 u123 123),(R (R Z6981 u64 64) u88 88),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3294,(R Z7003 u30 30),(R u1 Z8 1)⟩,⟨Z932,Z4520,(R Z7822 u64 64),Z932⟩,⟨Z1778,Z5200,Z1778,Z1778⟩,⟨Z2486,Z6334,Z2486,Z2486⟩⟩,⟨⟨(R Z167 u12 12),Z3496,(R Z7260 u30 30),(R Z167 u12 12)⟩,⟨Z1129,(R Z4805 u22 22),Z1129,Z1129⟩,⟨Z1965,(R Z5482 u22 22),Z1965,Z1965⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6492 u64 64) u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z335,Z3733,(R Z7386 u16 16),Z335⟩,⟨Z1339,(R (R (R Z4961 u12 12) u22 22) u76 76),Z1339,Z1339⟩,⟨Z2091,(R Z5994 u30 30),Z2091,Z2091⟩,⟨(R (R Z2811 u23 23) u56 56),Z6644,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z618,(R (R Z4060 u12 12) u76 76),(R Z7632 u64 64),Z618⟩,⟨Z1567,(R Z5068 u78 78),Z1567,Z1567⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6190,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2991,Z6800,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3314,(R (R Z7117 u64 64) u88 88),(R u65 Z29 65)⟩,⟨Z990,(R Z4636 u56 56),Z990,Z990⟩,⟨Z1853,Z5271,Z1853,Z1853⟩,⟨(R u113 Z2513 113),Z6374,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3550,(R Z7301 u16 16),(R u1 Z200 1)⟩,⟨(R u87 Z1189 87),(R Z4879 u56 56),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1992,Z5754,Z1992,Z1992⟩,⟨Z2677,(R (R Z6536 u30 30) u92 92),Z2677,Z2677⟩⟩,⟨⟨Z369,Z3793,(R Z7422 u64 64),Z369⟩,⟨(R u91 Z1398 91),(R (R Z5004 u12 12) u76 76),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6044,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2833 87),Z6696,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4100 u12 12) u76 76),(R (R Z7681 u64 64) u88 88),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 Z1604 91),(R (R Z5096 u22 22) u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2321 109),(R Z6232 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3115 45),(R (R Z6847 u64 64) u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,(R Z7182 u16 16),(R u65 Z62 65)⟩,⟨Z1006,(R (R Z4743 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1878,(R Z5369 u56 56),Z1878,Z1878⟩,⟨(R u49 Z2530 49),(R Z6410 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z256,Z3606,(R (R Z7337 u16 16) u88 88),Z256⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2044,(R Z5779 u56 56),Z2044,Z2044⟩,⟨(R u113 Z2725 113),(R Z6572 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3845,(R Z7443 u64 64),(R Z402 u88 88)⟩,⟨Z1484,(R (R Z5022 u12 12) u76 76),Z1484,Z1484⟩,⟨Z2204,(R Z6106 u16 16),Z2204,Z2204⟩,⟨(R Z2891 u88 88),(R Z6732 u16 16),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z812,(R (R Z4132 u22 22) u78 78),(R (R Z7737 u30 30) u92 92),Z812⟩,⟨Z1630,(R (R Z5144 u56 56) u78 78),Z1630,Z1630⟩,⟨(R u45 Z2337 45),(R Z6269 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6873 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3451,(R (R Z7229 u30 30) u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4766 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1924 109),Z5390,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z6444,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3670,(R (R Z7360 u16 16) u92 92),(R Z295 u78 78)⟩,⟨(R u91 Z1296 91),(R (R (R Z4937 u12 12) u22 22) u76 76),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R Z2075 u56 56),Z5956,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2775,(R (R Z6600 u30 30) u64 64),Z2775,Z2775⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R (R Z7502 u88 88) u92 92),(R Z483 u12 12)⟩,⟨Z1514,(R (R (R Z5043 u12 12) u56 56) u76 76),Z1514,Z1514⟩,⟨(R u107 Z2228 107),Z6148,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2971,(R Z6772 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4224,(R Z7778 u30 30),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6300,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),(R (R Z6923 u16 16) u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3298,Z7025,(R u1 Z16 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4548,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1782,(R Z5216 u22 22),Z1782,Z1782⟩,⟨(R u49 Z2493 49),Z6342,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z179,Z3503,Z7276,Z179⟩,⟨Z1139,(R Z4811 u22 22),Z1139,Z1139⟩,⟨Z1975,(R (R Z5505 u22 22) u56 56),Z1975,Z1975⟩,⟨(R u124 Z2662 124),Z6506,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u87 Z345 87),Z3758,(R (R Z7394 u16 16) u64 64),(R u87 Z345 87)⟩,⟨Z1343,(R (R Z4980 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2095,Z6006,Z2095,Z2095⟩,⟨(R u87 Z2817 87),Z6656,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4064 u12 12) u22 22) u76 76),(R (R Z7642 u64 64) u88 88),(R u109 Z657 109)⟩,⟨(R Z1571 u78 78),(R Z5078 u78 78),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2301 45),(R Z6199 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3089 124),(R (R Z6819 u88 88) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,(R Z7141 u30 30),(R u65 Z34 65)⟩,⟨Z994,Z4675,Z994,Z994⟩,⟨Z1861,(R Z5288 u56 56),Z1861,Z1861⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3557,(R Z7305 u16 16),(R u1 Z213 1)⟩,⟨(R u87 Z1193 87),Z4897,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1996,Z5763,Z1996,Z1996⟩,⟨(R u49 Z2688 49),(R Z6546 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3800,(R Z7429 u88 88),(R Z379 u16 16)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R Z5008 u12 12) u56 56) u76 76),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨Z2176,(R Z6056 u88 88),Z2176,Z2176⟩,⟨Z2869,(R Z6708 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4104 u12 12) u76 76),(R Z7695 u92 92),(R Z748 u16 16)⟩,⟨Z1608,(R Z5116 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2325 109),(R Z6240 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3139 109),(R Z6851 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,(R Z7190 u88 88),(R u65 Z66 65)⟩,⟨Z1018,(R (R Z4749 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1883,Z5374,Z1883,Z1883⟩,⟨(R u113 Z2550 113),Z6418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3618,(R (R Z7343 u16 16) u92 92),(R Z270 u22 22)⟩,⟨(R Z1275 u27 27),(R (R (R Z4922 u12 12) u22 22) u76 76),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2049,Z5795,Z2049,Z2049⟩,⟨(R Z2755 u56 56),(R Z6580 u30 30),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z406,Z3866,(R Z7451 u92 92),Z406⟩,⟨Z1492,(R (R Z5027 u12 12) u76 76),Z1492,Z1492⟩,⟨(R u43 Z2212 43),Z6114,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2908 49),(R Z6747 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4166 u78 78),(R (R Z7753 u64 64) u92 92),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5150 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6276 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3197,(R Z6889 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3456,(R Z7238 u92 92),(R u65 Z126 65)⟩,⟨(R Z1068 u23 23),Z4774,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1939,Z5396,Z1939,Z1939⟩,⟨(R u113 Z2604 113),(R (R Z6458 u30 30) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3677,(R (R Z7364 u16 16) u30 30),(R Z299 u78 78)⟩,⟨Z1309,(R (R Z4946 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2079,Z5964,Z2079,Z2079⟩,⟨Z2779,Z6610,Z2779,Z2779⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z3976 u12 12) u76 76),(R (R Z7522 u30 30) u92 92),(R (R Z507 u76 76) u78 78)⟩,⟨Z1518,(R (R Z5049 u12 12) u76 76),Z1518,Z1518⟩,⟨(R u107 Z2235 107),Z6158,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2976 124),(R Z6777 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z906 u22 22),Z4248,(R Z7783 u30 30),(R Z906 u22 22)⟩,⟨Z1742,(R Z5173 u78 78),Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R Z6310 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3239,(R (R Z6931 u16 16) u64 64),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3303 124),(R Z7052 u64 64),(R u65 Z21 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R Z4576 u56 56),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u107 Z1818 107),(R Z5243 u56 56),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2505 49),Z6350,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3519,(R Z7289 u64 64),(R Z188 u76 76)⟩,⟨(R Z1143 u88 88),Z4859,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1983,Z5638,Z1983,Z1983⟩,⟨Z2666,Z6518,Z2666,Z2666⟩⟩,⟨⟨Z354,Z3762,Z7400,Z354⟩,⟨Z1353,(R (R Z4984 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2099,Z6016,Z2099,Z2099⟩,⟨Z2821,Z6674,Z2821,Z2821⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4079 u12 12) u76 76),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u109 Z664 109)⟩,⟨Z1582,(R Z5082 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z6208,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z6828 u64 64) u88 88),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,(R Z7173 u16 16),(R u1 Z38 1)⟩,⟨Z998,(R (R (R Z4733 u12 12) u76 76) u78 78),Z998,Z998⟩,⟨Z1866,(R Z5309 u56 56),Z1866,Z1866⟩,⟨Z2522,Z6390,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3581,(R (R Z7319 u16 16) u64 64),(R u65 Z227 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z4908 u12 12) u76 76) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2020,Z5768,Z2020,Z2020⟩,⟨(R u49 Z2700 49),(R Z6556 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z384,Z3816,(R Z7435 u30 30),Z384⟩,⟨Z1424,(R (R Z5013 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2195,(R Z6068 u30 30),Z2195,Z2195⟩,⟨Z2877,Z6714,Z2877,Z2877⟩⟩,⟨⟨Z755,(R (R (R Z4108 u12 12) u56 56) u76 76),(R Z7703 u30 30),Z755⟩,⟨(R u87 Z1612 87),(R Z5122 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2329,(R (R Z6248 u16 16) u88 88),Z2329,Z2329⟩,⟨(R u109 Z3147 109),Z6857,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3388,Z7200,(R u65 Z70 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4753 u22 22) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1887,(R Z5378 u56 56),Z1887,Z1887⟩,⟨(R u113 Z2554 113),Z6426,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z276,Z3635,(R Z7351 u16 16),Z276⟩,⟨(R Z1280 u27 27),(R (R Z4928 u12 12) u76 76),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2054,Z5818,Z2054,Z2054⟩,⟨Z2762,(R Z6588 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R Z7457 u30 30),(R u65 Z440 65)⟩,⟨Z1496,(R (R (R Z5032 u12 12) u56 56) u76 76),Z1496,Z1496⟩,⟨(R u43 Z2217 43),Z6126,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2942 u123 123),Z6758,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4176 u56 56) u78 78),(R Z7764 u92 92),(R (R Z829 u76 76) u78 78)⟩,⟨Z1667,(R Z5156 u78 78),Z1667,Z1667⟩,⟨(R u109 Z2363 109),(R Z6284 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3205,(R Z6901 u16 16),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z139,Z3464,(R Z7247 u64 64),Z139⟩,⟨Z1076,Z4791,Z1076,Z1076⟩,⟨Z1947,(R Z5404 u56 56),Z1947,Z1947⟩,⟨(R u113 Z2617 113),(R Z6468 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3688,(R (R Z7368 u16 16) u30 30),(R Z321 u23 23)⟩,⟨Z1316,(R (R Z4951 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨Z2783,Z6618,Z2783,Z2783⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4049 u12 12) u76 76) u78 78),(R Z7535 u30 30),(R (R Z511 u76 76) u78 78)⟩,⟨Z1550,(R (R Z5056 u12 12) u76 76),Z1550,Z1550⟩,⟨Z2242,(R Z6172 u16 16),Z2242,Z2242⟩,⟨(R u124 Z2983 124),Z6782,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z921,Z4296,(R (R Z7790 u30 30) u64 64),Z921⟩,⟨Z1755,(R (R Z5183 u56 56) u78 78),Z1755,Z1755⟩,⟨Z2476,Z6318,Z2476,Z2476⟩,⟨(R Z3258 u123 123),(R Z6945 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3307 124),(R (R Z7067 u16 16) u64 64),(R u65 Z25 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4624,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1833,Z5267,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z6364 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3525,(R Z7296 u16 16),(R Z192 u76 76)⟩,⟨(R u87 Z1185 87),(R Z4864 u56 56),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1988,(R Z5739 u56 56),Z1988,Z1988⟩,⟨(R u124 Z2671 124),Z6528,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z360,Z3767,(R Z7410 u64 64),Z360⟩,⟨(R Z1357 u92 92),(R (R Z4989 u12 12) u76 76),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6032,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2828 87),Z6684,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4088 u12 12) u76 76),(R (R Z7655 u30 30) u88 88),(R Z693 u16 16)⟩,⟨(R u87 Z1600 87),(R Z5087 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2316 109),Z6220,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u123 123) 124),(R (R Z6839 u30 30) u92 92),(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,(R (R Z7178 u16 16) u92 92),(R u1 Z42 1)⟩,⟨Z1002,(R (R Z4738 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1873,Z5363,Z1873,Z1873⟩,⟨(R u49 Z2526 49),(R Z6400 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,(R Z7326 u16 16),(R u65 Z239 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2032,Z5773,Z2032,Z2032⟩,⟨(R u113 Z2714 113),(R Z6564 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,Z3823,Z7439,Z392⟩,⟨Z1466,(R (R (R Z5017 u12 12) u56 56) u76 76),Z1466,Z1466⟩,⟨Z2200,Z6084,Z2200,Z2200⟩,⟨Z2887,(R Z6722 u30 30),Z2887,Z2887⟩⟩,⟨⟨Z774,(R (R Z4118 u12 12) u76 76),Z7728,Z774⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5139 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2333 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z6869,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,(R Z7217 u92 92),(R u1 Z89 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4760 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 Z1892 45),Z5383,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z286,Z3652,(R (R Z7355 u16 16) u92 92),Z286⟩,⟨Z1286,(R (R Z4932 u12 12) u76 76),Z1286,Z1286⟩,⟨Z2062,Z5855,Z2062,Z2062⟩,⟨Z2770,(R Z6596 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z459,Z3880,Z7477,Z459⟩,⟨Z1506,(R (R (R Z5038 u12 12) u56 56) u76 76),Z1506,Z1506⟩,⟨(R u43 Z2223 43),(R Z6136 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2963,(R Z6766 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4196 u22 22),(R Z7774 u30 30),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1676 u88 88) u92 92),(R (R Z5161 u56 56) u78 78),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6292 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3209,(R Z6916 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3489,(R Z7253 u92 92),(R Z162 u12 12)⟩,⟨Z1093,Z4797,Z1093,Z1093⟩,⟨Z1956,(R Z5435 u22 22),Z1956,Z1956⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6480 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u87 Z329 87),Z3708,(R Z7377 u16 16),(R u87 Z329 87)⟩,⟨Z1323,(R (R (R Z4957 u12 12) u22 22) u76 76),Z1323,Z1323⟩,⟨Z2087,(R Z5984 u88 88),Z2087,Z2087⟩,⟨Z2787,Z6634,Z2787,Z2787⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4053 u12 12) u76 76),(R Z7595 u92 92),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1558,(R Z5064 u78 78),Z1558,Z1558⟩,⟨(R u107 Z2269 107),Z6182,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2987 124),(R Z6792 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z926,(R Z4340 u22 22),(R (R Z7796 u30 30) u64 64),Z926⟩,⟨Z1771,(R (R Z5189 u56 56) u78 78),Z1771,Z1771⟩,⟨Z2482,Z6326,Z2482,Z2482⟩,⟨(R Z3263 u123 123),(R Z6982 u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38975 ok38975)
