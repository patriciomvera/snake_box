import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s17047 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7527172396562072010796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 828759099599880230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 794719) (lf 3457357)) (node (node (lf 13624270987) (lf 8265096221399022469198) (lf 13624270987) (lf 13624270987)) (lf 8523341855) (lf 132506789159081) (lf 107214598815774)) (node (node (lf 10000416900) (lf 738678309214519308) (lf 10000416900) (lf 10000416900)) (lf 100344237589254090412032012) (lf 8389599349) (lf 1144027568137027662)) (node (node (lf 1026915284114751620) (lf 1507476) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 974871) (lf 1139544861982818492) (lf 819749700784979998))) (node (node (node (lf 1089541) (lf 9298276000423524368428) (lf 1089541) (lf 1089541)) (node (lf 7449436175) (lf 1062950678538584106) (lf 7449436175) (lf 7449436175)) (lf 123709958095008) (lf 3375457)) (node (node (lf 1171471) (lf 9298276022413756923988) (lf 1171471) (lf 1171471)) (lf 1613893) (lf 68727060930637) (lf 100067102187564)) (node (node (lf 18790662152) (lf 846770197829599244) (lf 18790662152) (lf 18790662152)) (lf 113813078204559) (lf 1135043461982748884) (lf 1117024662070427760)) (node (node (lf 26940786647049) (lf 103365100175396) (lf 26940786647049) (lf 26940786647049)) (lf 729173) (lf 3350935) (lf 8265042151815214858270))) (node (node (node (lf 2617319431) (lf 1080980471016194132) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 12349489202) (lf 1466419) (lf 1466419)) (lf 7315693605) (lf 3408249)) (node (node (lf 9346855575561) (lf 14161412144) (lf 9346855575561) (lf 9346855575561)) (lf 13490512007) (lf 1957999) (lf 131953610481776)) (node (node (lf 19059671052) (lf 792721504877281294) (lf 19059671052) (lf 19059671052)) (lf 62127843434513) (lf 1693419988264583256) (lf 819749699845455888)) (node (node (lf 128104447385737) (lf 101166882226224) (lf 128104447385737) (lf 128104447385737)) (lf 761883) (lf 3473693) (lf 9371954882630858309662))) (node (node (node (lf 4899282953) (lf 9371873840927309676616) (lf 4899282953) (lf 4899282953)) (node (lf 12416630952) (lf 130857453863016) (lf 12416630952) (lf 12416630952)) (lf 15638257831) (lf 3408255)) (node (node (lf 97316511015049) (lf 6493992579054663139336) (lf 97316511015049) (lf 97316511015049)) (lf 1044953874296258696) (lf 1144045712696983758) (lf 1144024269602144328)) (node (node (lf 123156108132496) (lf 101166076821540) (lf 123156108132496) (lf 123156108132496)) (lf 1744981) (lf 2089211) (lf 9298113855443775946768)) (node (node (lf 24741897609229) (lf 8560036937906308562980) (lf 24741897609229) (lf 24741897609229)) (lf 6510321749) (lf 3408193) (lf 1008906383364194344)))) (node (node (node (node (lf 1335429) (lf 9371846803936382615596) (lf 1335429) (lf 1335429)) (node (lf 3288686607) (lf 828760199111524390) (lf 3288686607) (lf 3288686607)) (lf 1843423) (lf 3457359)) (node (node (lf 1140957189) (lf 9371900865823608832078) (lf 1140957189) (lf 1140957189)) (lf 140200551833759) (lf 9150634525732254580904) (lf 954852741804097566)) (node (node (lf 116558232961156) (lf 101165808320524) (lf 116558232961156) (lf 116558232961156)) (lf 1062970472097464516) (lf 139104933028083) (lf 1080980466318344259)) (node (node (lf 819747502366670982) (lf 104463537406014) (lf 819747502366670982) (lf 819747502366670982)) (lf 1777815) (lf 14093884496544365527102) (lf 9150359766565317345310))) (node (node (node (lf 4630618117) (lf 1080973873946427464) (lf 4630618117) (lf 4630618117)) (node (lf 401425) (lf 12617859114) (lf 401425) (lf 401425)) (lf 1876163) (lf 3490145)) (node (node (lf 5301854223) (lf 9372026976508780085344) (lf 5301854223) (lf 5301854223)) (lf 117111747322053) (lf 139104127639725) (lf 109963377926216)) (node (node (lf 18791202824) (lf 792710505600253964) (lf 18791202824) (lf 18791202824)) (lf 999912930287337614) (lf 8523800679) (lf 1144050657881211000)) (node (node (lf 97318121824421) (lf 792724804620124198) (lf 97318121824421) (lf 97318121824421)) (lf 8120901705) (lf 3408145) (lf 8265060166213724373022))) (node (node (node (lf 13355835527) (lf 1080987068085960800) (lf 13355835527) (lf 13355835527)) (node (lf 20669939748) (lf 15973417070) (lf 20669939748) (lf 20669939748)) (lf 15638241477) (lf 3506553)) (node (node (lf 26939175837705) (lf 76974940848136) (lf 26939175837705) (lf 26939175837705)) (lf 1646665) (lf 69826438324303) (lf 136352529563768)) (node (node (lf 10551960982613777399822) (lf 828753600431046670) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 53331750395921) (lf 1121531563521933496) (lf 9371720687753653223440)) (node (node (lf 6789194545579406164104) (lf 11812470832) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1007643) (lf 3408159) (lf 9298275992726942973982))) (node (node (node (lf 756683911430455428) (lf 9371954905720602493000) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819341491) (lf 15503777959) (lf 13087719459)) (node (node (lf 97317584773261) (lf 8560081958509419560968) (lf 97317584773261) (lf 97317584773261)) (lf 5302214667) (lf 132507192107185) (lf 954875284275494988)) (node (node (lf 352291) (lf 101166479474730) (lf 352291) (lf 352291)) (lf 8117540287063797563540) (lf 1711436586065756268) (lf 9371954874934276915216)) (node (node (lf 59926672416805) (lf 8707628904894762926116) (lf 59926672416805) (lf 59926672416805)) (lf 6241820749) (lf 3522881) (lf 9371864816135868874792)))) (node (node (node (node (lf 1335431) (lf 9150512896649229615148) (lf 1335431) (lf 1335431)) (node (lf 4228259855) (lf 12349390886) (lf 4228259855) (lf 4228259855)) (lf 1843297) (lf 3391829)) (node (node (lf 81000834017446539126980612) (lf 9372062995410194464846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 21475344432) (lf 16846266603) (lf 1116982328389730334)) (node (node (lf 253975) (lf 1071944681640542220) (lf 253975) (lf 253975)) (lf 1062970472097415308) (lf 139104933028053) (lf 1135023667417153620)) (node (node (lf 1035927981061849222) (lf 1071964473386713156) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 2023623) (lf 1148555360443547838) (lf 918834390145531934))) (node (node (node (lf 13221568645) (lf 1080976072969683020) (lf 13221568645) (lf 13221568645)) (node (lf 3288670225) (lf 12349472816) (lf 3288670225) (lf 3288670225)) (lf 1925315) (lf 3309923)) (node (node (lf 113809185431687) (lf 9372081028500401651824) (lf 113809185431687) (lf 113809185431687)) (lf 8412634141899923931268) (lf 139104396091565) (lf 113262785380430)) (node (node (lf 221195) (lf 12617613324) (lf 221195) (lf 221195)) (lf 53331750412365) (lf 16712130743) (lf 8264852992934283558928)) (node (node (lf 101716705222823) (lf 792727003643379754) (lf 101716705222823) (lf 101716705222823)) (lf 14564368585) (lf 3375385) (lf 8265096195010743402526))) (node (node (node (lf 1122313) (lf 1117024661198012528) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 15570796648) (lf 101717107957927) (lf 101717107957927)) (lf 15906676901) (lf 3375485)) (node (node (lf 10035244958226898321416) (lf 738678308946083848) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 57729259970569) (lf 140203907735783) (lf 918844288233209928)) (node (node (lf 105014166282383) (lf 9530114062) (lf 105014166282383) (lf 105014166282383)) (lf 62127843385361) (lf 1121530463204868280) (lf 1135007171320184848)) (node (node (lf 8560118009301034123400) (lf 1540256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1810635) (lf 3522847) (lf 7379472340983537303592))) (node (node (node (lf 900812294115631238) (lf 8855392030659290234956) (lf 900812294115631238) (lf 900812294115631238)) (lf 1126003272882405530) (lf 108807456308923179341512744) (lf 1008885487811190800)) (node (node (lf 792721505079378060) (lf 882780299124572168) (lf 792721505079378060) (lf 792721505079378060)) (lf 13893197963) (lf 132507124957360) (lf 1117004870861127756)) (node (node (lf 1466531) (lf 1044931880506163248) (lf 1466531) (lf 1466531)) (lf 729159) (lf 1711436585663037532) (lf 9372080975723843518480)) (node (node (lf 103915460059301) (lf 8707655926492527198244) (lf 103915460059301) (lf 103915460059301)) (lf 761933) (lf 3293509) (lf 9371954888128416448552)))) (node (node (node (node (lf 1597579) (lf 8855446056262632734764) (lf 1597579) (lf 1597579)) (node (lf 2886000655) (lf 828759099868315690) (lf 2886000655) (lf 2886000655)) (lf 1585320401457315920) (lf 3359063)) (node (node (lf 112711552868493) (lf 9371954912317672259668) (lf 112711552868493) (lf 112711552868493)) (lf 565315) (lf 16040943819) (lf 1144021518340046878)) (node (node (lf 10671546503) (lf 846766899294666764) (lf 10671546503) (lf 10671546503)) (lf 100949364644900102929465358) (lf 1135043461982863588) (lf 1117015865977405536)) (node (node (lf 57727112241189) (lf 15973122158) (lf 57727112241189) (lf 57727112241189)) (lf 1777753) (lf 3162371) (lf 1080963976731164702))) (node (node (node (lf 11074183301) (lf 1080977172481310798) (lf 11074183301) (lf 11074183301)) (node (lf 132503030800529) (lf 8781505959779352690736) (lf 132503030800529) (lf 132503030800529)) (lf 8929278100447367282850) (lf 3178861)) (node (node (lf 7600770206283894702214) (lf 116010289102896) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 5302198343) (lf 9298240007368016167116) (lf 116561320263764)) (node (node (lf 19059130380) (lf 87970863497230) (lf 19059130380) (lf 19059130380)) (lf 62127843434569) (lf 17114783927) (lf 6346436645261274316816)) (node (node (lf 101716705222821) (lf 1044928582776586282) (lf 101716705222821) (lf 101716705222821)) (lf 16711885001) (lf 3522841) (lf 9371900839435329765406))) (node (node (node (lf 1140924421) (lf 1144050657008795768) (lf 1140924421) (lf 1140924421)) (node (lf 9076653869361651925142) (lf 129755526299716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7449944167) (lf 3506557)) (node (node (lf 79724190736521) (lf 101165808287752) (lf 79724190736521) (lf 79724190736521)) (lf 1044953874296258756) (lf 1144046262788374758) (lf 1008916280780783688)) (node (node (lf 8191210140077751713934) (lf 12349341844) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1745107) (lf 16980599019) (lf 9371864802941729341456)) (node (node (lf 1417261) (lf 15973220462) (lf 1417261) (lf 1417261)) (lf 1663131) (lf 3506485) (lf 8855211866882985787432))) (node (node (node (lf 10403029131) (lf 9298167931624653324364) (lf 10403029131) (lf 10403029131)) (lf 1564735) (lf 136905372803301) (lf 878296495940796446)) (node (node (lf 10134659219) (lf 792714907673296908) (lf 10134659219) (lf 10134659219)) (lf 59928820162629) (lf 68727597867123) (lf 954876383787122766)) (node (node (lf 125905692598437) (lf 12617973908) (lf 125905692598437) (lf 125905692598437)) (lf 974931) (lf 1139548161054703804) (lf 8264898036627138740254)) (node (node (lf 103915460010125) (lf 1062952877159186468) (lf 103915460010125) (lf 103915460010125)) (lf 16980386013) (lf 3424585) (lf 1080963977670688812))))) (node (node (node (node (node (lf 1106053) (lf 8265042159511796252716) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 846773498109362214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 778319) (lf 3490125)) (node (node (lf 13624500363) (lf 8855392031758801862734) (lf 13624500363) (lf 13624500363)) (lf 12819292319) (lf 136904835670185) (lf 900827138461597726)) (node (node (lf 116558232961156) (lf 747685508469276684) (lf 116558232961156) (lf 116558232961156)) (lf 100344827939109294114947084) (lf 8121131093) (lf 1008922875703066708)) (node (node (lf 10847144904496058220550) (lf 12617678928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 103367511432038938879508502) (lf 2089087) (lf 7379472335485979164702))) (node (node (node (lf 872488965) (lf 9372062976718496792620) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 12349423658) (lf 1450033) (lf 1450033)) (lf 123709958062240) (lf 3408225)) (node (node (lf 2080514063) (lf 9372062998708729348180) (lf 2080514063) (lf 2080514063)) (lf 46734412161093) (lf 62129722466349) (lf 1008900885470511148)) (node (node (lf 153937533648904) (lf 8707628891700623392780) (lf 153937533648904) (lf 153937533648904)) (lf 131405532717199) (lf 2023543) (lf 1135039060579942512)) (node (node (lf 57727649128485) (lf 90170691551268) (lf 57727649128485) (lf 57727649128485)) (lf 6510288969) (lf 3547567) (lf 9298059819944828796958))) (node (node (node (lf 9597689991) (lf 1117009268035223636) (lf 9597689991) (lf 9597689991)) (node (lf 12282388627) (lf 1540280) (lf 12282388627) (lf 12282388627)) (lf 7852564549) (lf 3424633)) (node (node (lf 44531361898509) (lf 14161526846) (lf 44531361898509) (lf 44531361898509)) (lf 15503843527) (lf 69826572574799) (lf 131953610063939)) (node (node (lf 1302559) (lf 87970460336142) (lf 1302559) (lf 1302559)) (lf 53331750395977) (lf 1693419988264484952) (lf 8855211853688846254096)) (node (node (lf 101716705222793) (lf 96767761317936) (lf 101716705222793) (lf 101716705222793)) (lf 1007699) (lf 3490077) (lf 9150666011339979096094))) (node (node (node (lf 92918464454791) (lf 9150539933640156676168) (lf 92918464454791) (lf 92918464454791)) (node (lf 136351858475176) (lf 134156391448686) (lf 136351858475176) (lf 136351858475176)) (lf 16040911047) (lf 3473791)) (node (node (lf 97317584773263) (lf 8560027915313891016712) (lf 97317584773263) (lf 97317584773263)) (lf 1044953874296242312) (lf 1974385) (lf 927853686511222860)) (node (node (lf 15033704592) (lf 792724803814817830) (lf 15033704592) (lf 15033704592)) (lf 12544200349672429731908) (lf 2056435) (lf 9371900831738748370960)) (node (node (lf 59926403964965) (lf 6494019616045590200356) (lf 59926403964965) (lf 59926403964965)) (lf 6510321741) (lf 3440961) (lf 1080963977402253352)))) (node (node (node (node (lf 1597573) (lf 9150503889449974857772) (lf 1597573) (lf 1597573)) (node (lf 7449485355) (lf 103366442401830) (lf 7449485355) (lf 7449485355)) (lf 1827023) (lf 3539279)) (node (node (lf 3020038157) (lf 9150593980134220103758) (lf 3020038157) (lf 3020038157)) (lf 139650796011678) (lf 7449976939) (lf 954870333990141982)) (node (node (lf 14228299908) (lf 855771899526365196) (lf 14228299908) (lf 14228299908)) (lf 990904631520952460) (lf 136905641320661) (lf 1117009263874179107)) (node (node (lf 1035927981128999074) (lf 1071961174851829822) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1728711) (lf 14093884494345342271550) (lf 9297933719155262193694))) (node (node (node (lf 9463472261) (lf 1135017069474971720) (lf 9463472261) (lf 9463472261)) (node (lf 925745) (lf 104465013653546) (lf 925745) (lf 925745)) (lf 1876131) (lf 3514795)) (node (node (lf 87420906365067) (lf 9372063005305799114848) (lf 87420906365067) (lf 87420906365067)) (lf 112713432342661) (lf 139104396091621) (lf 109964250497096)) (node (node (lf 1269787) (lf 8707655913298387664908) (lf 1269787) (lf 1269787)) (lf 1071978770998050958) (lf 16712130803) (lf 1144052856904466556)) (node (node (lf 101716168335525) (lf 101166211137574) (lf 101716168335525) (lf 101716168335525)) (lf 729161) (lf 3440913) (lf 9298077834343338311710))) (node (node (node (lf 11208417415) (lf 1117015865104990304) (lf 11208417415) (lf 11208417415)) (node (lf 20670480434) (lf 16376070260) (lf 20670480434) (lf 20670480434)) (lf 15638241445) (lf 3539321)) (node (node (lf 44531361882121) (lf 720654014831771656) (lf 44531361882121) (lf 44531361882121)) (lf 57729259986953) (lf 8523735119) (lf 138551552819324)) (node (node (lf 10551960982613777367054) (lf 828759097989267470) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 62127843418129) (lf 1121531563521802424) (lf 954863186225037328)) (node (node (lf 8560118009301034123428) (lf 127555698163816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 104576584825608356753915930) (lf 3440927) (lf 9372062969021915398174))) (node (node (node (lf 900799099506311300) (lf 9372081006510169096264) (lf 900799099506311300) (lf 900799099506311300)) (lf 12685041835) (lf 1908841) (lf 878288798419763216)) (node (node (lf 97317584773257) (lf 96766150443016) (lf 97317584773257) (lf 97317584773257)) (lf 13893214411) (lf 132507192074417) (lf 1008918477656555596)) (node (node (lf 1351843) (lf 101166882127920) (lf 1351843) (lf 1351843)) (lf 9003002018649834406036) (lf 1711436586065756252) (lf 9298239956233342550032)) (node (node (lf 59926672416781) (lf 828759099465662500) (lf 59926672416781) (lf 59926672416781)) (lf 8389369941) (lf 3547567) (lf 9371873823335123632168)))) (node (node (node (node (lf 1597575) (lf 9298086849239174463532) (lf 1597575) (lf 1597575)) (node (lf 7449600049) (lf 1044938478783889446) (lf 7449600049) (lf 7449600049)) (lf 12986944728738600517712) (lf 3424597)) (node (node (lf 95117487743115) (lf 9372081009808703979598) (lf 95117487743115) (lf 95117487743115)) (lf 21475344432) (lf 15906726091) (lf 1116999920575774750)) (node (node (lf 188423) (lf 6272631652368769122316) (lf 188423) (lf 188423)) (lf 61028197556295) (lf 136905641205973) (lf 1144030866671910996)) (node (node (lf 1384489) (lf 13154549828) (lf 1384489) (lf 1384489)) (lf 1630359) (lf 1148555359906676926) (lf 927841589400289310))) (node (node (node (lf 10000375941) (lf 1135019268498227276) (lf 10000375941) (lf 10000375941)) (node (lf 7583703081) (lf 103365904826416) (lf 7583703081) (lf 7583703081)) (lf 1925283) (lf 3342691)) (node (node (lf 113810124972175) (lf 9372081032898448162936) (lf 113810124972175) (lf 113810124972175)) (lf 8412670170696942895236) (lf 132507057627309) (lf 116560447045667)) (node (node (lf 10671579283) (lf 107761535320076) (lf 10671579283) (lf 10671579283)) (lf 62127843434573) (lf 17114783987) (lf 8855148803294062952464)) (node (node (lf 97318121824393) (lf 101166479573034) (lf 97318121824393) (lf 97318121824393)) (lf 16711885013) (lf 3408153) (lf 8855392005370522796062))) (node (node (node (lf 1140924423) (lf 1135039059707527280) (lf 1140924423) (lf 1140924423)) (node (lf 105015777091751) (lf 15839232108) (lf 105015777091751) (lf 105015777091751)) (lf 16443547845) (lf 3391869)) (node (node (lf 10035389073414974177288) (lf 747685508200841224) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 99135754527527676485877828) (lf 132507192058063) (lf 927851487487967304)) (node (node (lf 8191075032088930599054) (lf 90170692108324) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 62128917192721) (lf 2056315) (lf 1144014370574942224)) (node (node (lf 8560118009301034107016) (lf 13154648132) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 2056413) (lf 3227941) (lf 7600833269868454576168))) (node (node (node (lf 900812294115631236) (lf 9150539935839179931724) (lf 900812294115631236) (lf 900812294115631236)) (lf 1126004372394033306) (lf 136905372803303) (lf 1116999919636250640)) (node (node (lf 792721505079378056) (lf 9127460872) (lf 792721505079378056) (lf 792721505079378056)) (lf 8634004080183119200394) (lf 132506990739632) (lf 1135019269370642508)) (node (node (lf 1351717) (lf 1071953478270435376) (lf 1351717) (lf 1351717)) (lf 974937) (lf 139105067180221) (lf 6346436652957855711262)) (node (node (lf 103915460059277) (lf 1044936279626416164) (lf 103915460059277) (lf 103915460059277)) (lf 1024093) (lf 3342661) (lf 9298239969427482083368)))) (node (node (node (node (lf 1335443) (lf 9150593961442522431532) (lf 1335443) (lf 1335443)) (node (lf 7449436199) (lf 846773498377797674) (lf 7449436199) (lf 7449436199)) (lf 123709958095064) (lf 3424599)) (node (node (lf 774698310208405636) (lf 9150666041026793046100) (lf 774698310208405636) (lf 774698310208405636)) (lf 1614019) (lf 16040943787) (lf 100066833752104)) (node (node (lf 12282224791) (lf 8707601870102859120652) (lf 12282224791) (lf 12282224791)) (lf 100949364644900102929432590) (lf 1135043461982863572) (lf 1135030264486920288)) (node (node (lf 26940786663433) (lf 747687708834709540) (lf 26940786663433) (lf 26940786663433)) (lf 6510288981) (lf 3227907) (lf 1116992773750194206))) (node (node (node (lf 13221666949) (lf 1135020368009855054) (lf 13221666949) (lf 13221666949)) (node (lf 97318323159184) (lf 104465416306736) (lf 97318323159184) (lf 97318323159184)) (lf 7047258181) (lf 3482023)) (node (node (lf 927820697673220230) (lf 122607358967856) (lf 927820697673220230) (lf 927820697673220230)) (lf 6912860231) (lf 9298240007368016167084) (lf 123157517459552)) (node (node (lf 156136825372684) (lf 738678309348737038) (lf 156136825372684) (lf 156136825372684)) (lf 44535523123217) (lf 16577781943) (lf 7822176171160722800656)) (node (node (lf 97318121808009) (lf 1062942981286101034) (lf 97318121808009) (lf 97318121808009)) (lf 1117015867454554312) (lf 3375389) (lf 8855446048566051340318))) (node (node (node (lf 2751602697) (lf 1144052856032051324) (lf 2751602697) (lf 2751602697)) (node (lf 9076653869361651826838) (lf 130855037943876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047274535) (lf 3539325)) (node (node (lf 88520417992845) (lf 87970057682952) (lf 88520417992845) (lf 88520417992845)) (lf 972888033719779464) (lf 1080995317913796814) (lf 1117002671837872200)) (node (node (lf 123705863954577) (lf 12617777300) (lf 123705863954577) (lf 123705863954577)) (lf 1728707) (lf 2072827) (lf 8265096187314162008080)) (node (node (lf 26941055131685) (lf 16375873652) (lf 26941055131685) (lf 26941055131685)) (lf 2056347) (lf 3522869) (lf 9150359772062875484200))) (node (node (node (lf 11476770955) (lf 9371954907919625748556) (lf 11476770955) (lf 11476770955)) (lf 516127) (lf 132506789388457) (lf 100066161614878)) (node (node (lf 10403094675) (lf 855765302456598540) (lf 10403094675) (lf 10403094675)) (lf 44535388872717) (lf 8389566579) (lf 1008919579315667022)) (node (node (lf 774711505958748292) (lf 104465953882174) (lf 774711505958748292) (lf 774711505958748292)) (lf 778263) (lf 1139548161054572732) (lf 9150341752166807830558)) (node (node (lf 130304812884109) (lf 12617809956) (lf 130304812884109) (lf 130304812884109)) (lf 14832804045) (lf 3457353) (lf 1116992774689718316))))) (node (node (node (node (node (lf 1138821) (lf 9150485875051465343020) (lf 1138821) (lf 1138821)) (node (lf 3288686631) (lf 8560081975002093977638) (lf 3288686631) (lf 3288686631)) (lf 1040479) (lf 3359055)) (node (node (lf 1155085) (lf 9150539936938691559502) (lf 1155085) (lf 1155085)) (lf 17114325175) (lf 9150666052579048063176) (lf 918841536971112478)) (node (node (lf 14228299922) (lf 765699906978791436) (lf 14228299922) (lf 14228299922)) (lf 130305886871749) (lf 8389566565) (lf 1008922877850550356)) (node (node (lf 100616656707719) (lf 134153036267636) (lf 100616656707719) (lf 100616656707719)) (lf 1777863) (lf 14093884496544902529118) (lf 7822194193255813709854))) (node (node (node (lf 4630585349) (lf 9372080991117006307372) (lf 4630585349) (lf 4630585349)) (node (lf 401453) (lf 1044938479052324906) (lf 401453) (lf 401453)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 43432789811215) (lf 9372081013107238862932) (lf 43432789811215) (lf 43432789811215)) (lf 97926681079912863791333380) (lf 110016382146554406048989228) (lf 1135001675037114412)) (node (node (lf 18791202838) (lf 828759097855049740) (lf 18791202838) (lf 18791202838)) (lf 131405532684431) (lf 8523817079) (lf 1144046259834699888)) (node (node (lf 57727112224777) (lf 11007164452) (lf 57727112224777) (lf 57727112224777)) (lf 8120967257) (lf 3244301) (lf 9371846796239801221150))) (node (node (node (lf 11208302727) (lf 1135023666544738388) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 12752191550) (lf 16308953267) (lf 16308953267)) (lf 15906709733) (lf 3449251)) (node (node (lf 26939175854089) (lf 720652915320127496) (lf 26939175854089) (lf 26939175854089)) (lf 13893165191) (lf 8523751535) (lf 131954483052656)) (node (node (lf 10551960965571011592206) (lf 1062937482520002574) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 44535388905489) (lf 136905641238713) (lf 9150359758868735950864)) (node (node (lf 128104984289417) (lf 1044931881311469616) (lf 128104984289417) (lf 128104984289417)) (lf 1007691) (lf 3522845) (lf 9298239963929923944478))) (node (node (node (lf 92918464454789) (lf 9371900862525073948744) (lf 92918464454789) (lf 92918464454789)) (lf 16644513974) (lf 16040911015) (lf 3506559)) (node (node (lf 88520417976457) (lf 6494001586253917896712) (lf 88520417976457) (lf 88520417976457)) (lf 1663051) (lf 62129856946225) (lf 954875276826345507)) (node (node (lf 303139) (lf 1044926382948024358) (lf 303139) (lf 303139)) (lf 12544308438262711230546) (lf 2056427) (lf 8855446040869469945872)) (node (node (lf 59926403964941) (lf 828755800930730020) (lf 59926403964941) (lf 59926403964941)) (lf 8389402717) (lf 3473729) (lf 1135007172930797608)))) (node (node (node (node (lf 1138823) (lf 9298077842039919706156) (lf 1138823) (lf 1138823)) (node (lf 4228259879) (lf 1044936279760633894) (lf 4228259879) (lf 4228259879)) (lf 2089183) (lf 3211601)) (node (node (lf 5167521805) (lf 9371954909019137376334) (lf 5167521805) (lf 5167521805)) (lf 21475344432) (lf 7315742795) (lf 1008913529518686238)) (node (node (lf 1237015) (lf 1044923083876270092) (lf 1237015) (lf 1237015)) (lf 1062962225558880396) (lf 139104664576213) (lf 1117009263874179139)) (node (node (lf 1035920284480454790) (lf 12751896638) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 2023635) (lf 115457101795695841518534718) (lf 9371720695450234617886))) (node (node (node (lf 10000343173) (lf 1144024268729729096) (lf 10000343173) (lf 10000343173)) (node (lf 3288702993) (lf 1044936280431722544) (lf 3288702993) (lf 3288702993)) (lf 1925351) (lf 3539297)) (node (node (lf 113809185431691) (lf 9372081019704308629600) (lf 113809185431691) (lf 113809185431691)) (lf 125908377215173) (lf 132507057823949) (lf 112162401181772)) (node (node (lf 253979) (lf 1062950676525318156) (lf 253979) (lf 253979)) (lf 1071978770998018190) (lf 17114800375) (lf 819742003263946768)) (node (node (lf 92919941079177) (lf 1062940782262845478) (lf 92919941079177) (lf 92919941079177)) (lf 991321) (lf 3457297) (lf 9371864810638310735902))) (node (node (node (lf 13356032135) (lf 1135030263614505056) (lf 13356032135) (lf 13356032135)) (node (lf 20670480420) (lf 12752224318) (lf 20670480420) (lf 20670480420)) (lf 16443613413) (lf 3187075)) (node (node (lf 44533509398541) (lf 87970863448072) (lf 44533509398541) (lf 44533509398541)) (lf 57729796874309) (lf 140203907735787) (lf 139650191876222)) (node (node (lf 88521357615247) (lf 846773496498749454) (lf 88521357615247) (lf 88521357615247)) (lf 62128917192777) (lf 9187586568371679461560) (lf 1008906381753581584)) (node (node (lf 8560081976655523119240) (lf 1507488) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1827037) (lf 3473695) (lf 9372080983420424912926))) (node (node (node (lf 7379454313395251101828) (lf 7822347340931912024140) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1126004373065187482) (lf 66528037642313) (lf 107214598701072)) (node (node (lf 720655664502898824) (lf 12349145096) (lf 720655664502898824) (lf 720655664502898824)) (lf 15772262603) (lf 132507124990184) (lf 1008918479804039244)) (node (node (lf 1368227) (lf 855780696156258352) (lf 1368227) (lf 1368227)) (lf 9002984002601856041108) (lf 1711436586065690716) (lf 9372026932528314974224)) (node (node (lf 59926403915789) (lf 846773497975144484) (lf 59926403915789) (lf 59926403915789)) (lf 761941) (lf 3178821) (lf 9371900844932887904296)))) (node (node (node (node (lf 1204363) (lf 9150539918246993887276) (lf 1204363) (lf 1204363)) (node (lf 7449485327) (lf 104464745218086) (lf 7449485327) (lf 7449485327)) (lf 12986944728738600517712) (lf 3490133)) (node (node (lf 95117487743109) (lf 8855446078252865290324) (lf 95117487743109) (lf 95117487743109)) (lf 2621488) (lf 15906726059) (lf 1134996726899245086)) (node (node (lf 10671546515) (lf 6493992581253686394892) (lf 10671546515) (lf 10671546515)) (lf 100949364644900102929465414) (lf 139104664461525) (lf 1080987063388209187)) (node (node (lf 26940786663461) (lf 129752305074256) (lf 26940786663461) (lf 26940786663461)) (lf 2023575) (lf 1148553160883421374) (lf 954863187164561438))) (node (node (node (lf 11074117765) (lf 1144026467752984652) (lf 11074117765) (lf 11074117765)) (node (lf 7583703057) (lf 1062952877964492848) (lf 7583703057) (lf 7583703057)) (lf 1990851) (lf 3178857)) (node (node (lf 113810124955787) (lf 116009215262728) (lf 113810124955787) (lf 113810124955787)) (lf 8412670172895966150788) (lf 139104127590573) (lf 116560447692884)) (node (node (lf 10671579275) (lf 9395896332) (lf 10671579275) (lf 10671579275)) (lf 44535523155985) (lf 16577880247) (lf 9297870661063897497616)) (node (node (lf 128105521160359) (lf 103365502828586) (lf 128105521160359) (lf 128105521160359)) (lf 15101272265) (lf 3424537) (lf 9150539910550412492830))) (node (node (node (lf 2751537159) (lf 1144046258962284656) (lf 2751537159) (lf 2751537159)) (node (lf 101717107859607) (lf 130854635290686) (lf 101717107859607) (lf 101717107859607)) (lf 16443547813) (lf 3416479)) (node (node (lf 10035389090457605750796) (lf 765699906710355976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 99135164195684672269221896) (lf 140203907735759) (lf 954873085252239432)) (node (node (lf 8191210140627843104918) (lf 93469226991658) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101553901283135817486237712) (lf 8523849851) (lf 7822320286348798918672)) (node (node (lf 15772000427) (lf 130852622024784) (lf 15772000427) (lf 15772000427)) (lf 1810587) (lf 3162407) (lf 7822194198753371848744))) (node (node (node (lf 2885804043) (lf 9298113888429124780108) (lf 2885804043) (lf 2885804043)) (lf 16980091053) (lf 132506789404841) (lf 1135014318145765392)) (node (node (lf 792721505079361672) (lf 130851011411976) (lf 792721505079361672) (lf 792721505079361672)) (lf 1679437) (lf 9224480056519836713138) (lf 1144026466477916236)) (node (node (lf 3020234789) (lf 11812372528) (lf 3020234789) (lf 3020234789)) (lf 729111) (lf 139104664527037) (lf 819747501761691678)) (node (node (lf 103915728511141) (lf 1062950678135930916) (lf 103915728511141) (lf 103915728511141)) (lf 15101305045) (lf 3375433) (lf 9372080988917983051816)))) (node (node (node (node (lf 1597587) (lf 9298167914032467279916) (lf 1597587) (lf 1597587)) (node (lf 4228210703) (lf 8707655929791062081578) (lf 4228210703) (lf 4228210703)) (lf 1013431976714764448) (lf 3391835)) (node (node (lf 918813498284261508) (lf 9298239993616737894484) (lf 918813498284261508) (lf 918813498284261508)) (lf 1630403) (lf 15772246187) (lf 1135014319756378152)) (node (node (lf 12282159239) (lf 6494019602851450667020) (lf 12282159239) (lf 12282159239)) (lf 100949364644899552838074382) (lf 1117027414004498644) (lf 1144037461594194016)) (node (node (lf 57727649128487) (lf 765702107344224292) (lf 57727649128487) (lf 57727649128487)) (lf 5973385289) (lf 3293443) (lf 1135007172259708958))) (node (node (node (lf 13221798021) (lf 1144027567264612430) (lf 13221798021) (lf 13221798021)) (node (lf 131953275011216) (lf 11811815472) (lf 131953275011216) (lf 131953275011216)) (lf 7852630117) (lf 3252619)) (node (node (lf 927828394254614662) (lf 1310803) (lf 927828394254614662) (lf 927828394254614662)) (lf 13893181639) (lf 8855504637150434525356) (lf 123158390030432)) (node (node (lf 19059671066) (lf 747685508603494414) (lf 19059671066) (lf 19059671066)) (lf 62128917192783) (lf 9372063017957968363702) (lf 9297915697060171284496)) (node (node (lf 128104984289445) (lf 1098971778305130538) (lf 128104984289445) (lf 128104984289445)) (lf 761931) (lf 3391773) (lf 9150593953745941037086))) (node (node (node (lf 4899086345) (lf 7822338331533634011208) (lf 4899086345) (lf 4899086345)) (node (lf 9076653868811560468630) (lf 15838576720) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040927463) (lf 3359103)) (node (node (lf 97316511015053) (lf 10738532360) (lf 97316511015053) (lf 97316511015053)) (lf 1044945627757707400) (lf 1144046262788374734) (lf 1135017070347386952)) (node (node (lf 10805821584) (lf 10738630736) (lf 10805821584) (lf 10805821584)) (lf 1990867) (lf 17114816755) (lf 8855391997673941401616)) (node (node (lf 26941055131661) (lf 6494001601647080685604) (lf 26941055131661) (lf 26941055131661)) (lf 9224371956932425629850) (lf 3350935) (lf 9297933724652820332584))) (node (node (node (lf 13624254603) (lf 9372026965513663807564) (lf 13624254603) (lf 13624254603)) (lf 1040447) (lf 136905372803273) (lf 100066498166814)) (node (node (lf 12013707411) (lf 882786900220870668) (lf 12013707411) (lf 12013707411)) (lf 59928820162573) (lf 68727597867109) (lf 1117005970372755534)) (node (node (lf 1026915284316102818) (lf 12349243472) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 974919) (lf 1139548160517701820) (lf 9297915704756752678942)) (node (node (lf 8707709976289488486564) (lf 828755801064947750) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16980353237) (lf 3539273) (lf 1135007173199233068))))) (node (node (node (node (node (lf 1204357) (lf 9298059827641410191404) (lf 1204357) (lf 1204357)) (node (lf 4228259883) (lf 96768163708966) (lf 4228259883) (lf 4228259883)) (lf 778271) (lf 3440975)) (node (node (lf 1140957195) (lf 9298113889528636407886) (lf 1140957195) (lf 1140957195)) (lf 17114325151) (lf 9150666052579048063144) (lf 927848736225869854)) (node (node (lf 116558232961156) (lf 792721504743063564) (lf 116558232961156) (lf 116558232961156)) (lf 130306960629957) (lf 8389566549) (lf 1080980466318344227)) (node (node (lf 127005875314855) (lf 1540244) (lf 127005875314855) (lf 127005875314855)) (lf 2023641) (lf 14093884496544902398014) (lf 8855211861385427648542))) (node (node (node (lf 2483134469) (lf 954873084379824200) (lf 2483134469) (lf 2483134469)) (node (lf 401449) (lf 1062952877561839658) (lf 401449) (lf 401449)) (lf 1990885) (lf 3473761)) (node (node (lf 5301739535) (lf 9150666047623862812768) (lf 5301739535) (lf 5301739535)) (lf 97926681115941660810297348) (lf 139104396091627) (lf 1144008874291871788)) (node (node (lf 153937533648904) (lf 846773496364531724) (lf 153937533648904) (lf 153937533648904)) (lf 1071978770998051014) (lf 8523800691) (lf 1135043458626453624)) (node (node (lf 57727649128457) (lf 765703206855852070) (lf 57727649128457) (lf 57727649128457)) (lf 794713) (lf 3375377) (lf 7822338308443889827870))) (node (node (node (lf 11208351879) (lf 1144030865799495764) (lf 11208351879) (lf 11208351879)) (node (lf 7852154917) (lf 15570763880) (lf 7852154917) (lf 7852154917)) (lf 16443580645) (lf 3473785)) (node (node (lf 44531361898505) (lf 630578719991365640) (lf 44531361898505) (lf 44531361898505)) (lf 8486430125394151096454) (lf 7584211023) (lf 136351656992888)) (node (node (lf 10551960982613777399830) (lf 10738581518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 62128917192781) (lf 1121531563521933528) (lf 9297933711458680799248)) (node (node (lf 128105521160329) (lf 1062946279820984368) (lf 128105521160329) (lf 128105521160329)) (lf 614427) (lf 3359007) (lf 9372026940224896368670))) (node (node (node (lf 110512261177481) (lf 9298167929425630068808) (lf 110512261177481) (lf 110512261177481)) (lf 16644513960) (lf 16577781927) (lf 3539327)) (node (node (lf 97316510998665) (lf 8560036922513145774088) (lf 97316510998665) (lf 97316510998665)) (lf 5302231115) (lf 62129722695729) (lf 954875276826345539)) (node (node (lf 319523) (lf 792727002838073386) (lf 319523) (lf 319523)) (lf 9003002018649834406084) (lf 2072701) (lf 9298167898639304491024)) (node (node (lf 26941055082509) (lf 846770199440212004) (lf 26941055082509) (lf 26941055082509)) (lf 794717) (lf 3506497) (lf 1144014372185554984)))) (node (node (node (node (lf 1204359) (lf 9371864818334892130348) (lf 1204359) (lf 1204359)) (node (lf 3288653839) (lf 1098979475289178150) (lf 3288653839) (lf 3288653839)) (lf 1826975) (lf 3375445)) (node (node (lf 5167751181) (lf 9372026966613175435342) (lf 5167751181) (lf 5167751181)) (lf 2621502) (lf 16040960235) (lf 1080971123556745246)) (node (node (lf 188435) (lf 1062937482385784844) (lf 188435) (lf 188435)) (lf 1062970472097464460) (lf 139104933028069) (lf 1117009268907638868)) (node (node (lf 8486322021408760414342) (lf 107762072289348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1728663) (lf 1148555360443678942) (lf 900819991636017182))) (node (node (node (lf 11074084997) (lf 954875283403079756) (lf 11074084997) (lf 11074084997)) (node (lf 7583703085) (lf 1062950678941237296) (lf 7583703085) (lf 7583703085)) (lf 1892547) (lf 3162467)) (node (node (lf 87420906365063) (lf 9372063014101892137072) (lf 87420906365063) (lf 87420906365063)) (lf 125908377247941) (lf 139104396091597) (lf 112163273752652)) (node (node (lf 221203) (lf 1062952875548573708) (lf 221203) (lf 221203)) (lf 44535523156041) (lf 16712130791) (lf 7822131135164449013776)) (node (node (lf 128104447402149) (lf 11141382182) (lf 128104447402149) (lf 128104447402149)) (lf 15101272277) (lf 3522833) (lf 9150512888952648220702))) (node (node (node (lf 7305658333200028598407) (lf 1144037462869262432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015777091763) (lf 13154877508) (lf 105015777091763) (lf 105015777091763)) (lf 15906676933) (lf 3219847)) (node (node (lf 44533509398537) (lf 855765302188163080) (lf 44533509398537) (lf 44533509398537)) (lf 44535120437257) (lf 132507192090831) (lf 139651064447102)) (node (node (lf 105014166282391) (lf 1044938477173276686) (lf 105014166282391) (lf 105014166282391)) (lf 53331750363153) (lf 1121531562716496056) (lf 1080963975791640592)) (node (node (lf 8560118005452542083208) (lf 129754989854828) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1810643) (lf 3490079) (lf 819749701456068648))) (node (node (node (lf 900812293645844612) (lf 8265096220299510841420) (lf 900812293645844612) (lf 900812293645844612)) (lf 1126004373065121946) (lf 66528037642281) (lf 1008885487810928656)) (node (node (lf 792713258540826760) (lf 12617580552) (lf 792713258540826760) (lf 792713258540826760)) (lf 15772278987) (lf 132507124990128) (lf 1080976073842098252)) (node (node (lf 1400995) (lf 96766956011568) (lf 1400995) (lf 1400995)) (lf 9003002017000365523092) (lf 14020088513050675347548) (lf 9372062961325334003728)) (node (node (lf 130304007577771) (lf 8560081973902582349860) (lf 130304007577771) (lf 130304007577771)) (lf 8389369933) (lf 3195205) (lf 8855446054063609479208)))) (node (node (node (node (lf 1335435) (lf 9371900847131911159852) (lf 1335435) (lf 1335435)) (node (lf 4228210727) (lf 11140726822) (lf 4228210727) (lf 4228210727)) (lf 1585320401457348696) (lf 3539285)) (node (node (lf 112709673787525) (lf 9150593983432754987092) (lf 112709673787525) (lf 112709673787525)) (lf 1597507) (lf 16846282987) (lf 1135014319085289502)) (node (node (lf 12282159251) (lf 828752500785184780) (lf 12282159251) (lf 12282159251)) (lf 100948774286038799349235726) (lf 9298276040563618513108) (lf 1080987063388209219)) (node (node (lf 22542605918217) (lf 1212496) (lf 22542605918217) (lf 22542605918217)) (lf 9076798002143725928598) (lf 9408965512754617893054) (lf 1008906382693105694))) (node (node (node (lf 13221601413) (lf 954876382914707534) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833297) (lf 855780691592855600) (lf 132503030833297) (lf 132503030833297)) (lf 1990819) (lf 3309929)) (node (node (lf 113810124955783) (lf 14161281172) (lf 113810124955783) (lf 113810124955783)) (lf 1630279) (lf 139104127393965) (lf 116560447045699)) (node (node (lf 1302683) (lf 129751768203276) (lf 1302683) (lf 1302683)) (lf 53331750412361) (lf 17114783975) (lf 9371657637358869921808)) (node (node (lf 128104447402121) (lf 882798996190953514) (lf 128104447402121) (lf 128104447402121)) (lf 16711950553) (lf 3490073) (lf 9298113863140357341214))) (node (node (node (lf 4899020807) (lf 1135043457754038392) (lf 4899020807) (lf 4899020807)) (node (lf 135802102669479) (lf 13153992772) (lf 135802102669479) (lf 135802102669479)) (lf 15369543845) (lf 3441021)) (node (node (lf 10035389090457605750792) (lf 792721504474628104) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 99135754527527676485877768) (lf 9372026984762366017742) (lf 1008916278633300040)) (node (node (lf 8191210140627843104910) (lf 96767761874992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 696403) (lf 17114833147) (lf 9371846788543219826704)) (node (node (lf 1053936882281627786) (lf 15570567272) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 2056395) (lf 3391797) (lf 8264916056523206393896))) (node (node (node (lf 9597722763) (lf 9371900864724097204300) (lf 9597722763) (lf 9597722763)) (lf 16912982188) (lf 136904835915977) (lf 1144021517400522768)) (node (node (lf 1204243) (lf 720654015100207116) (lf 1204243) (lf 1204243)) (lf 59928551710733) (lf 2007157) (lf 1144026468625399884)) (node (node (lf 88255274378863047984037892) (lf 101167016345650) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 680007) (lf 1139548161054703836) (lf 7822176178857304195102)) (node (node (lf 103915728511117) (lf 12349374500) (lf 103915728511117) (lf 103915728511117)) (lf 15101305037) (lf 3408201) (lf 900819992575541292)))) (node (node (node (node (lf 7158066364012550996100) (lf 9371954890327439704108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600043) (lf 96768432144426) (lf 7449600043) (lf 7449600043)) (lf 1013431976714764448) (lf 3318163)) (node (node (lf 918828891447050372) (lf 9372026969911710318676) (lf 918828891447050372) (lf 918828891447050372)) (lf 1663171) (lf 1941613) (lf 1144021519011135528)) (node (node (lf 819742003734659206) (lf 828755799320117260) (lf 819742003734659206) (lf 819742003734659206)) (lf 131405532717255) (lf 1135041812513980628) (lf 1144037463741677664)) (node (node (lf 57727112241161) (lf 792723705108496420) (lf 57727112241161) (lf 57727112241161)) (lf 8120901717) (lf 3326211) (lf 1144014371514466334))) (node (node (node (lf 1006706695) (lf 1008922876978135124) (lf 1006706695) (lf 1006706695)) (node (lf 1080961228892078224) (lf 130853695766576) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7315693637) (lf 3375481)) (node (node (lf 1187857) (lf 950363986791481392) (lf 1187857) (lf 1187857)) (lf 15503794375) (lf 9298226494919463764140) (lf 131953610063907)) (node (node (lf 156136825372684) (lf 765699907113009166) (lf 156136825372684) (lf 156136825372684)) (lf 53331750412305) (lf 2039929) (lf 9371702673355143708688)) (node (node (lf 128105521160357) (lf 11409817642) (lf 128105521160357) (lf 128105521160357)) (lf 1007709) (lf 3440925) (lf 9298167906335885885470))) (node (node (node (lf 40134926016521) (lf 9371864833728054919240) (lf 40134926016521) (lf 40134926016521)) (node (lf 136901614297257) (lf 15972810832) (lf 136901614297257) (lf 136901614297257)) (lf 16577798375) (lf 3383707)) (node (node (lf 88520417992841) (lf 6125057697579801018376) (lf 88520417992841) (lf 88520417992841)) (lf 8560262138234951729288) (lf 1144046262788341966) (lf 1144024267454660680)) (node (node (lf 15033704606) (lf 1310868) (lf 15033704606) (lf 15033704606)) (lf 1728659) (lf 17114816747) (lf 9150539902853831098384)) (node (node (lf 59926672416811) (lf 828753601907441700) (lf 59926672416811) (lf 59926672416811)) (lf 1810525) (lf 3375425) (lf 9371720700947792756776))) (node (node (node (lf 11476787339) (lf 9372081008709192351820) (lf 11476787339) (lf 11476787339)) (lf 8523341855) (lf 136905372803241) (lf 100066161877022)) (node (node (lf 7748434236364146507923) (lf 81373256351756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 59928551661581) (lf 68727597867093) (lf 1135020368882270286)) (node (node (lf 1026913085091496068) (lf 134152767832180) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 581655) (lf 9335178535360133824700) (lf 9371702681051725103134)) (node (node (lf 8707655931444491223180) (lf 93469628776486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16980353229) (lf 3391821) (lf 1144014372453990444))))))
set_option maxRecDepth 524288 in
private def p17047 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b6c3b98ad9150e1f52596c5cf028d2b66088812d00e61f6c1d683ed15e916f632a85bd02792b0e5508290957f01cc3ed87d708022c4c310865f0b8e2b6c3b9812d022209ec0a34ab5881e2b622dac3df00e61f6c2da8abf07ea0fe43b987d50fba04b41cf84ff155d16d603987db0fae100458986250c8a16d41d28ab502490f361ea83cd15852ad608681110ee60f3455a87ce965710242104b299502190255fc7cf0236103c03987db07aa0f7c1fa83f902aa1f543ee8279051213fc3ef8525157d29e620083a507ca29e2593c6410a812c9656f863e8c33197c30c8382964714cc29b8438964315ec27b8540963f10241da841a8bd317ac2f44b1d8cc6182631d8608963712bc1874b198aae164258bc05d024d2c5602e88ec96270e941f384169623161c570841680ff01fc1374b0f881e0a1c5344b0d875211b42a14b0b88f210e42acc4a70ab215da0bec44b02f92a6609e8a990cb90dae1fe836a96130f9c5694af18bbe179c32f862b0b8e18a45788146960b09fc20284c504560a442ef865f0b8e19740a383810b152a461ac8a9096072b4c088862d028e17462f585d095770fdc20e4ab5850629a2460c3e7074e2b4c09287d98c4a1f4e32285b4847f14bc295843880e72ad43ef840500e61dcc13f812d160501ce582840f16121f5c0ad87cf0a62046c39c83b71576151c039847d0fa201c402e88ef04ee0fe420d40738e721f6411f823500e623043e9839696132ad43ef8b0784fa2b5a582cab50fbe2b6c3b9827f025a1014581c11115472a8c0a34aa19542197257bc22913912b5e20283e715ed157e56b85c68abb157c2ae843895cb0d742ae84f48b9f173c5728290960310342b082870b2d2bfe1ac836a95fb0aa41b34afb84560a5257cc35906cd28f63158628942f0ae41d1833708060f9420b8a17147a1884107865f0c0a0c6a57bc3a715d2105a57ac125153704f455285b294d704b40888a9b028d23ae53581248fa70af451e83410fa50b0608c82c1072d01ce39c87d100ba23ac038c071000601ca579c22905212aae23c8aaa95e30dd420b4aef80ba0b5255dcabb156a1f7a557c357155d2bb626684d108712ade2028ab695af197c3104ac38236055255bc4170c42197c2e3865d156d2ae61f98ab8957b0e841ab8abc95772b0c3b98ad715761f52575ca6715d30a3c573c62915cb18ac2f34ae3877211f42a74ae18c422b7e32f865c8183030409d4ac3881e2b5c3ea835709ee2b7c3eb83a107da0d9430a862b0cb22a743ee83f915852b7e56b87d509ee2b0256dcadb081e29a408d87ce95bb18845334adb85061f3a56bc5110fba13dc56b4ad98506046c5344ad787e62a7432986550bc22b5a55cc27f15712b5e13e828e95ab09842a74ad3874e105a568c5870cba197c2ef828e959f13142c44ab188122ac2566c22b05212b2e15e82e0959319543294ac78cae184c1b24ac58c2a18ac32c856a955b0fb41ab812d155a0e841b246138c8a184a55dc27f15752b061f68ac095870fb456087d7076e106a560c35707360d945418a66957f10142aa8a9d0b0e194c32a8660957b0d9409286118c2219542d94abb880a0fb41ab84f7025a04f42de85bf0caa19142e48613028e0dd41b24ab9880a155454e86530caa17243308ab7828e0e042c34ab58ac214b42068591050a1f3a559c6110caa1722558c3b7083d2abe1b28aad8c2619142df813c88bb11742c74a798ad6105c53c8652955714b420684730872157c266858e955313dc2b5450f8a12143c21c4aa78c56173a552c6550b79107e1fc841e95470a3c2e38aa18cbe177a54fc40d0a5a164254ec5550ad52a6e09e85c71533197c2dd4a8988122a2254bc2b905a92a361fd82a906d111a61d6812680f701ec545446788d2119c1cb45a38ac2154629c859084c705b423485a284af05b41318257072e11a4546426382da062c131852f0aa12a56019809e8b6f18ac2db4a9381ba026a2ccc4610b3112fe2ba844d097d29d61c2838714e92a461fa836a951f14c41dc84830a992a36026818c8be3187c2f846398066040222fc45f087116e6160801e8b4701340c7455188d20e5a2a4c549070e15422ccc04703210c1e2cc800082ef05ac0bb4305860e0c141ee45818b4616e22bcc57907a6160215ac29b056918ce026839683f305ac01a81f902f51756023818c8b4319342ea44a582d600f422b817e892718e42524491884a16843194325853a01241928463058d0c46248849307b90c3618883d10619174e31e85d280ff01fc545c49b03ad2a261fa8a87875e1072542c65f0b8d29d6204858f07ae0c9a2fdc63b0bf5238e0ce819511c529ce20483b7083d15962048a748933102c53942e38aca158c21c4135896a056409a801e85bb0b8c1c282dc892f126424b83dc9507188c540c6550c2129fe1f683630276184c32285be94fb0f9c09d841514f716f453cc6550c4529de173830086f70e041bd858694eb0bac1944a73857a0cb2538c2bd14df10241944a6d8ac2164a26fc40907ee106a26ec55b0afd10b626f842d09b929ae2e3865f0b61193e2c3860d8b9e18ac33245ef8bde193c30644b5822a04cc0ac44a9895212d421c4a69826e0552533c40107360f8420b4a6588020d4c1d3841888270f8c200834900fb0e9c209407980f201f41ee4177807206020b2c16502ed) (q (ReplayFast.packedGroup 6 0x2a942ee813b078e0c025c6c61102412e2e3028adf062a2e261e28584970f15542928584970b00540804b838a4a161a5c0c49706460bca588c52516212dfe15c8316823b0bb41ee4117823a045a553caa702952df61408b0296f704dc0ac4b798c422a140a24b7780ce0ee42418aca96eb2a04311841696e70d8c540862308292dc62aa858696df04dc0a94b27967615aa290c6570ad5146e151898e884f1484213851a957b0e8427f83eb06ca2af45408381164d2db61db842296d70b9c18b4b69878e0c5a541c41515060d9207fc11501fd2d9e23281908b3b155c2c9459b8b3a166a589c3ad02492bc63118a81162929fe1fa83af083529f61e4861a94d700f422b818091c70b9c18a48c1954a186a32ac3e716c9060e0c180908c9b02cc17583288c8b127c1874643876e137a0c1c1830b4918c61d986308c7b0abc57c463b857a0b6a318c3f50835045e08b801e855b0d64156440188022302317c40714d518ae2008af0826b103c09a435786ae29fa30ec40114f9186e1f9813c8c030fcc54e45eb88022c4a160c40f0581066e0cd88e28293101c0a4441988021062152c29905490a9e14c82a6862f100c18b436586ae0d922c3c4050b0d051620381448297101c0a54589880a16222c2c4050b091636202858c863b100c18e431b88060c6a18ac40306290c6620183188bb717ac2ed45c38c56170a0c1c63d030517fe31d86008b5b18ec2d643838c8a0e0a2f9c6450c850f2e32a83ca8bbb19542ff45d78caa175a2cfc5dd0be510963268424860f193418344258c5e10922cdc63108490f2e30e83ca8707186c1c140018b3e00020c1c59b0001059e0b38182828f101c0a34b65874e1056200841495fb0ec41fd8afc8b1710142c5445d881a117220fc40d083d16660b68598951f097c54745d582da175203dc16f00f529b62068a6c830305ac0c0417f82d605fa159c29b056513d61ae84f481ff0d7c07f417b82d605ea0c7c16d031d06460b68190883b102420e418d82da06320c5c16d031506260b6818886df0d641b7436986b20da21b6c35906d90bce14f82f285630a6c158432988160ca2211c40908450b1e14e82c683af05bc0eb432b88160caa193c40b064d0cb6205832c8b2f10342cb458f881a163a2c9c40d0b25054e207815294d3103c5344155881e05520abc40f02ad164620685908b2b10342ca4b63876a2aea59cc28316712a7e2ab8a9e96c30ed426f44b5881e12d2585c54b0a921f442958b0a8a9b0ee423e854c948f131c51f4159881e05623ecc9f7148e06645084127857e0e5a083c00f020d01f61d38401024e1f6403e4b5f877211f42a34b25964a15021e6c2890799117629b845c96bb155c1b34b5b88160af41cb42598506046c12c4ac78a0e2b1a55dc40915752d6620483b908452d5e1ab850706c92abe2838aae96ab1964301c62b0c052b1e1ab83f3158e15aa584c40116112a1e1d683f3150d2abe1f98aae882f100420b4a9b953604825a9c3f706112d362038b4c82fb05ac0be45f98c8a17e25a8c7d90241129e25584a68b8b17ac2e24acf87f2106a55bc3f90841129e25384388cbf0fe458f465d8cbe101432e85868aa3101456744bd956e0dd41b9864e884310240ad842086cf103c144855086c70d5c1b142ad86ce2bf415684bc969f2cbc14a4b4d8222051a5a5c50315792d261f68abc965b101c5964b47954a17825a2c6050b4d2cde1f88b3686d70ecc1b54b4387da2aba30fc52d0a951676000861f0b392c0e1f3812d080e2c0a545c16f15152d060888124967f2a942d447df87e21f7a30ac62b0c2916be2f585ae967b0fe4572c3b70837102420d46058cbe1812094c3f916550486094837502412aae2a38ae515552cee1e483bf02792cbe0928b298fa6178a1b5c35906d52c561ab839f0a060fb41b24afd86b22bf2569c08d066a0352546c359151918a620083e70c522b4a56cc62d154717a414a47df811a05023eec3ff095e15da3ebc3dd0aee156425782f28fa314bc239854680ff14e403f8b008f9f089c13e829286d714441b5477387420492314c6290c56179c2e3c227052916d6088827b0b47101c55140738b8e01cc3eb84090b6a1dcc3e785a30fbe09fc1338a448b8f1f3c14285c70fbd16d63ee85b504ed1ce6292855504fa1f6a329c54115b2194a2dac7d700e60fe413387d70b6a056c58f87390fa201c458a4b21959217823eec7cf0fba2cba568c3f315e901fe2b08285026e01fc59c464f880a193a526cb290a811f6e2028ad08b8f01cc3ed8525080a1f3c13c82830ee60eb408885c70cbe16c409247dd80e61f6c2928a4d0fba0fcc2808a9d0ca6195432083ad0a812936590827d14992c862ad87d707f201cc3ed8525080a1f3c13c8283051e1dcc2ef85e30cbe19142e3864306ea2c8259cc40f023604dc0ac4a798a0229e259bc08d02752cd617583dc965f1f7c3eac40d0fa91f5e3e787d7081a2cbc2d14b338a1a10e23ebc7df04fa01cc3ed87d7166310045748b12965f1f3c59782850fbd2cbe13c87cf05062cba588c40107ca155458845c78b8e19740a383c90b0d2cbe3b980730fb614943eb840107ce2c4c0968af10c42197c2e3865d0292162c58cc21505192b6e1f68503155d2b6632a86408c9f193c0a34abf881a2c62543c35709fe0d923eac2850b4516d655f84090b6a) (ReplayFast.packedGroup 6 0x2b242b44383844a0a4a165c2cb07050d161a28aee8e7b1cf43f94a7589aa29d420d48c980ba2322622c4f711cd206613f884e8fdf08ac112881887df089c11587ee80c7018c00f40a38452028a0c2c3ef186d02c619980a91869018e08b818500c602c4027c2c5009d166603382e0886f10ac21b8518890f10a421784868a7b10bc21a853d17dd1216214842f0909062e0e4859903a5062656f858a80e301c446e404b8312062c0258466808b072c02281d28cc70b9c19884cb0cc6162a621c501172931061988c1a894b129416e4951814e254261fc05d105930f6415805d0ea12e561d284170c4a17cc3e98b9498771b04362801e815b0af40564c398546295a022c04503210ab61d882ac8e7b08cc11a873c986f0a3c2d185e107922b24526c5010ad50fa6526838107d12a861158525098a09f45504c35898e2ffa590cb2105212b2e1da8aca8147028c13d85cf02952e665cc83169773044461a8b83950a2b7c5c14b4b8ada0efc5dc43e987d22d2a61ac5b116252e0e13f8b8307922d32618c3ad0a852fbe14e835b072d024e0498095003d09361268bee984319f4340801e8d2b1a5434b801e949b0eb4526441d883a0e141c4832917d70f640a94a8387d22faa1f0c3e1150511560ed845497db0eb45f64bb787ce2eda55cc12d15712b6e0178ada96af0e845ab4b7387360f845b94c11875e30c22aec4c31822162225ec55504fe12f229bc5370a661574576859297030cdc15c8314958f0f740408b80955f2abc1e48ac6978704dc207855b07fe0f725a9c3e107362f0a4f0c2e7184123a61d383a10e09174e28385d291cf0ebc1fa8af891bf0a6c14f8b528337237c474819b13c206844734bd98702051a517ca05144207a450c4a0583b6078c51746e397ca0414369c6e306620d0c36946e38dc60cdc368410585360a7c08249ef853e0a745ec48e991be23a44f7819714092f9614d829d17c930ce1d9836885e31bdc37082a30e2502b605682f1065130c61fa83688ae30e845a145698ad20efc2b84813904a132c4094c2f82e205bc1384aa185262a842c54c2d844a01ca615c009013d30a602280ec88c311840c544898346079c03941b7888e12220c7c1b7031d161617385550b09063e2308045031d309e232818a808f011c0c44c25808a06220b3c6630b1101060208166944f14945134bdb87362f6a2eac4650ba9059601381649847132c2c44c2185720cdc18b4c1f87660ff42888af8983b134c1618326895b0fec17584ad055e0c225c5c3a3066e105251ac3a30831289e1d182b9066e132c20c8b8b0c4127760238c148abf0dc41bf84150abe051a2c2c33d0986198c2c2837306fa105431383148cc7198c3328609147a0c541b8841491cb249c4f681ed14692386072830a91bf23840d1819d034e237a470c8e1034a066447248e193ba2382490c02d00dd176e51385db1242078c48c45db83ca176a513c92f13f207845134a8387362a0a2edc1ed13cd093630b85db049927760cf89dc95b706ec0bd4141873e2b6a09cc1390782050228ac3fd095614542bb43bd86320ef420a4c1b87c6105260cc4f715f9305e217843109b530560c8853708ca165a609c279160530461e28314981f2be46078afe81fb2bfc57c80fd181f00ec0804135896a30340ac813507b20b141944c0d8726046419482f1003d2a36196832b07260f640ac449b87622a3224ac1d709361254277406580ca018c00f4c0b874e105a604c06701e5301e09b8156980b0b1405883288927140c4ed41338a0e2b0207fc3e10925022609980fe810f02240434c038c462c22600c33117ff0b9c18c4bfd962a2a0432086170b02140c5fdc3ad172923f604682a311f92fe6261858a97ef131c4444bf5800e257a5f9c3f716552b161da82e08bb304b45a645d3958a0d92125c3650bb2092a2d2c5d30b492fc60ed81e9144d11560f18a34820f000c083418188aa0602475c11111d62d32570c58b15c210525f7c3e906c92fb61d38896888b111c2224a4d8a060fa45264beb85460d8a592c555164a161a30ac3ad0be61f4c2a183810249176630a85d897d30d4c5b2410b8fa61dca082c3ff095e0c22003c10b000e04125f3c4ff0a812f961dc847d05b12f8e2308190818303040a2459f95e2299a043c08d010e0006152859f00011116222857889231244029800097c32c24460862297bf0f4420d403180620ad25eec29f07b92f6e1f0841497b313541934bd7872a05625eac49d03ad2f4e24e808303ad2f4601a8180889b11342478438979f15841364bcd878e0c0a5e5c0a50289113e0d08a308563113c1584bc9825a051a5e3c2c7072d2ec65d8814489cb2b4c2728302978b09e45344bc3976e29ec20b4bc1947a105a5dfc07701352ef615e83269777188c593caa515922c9a5dcc3c506052ede096813c96eb0f841cd834305462dca249cb7506c90ace159844f061d10962128492976b155c5d9c52d0b1d091612284f48c4f18243134bb186fe0c5a5d7c33111c52eb61da8422971f02345c74bab822204b45d14ba988fe1522526ca4d06c92e9e01b82b0974b17e416a4b5787d62d5a5d1c0a302892e862ad8576972315542928b90973f0a1c5cd400f80d6003c0804b9d8aaa2b1a5cdc5610b212e6630485cc972f156c1ee4b95824a2e4e1c085409723130c2c24b8f87e2))) (q (q (ReplayFast.packedGroup 6 0xf8c1988166812f025c07d849a812f0f641ea82ab012e0c2a509c3b905c110ee21d8c34929f28945098219129d165e1738597062d298647a8a6105a2296a574c5250b1527e61fd82a9061127b63068bc893cf01845a249e396a2105a4f0cae916111d8e2808bfa8ec309e45cd474b82e205bc1394603810202ea252c4a50f92141c3da44a58a02140c3db445583ca278a220c27f025a15543ed83810b4506f60de8bf108aa286a0dec9ed13f2077c4f3417d837a05f20cdc47d094a066a12ac3ed027907d60fa8ada809709540254165888207b40b245c387e6023463486590b86180c5e6813e8aa315542a8416789960b9c0b3472f8e5e1d2a3adc287153d1cee31685e915f51cbe39787d50ec51cbe39d875b04fa058c5818ab50e5d1d7e1d28b1087870f0c148475d86e62f023aac27d07ca0e9c574841682c302a40b089468e771d543b08bb10ec631c43978ab90cba13dc3a589e10ebe14c41db822b044e1d7439d847f0a8d278613f89e0965b04b4596475598e21cbc32f875517621d8c5c48ab10ebe31ce09682ca971331c45c4872e98e31d2c3ea8763182b0a0c13e800713190136026818c97af14b45cf4bc78a5a163a5d8c7d50e9510661d38419051d2e661fc84b10afb156c13a857c9713050c0ae45bd87460ae42de425785f20b3c152425584aa095a29cc4b3061901b6006800500d90f6e08d853907b6056258bc3ab162d01c605f805d00e12d165c6839c96672e345ab455f8c0a2a140968bb0829302a413d81490abe2e62527c8ef05a2293a4c2c507130921e61f883f310f12c76552862316c92c56017817f889605fa28ac3fd0a2a2ccc2bb4ac7962a185c4f9c5c50271010e021806b1233001405d48e591ca24621bacac717ad0b5e1ba837f05ad046660a89dd0232056232ec55504fe04b4596829107021972497c60515be0c6a493c3eb0c5d06764f589f3033a277a472c92711ca079c497492783da07a4493491993f224644724ad388ce2f1a2eec2e7066a029c18c8597968a2b4a1bbc3fd0aae15da07dc0fb02010c4e1bb8313079514e629c859686370c6c18c837d17111076059841d02b60f441ea832902a70e4c0a944e5829605241bf8381078e0f2418e8b1d0b1911de1738335014a0fc4046812d028a11dc2e485cd0bba16b4272458f8ac2163a61ac2d10549303611a8ad917d10ef61f3841686f709fc56f8a8506f50dc62e683bd0c120dc418d463d8a260ecc31e4a83866630d220ec15b0839091629a8244873b0e7454147d797ba1f5a25ec3e50979045608a8c0c98a3144457e4477814a314418c437b8292052c1e4837a857f11dc15f82d8878302a41e04599877211f42a385490b320982637c47f0a9d197632e85de98db2a1456f85890b160f245ec491983d62462634c5550ad9187e296861f0a8e11fc1304aa7815231a2332cc230cca02a455344d9892e1362573c2290e9d1066573841898d70e945a04c6984f6052a5c9c11117252f761ad8bdc83130624310451d885210d428e4c67896e15fa632c1111625318e11a822d0ff10d4e1a9833f1071318624082d898930bac19544ad86b2102c1758c1d09592cd62058b348c8b021432243c18b1e16442608279077a05241e083c7082a189c18c44ad895a31225d8c2e7014a2ec21dec5cd150a182431083bc971703a427943c5878a2e0258dc3ff163516f619b85bd1715198e1f18662816302c43104c5f810a04e262ec33906293166004801b020101e603c809e8a6f155c28a85370b21099e13389cc936b078c4da4b838fb6193e62c828e8c7f0a8c376462b8c2a178a2a1c62b05210d361a68418880f0ae451a86210c0a2eba1e1cbc10bcd0ea601c817a859704441d484070a4a2e0c13f864f0c7e16c45a683c30a8611a416585ca935f23744d28197135d1f3e2f487ce98b705c40b6825c98b317845528b3a98af09944e6441f883e0e1c55f45b5875a16d262ac12d11d5143628682448b6b04440968b4f1682088c2d885b3150a2a940a285b50271314e31085ea981308e460449db8222276a628c60b0ba20512058c605016103d611180f48b330e441c384810b312f860968be097cf04b430d439f873e2f9a159c2b30615313e1f8808f027d313611480d6988f09ec5814b6b845e0a52193ca7509aa0f441e983270722163a5a5c4a107e602341a5813f0b8217142ff865b169516d6050808501e1165609685b4830b06142ca8b6b02222ee420088ac818b031414a4595830a2a245b58bb90b2a229261bc2a905b92e963158acc855f0abc47345bd974a18920c2cb6b030a1f542de884c97e70f9420b4b9384f608ac596418596d606145f987d510652dae13d89e095472a8c32549e18a020a3c2f185f313c230dc1e085a293c30dd45c94427815227820c2c42704f614040c2828f0bc60dd46234427884e16f613d8b30884f109c54485bc96872d1c14a45bd909a1f542de88ac93b704b413d8146846708cc14a45bd87e2124a2cac39f0a06276a213c595084e0fc442284930faa2292249c12d04fe0a3c2de85e0884f14fc213849293b704b45a145958a7e109c28089da8a770cc45b541278a76049a24ec539050a1652179c49d05e5312e11a829494ef0cd453b4c4985c60f72623c5f317252bbe19a831695230ebc548463b876a18ea051c111014516e614e85b88ad3) (ReplayFast.packedGroup 6 0x15b202bc8531092015c067885301a62122067c3fb10620f541d38bf30c462b24552862115be18141f9800102722cec5db856d0f320bf406780d510aa15f40ac810d08010356000852d16021304200810d06fe056447180b31071015e424885300ae034e42880cd87e6310a02bc84910a60e9c5f98623154a015c5f3879880af0ecc4248853074e2fcc3118ac9154a188456f860500ae20c41ac83f30002103c09b80cf019a0f742a9856110aa04e42b5856d09ee0bf457f8af90afa00ec25a8100819b0ecc06640cf850e1d5442a40cd87ae04dc1d38bf30c462b24552883107e6000409c8b3b0ad615b427b82fd01fa2bfc57c803b0202005407c80cf05e602cc0668158819f09cc066c2790831015e42483a710a60fcc36186bf019a0b9417588391612188431186250c0a2a9456485f90c3604e459d812f026229e442883b30ad615b427b850509f62bf457c882905420cdc15c8b810b7a0b4c2458057004611642cd40cd90a621241d383f317e6188c5528ac902722cec32240cb87da0d92063c3e71729031630983c90a41000600080b70e9d030615482d8816f02dc09c85bf154a1f4c2f08121019e0a5205bc0cd0196021e14a807d96520482029c6410c92192c55285b70bd204e458881208003014c3a780011062023403e8851076e04e42dd85bf0b822a9430287d30bfe1784090805100ba016c41487e309062b2c41c82e70a060a8416f82b7018a2bba03ec74f000220c40468053158e29fc420400180a601f43a7805316c220a402e83ab00020fb45c6836480fb21041d784de80a7014c424874f02c6195431685e90c4a1f4c3118aa5074e04e40928121019204345e2828c80a7212432a8621150a1d3c5d5879880031d3c0008799022204b4043807d00a621241f386550c42188c5428aa50181014e3a7807d00ba20a4028808700021e6427b805316c220c2029c12d011a02dc42083a106ae014c15085bb0c76157c41c40b7811a0fc4096811111ce0a845c78b370b92170453b81450bfe20e4050830105ca29c203ec08700021e64096811109ee1d3c05b8841018e20c41f8808d00fa239c1508b8f166e17242fb85c114ee05142ff883901420c0415e82e514dd01f6063883107e2021c0008799022201f442440c78e9e00043cc8087016e210408884f715fa20a41d581230e9e00043cc812d022216c45428ba2816f04b408883ed0742048c2d885b30fa62a145528a810c4a2f2c0298b3706c6195441c808510620a8442482eb016b0fdc185408780021e64096811109ee1d3c04380b510820e8409185b10b662a1455281450186014a05ac74f09ee0cd453f8848810f04b4088805d0196031c41481450b922a94029884115fa2cdc418405387da04ea000c74f055e210404380b500b2017402980cb17e220a4000865f109100061d086c30d7e0d2460183ed154a2a0409d8363025e04c42218000816b0abc420874f016a214c27f8851024216cc05b8bd710a902de1d083ed154a2a04564813906c631a4042808d0542127c1868830816b021c157884105561d3c069884902c60d241a98831016a02dc1758bc306be22dc45a802d1875034e59e8c34810f0abc42082ab014213dc3a780d31092021c28380d510a60fe42ad82750af503563fc8c630116035c59f8138810f1d3c02e882900a601440698849055e21041d083ed0556028436186bf05d203542d385a90b56181454087d306c61dcc150844306fe043c31d808710722da409d42e980ba20a4029805900a20e841f686c30d7e16ec2df86050fa6184c3b9836306fe043c17440d58e9e014c02e82af10820e841f682ab01421b0c35f834f0ee616cc5528a8101aa0d8c2218564869f1d3c02e882900a6016402880d310920abc42083a107da0aac05086c30d7e0dfc087834f0c16185c1b182e98542110c31d8839062e0b9c1748000869f1d3c2f48b1101ab1d3c57380d481a70abc42083a107da0aac050874f0d861afc5ed8b730c4618b42218aa50b5e0d3c0698c4d00ba014c2b2c087025e04f2069c0d30c3a016402e8053025e04c4000434f8e9e0abc420834597b6188c55287de866b0d3c1a48bc0855f0abc09c8aa50bc22892157c74f09ee02344188afd10521d3c02e81210fa6178c51242ab89ee2e2419a88e705420fd43a786c10d8a04dc1558139167602344188afd055e20a441c83ab00ba0cec15c82d50bea17dc2fe8adf0b022f340918b7b070209e4143885509961632155c8e7152200ec150874f0d821b1455285e114ee20e409a827905550af615b82bd10520eac1a242af87ea0d641578c49166a159423182e294ef17042ff85bf0bf2140c4188afd10520eac02e833b152d140e1f8808d14ed0cd65c4874f1082140c1fc885309fe21445eb83f710620f4404681390b7e184c1ce882914e220e419a8c7110a9140e5c4850315ca2142638c5bb0b7e18143e9877306fe132c47145038a06210261ac50310a12fc62838852979b04341c48af90542048c5c7805d178320c457e882897630ff41ee4b8990920e9c0b18b6f021a2b9c5a744bd825a12f24ecc42d1072132c4ec457d814202cc41c84cb063512de1ff84b70af904fe096827f027e16ec5428adf17920e045b846458c8a15b25a8c22503052c4606482948cc709f433140d181420342512cae705290aae573829082cf)) (q (ReplayFast.packedGroup 6 0x8ee1fc842114fe1e340c08816841704b45c941f5800e26020ddc05d08da0d4458686470c9217ec2db82d6836301745a2414d8a4a2e0a040c12d1609010607f807f04fa01040408b3d0299061e2168a3e829b09f43c4814382222cb2040c227045601cc040878914fe00fc40a408183721e1c08881b28083053413e8ab502b601043a1823d04520a0c51d4041956a056c13e81430b060fe4204855b05062ce409b88c307ba02045ea8a2b0082089c102820b00e6285452a81870646125c270404184fa28ec148823b0bbe2b7c0dc804115d2291410d81b1142906e61db81518a6211fc12f854e829b2ce426284e30236160c1fc840903722cf413e822b154206ec094880502b605440a683b5047a22fc51c812709b106ee1a883390e8a107440841b9898a138c2c1827d045606e40ad8151047a28da0dcc9c9047a107421689d480ff01fc40e81bb104207d441280ff8a4a09f45c1407f80fe311c3c5407f8ffa03fc41086a504ee2cc403f81b881ff1ff4352827700fe03fa110c08d0826087653d8138841f26bc03941f9857a2b720fac7d50ff903fe41281bb103a2df43c58ab51672058c0598813080209f41c080fe837f0edc63741ab868206aa0ddc1bf0f1604440dd81b2837f09dc4e883b7037e056c2d98747154a04e404684df101906fe09081bf02b61d1c02e880703760a3c2f08aa5027202345b0880c837f2ad43fe41bb84f2034c0dcc27d104906ce09685a2835b029411a847706fe165a0d5c27f09860abc05284e4830b12841a585c282532eb45b68805025206143c18ab50fed06a65618588834709fc01f419f82b62db2018c3b7163e11f457183f50a920e44018418184f600fa018c2d91426114c01841778c662b4a0b4ca0f13be091c50440f78a5e11cc2a740e189e61134278400f805a003a06cc013003a047c5f74077941a068c50040759406253410c8a1a80db0fec256404787e618ba020c65f100a1e241d58ab70e8a017409085b3154a2a0409c8085011a202c2578a7f061a205415083ed06c500fe1f6862e804b04b40888ad0804329d426a83d3176500561b289a5002a05dc4e94015802a07940ef836503b227440108025134a00fc48383d5138900fe0dc817d03f22432012c365134a00844e5801503ca127c0ec802502fa0d4a012c1d907a900864e8801503ca077c1b281d900420b2416882cd007e01044cf890111a20094019809b177e01b449d8219036501064e1803903ea23140128b85013500fe01082d113a200540ef836512a623340fa8956804b039c46d402193a200540f281df06ca0084012899f03f2241a012c02113a2005415381e503b207e411d803f1206116c10c88f701c22314012819f008100fe01f890b008e23dc110891108ca30a40c64047808e094c484403f842e087c10e89031222175447b4021802a07941b281d9007e00840128075036601dc48088d101ce2efc10c893a80ef01d40d981e503be06ec10c818080eb07940ef899f11ae06b406c8219135100fe00a81df06ca06fc22d81ab037e116c1078365002a077c0f281bf00ee116c0d9803f00ea10fc0b4890101ee095c4d140f7853217b418380f70c72254a03bc357134a116c0ec81a9120601dc49e435788b606aa0dfc01503be0d940df81ab037e083c153c365134906ae4cf89a903562702107c1b9035226aa0d9c1b311a606a446841b3836606ec4cd40d983b2267c4838941005e03620dfc193002a07940ef8365043201040c089c9037626920c0c1d911a2235c46288cb00ef00d403b40418302010431a4181887e11c4251843b008217b20bbc1d914d500561b2899d002a05dc0dc89b282ef0d944ce81d90752255200ac365133a127c0ec835706a600d40bd81d906ca267424f835706a600d44d88181137a10f410788d512aa05dc2258457137226dc00a85f10c6e06fc4d94015804a0b44153843b06c20bd4084801515290f562258bd0837f064c0d581bf134e26e422d82d109ce11c2107c365133a127c0ec802f07aa0d5c4d8835308b206b44d3820f127e036606c8bbe88b3076420fc02f02f50f561b2899d03b22b6a03bc07715250d960f189be80831684020435f936a273a1abc35703d607944d84357937607744e34353920e243c0ef8904869f09ec4754335845a022c5a181388637178c2fc87d305af0b5c58b430187e60c045528ac916762932180c5b30c821d8a174c55315510b7e09683e70a850b4e0ad8ab4857b09fc63642af8ba2199c2e68609014a130c18d42ab876a2f7c5de405980b212420c4c2e5063905162968aaa824b13fc2928b2482470ff41ac836b0a22307c2bb803b060a0ac202bc05702462124000812510aa05143cc815b028f0a1c20f414584f604b4091884900ae0fe458f882902770eac47541258246212402b81250f320444096827f028e172c3e98b13167a2142092c58302462124000841d02b62762091c123160e2152091c123161218b42f486250fa6015c2ad83a71682049414a8799021a0a1c3ad8b7b13c209944ee820d1415048e584862d0bd2015c13a87f9044a0a5207fc1891611015e42980571082141c02b88410742048c07f88488247015c420885302462af4428412396da015c420885307e600040ad8799124e124c42a80d584f2034e2968b9a80af015c544800102b616543cc40cf96aa) (ReplayFast.packedGroup 6 0x540a480b1035a305c24e8056835b052c198809b016202a439240b182960cc41f1809b01622d92084c1031331026e00e800b002600646108431085e1a3c0a5868509b60cc424e86990212130c1a98bdb0c42181404d4149802a01a40a58be50da605240d681c5178e132c34c41c5829601a400a8be50da605245e38be505ae0e8c0e28c410c42181421341c581521bda0d6c1c505d20e8c20380a903590ba65f28bc705af02a437041c597ca07120a4cbe50da6052c2608149038b1a14203868282932f940a486d107461b4c0a58431085e06b42c184e0835b1bdc2968561078105265f286d302960f8c1738148832308a42ee40a98152132c140837109c90526096814882c3058c55a410987c6161204dcbaf06fa198a00ac0690136004c00a8019021202e4335841102c2052a084c015053e0d6c5e18675074e2fcc3118a8116ae037439740a785360fec57c82e9060d026e0348411013600540b1409b802a002c00e80dd0206006400980bb0296029c49c40158296071404d8015021203741d38aaf0d15042634c814b0536002c218801d085e1a5c60f810509ae1a3c08483f481bb0a6c005801d02020fec61940158ac2026c0a5829b0862006421780130faa2ecc0c884db017a0ea40d684e9061a03a400a80a9128d005600c843103ae19e400a80dc835b10bc21885611766136c04d814b020a2f942b08bb30982034c13c8013085e1f540c88b030d2e285c341409b886210bc0d6809b0a5a136c580409b835a052c218842f09ae0a7c1ad8bc305ae026c391833d0986297a04dc2d70aaa104412b8b090c462b242b6849f01360a6c18642d7853e0d6c5e1841104ae0a6c1af872b16ca188c5528ac902722cec2b68085093e0c320d6c29b0752104412b829f06b62f0c04d830d07b6127c5848623154a2b240d6821d967615b20d6c00b003a040c16b82771305026e042821d161101a614d829f06b601a40d683090d262f0c39383f30136056c38c8b090c462a945648413079215b424f8c5f061902d614d829f016903764dd89ad043208144a280dd138d026e04d8309835a052c1848719038b0f9c0e282b286130a6c14f83f70616021409c85bb150a0aca0e2ca850c42302a0d6c14b0de201a40d68719066219543108a85038a026c159c111154d0716378814b00d206b438c83310caa1884302815f0d922ce40508bff098210ea0d6c6f107e20a6c14e8a7f0e1e0e840d6832f0db60ed416d8051024216cc5528a8102720bec1b141ad94fe002c00e810307e20a6c14e81ad12ba1b6c0ad83b505b61a4c028812d153506b614d800b003a1c3c081851a80d3052c339843f05661c841a08069038a1bc40d6809b81361a4a0e2c069029610fc339800b0032004c5b186db00d6017404d86930172108204dcab50d9101a6339814b087e0acc390823506820a6c0058431085e004c0ae806907ee0c1c2b0809b0e52135c36d806b090a130c53040698ce6052c21f82b30e4208d41a0800b00321bc404e808d06120ed414d800b053a004c49482db05b2071403443098ce61bc4046800b003202740a5843f05661c841a080130db601ac1f542b38ce6002c00c801305660c24378809d0db601ac04688c8887f006400980bb087e1a4c59c86c8887f19cc38c814b067e0294088812d16f2195221dc49d09961ca2210c0a51195104e1f3813c87eb130c4cc4099813212ea1f5c05d118d0f6e14d829f07f60c2a1cfc3b107fa0a6c005801d02020da21b2c4ff0db9059e38d86f302ce1caa184c29b00160a7400983b506ca0e7a04dc3b50536002c14f829d00320fdc18582d905b60c2404d8487038a07ec51943d58c7e1c121d4c0990a710e7e03482da85130a241ed436585360a741da8c6085670a6c005829f00320fdc26f8b61075e0acc18484b301350d7e19b833d0dc22f94392435792fe25dc123896086a70a6c005801d0032004c3458c1f0d29095e1f383f307da095a191c2a313250b5e0a583370dc62f9436e42578536095a168c71f0d9e046c16642578e36307c382414b85a2095c2d882d70d0e052c63286fc82970b5c343814b0dfe0a6c60f81a30df10b5e16b814b0dfe0fe415e42cd8a620b3212bc2d702961bfc1fc82570d0e0af62ad830684af2a14088827f1791052e16b83530df20d5c32886570cb62a142f985e906461ac437e8531076e0b3412b810d0d0e09fc15e8b1902950d5e1a986f907d60b5c54e84ff0dfa0edc22086b1055e1a1a1a9c2a705ad0c8e292839e85af0b5c3808b070df50b5e1a982d716ba1ac216bc6fb0dfe0c8c16b43538df6311c34343238df62f5c34383230dfe304c54f432397c21a1a183c40f026e2f7216bc0cd0df90b4635887d50e010b3620483b717dd07060e08b1485970d7c4d042af8a62095a153c29b0016007414cc1011821095e207811b17dd094e48b891f03c624b211dcbbb1611070e492891703b6247a094c1c917c6074a091c22b035101c611c847f09e501062ad8122801f08ec020807f04a6003c32f87f6801f01c429f815b0e820b2402e826511da003c4c0407180e22adc3a0407182520b2402e8071139a23740e18af684a72cf43fd423b80fe010411d83f90cbe106c09687f7070e0e641db87fb059631543b087fe847b0a4c5948b1684771e04020c07f00821f5411d87490452197c404805d010d)))) (q (q (ReplayFast.packedGroup 6 0x1662f38a3d17d1009e2b18244803b00742d28164803b009c17e80c30121006600e80190339007603b89de803306540cc8a2c802b09ec3ca401384fa1542005c22d05210006000800b025a0eb41a7400b80b2004c00a8001053e0d6c0058bc302061bb41f487048017004c02c80010e36002c55e87048017004c02c86bd0026016438d8001002a14fc0a5843508522ce4050800b0a320062005c00b003a040200cc29b06da0dbc1d883fb0db21bb415c832f05ce0c5c30385f30fa61d8a009c0150032004c0348ab500de2ce2034c001002a01ac0348389084502661ca8b9e80d30e5409b8167029e2e6c36586cf075a0a6c55e8069188a1ae2035c0150032004c0358287161e2dec037c15b017501ae000853f002a103c29e83af076a01bc0ad800b002601ac00a813702ce000405a84350a7e10a428b814b053610c421784e1099623d45318a5f14b60b3c052406f800214fc00a840f0a7a0ebc1cc813702ce29a413c86cb0d7204943674059802a01bc00080b1029610c421780590bd618b42f48295051e02641d886e109c20cdc1098a5e813317ac081872b0c462b241f280a701361bda02cc0b1020601bc000814b01720ec4629829b053a2b7c02c809d156a026459c409d813a1b2a02ccadf0a4a104429f83a5081e100c0b18ab5117a14f408686190d960aec1d28403052e0f942aa8bf3170e188c31284c90cda19a456483130fa61804234812f026213e427e8058817302c4081800101b202e436e410387fa0af206cc14b144e000205cc27d0ebd02c60378001029602c405a85250bd6188456f84cb04fa162a058c29f06b62f0c0378001029602e4058859f0dd102e614f835b17860e9438986f715e2310205ac713157a1caa052c3650da901be3ea806f0ac20c1c1ef8001074a105c0a586b907f61abc04dc2e7066218b42f486210c0a278414a821304220c62037c561060e0f7c00083a5082e188c540806f0faa2a1c365409981be0b6a037c561060e0f7c143813700020e940a58b9f0b260e5426081590142105c310860518020a7c1ad8bc30faa1aba00ac0990002005434683a50296002c00e8019002601bc34b83e5013610543108adf184202743ea8698813b132c5c3409b853e0cc419b86850d062c243118abd0d162bf44fc84f7093e15a2037c68d00de0cc4082868480df002c00e8019002601bc005801d01361a0c1cf8103132d026e513868c81330054000853f0d1e0264341848508da057c4eb40998132052c347843100160074217809b0d32135c261839f021102660a580150d1a1a3c19e8001074a002c00e801900261a5c1f284150c422b7c5c8806f81321a6200ac0150d2e000429f806f054e147204dc00b003a006400980998faa3082037c16702560a6c47381410d15005614d800b003a0a6400a40698a4a194c300401580022af43454001800201bc0348015029610c421780990292135c34c80990d1e130c005801d054e042204cc29b001600743218be50d0a1a0c53f868b02060c8a037c09b00d2005404e800102960064009806f09c6052404c80b90cee02941a0815d1285026627184310852036437b88df016a2cf404c40d986660bd4271800b086200742148b3d0e5612e4153810309422652037c29b0016004c3ea87250c862f940dc86f70dc21a7c037832f00c229fc17888f0813701a400a809d01b206ac04d8b3d0e45026e5f281b901362cf453f86dd0d3a279c38841ab802a01a404e814b0aaa09fc166810d0cc9036613f801500d20274166810d0002052c0d580d9035a19d42aa8664835b057455840d9829609fc00a8069013a0b3408680d9154d059e204829f06b60fe45cb40d989860edc14d829f053a17342e886090cce2fe42c4837d0aaa15741998339167a1bcc36e8abb07ee238416d409d80d200541db80010296002c00e80190026027461d81490d9e09fc20480d90222148c4f68bf8829301a4218842f0a5a136c2c7409d8c861abc5f286ab065e2f9435586430d5e0a6c1538c390d71026e32183b7159e1bca00ac01501361c7c04e82850d79027600a80690136034c38f409b802a0004034868d04ae18bc140868c8003005404d800102c21af2000c09b00d205241db82af0cda002c00e82a702060a6c00c80010d72190c5f2809d0d5e23f4355414980d20a9c00a814b086210bc2718bd709ae0b44261800b003a042204dc069033e026c00a8166813700540ad86bd02b600540a580690136052417a85830536002c218801d085e0abc1d983b90202138436c84cb07aa26420a4c29f06b605240ad86ed01ba095c5e188e90e0a1c6c2aa85d2829305240b3cab50d7905261db8abb055e1aba085c10b0bc502a61fb815b14e5026e04d8bd700d1026e00a8069033e1c7a00ac06902960a6c005801d002a026c05483310292059c5f28bd7035a0abc1d9810105e2263a0d6cbd70d9d059e0548bd702961c9419884c7080e1b841dc82af0d9d05260348015013602a4058c14b0996198c19883e306e60df420a862711c502a6054814b067a1b4c5f286ee815302a45eb86f68153052c05486ef17ca1b4451a86210c0a2b7c265827d078a308a054c14b0986160c13e80a916ca1abc3108b39014224ba054c41107be0efc1f282bd02cd026e00a80690292026c058814b0dde0cf40548c170dee127435740b180d2) (q (ReplayFast.packedGroup 6 0x64001802d038e25e2001c02b08fe08e400c841d000605ac0b7801f037a07f43538b070d45000e11c80b301de00ac23d8245000606bc01c8bd0800708e405980ef005611fc00c801f00f2000a00fc23901660252001c04f047202cc077802b08f6120423a847f0032091420e84ef099e10e42bc835d000630141948093003e0e14033807f006600dc1b68104800702cc077841d081e0f44175831f174e000c08d8063016a00cc1cb836f0775000e05982650252000c09a81010185013e11c80b301de00ac23f801900f2013c04ac4d5065a0a241628265025101e60ec81bd17a601ec195404f805611fc05984f7047203bc20e8067012a0404027898080cf019c40f80ff1035019e58380c71045013e059824500c6013a032c2370166091410181fd01ca05bc59c8109007100be03989e110060184043402b801200640598b8b09da13cc26980eb046e08e4545802b0bb601cc47789fb034a2942015ca6b02f60c3416e80b9000606340158801149e253a015c93114a607945144009803202cc0a984d300ce000c00480cb00ca08dc27484eb1516063401580cb15b600d4076402b805600bc55a8260805700ac165820e805f03b401785db0fb201ca033c0190166091414b829907260ca41eb83d9185d00660598019048a01e4033829701962dbc08d83950712054c275806515aa02cc00c807900ce019405840cb81e600ac0784065848a08e403280f28163099c00cc07900ce02cc1228b39003208dc11c827704c2156c05884d3099e13a428a81f4816308dc13b80b3167208e41308245151a0cac24c832d04d20f44177838507220b0c0ef80b1174206dc27640b18a1e2c2a027c07104c9006600c80b104ee02cc59c807900ce091420e80cb00ca03bc01c804f03f606d45c540cb8fc22c1c3f3404f84ee02cc07780950202260201cc0b301de02540498115009d00660598b390326042413080cb003200e40738968803302cc59c8193003204266138263065900660c982610032064c130818e819702c413b80b3167201e4033824503e603bc0168065019502c605982750162075c5e984cf065502c613a807900ce02cc12280b101ca003400f803504ea00340598b39021204a4132847f04ae0732006cc0505d60032084c27501662ce41308281021212bc54a898082132ce4130812e816309d40598b3900f2019c12280ef00ca309420f8261016201cc0c7810881cf039c4a582191401039e1028209129101e605984d5050e2a32033c0b300f231640738b3900ce08e4065c2611301019e09b80b3167205bc0b58171083a03bc02881c504ee156c13986a1019612bc21984bf04f209dc0288c5902d605c41ab826104ca019c1b581c915ae1b320e4c6eb0dae2d1438141c582de05ac13a81ff09661aec048816d874e278a073c16b02da02cc07480e501ce07340e4847f16720992073c0b31672098462c898080f30024059840f01ce03b407981f716de0e3c1c9832907a20f5c175807881cf02cc07380f104722dbc08d82611399055e0e28a2104a607844fa40e782a602cc20e829907120e4c08d832907a20f64175815703da1aec073816b02da0a746048261048e006434d424782d605c423e8437048d0a7613c84c1053a10ac5d3827900a2024462c83690d5a1aa41d1834318362b84312837d0bf20b5415186b4853b1bd436f8343083107b613a81ec853302cc5b7415381660cac19683d902a50a5e059801f022a2fac6024247848e2902142c18f00e5091e4fb82471495027e25584af183e08fc01d8b5f05610036001800d013d09c62ad827084af2d9c2784245853e09120cac461032a287c5038217147506560ca8a15040e27fa0cac205041a28aa0c7c9f704ae063c518819514210a0603989f704af113c476421b9492288c10d8a10848b0a74194800083db005c61541e981362acc2ec41e386b22ec20efc5750ae613d4253412f83be07a44f540cb819604bc0f181ed08a9078e48a81e31239077e51789e503be27d2016c02d02010846239850e83d3281450c41418ab60ffc633413f87f60ecc57c40a584fe2dc4293852906f2155420283f3025a2ae432e8141027e172456483cb014a123421e81eb05ee10920a0c12d0281079e1158056819f0d2c25080ce83bb056c558418386920d12097c0cb13e228740f0892a80ab04e409e8121004604c4097805b00aa060a0edc3f30696023425080cf166d072e2da87b0803b07b400e41c584a607940f689e483870e341ba41ad87e62c9a053c287014d06ae28484f4833b0ffc187419987ce2c7409c40cf878e0f24067830282cf0e845f64005800a2e120b2c3b302ca144c2a341658892111c57c405980b22bca0a7cb210ad9052e0af89d08293140452686590cae16dc2f98bfa828309fc5ec8b70824b0a3c3ed875d0bcd04260e5801900e5041628385011029036615285ef06a9032e06581e703d607744f440cb8196246c0ed89228197077c0f48912818725e41348356817302e44998a5705fa296205dc40b07160c841ee40b98172297417d893681730be417f8934816b14d422f40b1838602c44f581dd13c902c60f381e11431029e09b8bce814b0fcc634409d87420d8a04dc3a1019502461f3887880d3158c034408381060bca03bc3fb0c7901be4f7800080d70e8c1a640698a6a143201cc0390201) (ReplayFast.packedGroup 6 0x1304600807b019a221a04ac0cd1089024e021800900a6024a021c00900a6010c0b18ab501fe211a021c0ff1132211c59c80a10166010a029c0530ac20a1c19387d50b22007c536838702b6130426f872f001a08a42ee883680a7014c55b872f0ace2e6419a800e80a702543978229017209f44528053052902e604a872f0172053445240b984520a4c029c5e1154a29f4029409585a6211c39c884480f702cc0b1405387e60522027c8970f6a2df4451402d8faa210a004c009113600b407f889e805b014c016804f00f5014e004889b0f66015c3ea8bb9113d013e2ad83f9050e2afc04a804e801301ec00488430faa228c02982d30e5e08d4058c2950bbe178456f8aa5098a09f459d858880a7082c3da4009805a01ec058800900a62a8442340538ab60fe40a38b9f009e056c2918b610e5e06ec4134009826e156c1fc840916ba0b4c59c872f00122a8411a83ad00a62d3c043838100a20174618886508d62b12058c0b1017102ee5b58b47189d02c63ea8aa1018501ee0588057112a311c3d9807b02c102e610587948163031c05c407b96720284059807b0982127405840b9907e035c06580bb156a2ce400380b301c608ac44080b912dd032e011883f0046225c0658aa11131032e011849d0982032c06bc163156a082c3d840cb804600340b3802d01762ad459c8007014202cc071822b052a2d3c44088b90bbe0dfc5e18605031103266258b4703b500b60168057005a211401680c901961cbc62585e1154a076c006801916c2209a065c0cb01ae056c62b40d7908e11043ca40cb84560a542ef8a850c0a276c3ca815b083a2c3c1438c07106e0e240508abb15060032064c02d107e031e39d8b08805b00b444e88a10faa2a84452402d805a031c3ea8755113d031e20881670e760ef2016c0c70192228444d8897005a1ed459c82d301421cbc0c28235001a2d84431805d06a2035c2d38adf0025032606380c915422272064c739018f031c39787d51132227c4528235052a178455281db001a2d8400c8864818f1f5444c889f05a6030e10587b88177225c0af81ca81730cc4199889481332a1404c40b18162132c2628882816b0ccc4ea40b197ee227a04cc795056620da04ac38709bd024e3ea883e80ff01742de407984ea0502031c27b174900be58288a4804b079c148402380461044012802f00c62ad459c8163016602843ea8042805f00940118411001a00bc55a8b3902c6028405980db00f22ce40508043093a130403dcb090c5a17a43118aa50c4218141f38401052a01ec09e40439612188c55283e700860f1c09e407996ba2c6c1728043961218b42f486210c0a2c1c45188891662100414a837f00c900be01187d5160e010a012c023082200bc0128ab51672058c059807880f70f1c1bf822b063a220a03ccb3901422f5c58486210c4618b43028aa50bd22c1c452888900eb100430d829513c20dfc039c3c700cb084c18e4025804600bc1d38b070faa1ee401288a4805f14c4208800d07fe156c3ea806502360af455a8b390506316c0b180e30166036c0038037160e227c017888880cf09f44bd40658822057c00389590faa0e9c1f3825f00ca1ee4088812d15e901965848b7d0c5a1f3c3bb406396120f9c03186250fa6188c552812d18d6186c45040638f6e129411d4043988e1ee201cc27b04560b7a01bc4af163613cc3ee82ed042100ce1c98b7a80472c2431685e90c462a941f383a70d6e1acc200829513c604e409e810f0226008c064813116a10036006886f13c200dc13e8876805f08ac19e896e803f026458740199896178c3e9805d0241003600f887100661e9c01c815b0e5e08d400c841b076e0ed4439885d08da0d44006401980661e9c01788750032010c43b4039805e21d401987a7003221dc59583cd105d007e01987a70072007c397403980661e9c0178875003221dc193886d00c6217419d803912a1018e01987a7005e21d400c806310ed00e601987a7005e21d400c887700722174031cb1f00870f4c1b3882e807300cc3d3802f10ea006443b832710da02fc164805d0676010c479402f807200bc43b40398aae0fe401c87a7009f04dc2078287173e070c5364039806621bc01b8b7d10ed00ce019803880931834052403990ee00de3ea882e806b16d4051872e80671b94373802f04fa21d42ec865d0ba208ac33380a4805f0fe4017872f04fa00cc43981dd163e1e9c42e812d027500ce017872f156e197c3d38c7310b900be0178b3d10e500be0178aa110e100be32f885d00ba159c5cc800f045a021a016c22b0cb90066016872f00321074265886c805b155413e822903520a4426084cb0bbe21b456f82ab16e221741c0823c8057016c0434019803221bc00fc15b156a20ba00cc5551612188456f827d0b11003602e831b05290026024838b07ba02ec3014003816600640018239003e261a001c003003200340598009003e09844bc401f820200b401980ee801b02cc59c4009816608dc274832b065a2f4c16282c3031a00dc10d400380120064059841d0056000c006822301d208dc275817d151a0cac24c827917a6176c017400d89de007c05980ef006a019403d800c806b00d40bf400d89a602cc032807900e600340c6822700e9007e05980eb01ca07044728203003e00de59c8260803f2ce414240038056))) (q (q (ReplayFast.packedGroup 6 0x2cf4009800100160d84026800700a60d8460a40538a62046c1418c5b03722ce41668137033e190c1db836100be13dc04d86170b0217140298b1f08fa0f3c09082c116b6014416e845312320ad2029c0530fbe1d5c4f3873e80bf06e429883a10c860edc01387d1006e151c23c843905c6014c02f8771036221aa02fc3ed0a0e2614125827704820754139405390fe1fa442f875900be2cca026c001033e190c005804d09ee026c30b86130b8a195c02986010ea21f7c4194053906a1f7c3a9404d802600040cf8643001600dc02680130c86067c01b83a100a601f45ce882a80fb0e845a28b9d1879014e5ce8832809b20d43a9808d027216fc309839d105900de1db83ed08fa151c1c88a1305b2014415080530241000e0478139154a17841c140018016004c026807306c2001c09b855b016a000c298811b05062ce455a8c5b02c6038c05980ab01be036c0008037011602245ba807c811711f41dc8b5f05c213c4284846301c101f6430833100fa23fc04788088113156c03e880f092a0894139896b12da259c1288098800702d41d08361000e0fb40458b75105a060c3a9859909ee0f841258331048220f404480ad0005022e2ad88350fba12dc27b809b0c2e27cc3ff84af010a022c3a9830d033a01c45358bd304c2055a05ac361000e156c38e871f109e2ce455a816301b6038c01b887b00fa207c047822511f101f6258827509e615e42a28978809b002c026807384fa01f2026c0b5115a216c59c8ab50142058c0598893007f0fb42008a6715d60dfc31086230c5a181455285e9027a00a603982948027004c59e80c50016004c026803f14ce188c552839b04fa0fb41b080570052057c00383c312b62edc11282750f0d00a601f8a670c462a041cd827d07da0d840038ac106c6110c55a82831672058c06d80df016602fc47d88cf131210b401482fb059e262c26580d8818b013406281810f750316026800b007e09f41b0800700ae2ad41418b3902c625ec071825f07de25b203ecb83051e0e04085403f807e22a45338aeb080204dc31086230c5a09e4086837f02aa05643028aa50bd2058c05080b308260a54039888e809b013400580b10456013c56c8a66809f06043e0404d801602c41b08007009a1cec533404d909e08ac59c8ab502c602cc071842d111a131c4b9403f91522d4c3e34035988e1e7a015c39708ce0132009c01300160d8401a80b5007e22c400381810f8a0a0c015825f00cd00ae1d0876b0fe6013c015403f8016004c01a80b501620d843b88007007e02dc3fa825f12f9016e1f680c4806b015c01a800b0162216a01fc05b00fa312a01ac05701ae00d4009800b0ea6002c01f40c58ae2031404d403f846a0a5406485e3106a1f4c5b08c3f024100d601a8013816a004c01f82d30016032c0d180d081cb04b412a40d18016004c01f82d3016a032c3e280b1845602c2065c1810f9902d61d08aae807f002c00980cb10b60edc02b827d098a02d401f879c816b015c20e815b085a20ec55d80b51065032e00980d10aaa032c02b40d1801606041db879f083a056c2168abb00ae20f441a84c70169004e005818100260d84068800712be057c14180e481a30d840748133116203443e640e98f8222a4068cb39156a08ac00380e312e9004e1f680e900ae03444268507035a004c02b40e9909e04cc42d40e7842a0dea009c661002503461cd80d081cb09f44c640d7898a09f42aa812281a308ac13e83c28197131413e812281871f5442540b98f7a04cc3e4400b8faa002c132836103e9026610b8962812b1ef456c8416812709ec3cd40538c220272010c27517a50076143813704e5002e00580530126034c13c803f074215845d984c10c8600841db852d07da2e7c3ea841b0c3e09841fc84f70326026c5a485710c1e185c309837f0f261e443ce83c7079204c430285c50cae0c7418a824d0ade007409c409381a609e401f86430a5a00c40df852d173e1f5402ec7750f1e279c3c8405386c2001c2968b9f02be257a027c231155e1cf2021c7d50f2d00d60b18042803f249c426400b97ae002c01a8a9f04f2007c1db84df0faa00fc3c8404386c22fd201ac00b030200d41db84df0faa1e4201ac181074200b4584862d0bd20a541158aaf0f8900b655787be8017002c012cb3d003f0d8400ac15f17e9002e0c0800b0faa1e72005c3ed01a61f5413c800b1676015c11584a1029d002e55285e10049002600a802d002a002c3da89db0ba2199c13d870b0e1a002427188a3009e029445083f908360e6462a4015803e002c00a815f006a1f543ca401f8016007a00ac00b0012007c19387d5002a0a3c04c85de803f03fc2ca87b88017007c02180090016225c58486210c0a210c44b8023156a2ce424e8163014202cc2608c011109007e02180090016225c58388a28017002c4518287064e007c5cf8a6d00a62212005c27d0126228455b8b990cbe1cbc40a822910c6022c005805d0bca210c2d680d11671024e13e855510860b4c39782290522177c56f858700f70e041b98b4e80a70e1c0ad84c109be1cbc0c8800c808704dc0218561050e1d2c004805300f61f542ce801f173e135426684d102c60e54299800116462dec25380e3015613cc23d8445032a09d424a407b808600240298093004617ac3108605012a2ad459c849d0142) (ReplayFast.packedGroup 6 0x2f408f8397058e2b8c6048260807b00e402b4037801e057c01e8045161218b42f48623154a0e9c1f389e302720a540288036808b0114088804b115a09fc0d9404b84161c5438b8013115101163dd804381621f0201ec00f007a0f9c0af83a7161201064f186230c5a014455285e9027200dc14a403d80861f540194037810a03d2019c20b00ad00560078014804b09f4092401387e604b454c80a4801f000400780250c62001c009872e806302c402b4025803e0092016c3a7161202dc316819913c617a45884025801e000401680250002003c016803d00622f5c0b18ab504421d4a018c3e717ae0ecc09b8163156a1b3c42d87530d9a20d458486210c461814018803f00da00cc41e80a1067e0c5c5bf82b7006e20b201fcc0d00ad00f65eb8161109d00ce06e8bd7076604dc5b783930d9a01b4019803788fa0302018c3c7118100b65eb8161108d00ae04680cf169500a6095813c804b040c012400f801e007e13e864f0fb60a3c1c08373165d003e0cf801f00022f5c0078028804b0dac62c836b0a220ff41ac840f026e156c012857b0aee09d4188809f0559003e016800f06d614441fe83b306b2103c60780fd01f200ac01e400f801e211c59c8007016622241988996805b22641b5851107fa0ecc1ac840f181e03f407c884f005714c4141825904ba097c025402997ae007c0008029005a00dc1d983590122103c01f853102362ad41418b39072e316c05080ab0166038c06f82b7006200ac0208b090c4218b430285e90a76171c3f540418fd20e9c0cd89e300c2217a01fc037007b20d458486210c5a18142f4840113c20a54086837f04f2084c5bd8baf016620f201bc71d07660d64207884f0a62046c55a8b39015602cc07180df00621fc401582270336021c03088688063046c2078531072e0a0c23f825f04b2096c0e9824302ee16e401e82dc805b229444c8b0908021884311862d13c2211c1bf8605154a17a459c861b052a028405983c704260c744444029803e02445eb8001006e00c41d983590122103c01f802d0a62046c59c8397014202cc15b8028807f031c43e4031909e2ad459c80b301c600c2016c85b005a015a01bc00f113e229444c802d868e12845b28623154a2b2410e401f8152007a012c40f026e010200fc001004a0bd45eb800f076604dc1ac840f005a14c408d8ab505062ce41cb801f01be02bc0718035064a0b1c23984f0806b11f461b402d81ba00b424d884f0d9a01b4019402d81ba01dc1d98c5900da213c0198afd05520afc28582e3005900ce1f3882d107a2c2415c83370c42188c31684190c0a2a942f4813d052a0f1c1098314804b000401283ff05ea103c3ad81370ab60af400783590a220dac60f8c51076601dc5e18b35060a0b9417684dd04ea303c07e8c5901f208fc1cb8bd3056e09cc13c828f0bbe179c3028a3d161222a4434888d098e3172016c3fb00ee03741d9835909360aa415f8c590872025c08e402585ea00045eb800f026e0d641fd80250766103c016853102362ad459c83970142038c15b803100532c2431685e90c462a94310860515f622c4447861b00522782018c42d115222341158a46805b213c013cb090c5a17a457d8056804b103c059864d1892118c26c401f816600cc326400f80462262005c22f080222a2000c0730016000400781810f95003e000800b06c2001c007876f002702dc4cb400f80020d84003800f02b60b4c1328958801f007c0168a670c462a943108adf04fa00941cd800107da004c1e18223044e08ac112800f0d261a4405c877b0f861e242ad827509622b0409c8b3b09ee021461180270afe080410187af07a207540bc8c1d087100b6012801f0002002c5a987ca804b007c012827d15d500960058001003e216455a8b3902c60284059803f1121007e000800b00e622aa009c00116a61e6a007c0e703f100060008025003e0004009800b0062068c1d0801f002600041b0802d0c8600d412f8007008a1eac3be89e70f462d6423e803702ba13dc04d824d0c2e05d42c0800f024208dc0d281a112e101161d08b9c806b0e840008b9d0f3900b61d08001160e00b2018c18107420d843e6803108120edc321841b0f5a0f3c3cf825f000e1dfc0268b330a0e093423e8197034a012c4b2403182661f0200fc001004a004c000800b008a00d400f8a670c462a9401880e50a62299c31287d3158213dc2a681330f461df403081208063299c31685e90c4a1f4c3118ac915022a941f68b7d0f3a19ec33f877518d2027414a813905fe07ac02a401f8016004c0008045006a007c298804f076e190c018854b09ee014c13f81e880a7026c30986570c021e8c3be89e70f55013e29881a302be0d843df877900b6256427b81070a9a1e84490806111b1007e00580130002011401a801f0c8600c40d1805c806b00d40278c4702661f3201ac0350a620edc32180310a9613dc556804d8efe1eb44f387a4806b00d43cf80530c8600c43f3883513ce20b2022c001008a02fc0ae804c808b0004022841102be01361b0800712b1011600080130016011402681b907420604016404d86c2001c000800b0516019a00fc04d003e1e5a026c27f0f2d011623f8361009a0edc0dc8ba9037e03dc3a9852b047201c428f8451008901363e0827b0099014e40c804d8f82249c45640018002)) (q (ReplayFast.packedGroup 6 0xa1c09b81190042103400380150016078c3f7800f0482000414a85e10bae178c0018265002a015c04380110c2a092402887e108d605cc0e74013802a01140008003002600a459c8ab5002a058c07180b3003a156c1418137081e001c0f18bd3002e1fbc0c38a3b043e287a00bc0291672005455a8163003a156c09b80ab0166005c0038015044a007c40f401787fa0d642078001075a01ec00b84f70fad00760138022800f0094003801504ea052a00dcb090c462a94209400780360074012840f04ea156c1418137167212dc13780b30106078c00389868037006c00e4025803a00ac012802f1612188454287d5003e00b2017c01d00560094006c0150faa2ce455a80a102c602cc4f0827d001900b64ed87cc801b2c2431685e9052a27843118aa50c4218141f38893042600342004025804a00ae00e8027802a00143ea801f115900760018265003a009a014c015003e213a013c02116121884542802313b6158400182650c5a17a431287d30002278414a8279044618a40138401000a04343ce81210c2a2dec028846b13ba0742013c0050fc9008e01189e1004a09f442d4025819a0002011c0150002213c39c884c80430054002884c803b09d4521401b802a058200cc7d518ad005e5518540802b000453f800300272ff400440038a7e000a008c46f0c5608ca002c3010003000c000800914fe0012005c1370ac20a1c3a581030a6d00160028b0700210016005800500061f2c62388aa8017002c20780050002000c0048359156a04dc59c8163014202cc008801307fa156c1ee82e5160e2c2431685e90c421814001889108020dfc4f080650529004e0028b07161218b42f48623154a18843028003116601d44484011800a000c00f88aa80170014001800b13c209f442c40058faa0012006c37f027a0f1c18e4005801a000c0028093002100160028003050e09945224005801a0014584862d0bd20a5400182790002002436486c70a6e215c2b0813702320f9c112820d040e1fec132823b141627f427b826b03e205a2008c00316061e6a007c561003a0084053400d8006030a002c005001e0f9c1d3800d188e000c1158094801f001400188a704161ef2006c003188e1f0a002c003000a058c55a8c568017000c4254005800a003c001800d156a2ce405980e300162c1c457400b801608ac2628186801f15841b3800d804e0012005c8910456131c0c340058006229c4258ab5167202cc071822b1116131c3ea81868007000400780050016007c1db8a7f000600440a8800d0fda09ec4ed82270b9d004653f8847001b000c1db801101aa18ba001c3b708360f4c3218a7f001a2cf434586890f6e1ee4296859104f2004c00380030f0a00542f08795051a05441138776802b13dc321800d154a15a409c849f05fa0234397897d046e151427940138a5a152c0a2824f0c3d002e0058a7f0009002e0028b3d0002003c0058013025a1f5413d8015005e227200ac015025a1c24383889f00922d3200ac22b0285004e3d987b70faa035c3dc400b8066002a008c3df0835002e00780010f2900160088005002a307c14d83b30a221f441fe855906d6316404f855b0a290016008800f0002004c00b8005188e1f54005801f0f8d002e1b58c1f007603ec28883fd076603f43ea80b10ab6006c4f0878d04f209d41364005802e006409687d5000a011c454400586d6316460f829b0076001408b80fb0a220ff41d980fd02be00643ea800b06d6307c01d851107fa0ecc1ac80690045002e0968047025a207c088800b169e02ec1d5887b18a221a2011c29b00f209d426e8271056212a40f78a8f024e0fbc45d40198f761f5402140178032311c00b4019802e008c1f387b3068e2d9431685e90faa1ee413e8acc802f22543ea889901021ec2009c00f002200040098019004a2df41f3801700ae2edc55285e10c4608cc5328b6500d61f9c3a9833d105a2ddc41e40258062005c3cf401b96d617842f38aa5147a04e4035808f0f4a31443d64019802e00c44274017983e0a6c1b5851107fa0ecc2968a9f176a155c1bb81650a8e15ec247845d04d206ac62c8438802720fc01e87948023003c00880170032006c01680128037004c62380130faa0f9c39b87350aaa0092009c4e300361f5405187690cde19c4009876680371f540224019802e003c00880190faa006c09683e70056028c014402b814612f401c876c80371f541f3802b0f9a1f1400d873480571f54015802d87ce00b2015c73701ae1cca014c0630ed500660078011000200ac00c80a30ed202043b2401980521eec39880190f7d00ae3ea801680330fcc01587a9046a0a5400c85e10f4230640d640298e5e028c3d840178002003c0088016803709f402c4017803600a400b8c1301a500a6051874c803700a43cb83e70f3a08ec27b801a805300cc3cb83e7007e1cb200dc7950f2e0f9c58486810cfa1cb43118221154a1e440148afd027e01b43c782a100fe1e4a008c00f002a00dc0088041188e006c13f85d90b961f4c220862f18aa048404883ab00a200d4433404784fe04442d1401b84f6006a020c01102be011c58383e70f9a0e9c0208bf2808f0044022c01f0f81005e62380168037011c45640179032011c42640118faa2f1c26884d500de14b420683b306b2057c30f850b0a262bb400880170036) (ReplayFast.packedGroup 3 0x2ca800300160014000801502be0062000c561161218b42f4862500020f9c003800313c2006c14a827902da1854095805108d6069c1b3822304ca04640e88c2c800b002c0028b090c5a17a400389e1052a089413e878c800b04dc2078b090c5a17a431185d7154a189400083e7000e000c200859f13c2001414a810d001209e40b686150272088c0ac805108d6003c006855b03c62f4c1398241049205cc24481cd04a2074a007c223026e103c003800304ca008c2ad81e317a609cc120824902e6062c244400b80261f540098015001e002c3cb400f800609940fa400b8ac2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17047 : (runProg 6 (evenMask 217) (s17047,get4 s17047 0) p17047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h32 h64 h76 h78 h87 h90 h93 h96 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u26 (R u14 (R u12 Z471 12) 14) 26)
  have u28 := (R u32 (R u26 (R u12 Z1425 12) 26) 32)
  have u30 := (R u32 (R u26 (R u14 Z1531 14) 26) 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17047 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5473,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,(R Z7502 u28 28),Z1145,Z1145⟩,(R u45 (R u43 Z2383 43) 45),Z3675⟩,⟨⟨(R u65 Z233 65),Z5838,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u23 Z1592 23),Z2673,(R Z4208 u27 27)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z6917 u16 16),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,Z1965,(R u26 Z2959 26),Z4672⟩,⟨⟨(R Z934 u90 90),(R (R (R (R Z7256 u10 10) u28 28) u64 64) u128 128),(R Z934 u90 90),(R Z934 u90 90)⟩,(R u43 Z2224 43),(R Z3210 u128 128),(R Z5210 u27 27)⟩⟩,⟨⟨⟨Z35,Z5506,Z35,Z35⟩,⟨(R u23 Z1164 23),(R Z7593 u28 28),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R (R Z2485 u104 104) u128 128),Z3758⟩,⟨⟨Z300,Z5860,Z300,Z300⟩,Z1731,Z2748,(R Z4322 u27 27)⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R Z6962 u30 30),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,Z2035,(R Z2998 u90 90),Z4712⟩,⟨⟨Z1001,(R (R Z7298 u16 16) u30 30),Z1001,Z1001⟩,(R u43 (R u12 Z2246 12) 43),Z3328,Z5280⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5694 u27 27),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R (R (R Z7696 u28 28) u64 64) u128 128),Z1254,Z1254⟩,(R u49 Z2529 49),Z3859⟩,⟨⟨Z354,(R (R Z6490 u64 64) u128 128),Z354,Z354⟩,(R u107 Z1819 107),Z2787,(R Z4498 u27 27)⟩,⟨⟨(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R Z7056 u16 16),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30)⟩,Z2059,(R (R Z3075 u28 28) u64 64),(R Z4801 u27 27)⟩,⟨⟨Z1031,(R (R Z7333 u16 16) u28 28),Z1031,Z1031⟩,(R u45 Z2301 45),Z3455,Z5306⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5801,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R Z7847 u64 64) u128 128),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨Z385,Z6781,Z385,Z385⟩,(R Z1888 u104 104),(R Z2839 u87 87),Z4620⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z7192 u10 10) u28 28),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,Z2155,(R u109 (R u93 Z3147 93) 109),Z4892⟩,⟨⟨Z1101,Z7406,Z1101,Z1101⟩,(R u45 Z2330 45),Z3615,(R Z5358 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5480,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1151 23),(R Z7512 u28 28),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u109 (R u107 Z2409 107) 109),Z3684⟩,⟨⟨(R u14 Z258 14),Z5842,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1617,Z2678,Z4230⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z6922 u16 16) u28 28),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R Z1990 u104 104),Z2973,Z4679⟩,⟨⟨(R Z983 u87 87),(R (R Z7266 u10 10) u104 104),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u107 Z2230 107),(R Z3235 u64 64),Z5219⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5676 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 (R u23 Z1209 23) 32),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,(R u113 Z2509 113),Z3762⟩,⟨⟨(R u23 Z320 23),Z5865,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1768,Z2769,(R Z4478 u27 27)⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R Z6976 u104 104),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,(R Z2044 u104 104),(R u43 Z3016 43),Z4728⟩,⟨⟨Z1016,(R Z7308 u16 16),Z1016,Z1016⟩,(R u43 Z2250 43),Z3393,Z5287⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5698 u27 27),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30),(R (R (R Z7767 u28 28) u64 64) u128 128),(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30)⟩,(R u113 Z2551 113),Z3863⟩,⟨⟨Z365,(R (R Z6730 u64 64) u128 128),Z365,Z365⟩,Z1837,Z2801,(R Z4504 u27 27)⟩,⟨⟨(R Z748 u16 16),(R Z7085 u28 28),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2064,(R Z3100 u128 128),Z4812⟩,⟨⟨Z1036,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1036,Z1036⟩,(R u45 Z2311 45),Z3462,Z5310⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5810,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u93 Z1493 93),(R u113 Z2617 113),(R Z3926 u27 27)⟩,⟨⟨Z393,Z6824,Z393,Z393⟩,(R u45 Z1905 45),Z2870,Z4628⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7217 u10 10) u28 28),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2203,(R (R Z3180 u30 30) u64 64),Z4897⟩,⟨⟨Z1108,Z7419,Z1108,Z1108⟩,(R u45 Z2334 45),Z3619,Z5396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5491,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1156 23),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u23 Z1156 23),(R u23 Z1156 23)⟩,Z2435,Z3708⟩,⟨⟨Z270,Z5851,Z270,Z270⟩,(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R u113 Z2712 113),Z4242⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z6929 u16 16),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,(R Z1995 u104 104),Z2984,Z4688⟩,⟨⟨(R Z988 u87 87),(R Z7275 u10 10),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u107 Z2238 107),(R Z3260 u128 128),(R Z5250 u27 27)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5683 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1218 32),(R (R (R Z7651 u28 28) u64 64) u128 128),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u113 Z2516 113),Z3773⟩,⟨⟨Z333,Z5871,Z333,Z333⟩,Z1780,Z2775,(R Z4488 u27 27)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,Z2051,(R u107 Z3035 107),Z4779⟩,⟨⟨Z1020,(R Z7320 u16 16),Z1020,Z1020⟩,(R u107 Z2270 107),Z3432,Z5298⟩⟩,⟨⟨⟨Z141,(R Z5702 u27 27),Z141,Z141⟩,⟨Z1388,(R (R (R Z7790 u30 30) u64 64) u128 128),Z1388,Z1388⟩,(R u113 Z2555 113),Z3873⟩,⟨⟨(R Z374 u16 16),(R Z6764 u16 16),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1853,Z2818,Z4592⟩,⟨⟨Z758,(R (R (R Z7162 u64 64) u104 104) u128 128),Z758,Z758⟩,Z2068,(R Z3104 u128 128),(R Z4847 u27 27)⟩,⟨⟨Z1040,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1040,Z1040⟩,(R u109 Z2315 109),Z3467,Z5318⟩⟩,⟨⟨⟨(R Z192 u76 76),Z5824,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u93 Z1517 93),Z2651,Z4031⟩,⟨⟨(R Z403 u104 104),(R Z6863 u104 104),(R Z403 u104 104),(R Z403 u104 104)⟩,(R u109 Z1931 109),(R (R Z2891 u104 104) u128 128),Z4640⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7233 u10 10),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2212 43),(R (R Z3184 u30 30) u64 64),Z4903⟩,⟨⟨Z1126,Z7430,Z1126,Z1126⟩,(R u45 (R u14 Z2338 14) 45),Z3639,Z5411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5499,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1160 23),(R Z7568 u28 28),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R (R Z2460 u16 16) u64 64),Z3716⟩,⟨⟨Z289,Z5856,Z289,Z289⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2719 113),Z4252⟩,⟨⟨(R u107 Z556 107),(R Z6937 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,Z2020,(R Z2994 u90 90),Z4700⟩,⟨⟨Z993,(R (R (R Z7291 u10 10) u64 64) u128 128),Z993,Z993⟩,Z2242,Z3317,(R Z5254 u27 27)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5689 u27 27),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1246,Z7664,Z1246,Z1246⟩,(R u113 Z2521 113),Z3810⟩,⟨⟨Z348,(R Z6186 u10 10),Z348,Z348⟩,(R u43 Z1789 43),Z2781,(R Z4492 u27 27)⟩,⟨⟨(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),(R (R Z7037 u10 10) u16 16),(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30)⟩,Z2055,(R u107 Z3044 107),Z4784⟩,⟨⟨Z1026,(R Z7327 u16 16),Z1026,Z1026⟩,(R u107 Z2276 107),Z3439,Z5302⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5706 u27 27),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1409,(R (R Z7829 u64 64) u128 128),Z1409,Z1409⟩,(R u49 Z2576 49),Z3878⟩,⟨⟨Z380,(R (R Z6769 u16 16) u28 28),Z380,Z380⟩,(R Z1884 u104 104),(R Z2835 u87 87),Z4604⟩,⟨⟨Z776,(R (R (R Z7178 u10 10) u16 16) u28 28),Z776,Z776⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3139 109),Z4882⟩,⟨⟨Z1095,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1095,Z1095⟩,(R u109 Z2326 109),Z3569,Z5323⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5830,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1572,Z2665,Z4196⟩,⟨⟨(R u65 Z434 65),(R Z6905 u10 10),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1955,Z2947,Z4652⟩,⟨⟨Z922,(R (R (R Z7248 u10 10) u28 28) u30 30),Z922,Z922⟩,(R u43 Z2217 43),(R Z3206 u128 128),Z5203⟩,⟨⟨Z1138,(R Z7457 u30 30),Z1138,Z1138⟩,(R u109 Z2358 109),Z3654,(R Z5450 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5476,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1147,(R Z7503 u30 30),Z1147,Z1147⟩,(R u45 (R u43 Z2393 43) 45),Z3677⟩,⟨⟨(R u65 Z239 65),Z5839,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u93 Z1610 93),Z2674,Z4220⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z6918 u16 16),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1967,(R u26 Z2962 26),Z4674⟩,⟨⟨(R Z960 u27 27),(R (R (R Z7259 u10 10) u30 30) u104 104),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u43 Z2225 43),Z3211,Z5213⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5507,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,(R (R (R Z7596 u28 28) u64 64) u128 128),Z1201,Z1201⟩,(R (R Z2486 u104 104) u128 128),Z3759⟩,⟨⟨(R u23 Z308 23),Z5861,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1742,Z2750,Z4350⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z6967,(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,Z2038,Z2999,Z4716⟩,⟨⟨Z1002,(R (R Z7301 u16 16) u104 104),Z1002,Z1002⟩,(R u43 Z2247 43),Z3339,Z5283⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5695 u27 27),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2530 49),Z3860⟩,⟨⟨Z357,(R (R Z6626 u64 64) u128 128),Z357,Z357⟩,(R u107 Z1827 107),Z2795,(R Z4499 u27 27)⟩,⟨⟨Z724,(R (R Z7062 u16 16) u104 104),Z724,Z724⟩,Z2060,(R (R Z3077 u28 28) u64 64),Z4809⟩,⟨⟨Z1032,(R (R Z7337 u16 16) u104 104),Z1032,Z1032⟩,(R u45 Z2307 45),Z3456,Z5307⟩⟩,⟨⟨⟨Z173,Z5804,Z173,Z173⟩,⟨(R (R Z1461 u90 90) u96 96),(R (R Z7852 u64 64) u128 128),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,(R u113 Z2613 113),Z3884⟩,⟨⟨Z387,Z6788,Z387,Z387⟩,(R Z1889 u104 104),Z2840,Z4624⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z7203 u10 10),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,(R Z2177 u10 10),(R u109 (R u93 Z3150 93) 109),Z4893⟩,⟨⟨Z1102,Z7411,Z1102,Z1102⟩,(R u45 Z2331 45),Z3616,(R Z5359 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5485,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1152 23),(R (R Z7522 u28 28) u30 30),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u109 (R u107 Z2419 107) 109),Z3688⟩,⟨⟨(R u14 Z261 14),Z5844,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R Z1623 u87 87) u96 96),(R u49 Z2682 49),Z4232⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z6924 u16 16),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,(R Z1991 u104 104),Z2975,Z4681⟩,⟨⟨(R Z984 u87 87),(R Z7269 u10 10),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u107 Z2232 107),(R Z3236 u64 64),Z5220⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5678 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 (R u23 Z1210 23) 32),(R (R Z7611 u64 64) u128 128),(R u32 (R u23 Z1210 23) 32),(R u32 (R u23 Z1210 23) 32)⟩,(R u113 Z2510 113),Z3763⟩,⟨⟨Z328,Z5867,Z328,Z328⟩,Z1770,Z2771,(R Z4480 u27 27)⟩,⟨⟨Z618,Z6978,Z618,Z618⟩,(R Z2046 u104 104),(R u107 Z3028 107),Z4732⟩,⟨⟨Z1017,(R (R Z7310 u16 16) u28 28),Z1017,Z1017⟩,(R u43 (R u12 Z2251 12) 43),Z3394,Z5290⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5699 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30),(R (R (R Z7768 u28 28) u64 64) u128 128),(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30)⟩,(R u113 Z2552 113),Z3864⟩,⟨⟨Z366,(R Z6732 u16 16),Z366,Z366⟩,Z1847,(R u23 Z2807 23),(R Z4508 u27 27)⟩,⟨⟨(R Z749 u16 16),(R Z7108 u28 28),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2065,(R Z3101 u128 128),(R Z4843 u27 27)⟩,⟨⟨Z1037,(R (R Z7357 u16 16) u28 28),Z1037,Z1037⟩,(R u45 Z2312 45),Z3463,Z5311⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5816,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u93 Z1497 93),Z2628,Z3984⟩,⟨⟨Z396,(R (R Z6828 u64 64) u128 128),Z396,Z396⟩,(R u109 Z1918 109),Z2873,Z4630⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7228 u10 10) u28 28),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2204,(R (R Z3181 u30 30) u64 64),Z4899⟩,⟨⟨Z1111,(R Z7424 u28 28),Z1111,Z1111⟩,(R u45 Z2335 45),Z3620,Z5402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5492,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1157 23),(R Z7534 u30 30),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R Z2456 u64 64),Z3710⟩,⟨⟨Z276,Z5852,Z276,Z276⟩,(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R u113 Z2713 113),Z4244⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z6933,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,Z2008,Z2986,Z4692⟩,⟨⟨Z989,(R (R (R Z7277 u10 10) u64 64) u128 128),Z989,Z989⟩,(R u107 Z2239 107),(R Z3261 u128 128),(R Z5251 u27 27)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5685 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1219 32),(R (R Z7654 u30 30) u104 104),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u113 Z2517 113),Z3774⟩,⟨⟨Z335,Z5872,Z335,Z335⟩,Z1781,Z2776,(R Z4489 u27 27)⟩,⟨⟨(R u109 Z657 109),(R (R Z7021 u64 64) u128 128),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2052,(R u107 Z3037 107),Z4780⟩,⟨⟨Z1021,(R (R Z7322 u16 16) u28 28),Z1021,Z1021⟩,(R u107 Z2271 107),Z3433,Z5299⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z5703 u27 27),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1391,(R (R (R Z7793 u30 30) u64 64) u128 128),Z1391,Z1391⟩,(R u113 Z2556 113),Z3874⟩,⟨⟨(R Z375 u16 16),(R Z6765 u16 16),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1858,Z2819,Z4596⟩,⟨⟨Z772,(R (R Z7173 u10 10) u16 16),Z772,Z772⟩,Z2069,Z3105,(R Z4848 u27 27)⟩,⟨⟨Z1041,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1041,Z1041⟩,(R u109 Z2316 109),Z3491,Z5320⟩⟩,⟨⟨⟨(R Z193 u76 76),Z5825,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u93 Z1518 93),Z2659,Z4040⟩,⟨⟨(R Z404 u104 104),(R (R (R Z6873 u64 64) u104 104) u128 128),(R Z404 u104 104),(R Z404 u104 104)⟩,Z1939,(R (R Z2892 u104 104) u128 128),Z4644⟩,⟨⟨Z883,(R Z7235 u10 10),Z883,Z883⟩,(R u43 Z2213 43),Z3193,Z5193⟩,⟨⟨Z1129,(R Z7448 u28 28),Z1129,Z1129⟩,(R u45 (R u14 Z2339 14) 45),Z3641,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1161 23),(R Z7569 u30 30),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R (R Z2482 u104 104) u128 128),Z3719⟩,⟨⟨(R Z294 u78 78),Z5857,(R Z294 u78 78),(R Z294 u78 78)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2720 113),(R Z4266 u27 27)⟩,⟨⟨(R u107 Z557 107),Z6942,(R u107 Z557 107),(R u107 Z557 107)⟩,Z2021,(R Z2995 u90 90),Z4704⟩,⟨⟨Z995,(R Z7293 u16 16),Z995,Z995⟩,(R u43 Z2243 43),Z3321,(R Z5255 u27 27)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5691 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R Z7666 u64 64) u128 128),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,(R u49 Z2525 49),Z3830⟩,⟨⟨(R Z349 u87 87),(R Z6248 u16 16),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u43 Z1801 43),Z2782,(R Z4494 u27 27)⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),(R Z7053 u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,Z2056,(R u107 Z3045 107),Z4793⟩,⟨⟨Z1027,(R Z7328 u16 16),Z1027,Z1027⟩,(R Z2294 u76 76),Z3451,Z5303⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5707 u27 27),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1411,(R (R Z7831 u64 64) u128 128),Z1411,Z1411⟩,(R u49 Z2579 49),Z3879⟩,⟨⟨Z381,(R (R Z6773 u16 16) u104 104),Z381,Z381⟩,(R Z1885 u104 104),(R Z2836 u87 87),Z4612⟩,⟨⟨Z812,(R (R (R Z7179 u10 10) u16 16) u30 30),Z812,Z812⟩,(R u109 (R u107 Z2139 107) 109),(R u109 (R u93 Z3141 93) 109),Z4889⟩,⟨⟨Z1096,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1096,Z1096⟩,(R u109 Z2327 109),Z3570,Z5324⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5831,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 (R u23 Z1580 23) 32),Z2667,(R Z4205 u27 27)⟩,⟨⟨(R u65 Z437 65),(R Z6909 u10 10),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1956,(R u26 Z2953 26),Z4656⟩,⟨⟨(R Z930 u90 90),(R (R Z7249 u10 10) u28 28),(R Z930 u90 90),(R Z930 u90 90)⟩,(R u43 Z2221 43),(R Z3207 u128 128),Z5205⟩,⟨⟨Z1141,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1141,Z1141⟩,(R u109 Z2360 109),Z3656,(R Z5451 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5478,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1149 23),Z7507,(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u45 (R u43 Z2394 43) 45),Z3680⟩,⟨⟨Z247,Z5840,Z247,Z247⟩,(R u93 Z1611 93),Z2675,Z4224⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z6919 u16 16),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,Z1975,(R u26 Z2964 26),Z4676⟩,⟨⟨Z970,(R (R Z7263 u10 10) u30 30),Z970,Z970⟩,(R u107 Z2228 107),(R Z3232 u64 64),Z5216⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 (R u23 Z1203 23) 32),(R Z7600 u30 30),(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨Z309,Z5862,Z309,Z309⟩,Z1754,Z2757,Z4362⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R Z6972 u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,Z2041,(R u43 Z3005 43),Z4720⟩,⟨⟨Z1005,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1005,Z1005⟩,(R u43 Z2248 43),Z3375,Z5284⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5696 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z7747 u28 28) u64 64) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2549 113),Z3861⟩,⟨⟨Z359,(R Z6715 u16 16),Z359,Z359⟩,(R u107 Z1828 107),(R u23 Z2796 23),(R Z4500 u27 27)⟩,⟨⟨(R Z746 u16 16),(R Z7064 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2062,Z3093,Z4810⟩,⟨⟨Z1034,(R Z7338 u16 16),Z1034,Z1034⟩,(R u45 Z2309 45),Z3458,Z5308⟩⟩,⟨⟨⟨Z179,Z5806,Z179,Z179⟩,(R (R (R Z1462 u76 76) u90 90) u96 96),(R u113 Z2614 113),Z3885⟩,⟨⟨Z390,Z6794,Z390,Z390⟩,Z1890,Z2844,Z4625⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7210 u10 10),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2178 u10 10),(R u109 (R u93 Z3151 93) 109),Z4894⟩,⟨⟨Z1105,(R Z7413 u28 28),Z1105,Z1105⟩,(R u45 Z2332 45),Z3617,(R Z5361 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5486,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1153 23),(R Z7526 u28 28),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u109 (R u107 Z2420 107) 109),Z3690⟩,⟨⟨(R u14 Z262 14),Z5846,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32),(R u49 Z2687 49),Z4236⟩,⟨⟨Z512,(R Z6927 u16 16),Z512,Z512⟩,(R Z1992 u104 104),Z2978,Z4683⟩,⟨⟨(R Z985 u87 87),(R (R (R Z7271 u10 10) u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u107 Z2233 107),Z3237,Z5221⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5679 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u32 Z1215 32),(R Z7647 u28 28),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u113 Z2511 113),Z3764⟩,⟨⟨Z330,Z5868,Z330,Z330⟩,Z1771,Z2772,(R Z4482 u27 27)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z6997 u28 28),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R Z2047 u104 104),(R u107 Z3031 107),(R Z4772 u27 27)⟩,⟨⟨Z1018,(R Z7316 u16 16),Z1018,Z1018⟩,(R u43 (R u12 Z2252 12) 43),Z3395,Z5291⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5700 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30)⟩,(R u113 Z2553 113),Z3866⟩,⟨⟨Z369,(R (R Z6748 u10 10) u16 16),Z369,Z369⟩,Z1849,Z2815,(R Z4510 u27 27)⟩,⟨⟨Z752,(R Z7109 u30 30),Z752,Z752⟩,Z2066,Z3102,(R Z4844 u27 27)⟩,⟨⟨Z1038,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),Z1038,Z1038⟩,(R u109 Z2313 109),Z3464,Z5312⟩⟩,⟨⟨⟨Z190,Z5817,Z190,Z190⟩,(R u93 Z1515 93),Z2645,(R Z4004 u27 27)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z6847 u28 28) u64 64) u128 128),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u109 Z1924 109),(R (R Z2887 u104 104) u128 128),Z4632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7230 u10 10),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2205,(R (R Z3182 u30 30) u64 64),Z4900⟩,⟨⟨Z1114,(R Z7425 u30 30),Z1114,Z1114⟩,(R u45 (R u14 Z2336 14) 45),Z3632,Z5407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1158 23),(R (R Z7545 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R Z2457 u16 16),Z3713⟩,⟨⟨Z285,Z5853,Z285,Z285⟩,(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),(R u113 Z2714 113),Z4246⟩,⟨⟨(R u107 Z551 107),Z6934,(R u107 Z551 107),(R u107 Z551 107)⟩,Z2017,Z2989,Z4693⟩,⟨⟨Z990,(R (R Z7279 u10 10) u104 104),Z990,Z990⟩,(R u107 Z2240 107),(R Z3262 u128 128),(R Z5252 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5686 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1221 32),(R Z7656 u30 30),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u113 Z2518 113),Z3793⟩,⟨⟨Z341,(R Z5966 u16 16),Z341,Z341⟩,Z1782,Z2778,(R Z4490 u27 27)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2053,(R u107 Z3041 107),Z4782⟩,⟨⟨Z1024,(R (R Z7323 u16 16) u30 30),Z1024,Z1024⟩,(R u107 Z2273 107),Z3434,Z5300⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z5704 u27 27),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1394,(R (R Z7816 u64 64) u128 128),Z1394,Z1394⟩,(R u113 Z2557 113),Z3875⟩,⟨⟨(R Z377 u16 16),(R Z6766 u16 16),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1859,Z2821,Z4600⟩,⟨⟨Z773,(R (R Z7175 u10 10) u16 16),Z773,Z773⟩,Z2072,(R u45 Z3108 45),Z4870⟩,⟨⟨(R u93 Z1077 93),(R (R Z7385 u16 16) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2317 109),Z3498,Z5321⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5826,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u93 Z1554 93),Z2661,Z4044⟩,⟨⟨(R Z405 u104 104),(R (R Z6882 u64 64) u128 128),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1943,Z2942,Z4646⟩,⟨⟨(R u26 Z894 26),(R (R (R Z7237 u10 10) u64 64) u128 128),(R u26 Z894 26),(R u26 Z894 26)⟩,(R u43 Z2214 43),Z3202,(R Z5196 u27 27)⟩,⟨⟨Z1132,(R Z7449 u28 28),Z1132,Z1132⟩,(R u109 Z2356 109),Z3652,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1162 23),Z7574,(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R Z2483 u104 104),Z3735⟩,⟨⟨(R Z295 u78 78),Z5858,(R Z295 u78 78),(R Z295 u78 78)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2726 113),Z4308⟩,⟨⟨(R u107 Z558 107),Z6959,(R u107 Z558 107),(R u107 Z558 107)⟩,Z2022,(R Z2996 u90 90),Z4706⟩,⟨⟨Z996,(R Z7294 u16 16),Z996,Z996⟩,(R u43 Z2244 43),Z3325,(R Z5256 u27 27)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5692 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R (R Z7677 u64 64) u104 104) u128 128),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,(R u49 Z2527 49),Z3854⟩,⟨⟨(R Z352 u87 87),(R (R (R Z6289 u16 16) u64 64) u128 128),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u107 Z1815 107),Z2783,(R Z4496 u27 27)⟩,⟨⟨(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R Z7054 u16 16),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30)⟩,Z2057,Z3047,Z4797⟩,⟨⟨Z1028,(R Z7330 u16 16),Z1028,Z1028⟩,(R u45 Z2299 45),Z3452,Z5304⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5790,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1412,(R (R (R Z7839 u64 64) u104 104) u128 128),Z1412,Z1412⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨Z382,(R (R (R Z6778 u16 16) u64 64) u128 128),Z382,Z382⟩,(R Z1886 u104 104),(R Z2837 u87 87),Z4616⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z7182 u10 10) u16 16) u104 104),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3143 109),Z4890⟩,⟨⟨Z1098,Z7399,Z1098,Z1098⟩,(R u109 Z2328 109),Z3613,Z5325⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5834,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 (R u23 Z1581 23) 32),Z2671,(R Z4206 u27 27)⟩,⟨⟨(R u65 Z440 65),(R Z6910 u10 10),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1959,Z2957,Z4664⟩,⟨⟨(R Z931 u90 90),(R (R (R Z7251 u10 10) u28 28) u104 104),(R Z931 u90 90),(R Z931 u90 90)⟩,(R u43 Z2222 43),(R Z3208 u128 128),Z5206⟩,⟨⟨Z1143,(R Z7491 u28 28),Z1143,Z1143⟩,(R u109 Z2361 109),Z3660,(R Z5452 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5479,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1150 23),(R (R Z7511 u64 64) u128 128),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u45 (R u43 Z2395 43) 45),Z3683⟩,⟨⟨(R u14 Z249 14),Z5841,(R u14 Z249 14),(R u14 Z249 14)⟩,(R u93 Z1614 93),Z2676,Z4228⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z6920 u16 16),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1986,(R u26 Z2965 26),Z4677⟩,⟨⟨Z971,(R (R (R (R Z7264 u10 10) u30 30) u64 64) u128 128),Z971,Z971⟩,(R u107 Z2229 107),(R Z3234 u64 64),Z5218⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5674 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 (R u23 Z1206 23) 32),(R Z7601 u30 30),(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,(R u113 Z2508 113),Z3761⟩,⟨⟨(R u23 Z310 23),Z5863,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1755,Z2762,Z4366⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z6973 u30 30),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,(R Z2043 u104 104),(R u43 Z3011 43),Z4724⟩,⟨⟨Z1008,(R Z7307 u16 16),Z1008,Z1008⟩,(R u43 (R u12 Z2249 12) 43),Z3392,Z5286⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5697 u27 27),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1316 26),(R (R (R Z7762 u28 28) u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u113 Z2550 113),Z3862⟩,⟨⟨Z360,(R Z6725 u104 104),Z360,Z360⟩,Z1833,(R u23 Z2797 23),(R Z4502 u27 27)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2063,(R Z3099 u128 128),Z4811⟩,⟨⟨Z1035,(R Z7339 u16 16),Z1035,Z1035⟩,(R u45 Z2310 45),Z3460,Z5309⟩⟩,⟨⟨⟨Z186,Z5809,Z186,Z186⟩,(R (R (R Z1465 u76 76) u90 90) u96 96),(R u113 Z2616 113),Z3886⟩,⟨⟨Z391,Z6801,Z391,Z391⟩,(R u45 Z1892 45),Z2853,Z4627⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7215 u10 10),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2202,Z3158,Z4896⟩,⟨⟨Z1107,(R Z7414 u30 30),Z1107,Z1107⟩,(R u45 (R u14 Z2333 14) 45),Z3618,(R Z5362 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5487,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1154 23),(R Z7529 u28 28),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u109 (R u107 Z2421 107) 109),Z3707⟩,⟨⟨(R u14 Z267 14),Z5849,(R u14 Z267 14),(R u14 Z267 14)⟩,(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64),(R u113 Z2708 113),Z4240⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z6928 u16 16),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,(R Z1993 u104 104),Z2983,Z4684⟩,⟨⟨Z986,(R (R Z7272 u10 10) u104 104),Z986,Z986⟩,(R u107 Z2234 107),(R Z3258 u128 128),(R Z5249 u27 27)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5681 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1216 32),(R Z7648 u28 28),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u113 Z2513 113),Z3765⟩,⟨⟨Z331,Z5870,Z331,Z331⟩,Z1774,Z2774,(R Z4484 u27 27)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z7005 u30 30),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,Z2050,(R u107 Z3033 107),Z4778⟩,⟨⟨Z1019,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1019,Z1019⟩,(R u107 Z2269 107),Z3399,Z5295⟩⟩,⟨⟨⟨Z139,(R Z5701 u27 27),Z139,Z139⟩,⟨Z1387,(R (R (R Z7781 u30 30) u64 64) u128 128),Z1387,Z1387⟩,(R u113 Z2554 113),Z3868⟩,⟨⟨Z372,(R Z6756 u10 10),Z372,Z372⟩,Z1850,Z2816,(R Z4512 u27 27)⟩,⟨⟨Z756,(R Z7140 u30 30),Z756,Z756⟩,Z2067,(R Z3103 u128 128),(R Z4845 u27 27)⟩,⟨⟨Z1039,(R (R Z7366 u16 16) u30 30),Z1039,Z1039⟩,(R u109 Z2314 109),Z3465,(R Z5315 u27 27)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5823,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u93 Z1516 93),Z2646,Z4029⟩,⟨⟨(R Z402 u104 104),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z402 u104 104),(R Z402 u104 104)⟩,(R u109 Z1930 109),(R (R Z2890 u104 104) u128 128),Z4636⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7232 u10 10) u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2206,(R Z3183 u30 30),Z4902⟩,⟨⟨Z1125,Z7429,Z1125,Z1125⟩,(R u45 Z2337 45),Z3633,Z5408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1159 23),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R (R Z2458 u16 16) u64 64),Z3715⟩,⟨⟨Z286,Z5854,Z286,Z286⟩,Z1678,(R u113 Z2718 113),Z4248⟩,⟨⟨(R u107 Z554 107),(R Z6936 u28 28),(R u107 Z554 107),(R u107 Z554 107)⟩,Z2018,Z2993,Z4695⟩,⟨⟨Z992,(R (R (R (R Z7282 u10 10) u64 64) u104 104) u128 128),Z992,Z992⟩,(R u107 Z2241 107),Z3263,(R Z5253 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5687 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1243,(R Z7661 u104 104),Z1243,Z1243⟩,(R u113 Z2519 113),Z3799⟩,⟨⟨Z344,(R (R Z6170 u10 10) u16 16),Z344,Z344⟩,Z1784,Z2780,(R Z4491 u27 27)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7033 u64 64) u128 128),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2054,(R u107 Z3042 107),Z4783⟩,⟨⟨Z1025,(R Z7325 u16 16),Z1025,Z1025⟩,(R u107 Z2274 107),Z3437,Z5301⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z5705 u27 27),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1395,(R (R (R Z7822 u64 64) u104 104) u128 128),Z1395,Z1395⟩,(R u113 Z2558 113),Z3876⟩,⟨⟨(R Z378 u16 16),(R Z6767 u16 16),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1862,Z2834,Z4602⟩,⟨⟨Z774,(R (R Z7176 u10 10) u16 16),Z774,Z774⟩,(R u45 (R u43 Z2103 43) 45),(R u109 Z3134 109),Z4875⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2325 109),Z3564,Z5322⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5827,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1571 u78 78) u90 90) u96 96),Z2662,Z4048⟩,⟨⟨Z406,(R Z6885 u16 16),Z406,Z406⟩,Z1953,Z2946,Z4648⟩,⟨⟨Z906,(R (R Z7238 u10 10) u28 28),Z906,Z906⟩,(R u43 Z2216 43),(R Z3205 u128 128),Z5202⟩,⟨⟨Z1135,(R (R (R Z7452 u28 28) u64 64) u128 128),Z1135,Z1135⟩,(R u109 Z2357 109),Z3653,(R Z5445 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1163 23),(R (R Z7577 u64 64) u128 128),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R Z2484 u128 128),Z3756⟩,⟨⟨(R Z298 u78 78),Z5859,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u113 (R u65 Z1723 65) 113),Z2734,Z4312⟩,⟨⟨(R Z559 u76 76),(R Z6961 u28 28),(R Z559 u76 76),(R Z559 u76 76)⟩,Z2034,(R Z2997 u90 90),Z4708⟩,⟨⟨Z999,(R Z7295 u16 16),Z999,Z999⟩,(R u43 Z2245 43),Z3327,(R Z5257 u27 27)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5693 u27 27),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1253 u96 96),(R (R Z7686 u64 64) u128 128),(R Z1253 u96 96),(R Z1253 u96 96)⟩,(R u49 Z2528 49),Z3858⟩,⟨⟨Z353,Z6462,Z353,Z353⟩,(R u107 Z1818 107),Z2785,(R Z4497 u27 27)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z7055 u16 16),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z2058,Z3052,Z4798⟩,⟨⟨Z1030,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1030,Z1030⟩,(R u45 Z2300 45),Z3454,Z5305⟩⟩,⟨⟨⟨Z160,Z5795,Z160,Z160⟩,⟨Z1448,(R (R (R Z7841 u64 64) u104 104) u128 128),Z1448,Z1448⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨Z384,Z6779,Z384,Z384⟩,Z1887,(R Z2838 u87 87),Z4618⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,(R u109 (R u107 Z2141 107) 109),(R u109 Z3145 109),Z4891⟩,⟨⟨Z1099,(R Z7401 u28 28),Z1099,Z1099⟩,Z2329,Z3614,Z5326⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5837,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1582 32),Z2672,(R Z4207 u27 27)⟩,⟨⟨Z455,(R (R Z6911 u10 10) u104 104),Z455,Z455⟩,Z1962,Z2958,Z4668⟩,⟨⟨(R Z933 u90 90),(R (R Z7255 u10 10) u28 28),(R Z933 u90 90),(R Z933 u90 90)⟩,(R u43 Z2223 43),Z3209,Z5207⟩,⟨⟨Z1144,(R (R Z7500 u64 64) u128 128),Z1144,Z1144⟩,(R u109 Z2363 109),Z3672,(R Z5453 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17047 ok17047)
