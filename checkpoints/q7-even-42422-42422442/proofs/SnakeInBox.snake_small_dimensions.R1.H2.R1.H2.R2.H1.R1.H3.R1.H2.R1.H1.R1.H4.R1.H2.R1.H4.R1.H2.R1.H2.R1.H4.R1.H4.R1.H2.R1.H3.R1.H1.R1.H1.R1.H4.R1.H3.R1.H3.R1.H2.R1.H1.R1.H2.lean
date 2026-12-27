import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s37012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 9002812842170206535722) (lf 57349)) (node (lf 303139) (lf 8264898028930557345808) (lf 303139) (lf 303139)) (node (lf 1135011022429913260) (lf 9298167914032467279916) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6241755165) (lf 6272631652368769122316) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432583) (lf 3309933) (lf 130854634897464) (lf 84122371432583)) (node (lf 1044931881915957412) (lf 8264916047727113371672) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485877828) (lf 950340894362599432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282128667113555558440) (lf 91269397528596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43432789811215) (lf 107213658325020) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288653839) (lf 864793387331960860) (lf 3288653839) (lf 3288653839)) (node (lf 8707854109071898132620) (lf 950356289404665892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1126034063570387122) (lf 104464611000356) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 810731505810817156) (lf 927848738104918074) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322573461) (lf 900806792530427934) (lf 134702322573461) (lf 134702322573461)) (node (lf 729171) (lf 7674512142180183867400) (lf 729171) (lf 729171)) (node (lf 1843393) (lf 129755526299716) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1597587) (lf 3178821) (lf 9003074050948594499626) (lf 1597587)) (node (lf 125905692598437) (lf 7379562399781945344016) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325087) (lf 7379562422871689527354) (lf 12819325087) (lf 12819325087)) (node (lf 942183) (lf 9002776796880513089548) (lf 942183) (lf 942183))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 1062977068025610344) (lf 6198790635083801870468)) (node (lf 837764100167843978) (lf 864774696976515096) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668906121) (lf 14161117196) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 846766899831537684) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394254614662) (lf 13086916636) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401425) (lf 1008916274136809500) (lf 401425) (lf 401425)) (node (lf 131405532684431) (lf 122607358115888) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664461493) (lf 134151559610406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237127) (lf 1135014321366990912) (lf 1237127) (lf 1237127)) (node (lf 11946737814) (lf 7084360464600666636328) (lf 11946737814) (lf 11946737814)) (node (lf 1827015) (lf 134149546344456) (lf 1827015) (lf 1827015)) (node (lf 3178765) (lf 6494019616045590200356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 1062952877964492848) (lf 13221568645)) (node (lf 1384489) (lf 756688302966538264) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 1135009369000935482) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1098955282677432332) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 878285499884830736) (lf 13624270987) (lf 13624270987)) (node (lf 11068532859376786292772) (lf 918821190502694940) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15772246155) (lf 950356288330924052) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 1071953478269927444) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059465) (lf 927848736225869854) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995911824) (lf 7527028273677414498334) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750395977) (lf 127557509644344) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980599019) (lf 107763951239216) (lf 16980599019) (lf 16980599019))) (node (node (lf 118757524668552) (lf 684626310076760080) (lf 118757524668552) (lf 118757524668552)) (node (lf 105016045559987) (lf 1008898681950863400) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777817) (lf 103363220275208) (lf 1777817) (lf 1777817)) (node (lf 3440925) (lf 103365099323428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 1062952878098710578) (lf 13355835527)) (node (lf 57727112224777) (lf 7526983234382605828120) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 104463134605326) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 878296495538143256) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511117) (lf 837764092583575580) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 1826872) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902862) (lf 1062952876085444628) (lf 16040902862) (lf 16040902862))) (node (node (lf 12013707411) (lf 1008900885470511148) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 8264952079822667284510) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 134154580099188) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549853) (lf 15570108472) (lf 16980549853) (lf 16980549853))) (node (node (lf 1279072873654468620) (lf 918813493921284112) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9224227824150619963546) (lf 7527136367765052981292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728715) (lf 8707529812508821061644) (lf 1728715) (lf 1728715)) (node (lf 3162407) (lf 792724797640802342) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1062942977796014122) (lf 1138821)) (node (lf 1351843) (lf 7527046280379342618640) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 8264979113515059462196) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980353229) (lf 846766899294666764) (lf 16980353229) (lf 16980353229))) (node (node (lf 110511187370119) (lf 3408241) (lf 1098992666072973368) (lf 110511187370119)) (node (lf 1044931881915941000) (lf 7379508360984463310872) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912455614661) (lf 950350789967396872) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 9932570644) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365067) (lf 107214463729692) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210703) (lf 102260219002908) (lf 4228210703) (lf 4228210703)) (node (lf 1504246261309063238) (lf 116011094540324) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 68727329300565) (lf 129753378816036) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 98966046916740) (lf 107214866645050) (lf 98966046916740) (lf 98966046916740)) (node (lf 134702322458773) (lf 8265060166213724373022) (lf 134702322458773) (lf 134702322458773)) (node (lf 680007) (lf 91268592222216) (lf 680007) (lf 680007)) (node (lf 3227907) (lf 129756331606096) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1071954579660619824) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 8265006115321614434320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047669808) (lf 8265006138411358617658) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 7010555458514021908492) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399558) (lf 3416479) (lf 8707800059272789360708) (lf 7379454317793767399558)) (node (lf 1053944578863022218) (lf 8265042148516679974936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262138234951729288) (lf 116011094343692) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 846767999343181844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 878294296917508126) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 1008918473160097820) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 1004410480854859824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007273) (lf 12617859114) (lf 2007273) (lf 2007273))) (node (node (lf 48932092846101) (lf 112161125466188) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339638497305) (lf 837761895305265192) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 846766899026231304) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 8707628904894762926116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3539279) (lf 1071971072335282224) (lf 11074183301)) (node (lf 57727112241189) (lf 864774695634042904) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 900825484228100160) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1062952875548573708) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 878304191582781456) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 1134993975837704220) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 1062965520469164052) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 7231925398996240449556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114910844559501) (lf 1135014319085289502) (lf 114910844559501) (lf 114910844559501)) (node (lf 11289920815357093109794) (lf 6641602572536254922782) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 53331750395921) (lf 104466221785150) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135045111048913082) (lf 15973351472) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 1946378251) (lf 7084234350616960499728) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648923) (lf 7084360466799689891884) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007691) (lf 882808890184990728) (lf 1007691) (lf 1007691)) (node (lf 3359007) (lf 1098968476816965668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3490145) (lf 9002947954557074407474) (lf 1122313)) (node (lf 57728185999369) (lf 9297870665461944008728) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 927851480038883400) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 846766899428884494) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 864774695634100248) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 927836086473162780) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 14966833214) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315529777) (lf 9002893894868871446548) (lf 7315529777) (lf 7315529777))) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 7527109338470707314718) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 1062965524495695952) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980353213) (lf 12752224318) (lf 16980353213) (lf 16980353213))) (node (node (lf 1288046537603203086) (lf 1134986279256293392) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 106115557187757) (lf 9298023798844391161900) (lf 106115557187757) (lf 106115557187757)) (node (lf 1663131) (lf 93467883945996) (lf 1663131) (lf 1663131)) (node (lf 3244331) (lf 103365233541158) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1044938479052324906) (lf 1138823)) (node (lf 1351717) (lf 7084360451406527102992) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 7600923348458071916596) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 747674507715854348) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499205) (lf 3506545) (lf 1099008059235991608) (lf 110510650499205)) (node (lf 7181017131) (lf 9297969744653746339864) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147913) (lf 116011094310920) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 114359142055956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113810124972175) (lf 107214866432028) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 918839882200645660) (lf 1450033) (lf 1450033)) (node (lf 1504245711217672206) (lf 1062965521542905892) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 112434676543674628493180980) (lf 96768163708966) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10268893331) (lf 918839888039215168) (lf 10268893331) (lf 10268893331)) (node (lf 1098977826827436180) (lf 1008893184392724510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 9127264264) (lf 974871) (lf 974871)) (node (lf 3326211) (lf 15973810280) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 1044931877552980016) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8265042144118633463824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047669808) (lf 9298059835337991585850) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 9002803818478277361676) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3539325) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416811) (lf 1134990677303263256) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 1062965519932293132) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 846770198366470164) (lf 8389501029) (lf 8389501029))) (node (node (lf 10035244958226898321416) (lf 878300893987373086) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 106114751766697) (lf 1135020364117164060) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465229) (lf 130856045117488) (lf 5436465229) (lf 5436465229)) (node (lf 2056315) (lf 127554758180906) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560988168) (lf 1008919579315667022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1405154423310975000) (lf 7527136365566029725736) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510288969) (lf 846767998537875464) (lf 6510288969) (lf 6510288969)) (node (lf 3522833) (lf 7010555471708161441828) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 9003074054247129382960) (lf 1006706695)) (node (lf 31338833174537) (lf 83568521084952) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 918839882737614912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1071971069919363084) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 89619862028304) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 864783491727163420) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 14161330214) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 882786895388934164) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7674638247921714299016) (lf 878307491728326696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308936883) (lf 7527046288075924013086) (lf 16308936883) (lf 16308936883)) (node (lf 5436416017) (lf 116012436914256) (lf 5436416017) (lf 5436416017)) (node (lf 1711436586065756252) (lf 107764085456946) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10671579275) (lf 9297843639466133225488) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276715) (lf 9297969755648862617644) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (node (lf 3490079) (lf 1062952877159186468) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 1099009162908434482) (lf 40134926016521)) (node (lf 97318121824393) (lf 7379454317788934766616) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 927853679062138956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 1071953477867274254) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 918841536568459288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 837768490630152220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 14966980688) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317387923504) (lf 1071986463619252244) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 29139004497941) (lf 1008913530995081268) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864357) (lf 9297996769550045495326) (lf 64325255864357) (lf 64325255864357)) (node (lf 696403) (lf 76974940848136) (lf 696403) (lf 696403)) (node (lf 25636585590) (lf 15839232108) (lf 25636585590) (lf 25636585590))) (node (node (lf 10551816850382935736334) (lf 6862900443329807499280) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139100906021037) (lf 7600977387255553949740) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321749) (lf 12617613324) (lf 6510321749) (lf 6510321749)) (node (lf 3457325) (lf 6567833617236861780010) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 7674728333653995716650) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 7379535378184181071888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516127) (lf 9298077846437966217268) (lf 516127) (lf 516127)) (node (lf 193520556802128) (lf 765688906225369100) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 92919001391241) (lf 3309941) (lf 130855038582852) (lf 92919001391241)) (node (lf 102815948431499) (lf 9297996766251510611992) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906181) (lf 130856044789768) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 134150351650836) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 112161125400604) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 1135012667535654940) (lf 4362477609) (lf 4362477609)) (node (lf 114912858267791) (lf 122606687027238) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664576181) (lf 114360350015526) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546515) (lf 105564055699520) (lf 10671546515) (lf 10671546515)) (node (lf 12013854871) (lf 7084324435803647606824) (lf 12013854871) (lf 12013854871)) (node (lf 1777863) (lf 114358336749576) (lf 1777863) (lf 1777863)) (node (lf 3211529) (lf 6494001601647080685604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 855787295105073200) (lf 4630814725)) (node (lf 15503532199) (lf 1008885487811330064) (lf 15503532199) (lf 15503532199)) (node (lf 12953575601) (lf 927843783457488954) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 103363488710668) (lf 1925283) (lf 1925283))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 810734797835190300) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 14161182740) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 6567833605142233874452) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724190736521) (lf 864780749256523806) (lf 79724190736521) (lf 79724190736521)) (node (lf 864788446778294416) (lf 6346436652957855711262) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523123217) (lf 14161510456) (lf 44535523123217) (lf 44535523123217)) (node (lf 1007723) (lf 97868346441776) (lf 1007723) (lf 1007723))) (node (node (lf 972861642219094152) (lf 138549404860500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104751532957909018) (lf 9298023796645367906344) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843417) (lf 792708304966385672) (lf 1843417) (lf 1843417)) (node (lf 3408153) (lf 801730897383931940) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 1098976173398360114) (lf 11208302727)) (node (lf 26940786647049) (lf 6641539518842936737816) (lf 26940786647049) (lf 26940786647049)) (node (lf 918844288368394372) (lf 8265069192104676802624) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580645) (lf 91268994875406) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000833945388945089052676) (lf 1135014318145765392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 92364614205468) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 14966718512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877774) (lf 1098959680723943444) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1204243) (lf 864785697394393132) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 9297933719155262193694) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 129754989428819) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980599021) (lf 134152364916786) (lf 16980599021) (lf 16980599021))) (node (node (lf 837756402512576650) (lf 810727101253779472) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001260109995) (lf 837764094328520748) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827027) (lf 6493920523659648335884) (lf 1827027) (lf 1827027)) (node (lf 3227941) (lf 8560172045895129923620) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 127555966140472) (lf 79791760605864921497911300)) (node (lf 128104984289445) (lf 7379472332187444281368) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 9298167931624653324364) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166769830) (lf 1044938477173276686) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1171471) (lf 1135014318682636312) (lf 1171471) (lf 1171471)) (node (lf 3288686631) (lf 927840484519739420) (lf 3288686631) (lf 3288686631)) (node (lf 130306960629901) (lf 1949919) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679219) (lf 96768029491236) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 864793387533336634) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 864777995511398430) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327135043605) (lf 78074452492296) (lf 64327135043605) (lf 64327135043605)) (node (lf 210014909153342) (lf 129755123646526) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 999903581552459926) (lf 8264852992934283558928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971885) (lf 927836086876094508) (lf 139100905971885) (lf 139100905971885)) (node (lf 6241820749) (lf 127552744914956) (lf 6241820749) (lf 6241820749)) (node (lf 3162419) (lf 8707655929791062081578) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90117) (lf 3326265) (lf 103365501976618) (lf 90117)) (node (lf 319523) (lf 6862963493724590800912) (lf 319523) (lf 319523)) (node (lf 1135012671898681516) (lf 7084387492795500675124) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369885) (lf 6493992581253686394892) (lf 8389369885) (lf 8389369885))) (node (node (lf 92918464454791) (lf 3342701) (lf 1062957271447273528) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 9297933715856727310360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 14161084424) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257865) (lf 93468420816916) (lf 15638257865) (lf 15638257865))) (node (node (lf 5301739535) (lf 94568939094044) (lf 5301739535) (lf 5301739535)) (node (lf 4228259855) (lf 900822184887795740) (lf 4228259855) (lf 4228259855)) (node (lf 8707854107422429315212) (lf 1004399484933111844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 107763145932836) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 102260219002915) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996881045) (lf 8265042151815214858270) (lf 103915996881045) (lf 103915996881045)) (node (lf 729159) (lf 8559955857719852957704) (lf 729159) (lf 729159)) (node (lf 16913268928) (lf 15973515332) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 801737494453698608) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 7527136352371890192400) (lf 99517145063557) (lf 99517145063557)) (node (lf 105565935583390) (lf 7527136375461634375738) (lf 105565935583390) (lf 105565935583390)) (node (lf 106994141370981130044981282) (lf 6567833600744187363340) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 130857454501992) (lf 7379382255801213173892)) (node (lf 1053944578930204834) (lf 8265006119719660945432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8560262142083443769540) (lf 950349690724188172) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 9002749779680795328532) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 123156241842204) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 1135017065582231580) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 116011094638640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135041812513980596) (lf 96768432144426) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1253401) (lf 918844286085726280) (lf 1253401) (lf 1253401)) (node (lf 12752044182) (lf 8264952085320225423400) (lf 12752044182) (lf 12752044182)) (node (lf 1826967) (lf 6125057697579801018376) (lf 1826967) (lf 1826967)) (node (lf 3195149) (lf 765702100364902436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 130854501613616) (lf 10000375941)) (node (lf 26940786663461) (lf 774702701744455704) (lf 26940786663461) (lf 26940786663461)) (node (lf 614467) (lf 9298167921729048674362) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 882808890453426188) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 107212047613968) (lf 11476885643) (lf 11476885643)) (node (lf 11068532859376786292748) (lf 927828389891653660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8634004080183119200394) (lf 116011094409236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900154029) (lf 9002803822876323872788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559503) (lf 107212987596830) (lf 114910844559503) (lf 114910844559503)) (node (lf 864788446778294416) (lf 756691604454309918) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436448841) (lf 127558314950712) (lf 5436448841) (lf 5436448841)) (node (lf 16980598971) (lf 114361021104176) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 5829855753602429288464) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 1134999473396285480) (lf 105016045559979) (lf 105016045559979)) (node (lf 761931) (lf 1044909887320424456) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 1044925280483213348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 130854501630002) (lf 11208417415)) (node (lf 31339370061833) (lf 7600770210677578252312) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 7600977402648716738632) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 129751902421006) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 878300893584719896) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812916909) (lf 864785690750451740) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 1728700) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877774) (lf 130854501384212) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 9297969747952281223198) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724066449) (lf 130856850538558) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980549821) (lf 15838576696) (lf 16980549821) (lf 16980549821))) (node (node (lf 10478164980977407000588) (lf 927820693310242832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224218816401005428890) (lf 7600923344060025405484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056403) (lf 9002677717688710758412) (lf 2056403) (lf 2056403)) (node (lf 3211559) (lf 8560081975002093977638) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1098971775351849002) (lf 1204357)) (node (lf 1368227) (lf 7600833256674315042832) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 9297996781644673400884) (lf 4362592315) (lf 4362592315)) (node (lf 1843423) (lf 7010501415318493364236) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111943) (lf 3441009) (lf 1062977062656868408) (lf 110512261111943)) (node (lf 1400875) (lf 7527082313574408159256) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1004399483054063624) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241449) (lf 12617678868) (lf 15638241449) (lf 15638241449))) (node (node (lf 113809185431691) (lf 102258473984028) (lf 113809185431691) (lf 113809185431691)) (node (lf 1360113478563840014) (lf 1008908577555300380) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 12322785372643846045710) (lf 122608164306980) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 68727329169461) (lf 15973253156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 98966248267908) (lf 1008913531397734458) (lf 98966248267908) (lf 98966248267908)) (node (lf 846776247694688404) (lf 9298077834343338311710) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 974931) (lf 93467615510536) (lf 974931) (lf 974931)) (node (lf 3285391) (lf 15973613648) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 9002812845468741419056) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 9298023783451228373008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047669808) (lf 9298023806540972556346) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 7674638245168773726220) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399556) (lf 3441021) (lf 1071984268622495824) (lf 7379454317793767399556)) (node (lf 1417261) (lf 918817892505059352) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 122608164110348) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 6494019607249497178132) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 774708756708950046) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477609) (lf 1135019264605519900) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 950373882396278832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007257) (lf 104465013653546) (lf 2007257) (lf 2007257))) (node (node (lf 10330428896601853558792) (lf 112163272949836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 8264979106917989695528) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 8560027915313891016712) (lf 6510288981) (lf 6510288981)) (node (lf 3375377) (lf 6567833613938326896676) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 1071984266475012144) (lf 13221666949)) (node (lf 31339370061863) (lf 900803493189877784) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 8265042170506912530496) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 130854501318668) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 864770297587589136) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390292621) (lf 774711497837576220) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 130856044888084) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 8707664924895688933396) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114910844559497) (lf 774711505823563816) (lf 114910844559497) (lf 114910844559497)) (node (lf 11289920812058490978322) (lf 6862963501421172195358) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5436448785) (lf 116011228954686) (lf 5436448785) (lf 5436448785)) (node (lf 2072701) (lf 134152230699056) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 7526956208386795044880) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 7527082324569524437036) (lf 138001394393267) (lf 138001394393267)) (node (lf 614427) (lf 936852085713534984) (lf 614427) (lf 614427)) (node (lf 3408159) (lf 855787294299766820) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666164743) (lf 3514795) (lf 1071984266609229874) (lf 22541666164743)) (node (lf 97318121824421) (lf 6346436649659320827928) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 8265069196502723313736) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 846767998940528654) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 864780748853870616) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 94563637493788) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 14161576004) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 1071971070456234004) (lf 7047094321) (lf 7047094321))) (node (node (lf 15944596496403) (lf 918841538447507508) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987412517) (lf 7600896314765679738910) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322190992) (lf 130857454690408) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 139104664527037) (lf 13154877508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1288063580369010710) (lf 6198817656675055681552) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 139101174472891) (lf 7527172396562072010796) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056347) (lf 96766418878476) (lf 2056347) (lf 2056347)) (node (lf 3309867) (lf 1044926379994841126) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1062952877561839658) (lf 1204359)) (node (lf 29140078370853) (lf 8264952072126085890064) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 864790090139303988) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401323098192) (lf 846767998806310924) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 92919001325701) (lf 3178869) (lf 1098982775300456510) (lf 92919001325701)) (node (lf 3959775243) (lf 7084387477402337886232) (lf 3959775243) (lf 3959775243)) (node (lf 119311039013061) (lf 122608164077576) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742763) (lf 127553281785876) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 105564055535644) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362477613) (lf 927847081589604380) (lf 4362477613) (lf 4362477613)) (node (lf 131405666967755) (lf 130856045019172) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724936101521842143284) (lf 97867675353126) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10671562903) (lf 918841539252813888) (lf 10671562903) (lf 10671562903)) (node (lf 1098981675319459988) (lf 1134993975838146590) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104419557378146326) (lf 12617580552) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 1062946276330897456) (lf 4630618117)) (node (lf 1368103) (lf 7600977371862391160848) (lf 1368103) (lf 1368103)) (node (lf 175926222979120) (lf 918836584202731578) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892547) (lf 801717703244398604) (lf 1892547) (lf 1892547))) (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (node (lf 24741897609229) (lf 9298167903037351002136) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181295691) (lf 1098994316951322636) (lf 7181295691) (lf 7181295691)) (node (lf 7315693645) (lf 8560054943508725055508) (lf 7315693645) (lf 7315693645))) (node (node (lf 10035389090457605750796) (lf 837756396002107422) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318390276241) (lf 123151745450012) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535523155985) (lf 1098994319367241776) (lf 44535523155985) (lf 44535523155985)) (node (lf 1024123) (lf 129753781469226) (lf 1024123) (lf 1024123))) (node (node (lf 10330573028832560971784) (lf 1135020368882270286) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1405158271937216536) (lf 7600923341861002149928) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6510288921) (lf 8560036922513145774088) (lf 6510288921) (lf 6510288921)) (node (lf 3277077) (lf 8560081973902582349860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 103366038847538) (lf 2617319431)) (node (lf 57728185999399) (lf 1008889885857382424) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 8265060184905422045248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 9003074034455920082956) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 107212048072720) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 900812289282998300) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 14161362986) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 936830091722686484) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 936845489248256140) (lf 878300894926897196) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 102816485367955) (lf 7600833264370896437278) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510223377) (lf 122609506680912) (lf 6510223377) (lf 6510223377)) (node (lf 1711436586065690716) (lf 114361155321906) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550660251) (lf 711647907975233552) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 7084387488397454164012) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810635) (lf 846754804666581004) (lf 1810635) (lf 1810635)) (node (lf 3522847) (lf 130854501515300) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40134926082057) (lf 3260771) (lf 104466221613112) (lf 40134926082057)) (node (lf 128104984289447) (lf 756688305919426584) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 8265069198701746569292) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 103363622928398) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401546) (lf 927848735823216664) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8707709976289488486540) (lf 864790088797028380) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 15570985064) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317119488048) (lf 9003074038853966594068) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 46731190542357) (lf 1135014320561684532) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864341) (lf 7379562407478526738462) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728707) (lf 630578718380752904) (lf 1728707) (lf 1728707)) (node (lf 210014909153342) (lf 1949884) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 87421577519247) (lf 7084261372214724771856) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 918828887621337132) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321741) (lf 104463000387596) (lf 6510321741) (lf 6510321741)) (node (lf 3359023) (lf 792726996664057898) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 8560172049193664806954) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 837748701165731856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 1008905279020630068) (lf 12953575611) (lf 12953575611)) (node (lf 193520556769360) (lf 846770197829599244) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 110511187435657) (lf 3342709) (lf 1044949475376562256) (lf 110511187435657)) (node (lf 129205167038635) (lf 7379562404179991855128) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 1098994316682887176) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 6493992585651732906004) (lf 15906726091) (lf 15906726091))) (node (node (lf 927820697673220230) (lf 112163272884252) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 401449) (lf 918844280247222300) (lf 401449) (lf 401449)) (node (lf 131405666967695) (lf 122608164323366) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549861) (lf 127554489745446) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237139) (lf 107215269298240) (lf 1237139) (lf 1237139)) (node (lf 12819161239) (lf 774711500521963560) (lf 12819161239) (lf 12819161239)) (node (lf 1777815) (lf 127552476479496) (lf 1777815) (lf 1777815)) (node (lf 3227913) (lf 747687701855387684) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 882808892869345328) (lf 9463472261)) (node (lf 127004935774343) (lf 1134986279256752144) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559217) (lf 8265069188806141919290) (lf 12953559217) (lf 12953559217)) (node (lf 1990851) (lf 882782497342423052) (lf 1990851) (lf 1990851))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 837756396002066460) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 14966489108) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 792714902036152340) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015053) (lf 878307491057238046) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995944616) (lf 6641584558137745408030) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510223439) (lf 14966816824) (lf 6510223439) (lf 6510223439)) (node (lf 1007675) (lf 11811618864) (lf 1007675) (lf 1007675))) (node (node (lf 118757524684948) (lf 138551552344148) (lf 118757524684948) (lf 118757524684948)) (node (lf 11585104751532957843482) (lf 7527172394363048755240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272217) (lf 846773496096096264) (lf 15101272217) (lf 15101272217)) (node (lf 3424537) (lf 846774597486788644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 855787295239290930) (lf 13355786375)) (node (lf 57727649128485) (lf 6862900447727854010392) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 9298086860234290741312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 93468018163726) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 89620398440472) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1008898681950502940) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114897932) (lf 14161428530) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040935654) (lf 855787293226024980) (lf 16040935654) (lf 16040935654))) (node (node (lf 3422724115) (lf 878307491996762156) (lf 3422724115) (lf 3422724115)) (node (lf 16308986035) (lf 6862999530218191224862) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573321) (lf 129756533588076) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980598973) (lf 1540152) (lf 16980598973) (lf 16980598973))) (node (node (lf 1279038238836817932) (lf 837748699420655632) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7010609527555859234970) (lf 8264979109117012951084) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827019) (lf 6567707499954620760076) (lf 1827019) (lf 1827019)) (node (lf 3260709) (lf 9003074047650059616292) (lf 3260709) (lf 3260709)))) (node (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 129754989428792) (lf 79791760605869319544422404)) (node (lf 128104447385737) (lf 7527046284777389129752) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 1008919572671791182) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 130854501335054) (lf 1908841) (lf 1908841))) (node (node (lf 1140973579) (lf 89620801110044) (lf 1140973579) (lf 1140973579)) (node (lf 4228259883) (lf 98961684070428) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898132676) (lf 16376291444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846332147) (lf 97867541135396) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840614172431630340) (lf 878307492936286266) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460787) (lf 8265006123018195828766) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400632900) (lf 81372987424776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072801) (lf 15973466174) (lf 2072801) (lf 2072801))) (node (node (lf 999903581552459918) (lf 9297870661063897497616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864795044787683500) (lf 9298086849239174463532) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8389369941) (lf 129751768203276) (lf 8389369941) (lf 8389369941)) (node (lf 3309875) (lf 9002803834970951778346) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 882798990016839722) (lf 77978150488493595035746308)) (node (lf 352291) (lf 7084324422609508073488) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 7379535397975390371892) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 6567779557548658819084) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3285391) (lf 1098986069003108408) (lf 110510650499207)) (node (lf 1044928033423917192) (lf 6862999526919656341528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 950349690455752712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257833) (lf 96766955749396) (lf 15638257833) (lf 15638257833))) (node (node (lf 43432789794823) (lf 107213926793244) (lf 43432789794823) (lf 43432789794823)) (node (lf 4228210727) (lf 918836583665713180) (lf 4228210727) (lf 4228210727)) (node (lf 8707854109071898083468) (lf 950357388916310052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329415253) (lf 114360215797796) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 98966248267922) (lf 102265520816186) (lf 98966248267922) (lf 98966248267922)) (node (lf 134702859460773) (lf 9298059819944828796958) (lf 134702859460773) (lf 134702859460773)) (node (lf 974937) (lf 9002677715489687502856) (lf 974937) (lf 974937)) (node (lf 3162371) (lf 134153572876356) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3227973) (lf 846774598292095024) (lf 1089541)) (node (lf 125906229469349) (lf 7600923328666862616592) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 7600923351756606799930) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 792710503989641228) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3375485) (lf 130857722937452) (lf 7379454313395251101828)) (node (lf 1053936882281627786) (lf 9298023787849274884120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7969930299079227113608) (lf 950357387305697292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 6567788569145960087572) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 123158389325852) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 927853678659469340) (lf 35737416605713) (lf 35737416605713)) (node (lf 8191291231262545068174) (lf 122608164405296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974963) (lf 97867943788586) (lf 974963) (lf 974963))) (node (node (lf 31337759301641) (lf 1008916280780783688) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542185) (lf 9297969753449839362088) (lf 35737953542185) (lf 35737953542185)) (node (lf 1630359) (lf 6493992579054663139336) (lf 1630359) (lf 1630359)) (node (lf 3244301) (lf 846770199440212004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 1098981674983522352) (lf 11074117765)) (node (lf 31338833174565) (lf 810731499300290584) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 7527172407557188288576) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 936852085981970444) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 878288798419763216) (lf 13624500363) (lf 13624500363)) (node (lf 11068532859376786243596) (lf 86867055984668) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1679437) (lf 950367283447365652) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 801722101290909716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 97316510998665) (lf 1008913529518686238) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 129756532932664) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315707) (lf 127555160834096) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080612379) (lf 6346364587667236257808) (lf 2080612379) (lf 2080612379)) (node (lf 138001528627387) (lf 9298167911833444024360) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007709) (lf 1062924286098341896) (lf 1007709) (lf 1007709)) (node (lf 3490077) (lf 1062939679261130788) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1098981675117740082) (lf 13356032135)) (node (lf 57728186064937) (lf 711652309645639704) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893181639) (lf 918844280784126024) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 15973072910) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 837753097467224088) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 900814488306286620) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 1827004) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726417) (lf 1098981673104474132) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013756563) (lf 1135014320024813612) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 7084387480700872769566) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556881) (lf 950373883738456132) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484317) (lf 1949752) (lf 16980484317) (lf 16980484317))) (node (node (lf 1279072873654419468) (lf 79170474573840) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9224227823600260169882) (lf 864785692092792876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728667) (lf 90169349013516) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 801731996895559718) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 882808892466692138) (lf 1335429)) (node (lf 1400995) (lf 9297933711458680799248) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 7379562419573154644020) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 8707601870102859120652) (lf 1827023) (lf 1827023))) (node (node (lf 84122371432581) (lf 3457393) (lf 130857453813816) (lf 84122371432581)) (node (lf 3959791659) (lf 810731501447970840) (lf 3959791659) (lf 3959791659)) (node (lf 110514274869385) (lf 116007603994632) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 104463537258516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87420906365063) (lf 102265520603164) (lf 87420906365063) (lf 87420906365063)) (node (lf 1360121175547920398) (lf 1135009369000722460) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 1504246261309063182) (lf 950373881590972452) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 13724936101522781798452) (lf 134151425392676) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 900825489529700416) (lf 1237015) (lf 1237015)) (node (lf 1098981675319574692) (lf 927828390294700062) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974919) (lf 96766150443016) (lf 974919) (lf 974919)) (node (lf 3293443) (lf 134154378182736) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 103365904629808) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 7527172381168909221904) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223028280) (lf 900822185693216826) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 8707655913298387664908) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3473789) (lf 1071986467645784144) (lf 1006739467)) (node (lf 26941055131685) (lf 927825091759816728) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 950367282910494732) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501035) (lf 6567806583544469602324) (lf 8389501035) (lf 8389501035))) (node (node (lf 26939175837705) (lf 878296495940796446) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288670225) (lf 113255335444508) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 1044951123838697520) (lf 1712209) (lf 1712209)) (node (lf 1908953) (lf 107763548586026) (lf 1908953) (lf 1908953))) (node (node (lf 10330573011789929414664) (lf 1135019269370642508) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11511056563710483300376) (lf 9297996775047603634216) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385289) (lf 6494001586253917896712) (lf 5973385289) (lf 5973385289)) (node (lf 3440913) (lf 792723698129174564) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 9003056039848619868208) (lf 13221798021)) (node (lf 26940786663433) (lf 918817891967795224) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 9298059838636526469184) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1098981672567603212) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626571) (lf 864780748316999696) (lf 42332338626571) (lf 42332338626571)) (node (lf 130304007577771) (lf 810740295393411100) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 14161313828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 9002812830075578630164) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 792713258540826760) (lf 878296496611885096) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12550840499) (lf 7084324430306089467934) (lf 12550840499) (lf 12550840499)) (node (lf 6510223433) (lf 116011631607876) (lf 6510223433) (lf 6510223433)) (node (lf 14020088513050675347548) (lf 11945836594) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3959676955) (lf 684626313834856464) (lf 3959676955) (lf 3959676955)) (node (lf 103916399583387) (lf 810742496564248620) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007643) (lf 1044938476770623496) (lf 1007643) (lf 1007643)) (node (lf 3440927) (lf 936852087592583204) (lf 3440927) (lf 3440927)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 1071986465632518194) (lf 22541666230281)) (node (lf 92919941079177) (lf 6641584554839210524696) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 1008916274136907848) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 765690005736996878) (lf 7047274535) (lf 7047274535))) (node (node (lf 774698310208405636) (lf 864774695835664408) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 1008900880973791260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960662733) (lf 14966882372) (lf 130306960662733) (lf 130306960662733)) (node (lf 202317388120144) (lf 9002947938064399990804) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 46731190509587) (lf 927848737702264884) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412501) (lf 837756397747126302) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322158224) (lf 130857723125868) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104664395965) (lf 13960183888) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1288063580369010702) (lf 6346391609265000529936) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 103916399665325) (lf 7600959372857044434988) (lf 103916399665325) (lf 103916399665325)) (node (lf 9224371956932425629850) (lf 97865930522636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326251) (lf 1062940778772758566) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 130854501564458) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 9297969740255699828752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516155) (lf 8265006135112823734324) (lf 516155) (lf 516155)) (node (lf 1585320401323098192) (lf 6494019602851450667020) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110511187370117) (lf 3228021) (lf 936856487249707076) (lf 110511187370117)) (node (lf 7181131819) (lf 837753099212242968) (lf 7181131819) (lf 7181131819)) (node (lf 128107132035269) (lf 950373879711924232) (lf 128107132035269) (lf 128107132035269)) (node (lf 7181262891) (lf 129752305074196) (lf 7181262891) (lf 7181262891))) (node (node (lf 113810124955783) (lf 107215269134364) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288702993) (lf 105558753935388) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 1098994318561935396) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980549875) (lf 11140530214) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893319) (lf 927847087293972544) (lf 10268893319) (lf 10268893319)) (node (lf 12819259559) (lf 9298167906335885885470) (lf 12819259559) (lf 12819259559)) (node (lf 1777875) (lf 104462731952136) (lf 1777875) (lf 1777875)) (node (lf 3514795) (lf 15973843052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 130853695324208) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 8265060158517142978576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691421873) (lf 8265060181606887161914) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990891) (lf 8707664920497642422284) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 756691601501437980) (lf 59926403964965) (lf 59926403964965)) (node (lf 99740291179273090748661770) (lf 14161133582) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 8707628896098669903892) (lf 8389501005) (lf 8389501005))) (node (node (lf 10035389090457605750792) (lf 837759151492251678) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766673) (lf 138546787287068) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412361) (lf 1062965522482430002) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615675) (lf 15973302314) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 123156241842260) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 864783493069537320) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 765686707202113544) (lf 5973286937) (lf 5973286937)) (node (lf 3293461) (lf 8707655926492527198244) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 882803388063350834) (lf 2617368583)) (node (lf 57727112241161) (lf 1134990677302804504) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 9298077853035035983936) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 81373390077966) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 1008895936393117712) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460059277) (lf 918826688060915740) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 14966669354) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1062930883168108564) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 936845489248256136) (lf 837764099630121004) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133603213615283) (lf 774706002963824670) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858317001) (lf 127557510332520) (lf 114912858317001) (lf 114912858317001)) (node (lf 1711436585663037532) (lf 127555295051826) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 12550627475) (lf 756683904920027152) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610995) (lf 7379535393577343860780) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056413) (lf 81373255860236) (lf 2056413) (lf 2056413)) (node (lf 3178789) (lf 1098981674178215972) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79790579942186610048679940) (lf 3309923) (lf 107764756545592) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 6862963498122637312024) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 1008918473160163404) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 1062927584633225230) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891447050372) (lf 107212584943640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707709974640019669132) (lf 900818886352863260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 15839420524) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657384043480219696) (lf 91270471270436) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 46732801155093) (lf 864793387331960867) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 7527136360068471586846) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 846753704886501384) (lf 1990867) (lf 1990867)) (node (lf 25636585534) (lf 16376103028) (lf 25636585534) (lf 25636585534))) (node (node (lf 105014032031887) (lf 7379409277394614468624) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 8265060173910305767468) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389402717) (lf 107761535320076) (lf 8389402717) (lf 8389402717)) (node (lf 3457327) (lf 846773498377797674) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 8707908131370195288106) (lf 1597579)) (node (lf 99517413531813) (lf 8264979093723850162192) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691405471) (lf 1135006070466052148) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305041) (lf 7010528436916257636364) (lf 15101305041) (lf 15101305041))) (node (node (lf 110512261177481) (lf 3252619) (lf 1062963873886077008) (lf 110512261177481)) (node (lf 129204227498123) (lf 7527136356769936703512) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668971721) (lf 950337596096102412) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 6567779561946705330196) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394321764490) (lf 113262784528412) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477585) (lf 927851479636181020) (lf 4362477585) (lf 4362477585)) (node (lf 113813078204559) (lf 122608164356138) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549813) (lf 129753513033766) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 1008911880586788928) (lf 10671546503) (lf 10671546503)) (node (lf 12752142502) (lf 8264916056523206393896) (lf 12752142502) (lf 12752142502)) (node (lf 1728711) (lf 129751499767816) (lf 1728711) (lf 1728711)) (node (lf 3293449) (lf 846768000416923684) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 936852088397889584) (lf 10000343173)) (node (lf 15503515783) (lf 9298167898639304491024) (lf 15503515783) (lf 15503515783)) (node (lf 106115624304816) (lf 9298086856935755857978) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990819) (lf 1044912086343680012) (lf 1990819) (lf 1990819))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416781) (lf 864777994168942620) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772278987) (lf 950349691261059092) (lf 15772278987) (lf 15772278987)) (node (lf 110016824868412175078228012) (lf 846773496901402644) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114908697059469) (lf 900827138461597726) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318323159184) (lf 6862945487022662680606) (lf 97318323159184) (lf 97318323159184)) (node (lf 53331750412305) (lf 116011630624824) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255266875) (lf 12617908272) (lf 8255266875) (lf 8255266875))) (node (node (lf 972861642219094152) (lf 1135030262339436640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11585104749883086422042) (lf 900812290088566824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777865) (lf 8560081958509419560968) (lf 1777865) (lf 1777865)) (node (lf 3375389) (lf 8707664933691781955620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 936852088532107314) (lf 10134610055)) (node (lf 31338833158153) (lf 7084261376612771282968) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 1008911876090396736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 96766553096206) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136196747268) (lf 107212584484888) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 1134999473395925020) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 14966734898) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877774) (lf 936852086518841364) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10134659219) (lf 900814494413422636) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 7084360459103108497438) (lf 16308920467) (lf 16308920467)) (node (lf 114912858284177) (lf 15973638332) (lf 114912858284177) (lf 114912858284177)) (node (lf 139105067245757) (lf 13153894456) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478164980977407000588) (lf 864770297587531792) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150620029098) (lf 9297996777246626889772) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056415) (lf 666609714423037964) (lf 2056415) (lf 2056415)) (node (lf 3309861) (lf 765703199876530214) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869320014209030) (lf 3178861) (lf 15973449784) (lf 79791760605869320014209030)) (node (lf 128104984289417) (lf 7600833261072361553944) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 9298167932724164952142) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274537) (lf 1071971070053580814) (lf 7047274537) (lf 7047274537))) (node (node (lf 43431850270727) (lf 107212987154460) (lf 43431850270727) (lf 43431850270727)) (node (lf 3288686607) (lf 1008905279020367900) (lf 3288686607) (lf 3288686607)) (node (lf 8117504253868195217548) (lf 16376389748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 11006312484) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190675) (lf 900827140340645946) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 9298023791147809767454) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 666607515399782408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072769) (lf 114362363281476) (lf 2072769) (lf 2072769))) (node (node (lf 999903581552427150) (lf 6641584550441164013584) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1135012671898730676) (lf 1008900880974118956) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 6241820701) (lf 15973056524) (lf 6241820701) (lf 6241820701)) (node (lf 3178809) (lf 801734195918815274) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 1106053) (lf 3391803) (lf 1044928579018096682) (lf 1106053)) (node (lf 417827) (lf 7379472327789397770256) (lf 417827) (lf 417827)) (node (lf 4362592315) (lf 837768492375031860) (lf 4362592315) (lf 4362592315)) (node (lf 16980386013) (lf 738667308461096972) (lf 16980386013) (lf 16980386013))) (node (node (lf 92919001325703) (lf 3375473) (lf 130855843004472) (lf 92919001325703)) (node (lf 1044931881915957384) (lf 7084360455804573614104) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135754527527676485861384) (lf 1004392885984198664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 97866467393556) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5301854223) (lf 98966985670684) (lf 5301854223) (lf 5301854223)) (node (lf 2886000655) (lf 927843783054671900) (lf 2886000655) (lf 2886000655)) (node (lf 1695823) (lf 122606552809508) (lf 1695823) (lf 1695823)) (node (lf 64329148440629) (lf 127554355527716) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 810731505810817156) (lf 102260219076666) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460757) (lf 918821191039942686) (lf 134702859460757) (lf 134702859460757)) (node (lf 729111) (lf 90169080578056) (lf 729111) (lf 729111)) (node (lf 3195139) (lf 127557308317776) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3260741) (lf 8707664940288851722288) (lf 872488965)) (node (lf 99517413499013) (lf 864770298930003984) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356228145) (lf 864793388674187322) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 846773496364531724) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 3391869) (lf 1071971073274806334) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 900803493995544600) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 116007872430092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 747678905762365460) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854093) (lf 138551552344092) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 112155823800348) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297806) (lf 950367285326413872) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974951) (lf 11408965674) (lf 974951) (lf 974951))) (node (node (lf 31337759285257) (lf 1135017070347386952) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 7084387486198430908456) (lf 35737953542169) (lf 35737953542169)) (node (lf 999917878626533526) (lf 738665109437841416) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3293453) (lf 7010528450110397169700) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 1071961176730484784) (lf 13221601413)) (node (lf 22542605918217) (lf 837753097467166744) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 7600959383852160712768) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1044938477039058956) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 878300893047848976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 1008893184392282140) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 950373880517230612) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127590573) (lf 846774596413046804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697043081) (lf 1134996726899245086) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289668610479358230546) (lf 9297915704756752678942) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6510223437) (lf 15973638200) (lf 6510223437) (lf 6510223437)) (node (lf 16846250171) (lf 129754184122416) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 6862873421732043227152) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648939) (lf 6862999537914772619308) (lf 103916399648939) (lf 103916399648939)) (node (lf 761883) (lf 1098953083654176776) (lf 761883) (lf 761883)) (node (lf 3522845) (lf 130852890017828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 9002893911361545863218) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 8264852997332330070040) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 8265060189303468556360) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 134149948997646) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 878304192119652376) (lf 112709673787525) (lf 112709673787525)) (node (lf 103915460010125) (lf 918828887084204060) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301381) (lf 14161526846) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726385) (lf 1071961174851436564) (lf 7315726385) (lf 7315726385))) (node (node (lf 7748434236364146507923) (lf 864790095440904244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 7379535385880762466334) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085524113) (lf 1062965523690389572) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980484285) (lf 16375513144) (lf 16980484285) (lf 16980484285))) (node (node (lf 1302559) (lf 1008885487810871312) (lf 1302559) (lf 1302559)) (node (lf 106115557187765) (lf 8265006130714777223212) (lf 106115557187765) (lf 106115557187765)) (node (lf 2056395) (lf 91268860657676) (lf 2056395) (lf 2056395)) (node (lf 3162411) (lf 9002812839971183280166) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 936852087995236394) (lf 1597573)) (node (lf 1466531) (lf 6862999522521609830416) (lf 1466531) (lf 1466531)) (node (lf 532543) (lf 7527136372163099492404) (lf 532543) (lf 532543)) (node (lf 1826975) (lf 9002749775282748817420) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454789) (lf 3482023) (lf 130857722282040) (lf 92918464454789)) (node (lf 3020251147) (lf 8264952076524132401176) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035271) (lf 122604673761288) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 107762072190996) (lf 15638012073) (lf 15638012073))) (node (node (lf 113809185431687) (lf 102259078152220) (lf 113809185431687) (lf 113809185431687)) (node (lf 1360121175547887630) (lf 900825483422728220) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 1504246261309030414) (lf 1044957720103157796) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 13724904574675183108148) (lf 93469628776486) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080579607) (lf 900827140743299136) (lf 2080579607) (lf 2080579607)) (node (lf 1098981675319574676) (lf 9298086841542593069086) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 581655) (lf 97865662087176) (lf 581655) (lf 581655)) (node (lf 3318163) (lf 129757942218856) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3408201) (lf 855780690384846896) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 7600959357463881646096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 175926223028272) (lf 8265042167208377647162) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 1071953477733056524) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3506557) (lf 1071986469256396904) (lf 2885787659)) (node (lf 26941055131661) (lf 1008889885857841176) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 950373879980359692) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 765693304271880212) (lf 7315742797) (lf 7315742797))) (node (node (lf 44531361882121) (lf 810734797835231262) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 1008919572671741980) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412365) (lf 1044957720908464176) (lf 53331750412365) (lf 53331750412365)) (node (lf 16376463576) (lf 114360618450986) (lf 16376463576) (lf 16376463576))) (node (node (lf 10330573028832560988180) (lf 113262784577614) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1405158271937314856) (lf 7379562412976084877352) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 5973385241) (lf 747672308692598792) (lf 5973385241) (lf 5973385241)) (node (lf 3457297) (lf 846773497975144484) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1071986465498300464) (lf 1105927)) (node (lf 57727649128487) (lf 927825091356753944) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 7600977398250670227520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 8707718963693170966540) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559941) (lf 878307490117713936) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460059301) (lf 837761893560287260) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 14966620196) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 103364025581588) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936828446616682632) (lf 864783498371137576) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 7379472335485979164702) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 122608701374532) (lf 53331750363153) (lf 53331750363153)) (node (lf 1711436586065756268) (lf 12617924658) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579283) (lf 8264825971336519286800) (lf 10671579283) (lf 10671579283)) (node (lf 138001394393259) (lf 8264952087519248678956) (lf 138001394393259) (lf 138001394393259)) (node (lf 12765696388744587329562) (lf 1062952875280138248) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3473695) (lf 1044938478649671716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 9003074055346641010738) (lf 40133852274697)) (node (lf 128104447402149) (lf 7084306412609045069848) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 9298167929425630068808) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 846770197963816974) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 878307490654584856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 1135001672419213340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301325) (lf 14161674320) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317388120112) (lf 1071984264595963924) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 46732801122323) (lf 107214463991860) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638464533) (lf 8264979101420431556638) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 1099008065611399276) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9335178535360133824700) (lf 15570796648) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1288063580368977934) (lf 6641539514444890226704) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 139100906021045) (lf 9298059827641410191404) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810525) (lf 9395699724) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 1044938478783889446) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 1098981674580869162) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 7084387473004291375120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 9298023803242437673012) (lf 4228341791) (lf 4228341791)) (node (lf 193520556802136) (lf 6567806579146423091212) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 110512261111941) (lf 3277173) (lf 1044942878306795588) (lf 110512261111941)) (node (lf 90068884532266470469812234) (lf 8264979098121896673304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455598217) (lf 1044951121154342920) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 15973122068) (lf 16040960235) (lf 16040960235))) (node (node (lf 711647915559436422) (lf 109964249595932) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 401453) (lf 1008911876090232860) (lf 401453) (lf 401453)) (node (lf 131405666967751) (lf 1004399485067329574) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662517) (lf 12617826342) (lf 16443662517) (lf 16443662517))) (node (node (lf 1253527) (lf 927848738507571264) (lf 1253527) (lf 1253527)) (node (lf 12819259543) (lf 6862963506918730334248) (lf 12819259543) (lf 12819259543)) (node (lf 1827033) (lf 107761266884616) (lf 1827033) (lf 1827033)) (node (lf 3178761) (lf 134156257230956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 1098975073886732336) (lf 4630683653)) (node (lf 11342766215) (lf 8265069165716397735952) (lf 11342766215) (lf 11342766215)) (node (lf 12953575613) (lf 9298077849736501100602) (lf 12953575613) (lf 12953575613)) (node (lf 1925315) (lf 9002812825677532119052) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3408255) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 774706000279355420) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 116011094360078) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 9002776801278559600660) (lf 8389500973) (lf 8389500973))) (node (node (lf 10035389090457605734408) (lf 878304192522305566) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751733905) (lf 1135030259721961500) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436465225) (lf 1098994319501459506) (lf 5436465225) (lf 5436465225)) (node (lf 1007731) (lf 134151828045866) (lf 1007731) (lf 1007731))) (node (node (lf 84122707067016) (lf 123158389325908) (lf 84122707067016) (lf 84122707067016)) (node (lf 34638576115755) (lf 8265006128515753967656) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 846770197561163784) (lf 15101272265) (lf 15101272265)) (node (lf 3375385) (lf 9002803831672416895012) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 1062947375842525234) (lf 9597689991)) (node (lf 31339370061861) (lf 6346391613663047041048) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026932878649893058) (lf 927847081992372288) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906709733) (lf 90169483231246) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 1008913528579162128) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884139) (lf 927833887449874460) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827885064449117683724) (lf 14161412144) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 130851816275988) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 936845489248239752) (lf 878304193461829676) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 133602810945683) (lf 8264916051025648255006) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085573325) (lf 127558315638888) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980599029) (lf 129754318340146) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627467) (lf 774698303697944592) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 7527109346167288709164) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 6272559594774731063308) (lf 1810587) (lf 1810587)) (node (lf 3195173) (lf 7674728330355460833316) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 114361826410552) (lf 79791760533807327459983364)) (node (lf 97318121808009) (lf 7084324427007554584600) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 1135019264605585484) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 882808890587643918) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 1008913529116033048) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488437388) (lf 918833285130780700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1949907) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 93469494558756) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509573) (lf 864793393975787578) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996995749) (lf 7600923336363444011038) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 8707493781512778776584) (lf 1728659) (lf 1728659)) (node (lf 25636552766) (lf 114361960628286) (lf 25636552766) (lf 25636552766))) (node (node (lf 999886538786652302) (lf 711647911599128592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139101174472877) (lf 9298077842039919706156) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321693) (lf 114358605185036) (lf 6510321693) (lf 6510321693)) (node (lf 3522863) (lf 7010555475006696325162) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 9003056036550084984874) (lf 1335443)) (node (lf 95119098552453) (lf 9297996761853464100880) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 9298167918430513791028) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 8707628891700623392780) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110512261243017) (lf 3449251) (lf 130855843889232) (lf 110512261243017)) (node (lf 129205167022219) (lf 7600923333064909127704) (lf 129205167022219) (lf 129205167022219)) (node (lf 128107132035209) (lf 950340894631034892) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 738671706507608084) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764486) (lf 10939432988) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 532529) (lf 109956800512028) (lf 532529) (lf 532529)) (node (lf 131405532717199) (lf 116010288349232) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443547829) (lf 15973269542) (lf 16443547829) (lf 16443547829))) (node (node (lf 1302679) (lf 1008913531800387648) (lf 1302679) (lf 1302679)) (node (lf 12752142486) (lf 9297933724652820332584) (lf 12752142486) (lf 12752142486)) (node (lf 1728663) (lf 15973023752) (lf 1728663) (lf 1728663)) (node (lf 3326217) (lf 8560036937906308562980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 1044938479454978096) (lf 11074084997)) (node (lf 1035920284480454790) (lf 711652306021744664) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1597507) (lf 1008908577555513402) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1062926485121597452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 107212987195422) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 900806791724777500) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 950350790772703252) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639757) (lf 8707655917696434176020) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015049) (lf 918841536971112478) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995944592) (lf 7084306415907579953182) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465169) (lf 116012436029496) (lf 5436465169) (lf 5436465169)) (node (lf 16980599027) (lf 104465416306736) (lf 16980599027) (lf 16980599027))) (node (node (lf 118757524684936) (lf 1135030264486920288) (lf 118757524684936) (lf 118757524684936)) (node (lf 94905178124557991190806554) (lf 8265042157312772997160) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564270233) (lf 9002812823478508863496) (lf 14564270233) (lf 14564270233)) (node (lf 3391773) (lf 9002812838871671652388) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 1044938479589195826) (lf 11208351879)) (node (lf 57728185999397) (lf 7379409281792660979736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026932878448541828) (lf 1135012667535818816) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 12617629710) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 878288798956634136) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 810742494416699420) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1728568) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935630) (lf 1044938477575929876) (lf 16040935630) (lf 16040935630))) (node (node (lf 10403094675) (lf 900827139401121836) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 810734799982854174) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573265) (lf 15973736636) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549869) (lf 13959299128) (lf 16980549869) (lf 16980549869))) (node (node (lf 1279072873654468628) (lf 900799095143366672) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9224227824150620029082) (lf 7379562415175108132908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826971) (lf 846758103201513484) (lf 1826971) (lf 1826971)) (node (lf 3326245) (lf 846770199574429734) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 134153036005432) (lf 79791760605869320014209028)) (node (lf 792726454291169416) (lf 774702704428941336) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729796874249) (lf 1135030259721961556) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 90169885884436) (lf 7047028777) (lf 7047028777))) (node (node (lf 2080514063) (lf 92369915805724) (lf 2080514063) (lf 2080514063)) (node (lf 4228259879) (lf 1135006070465789980) (lf 4228259879) (lf 4228259879)) (node (lf 8707800064226900869260) (lf 1004393987374891044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846315699) (lf 12617809956) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190661) (lf 918841538850160698) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 7527172388865490616350) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 7231790284410349322248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980385985) (lf 127556503011396) (lf 16980385985) (lf 16980385985))) (node (node (lf 8191210140077751713934) (lf 7084306408210998558736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135012671898730668) (lf 1135001672419541036) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8389369933) (lf 134149814779916) (lf 8389369933) (lf 8389369933)) (node (lf 3211577) (lf 8707664936990316838954) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p37012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467c535924fa3b24936430924b916a22cc3ba519f9596183c0cf9245172e072c8cf52499eb63dd41b88efea48f18142b2861ea48b108486052438bee16cc8ec9241835e48fe432923d913e1eea91dc8a9114e1d4a913c40f244d48e6409881b116a21ac3e4886903d6171c30b5199a33207aa8cad1951165225644e8894a44f17dc91352378086060491ac01901e947ce3e891f3085d41de83b836f1f9948ce2ac84b709f948c62fa881310c2229421786190dd21d4a917c81b234607b2916c6570d9d48ae2578502a45321ac43452278b6647de8fb8616a44b072c0ef522383be48868cd87b8a31f07140c7918f03d5434686881aea39f063c8e7521f880e4872055c19d08d2169a054c0a9000e02aa90ec32f085d486e07f81eea433161c30b521790f21a0290ac7170e3e18fa909c173235b15c48d65211869a0f6a907c7350ea148361a683dea41717040dd52098c1e107c0cf81f8a40f185c43088b5240b1f2445991aea40717048d3520182e62e6a8ffc8af23fb21ac3e281dea3f7074408481f6a3f342f48fbc42d23eb21a48f9c86b1035479e2f891e6a3e322d445951ef832e47a28f6c12503b947ae0cf91e9869a0e7a8f3c175236d46e60bc91b8a3c3108430791e0a3cb218485e51e3883207aa8f0c19f2181477e1d3840f085947764548863116e185c8edc5850ee147662d98616a3af1dcc45988b5102610b28eac31f085d474e23284aaa3a322a445351cf881207340f551cd9156213c2bf51cb90c642f28e4c7811739471e429886b115e1d428e2c6d32387034c35a8dfaa383121c42688a9105d46fe42390bca37b213445488630c2d46ee0b4817314d646ae2e091aa909f227c42751b98bfa46de2b885ab0afe46d687590bca367229c45488b6a363213445487b8a35f43740f551ad8afe213c44f87c103bd46ae0c981baa35316ac3a88617108f211c45351a7832e06ea8d2c7150e3618fa8d0d1a11595468e43587d0a34317040e285f7032e06ec0b481df0f7e22a443190bd1735467e2e08193037605a45cd85fd0ef62e7485e919da1be077a8cdc8a90f7d466621691978f92465645a8812a3271ccc3a8519187221cbc01f865d0459463e0ef918d8f92462e45a87bca313064c86044c183ae13042f6518783a207e210bc039042d435e25f90d6a30b1a8c36d51838c6a18e40b2835ea303010c07a517f817203b28bec7f90fa945ee32b86d0a2f304ec07640f78d3a02e416c82a681e703cc00480f6a2ef16f42d351758d3a0a8a8b9c74b07f945a61079168a2e31a5c17a516f8ce209cc897516d8cea1b6a8b5c05d0b4d45a60b083812219459e2de91658d1e1cba8b1c0bf0549458622084d108a520a642f8828a2bf03d48aec4e509f217b28adc161008606028acc6930d79455e2348022a2ab11042bc8450a2a7012c0c450f18cee169a44dc04b21e11e4e3c9889aa2a31a5c367514f83ae0754011514d82c206023d1c8a30f45452e31a86da8f0b1e1400251498d4619bc36d47878f0e00128a3c6630d9d451635285ec88bf111427b845ea2871104328857908a545061048049070608c2270c4f309c217b23fcc8a10ff122662f385008f1f1e3c44c513f8c4621f4450886ea27b01842d3513b888a117a89cc0650b4d44de3378690a26b209c44bc885112d44ce37c878b904e1e2c44b870ea263082402282e7045144be02f823ea25b1d8c39148838f26220a3f0c8a10fc144ae104804d0cd208ba894c64b088200cc26884530e161af2893c6990d3617b2892c6970db508f631f8023047a008c891c1a10745448600c829906bd447e3948286a23b09ac888c209223608b431286272221446e0038009047e18bc15251198d3a0a921a3c15b068d445e3fc88a10ff94456222804d0cd2116a889c445009a19a422e47b582f61e3e3c787b48fcf22843f35111847e004415245058b360e8a27fc5050ba613fa440c6bd01ba22043d3c85f0f4d443e3d28825913a2092886c6fd06bd442e104804d0cd208b23ecc89d0fb144263d0882101ba05e422951078d460a9236bc7e7114221f2369c6d30c4e1b5a882c7ab023f22d43e4411d823a004408f4a2f945e15442a19104945f441c8828531145d441e2a5853f18c5441651985371459440e05f869d0551440630585b70ace187a6d5c24f048636aa87fc60b0aae12dc29250d98c1a436287ec0b9059603b224cc4990916169a87dc6a30db934a66948d270b4d43e635282a4a1ef1a7c36c50f587c643ce3a387450c7d431e86381ff095b074401144a7895a166425350f1888a199422f469f8d421a7c2f650ef8b7e06f2876c5bf037d43ae43190e991522132873c1d1018d43962fe857d03ba438e427889f0f8143862fb81dd0c2a437e3df88479152218a3cac795108d43762c88772a1b7183423284b70aaa149286cc4650a51435e232860b0ab6149286ac7430edd434e6d68db904a636f2370c6a305511b7e370862f0dbd43463e488b50f6d433e2e081bea19b1dcc865c7d110d622ea864c1cb0771070635385ec836f07042cd81b687bb0f3406182a687b70f742f583daa18f06640e781fea18b1afc362863ea187034c09946c78d821b1c31f50c183a607e285fc4410a9a151c22750bd8b5617c430b50bb8aa642e62d9861aa16f17cc2a490b58b66184a859c0b7017617b2858c201042d) (ReplayFast.packedGroup 6 0xcac39d840b032e1c745fe85fd085e204c40a88b5115220143df83b9244a0d140b4919103794be64a592d310d21f24970840b0e764bde19592ed8856492c40952e18ef62f6a8d0c607220121a62e092d30f92252c97683a512ae21a25e3c813085d255e195873b081646842178585103b20743b9881f117925562bc8d330b4d21a64a5895512ae2f1c19581970e3a1cbc5ec867b217a21a4435881b11224bdc344868325f64be4217840508220e7c5a583790c1e4b8487783431406124424f85531a56169a97dc7410e7e18fa97cc6f30dde151c355929517ad4bde5ec90bd10d221ac448871d0e5e19ec4a5832b17aa153437952f58ab213ea976d2d30f92252c976832b0866206c4358869217a2f62979c5d70bd61dba978c89f10614bbe2da81b0a5db102c39d91a10b0a475a975c86d244a1f1e40f87c6a5d316cc8d052e18326026c0dc48b3916a22cc3b951a18bee1cec8d08616a5a74b843e48bd325a629dc973d25725cb2184971c8b511664b7639d92dca5a74b4c970c77b17cd4b4e3e48bd30e76252c2fb92d3140a154c30c886125bf22d445992dd882a1dd2969d2db169a064c2fb873b0b8210549698bdf013606fa96dc5f70e764b660e58417240f481c866c5870b0a4332969c5b10a9a19fc309886110ca22d444f88b310621dcc2c6848500d2433a966c0d31bed48ae37685090d5648aa95cc0e7004515f62b8857ca507034c0f047c98ef61f22922d19b10291eb609a8831113e1eb28ccc4630909446e41f87aa94ff1804941488b913e222a3e4d11b12964b348cc8a7f15020eac0c792450f9222d44098411253149160e2841103d547268e48bfc94ff466492285ab0b6629fa900c8610c31466688d92cd12964b4c4b09199179e0fbc9005199a5720e940e28411258e466440a85911152475c3df92baa5a74b3488d894b248a16ac96992db25b22f3296dc71d1799491688d924525994b661f7834d24024b5e104838ca35b05e48d652458bee185c43088b511661f240e2841124894b562268480a5a717dc0e2841124324b1a967d119069a07541c6838f0092060a966d11b17ce4b3445a87c91166106496752d182f2077a967d11b038a4912966c861217a2f9295fc38d257e0e3a965c36d03bd1e36002885f0f194b262fb81c524a14b1e1d2842ca20f083488352c5831e06ba961c1d7097617b2960c57102d215fa95fc0490459446e3bd911a90a721ac42947b1903e1ec241fc8b5107d4aae33786d8a2331d0c1f7920c8367083488c41ab8366161c0d5511ba23647845ab83ef1692252c9558b4ca57b0eac91352bb8b9a17140ef52b982f22ff295bc1af247a205a95ac813103622d443588b310d2185c2c292b3881e1dda958c0d30a6604ca957c86d24d210ca446c88f11194a860b98be4a237252c950911b16ae17dc9578a5707564764434886b10364a72957c94b16ae24ac9008b4925570e9420792aaa55b070c0ef52018b820d3438e838f071a480439752ab865610c440d886b10d242f45aa511b88421d0c0e983e107be083c945835922364aa60cf83a2a23702fc02f911b225e18cc01152a7902610c2952c5af23914a7e0c9860f03ee06fc0dd8109253d4a8e2c28616a5434a845a650d39fc609a486952a183a61d0c21083e1251602fc0cf8959054a18bc89783a2a53f05f493647f7903e1fda94ec31908654a6e9348430a5330c642185297861e22e43fac88f0fe94a56304876ea52705cc0ef5291863a03fc917d22f085d4a3e8e88814a51b105c866528b8c1e067c0e981fea5131cec20a8772a50f072c56552858b4a0e7a941c0d303b94a0625b85eca4ff21a4435881b23a949f62e68772a4f710547b452798f8a21ac45750cda19a07aa93bc5d50bae0f7a93ac4b70add465e0f59197086149ce8ca842ea4e30c74219526f813643b2936c08d0102008a403c8a9100d215e2b8844d0af5164e45a88570b2549ae8fa8430a4d3207c40e5205917221164478844a3c701bc6c851dd80de06c28e4c173035d46ee0698dfa99f310643ba46138b6215343094b9f8222436a5cdc6710d212e5e859802296731b7c67c4acb82e2077a439c8010c4622144394a6b8b1e06b24a5cb972392252c5358b9b1672063c56581c50bee476443088b50f92478a5cec06f03592e6e5cb91c9129629ac5cb8acb0bee476443188a90f7e48240e181df23762e6a4a6c65d0455252e5cb877d173e1e045ce8acb12962ce40e2920302d225328c5c1c50e66105c0ef918b2409253639985f703be47743df494b972e17044a5894d24cf064c932c1bb037e00f492f526383be49868c588b2883b183c20e525f8c1e107c92f805703f9497e307841f2412461c0e78022883b107486047d18fa221ac45d8776a4bb063c0f5925b8fa221ac92cc8bb0ee9495e2fb91d8a4ab1cec8d05253838a494a90cc813103622d443587c910d248640f5525388220c7c2178813116a1f24459924583d616443bb52018cba05fc1164b9990d221ac44886f2972f2e645658b97173e1ccc3019245167210440e29205116a1ef40ef816924064804535524597322e5c307819f248a0ffc19d831f1e794686205924c972f2e64565877b173a17dc5cb8b39082207148d08a6b24a347640c7919f90da07ac3e9c81f0fa52e5e565877b173a17dc5cc860f033e49145cb873b0816)) (q (ReplayFast.packedGroup 6 0x218c30a47958b9e22ea2c9c795112111d623a85930abe2f8c2b28be10ace458453b895912b61dec5f486d30d6a4a8474a9325031a063c5a691fb262e06949a68083011e0504011815f03ed4c963bd8be90d6a17fc5ef84630b6a12c49a981ad264a1eda9a9c46309621424420883f106a221c269847d0dd94d460cc8022a4bf1ccc3b9459397ce4a842c98be4a2eb1a2c3974793a5761d4237bc6b50de1164e53b90b910c62b8c2fb919b0b26063c5a691e1244a2f4a2c9d16114ee16cc23a90b910ca48f443190e915c617dc2bf87030afa459c5ef844d17c215645f184630ca215c48cd8861107e047c0d7859322ea1bdc5a687930a1e03e492f534f889a3a3a950ca7725422b8a9a6cbe117d21b4c35a8d9ca62f2f8498b8be8a1cb22ac3a8447588ea16e43bd924721ca2fa29a5c67b0e5d4d161a7816688eb11d45f248038cca116a23acbe708ea4d142f88a770b661854430886523e248f40d68591031e2d348f0928917a511d69a28be70be215c453b85b31ebe458403481a50c2a2184431811f233643a42bf857d089619448d68bdf08ea164c37b8ae326962d343c1874b0f2745841208a7723c22f4c943870d075e1e4c401534b838a43840f480c901f2053a9a4c4b70a454d1e231850ea68b29dc0b98ae2a6871854875857ea68306640b3533f880a07fa3c6c78d10b54cf6301920ea36346c40d65123846e448a99dc0b901e94cde99b81b0a67301343348230a66f48f4432861aa66b218430d533389621422998c37d04de0e82997d19b10d54cb62fb90b4a6570d341ce53298c221e0a3c4c78901b54c9e25b8524a64b20fc284525fa3224c645e952138b96077a8dbc8450a1146b634784a6a3531ccc67c518b8cb6115a3c4c7890f4945d60839312a2c31eec571513388ca128a890c7030e9944260d0805b80b6169a872cbe10da61ad47c450c78d561d4a6d5c19b004520de29886b509a6142441f88369597110488448b58d2e1b42454c5fd2359228e0cf925e914317d48d4489d8c06462a447c5fd242522161b3913290eb183c86348718ae24392437c5f1236d21ae3018aca842f195410b40ab8c1e02aa42fc20d22e92176326916090b309346d5481f803644821a3c207068d0d2e103834a8693081c1a44297840a0a5a227c441089d1146220845088a71104229421b8402086a2bfc5710afd15ee2b8857a8433080410c421584020852407c81f101d173e43585ce8f8b21ac3e2483390d620ca3c4c89d0f111e6e44e879a9077228c42c478791461e1a411c8a310451f5e45187d69073223c41d47f1911e1fc23d7c88f0f5d1e464548790906b22a441c47ef91521fba415c8b51069201645a88048fe722d43f94811902220aa3cec85f0f39200644288008f6722143d946239142188a3c2c8a10f09188e437862290b721d4311485990e2188a2e7c85d0b9d20d642c85ce8f23216c2e744b5906a12d2002c79100091e263c48004a51b1cec0e6928c846b19b4101c20304694c8e1e882a30c6a0a84990c01906bd4c7e0c981f8a48f182c92351878c1e461a8a1c0372285458e1069162a25f082c8975103841a440a886c20f22194c7633a90faa1f3083487c46e1841a1b82118c209046108be104822e88af111422b445d888a1172380c5750e010f7610683dc82cf15dc0b3422b841208aa116c209045908a6104822885430834150461f8c16187a11fc20b047d130e22484c288b3111422c445b888a116a292c60d0a4911c622384708553083415442a3841a0a8a153c20d054d0a9610682a48a4f183429345238c1a148a294c60d0a5114ae306852a86bf083c1af531b832e433a0fec60f03f907de30781f6a183183c86041f98c1e07e20fdc60f03f5222e2db888aa633108494540f7841a03da8b7c20b22dd4476163911c83ff183c0ff53178da61ad47b1531588ce169a989c1e92623172c285530f88ca1574255530d8b6606c491f90b4a61712dc280530980760282983c56309494c1630684650b4d4c0e381872ea6030dcc1ba8fc0a3f7183c8fd52fd8922169a970c42123b7067c1cf4d29895e032428047bb88521eec97085bd17d2252c4458be10da61ad419d831b1e8d25562de8729093612444aa8d28a39b15e469948a78e164732426c7330ae2180c3a688a7109a22a42bf889f916e476a445c60b0c0a158430f484d8e66180c8e347bf838a077a3ddcbe50ae210a45f4860312962f7c2d6888b0b3617042dc8a7717ce05cc03991d910c62194454889f0f7e21343dd857f035a1c2c0c78bc9169a46445e9842123d14646301922491172f944a58bdf08522fa4970867f0c1616b44ad92fd1116131435a844d0da63e3c8c88f8091172f8430292470c3e28142ab832d00e22f8c231848510631bcc4458830a5ff22bc41ec86b10794bf6305852d0a86187c3028be0a39b15c430191cca5f3214c45752e188521e0a969c7330c061d4295ec197037947363a8817923994726084810d0045464632d8456a313488c0d549618c1646224abc18f03d525362fe8173244921a6104894c8f93101c217442992961f24969886912ae10a41d5877b150110a6969886912961f244b089570e76102c3bd8a81065610a48eb88170b22161444f87bb23912586970895792ae4af453a48698b8221a496987c912964b8497c83a50ef6072c4a58961179e) (q (ReplayFast.packedGroup 6 0x1852a19c66305d608c2a18c11103ed50be226857ca85b4be48c9542b80120a92a14cf4f06d63bfaa13c2d90365509619882f6a8470a6c31f54218396180c0f0541f9ba235e40968e5ca83b154c30c53fda7fa128aa0dc7330396506620a83b8916722cc43051cb8f8a20320c5d19b239506160c5800b0309505e2a480d321c1505600480a2a3db063c0e285af02e617f48d8857f1096215408f87c723da07a2a09c78108e9504641587bca5bf1cec96f400590220012a07c04501d950360368134a6f7107c1f3937aa817464439a92dfa5be1ef2453c733114d2f562de8bd4a813212c8f88770a28f1a748a354078e6610649035405a33a495aa01d0df24ad50061b283b8a7ff02e4152530980b24c229fec04122754fee22485eca7f348a485e53f7889613f29fac86d0f6204d290dc41924354fce081850ea7e317c430a53efa5ba2d2a9f6c32101fe04d29f5c70b241d4fa625b8502a7cf1a9c06282a4a77b166c20d91e88827104c0f6511983a644629d2c1cd082e1cec90351c58cc62fa6022823097cb1a5c31f4be390b620a42274be1a352432c5714bdfa3e246a25e9c101238a14325e4c5cb09b12d3608081e895c707349d24a058d6a2b9a3efc8110fbd22a60e8811303ed213635a86d31ee11eee39991f121de1dd407c840503f91a360e281ea88e311c42d344d39d163bfc1b78f5a88eb2f4c3bd8be911522f845f293bd02d22b8c23a8bc90e161ad4426447597ca22a45f493bd15c61eec0b48bd308ea05fc2698be30d1a2f7c22c8be117d2113435a86d31f011a362dd855b013e1194252868d0955134e5f084750962281426985ad12b62f7a502c53117c1134e2fc8a0517be1ad42694a0588ea256e04f819721d925662bd934d09b522a65e9877b17a6222c5ef847517ca16b45f485fb277a05a49f48b4d032628144ac8bc90e162b8c45385cd1151256623a8bd30b7625644ad817d02fe2b8c01187bb010e06fa502c47503262f4c4458bdf0b76181430f855717c6118c2d6852d248e281425d81d103ee03e405a83210a1e210441f90e9110e15f49f386f0a7d32b8c0e28bd308ea16ec302861f0aae2f8c9238a050202222c5ef84630a5a143c20c88490fa607b29f3c6ab27cb112c28153e3a16603b2407c3b9101e22c29f0c4bb0a054f7e3df90df0c2d4f769148616a7b7065405253d9816a03b29ebc197037d4f562328522a7a7218c3c9d19b23a21e4a9e8c5c909b14f3e043819527594f36258882aa797011c22c53c98bd214029e3c66508b94f1608081eca787118c99953c18be216ac2a0844d25414efe0878022a37b46f42bf53bb88ba19842805369a72e1dba5f3c74307de1dba5e9c4750b822f9c5e98bdf0a9a2f942f8895912b6184c431886d23361ec49de81692776281457187bb0f7e2d340c981bf00d2021c01e936903ee07440af8022a27f44fc35e53bb82d211d42e093bb17ca17c4309886323361efc57153bda40611d29ddcae3169a1eec0c993b9813206fa9dbc35b0e014ed631286270db54ece345863ea763469439753af896e14aa9d6c5c103794eae334913a9e333e1c78c82491e094ea64228866a747064c0df530f8a5e4cca5e9cbe717ca2b8c3dd8475013e17c42d5868f0c2e218c8748bd302d215fc3819166a38b172c0f4516188ca15aa877d1f1107e1ccc3b8858d0a1d2f4e98790ee908701641404475a2c211d450288430aa2152c5ef888b17c1210e8b0877b108529de8cd81dc90872fa48e28be515c629dc0b9916111162f7c2da8475140a01bc30286030b72187c2ab8be308c6210c5a691e117a6072c8c8888f0f821c0c978923d109e4e8a8b0d16117c920d60698834a38b2fa423a8a0515c62f8407991c4a2c32b8c53b817317ce17dc23a8a050aa64cb4431919b255a45829c9c18f038a4e4a8b0ca7717ce16cc57181730bee11d45028553265a218c874857f0e0621b43d88865247a45845ef806f035a06340c78b4d26d207da8b0d16722c14e9e42288b90eed470622685f9238215f29d2c41712ad4e8e2bf934b14d54e8697c874ca6f34de445c539f8a1248143b84843831e04040d6923d108546c68d8857ea73b4bc42424a6b890e12142bc8a6aa7371b7c7ca530f8b7a1694254930f0e5d4e662fd81750e1615fa9cbc5e70a054e560648502a72703fc0f4539190721f0a9c7c0a3002606029c6c8450f9d4e2e97d85eca5831c0c960538986421bca9c3c7330ee14e16020803b09fd4e0e27d804708b920d6300919b106a07742e584d48d1b1a3489d5381808603b29bfc3510e014df62e48770a6f7074c1a6931907be0f6c3a39162a6f3211428643d987b217b29bbc40503a607fa9bac03d01454dce00c8180a68b066c9a25313817e441a421c7cd10864c4a9b8c6b10e994dbe35586f0a6db11942924e7d820639f2987c703261d4dae0208458a6d303e49b3c32102694d9632f872ea6af197c367530f889615ea23ad36517c24d5c23a91610a8614c45ef8be30b6e02749874dab834236aa86bc10b21ad4d969ab93638b72491a9b0d1a303dd4d7e45d91a8a6bb1064964535b831e07140f450eba1d615ea9acc5f70c2e0714430811f03d14d5e5f3847522c2153429d8bdf17c64d5604e85bd261f1a3c9875353a37a15f2269c44d0afa134c9a6c83910a14c962879317a40a1dd2950c57d21d2) (ReplayFast.packedGroup 6 0x18142b284faaa93158caa4555b8e9217b2aacc6db0a453a8e74e8ed906c63a8aaa2c6db0a55369613b822c90b33694aa288591f3e09646d9546da8da43b2a59d4b3201d555e0e69555882e46baaa9c59103d55546036930caa9f15144ac554daa96402415d8ff2aa970ab415a9032a78b105c9e25549888a111c04d85bf0949551e7128e3f05623862aa2cda51b7a3ecc1238fe2aa8717c4a4d93f0aa8309e4a7f532d8b8215cc22381970b4d4a1e99690df250d54fe0ba8171124154f616686d0aa7708741988288a0c7418c83e83631fa554e64c9844d133554de1ce82370472453c87983deaa6b0fb410e838caa67042c25f8524a8af118c30085b5089a05cc2be884b107e515a9d0c5fb274215fa37bc54b0ded54c606880d316a14ece34293b2911f16bc4474755865254c23a7c74f0b8a1d52a98c6b70de1541e0e29206a4a30714a834d258b8a17349284d1d88ba13ea685cd251a16347222fc0470cc2117aa97c637054954b60038009024154ae15082a300125472a94c20f041a0f8aa13c0b9284d549e354863ea61305149845525a47210c2a91c3131295342e1568d0aaa43003407a4d3b8b2e34eaa54c04529515476313822c99b33364667550b81720a8266cccd9055a3352a7fc65d241b01141164cab9956342c15c8d24a2fb45f410c4d218cba348269dd50b0e5d348613d8d1b807e08b268cc0790f3a1f7268bc62f0da1343e6728d0f081e33a2687c4250c1e53fc1f784229a0f12c439994c49a074bc48cc4cff9a4a547468d8d3a991f177c2ee920c991700f40524c879a1e321c6478d21048a09746454c879a1e09046818d070496098c67f951b190d323e120824304ae096468c951b191d322e1208d0f1a2e546c645551f80b208fa68dc24b1a3554761208d251a76098c1328c931aae546e02c95198ce208faa8bc05100f154562398568aa2753043ba4b398c1a2ce2a88c5b11891543e2fa93a4aa1b194c37c870c86931f543fc8348aa17182ca84c75f0f055406a808ce4aa0f1ccc90355058be24e92a81c423073d4b66301873525b154061fc83f329ff182c3c154fd8c4e0aa2a7dc675047d53e61db8348a9ef014c10154f582460472a79c057024153c638e8782a9df1b0c31f52ab8d464aaaa76c0bf0dc153ae0e285f703b953a62a9861aa7e316ac9f854e7880a492aa72c4cb1775538e02b8118a9c3183436f54df8cea44ba10ac0310429350e05f805f0241343e6878d431a42096c683510f86de3f52687cd0f1a5e097c6814d0f84ae099468740d98066113c88780d8a2c71a741669162a9bb00c485854db80f220443cf524382e20ea492154d98b76491aa41c03b0272520aa6bc36f06ca3eaaa6ad4d506de0d947de54d59f8a0da482b4c638a8e318aa69c5310a6e319a631c53b0a9a318a873c11321cd4e2e304938aa9a3126c32d804108b9533e2de872e92b316b44ac54cd8b6214d430a54cb82be02f401154c98b62186a8cfc5830b1e467c30a54c7833e107c0fe54c58a7653043b885850b1a1854a61d3a90a11530645c88bb108a48a428485830c2952fe7138faf057e4102a5ec0410cb6126c22d54bb8d3a198c16986d09f2b3e547a486e71f2152e6168804501e9416615482ec9b5b182489d4da59b4a096c12782671b4536966d28261049236b26d2d0591b4952de8088fcf055a40faa5acd9b1e36091c78354b39f9a0acc72254a1a966528470d82b51c11528615b94a0a96739247e882b3202552c609d81490a4952be0048019030552b60038013030552ae00e800f01e952a6331822ca68716ac9a154a78f6221b2a52c0d3026d528e333822aa9430afc7d2549f808a08a2753c36d1d4d52768599380a937437c0f04fdb9c1e3f6c15e8fb6a9330ad474a505984aa3e627dfd403250d3b3613b82289d8b00640c44e9d9d8a3b347df83731d393b361b8836f1d993b1682c8ec506ea3ee24a9c95312120344463549782221b72a4ac6630455524e021818883cb180406b81e283b7076c2e381e4a923012c011548f8a1a52362e18614a91717cc30a54898be6151c30a5487822a044c0115485808e520e05a80eea90302e4077547f8c6618dc36e4c198c4e1b725e5cc190d6e1ad45e54c1998321ae45e84a7794ee1f2a2e4c5c90a1151f645c8845278551ee2ea85d707c151e600380eea8ef12fc0114e2b8a96034c71551c985fa3cd278fc3011e3d12b6a3391c9033b519c0fe81fb033a12b2a3ac08f0106008aa19c045286551ce05a811aa8e31cec459546f8bce13eaa36c59b0b4a12a2a35c46d021e1492a34cf4f1d160da477f5467839e06640fc54658e1621ba8dec5f12379518e3ef844ea683073c9a05461839e17b2a2fc51b0ad5517601d80eea8b712c42865351833a4d429e1c543278551662318508a8af150c9995455838a255aa29c6b50e6a1d4aa28c4c30bd925662fc844d12b1513e2e788aea38f471c2bf544d8fb21e92a25c5af0bf61c2c9cc884f1156483aa24c6bb0ea5440e176910305ed510ea21944b28923fd2a25c2ad0572386aa24c2b31c4d510e7d794431f49511e15682bb2025511615a9040a8870abc7045441809250fe3338230a1a3063c8688956a87b012c89d543b8b8a185a24ec49d091e169aa1cc5f10afd50de2a191c0955316ac2d785ad155150a6a148f74a86b14b429148b39166)))) (q (q (ReplayFast.packedGroup 6 0x18520f4c1e917a6171c41f88612169523e3e7811f108a2184a47441381fe104a9efc5f727bd593e23185370636593ab4cc53b188d5a5e9eb91a700d205a4a1b4b978b3e06545cb569588d6169a9d3d3a726655a4e02584a4a98317cca605691832205f40dc568f82e615fab46c0c903b55a2e0b98c12ad130fe4aea52cf87de4b3ab43c09d06665592b42c54d0a8e3112b41c66122755a0615a8f28acff00ac3278218acfb01240c452958d564a52b3dc04b278d59e611b8066acef0c9c2175675a4d25872b39c2bf1e8d59ae2a6966aace3153430d550386f2540ab37c5990a4959b6334845cacd72184a64566988c65324430883f261d599e9ee881aaccb182407486cb2c4d598e9bf90c50edd598609086e3020e39920b3c17d02cd597e8fa90bcacbb20548cd92baacb705dc3c64427884e3cf2b2cc20f041a0f6aab2c5632ac9595e0ba8af4acab10640f65641ac8249bab29c0c903c5594629b84632c9f041c2c9564d8086060ab25c8490fa607a2b24d191034e12129c8c6610d9d1aceb23963127221acab23c6030d7658c4b22d2790ea54c9e2ac9326ac8718bc3674c698a9a14ec63456418b4a55da1eec69d07b958fe8958502ac7b1aacaa382b7057a3fca8e3c5fb238d45ae030916aac77015c0115245885e49140f0487181a61134438563980560862b1bcb3516461134595416783aa059ab1ac14b06814eee9dd84fcac67188c44956318c02035c0f0551d808a02e4168951d054958be1a283b8a20b441409a55efabde07b2b16c0812b0a054ab15c1cd2a6d1ed60ad87b4ac53153c09b5627896e156428056258c92086a3fdc32b15b11ed63da87faac4707349e2562189a22932b0fc0d103c1587619384328e9f1adc3a751f380be045a0f5d1f303d54f4635a860301a6152c0f087c78f861f1c41c88b127a1586e2068107063e48bab0cc16900d206e2b0bc0e909fd55960748156a69318142ab9565269158562ab861eac2716ec30f5611816a055ab07c5f50c2d530e23185352985164e37985930a1d583628b85a6ac1710340f65609a4f20782b03c88d11594a460e2929090ab1ec442a55a785a2569ab02c66108ad580e232855d2aed4b562a192d4ac030c7409955ff869a54d2afec44b00d257daafdc8890de957e635a86b9141957de2db84650ab612928abc44722ad57d614d90f4abe71eac09a55f181fe0c843d58132ab230cfc7a353fd8ab611942db93fd2b211e8e3d18798abdf44140994f879efa462c7c355ed8abe51aa8e3c175238d09fe10e833304fd57ae2589572abd320542e6923aabcb579401155e7869a0f8a86cc55d21b157966d582370106043c2368066a71b14c408381f1271a516aaf1c5892665483e02295a2a0a73f0482983691d9d203e407920eab771894add555b8c7618dc224955aaa8b18cc223863708925512af0c0b52bb9577e0cb83a2abbb015c08b55db80da3632aecc04d27550efe024822e840f081410383beabaf0124ad455d5843a0e4aae9c0b5022d574631386290e91573e0b0835eab9b08fc031839eab971ae419480d51c59572606282a884ff020c11b827e89b7082410682ec847b083c1ac823c89af135c2e184daab8f166c1d055c5839a1cd41df55c3868a0ef2a12c21d28495706a7e822eab7f198c11755bd8d3a1b32addc62f0d9956e634e82a8ab6f11a404584a8ab6b56c47b155b38cce0b7490655b19d2a069c6ce55af86c63b2a1cbc3970b4d165e2cb85ecab5b152c7c454c1896214bca608776ab5711a425555a98cc608c2ad3c0b901e14efe08593beab4b08e414355a38cce08baad0c3950501567e11382f6908754ec10e8843014545862549161094d5676330943cab371194a9950eb84e2016405245418a8211348758614ab33149c29584650add565e104838aab2b0a341dd5471882e51c2ac9c5cd03d9206618f840708561bcc4468818ab2316dc2ad91d2aa470caca915197839a10248cb53d18ea61ace2e293d08d5f1acc357883aab1f087413f558d854e189c118558b888e15cc2d355898d721bc2ac3c5f30c25561606f80e50045059e1a98166ab0716542cf81b882cf06440b355818b2a167c0dd557f841e082c1d0557d8aea0d7c1d0557b832e0e82abcd03b208a15e475e557789561294abac65b227528de2a585470a6228daab9c5710bf21e42ab8c91f1242008a03fd45b00fb164c379400180fa000403f53b9832e4ee2ab7c55d26d955b62db855b0c3d55962cc861eaa7b157c30f85990b3614942f481f6a85f17e4a1754538bfe514a941c601250550de2d69436a38316b48e048a18e162282948c40d2521534e34e953ca88b14eca6953438be24d0a0ccc19903ed443e1b9910ea6130ab4a2244b5888612d2873c271261112fe25f90e6a97302e4a5c4ecd807e3b329ccc0bf054144662109118842f16bc9cc42018402085a42ec03310b94a862d585f1254110760c9841ca8830e24a2045c98b921dd2aabc1792ac9481e3998411240d54de1dc880d100e468c45b9556a8ef14a4293846d28ed08961a68225044654daa2cc53528b120de25885ff106d55ae0e9860f0e8618242f6556983a607da9b3c06f26cd559e0c981bf23f649b2ab2c5f10b564f7aab1c73b2989558604c8690a38f1c2c8e3555f916e47443a65559889218dc22386330abe5562aaec4450892) (q (ReplayFast.packedGroup 6 0x102c2164391a67a05a41a2870307215dfe18f840f2efd50ee96e88bd24d250eabc4c065047d50ee18f87c8901f1cd4407527dae6a218290cc813287648648f8858524f95e1e0ca808921d943368669785aaaa2182bc1c3a70b6647d42165781820e39c2bbfc42f1026206c8f892290eee1dd42c285c50e66185c51d877b14715df62089553178d5dee07180eb0045446e297948b223621825f1c44117c5109e7b484271eb55de602c849f0152322c90155278ae615d42f085e32a4d5dde7458f7506e63d6a89ac65122695dd632d845caee7132c23c844eaee30aac36851358af2455489a87128f1715e43c59154aedf395c78083091ded33a60a480f299cf33a467385a6876f3da41db8f28aedb18bc348576b8d260a5a78fcf491e3e3992832cdd502f637b27eac0ed016e07da7ddc01100120292763cec71d423f541b68fba9d8f4194763836b1dc941961ba836920c95da6008800901410d2e37c834aaecf194c1ba803504315d963248218a90b091410c5483a90a520c25257638822463a8eec5b523b95d862df915700460224252575f80ae51ca9edc193037e559c0a081cf03ed48ee35a86030e664f0c91d88408fcb157c3f2515983764f6c0db478f85ce53fa388c2b522b105ee0ad85790df205ec3c787108f6705ec3d98452aeb75d6c8b0856eaebb119c254575b8b7a16e42b757598026006408d575380125d4a9d3c531274d5d5eadc82f6aeab17c42f985f7164d5d4e05f95beaea30bbc3b790d50e820aa2ba7d19b10c61862ba6d12b045e1974254569d838a1064b4e574ba5625cb6a538132ae575cacb9657498fc21fe4a7b862106955d1e86f9190ae8b22bc91493f0a99717040df81bb00ae00f4a655743807e5d0632e822eae7f15dc0c443bf87120efab9ec051004e049403c573b80ae028ca5fc00902353826a5f8e08ae73161c2c78484834b16d42c781a509095cde20d82248d4b1a941534cf199de33c42f6481d8e6610440e281eb085e164440e5735907e47c49be525d88221ccc92e57338bf65c42236c5230a4e11b408b573180b209b4053572f9f5a3f0c1278f9aae5b3be477e82651e0d3a7e74f836d1f9152feb9694bf05723922b96c2bf0576389a704cfd11c1252fab95d72b04b6095c7b0572b9e8a097c79d56f79e1a39fc2bc8f0288e343c4238569f8d4a0a8a9e6c171231d44ce2aa9132a6df436c07c832f26dd4ac62f985490c31446e2f993cc8a6712c429981030a1a446c958564b8aea1c8a9b3c55126cd54f62a7969ea6fb143c286858d26f91f96088953d0ba6175c29285a503ed1de629e970d10c25bdcb25451183de07b42c785910b96173428892050ef11e1e0c981fc819b11043f187e510461e1c3ce844f019a01e2b94c00b00120f1c16782a70c6a0d7ab93c64d09a22b2ab92c0270c861344b91c47d089d5c8616995a8ae3f3cecb8ec43b1eb55c6e09196bb0aa2312ab8cd3550676548c7a3529fa53e073cab35717874e10b2b8ac5f70c2d5c4e07991baab9b0e7431895ccae2305cc8c7570f832e55fa866c1cd0e76433430d47078ca21c1c5f1569b83de07b42c3969aae1b20fc08f8bd2a91f1f3ca4788450b06143ab25c6190c36170cb2556ab8bea1862ae4c5f52d515546298945aa87316aca1c548d8b565aaaa17c5ad285d06660e781988d4f1a9cae44a6b8b6a29aa112c20904492b2e0198acaa40f17d490351b18b5e46c29c8d39109f94f161d49550a33f105c0e681010a7a4f148cf948cae1712e435457098d1e12a2b83c37f2e0b1bf4391570390c2564e20c9592ae0316343b856ff8bea211aaaac1cd23e2047c39d9554add31064b7456fd8822554a9b7c13301924dbab7dc3e107465b9633a9184ab27047cac996e4adf302fc8f9564b8b0e592aac9c0ff2b255bde2e38618ac970404b25850c8f5b1eb424256f5a9a2010422e86650e5d5bce2a794c8ade31a0c23384a2addf05d49a15241a482186ab76c53b0c315bae381934aadd32184aa9c11f23e21dd43bb85cd2aa55b9e3338722a8771044409881b247247c491490dda8764372adfc2f32b7e0bb2b72d1f1023e106486e921a9c130af4704474f8e161d3a91fd23f03595b8e1e083a2adc3197c39156df8e860f82b6ec449088a140a11ec35b04795b6e3998752adab1064b6a56d98e06464ab19d6330e195b5e3bb858d0b915b0e08396c2adab1ccc3ba93611176161cb69d2292c1d4d863ba88bb020e4d82b68c7330ee9142e9d4850aad9f11ac292469f8d3e1b6ab66d0db18215a662a696989a4b1064692877511765b2e91491a323b2171c4ab56c98b7a11942aa84aaa62320fc08f810103de07b42c79310ad8f063c0f756c58b66583a8fad1f50c35580607f9600ab371574acd55a7808a569ab61c40d03dd5b0625d80c6ad7f598c38c863f0e42598a9fdc57327f55af6510853d188d5aee2a6855314415ae628184ff096e15b2b5bc54f0a6a2892b5ac42307455ace04392bcad6317d48c95597841e565ab57c4b70a4d5ab6365876e908f211c3a947b38f66209ab55c5f10af55aa639a96a78d6e1d4a940c60d25014cde2a7806f266d5a964118878ad470c8437b536f896e15549b7850097a703fc5e9858f0a1d104e0e68412ad4312dc2aa93d4ad3f01bc09a548d8f9e047c4228861291a142ab4ec1ed061a1fd43e7569b8b8e) (ReplayFast.packedGroup 6 0xaec791803506de0974b3f87dd1052617cc2a985b008e11cc9e584eb1e5e11fcbba8f30a7970ad415f93cb1bd16156bb991431e5e131467458479e3a069c1b7816900d206dc35596810d6e1d8c54854f7b0b63c0a78ecefd056a3c9a3ccc2ab29465104333943f17d20904012804d007e1e64c1898552f3609acc3298471f1e56d478e866d00a601ec3cb87e129ed619615b8e831e5a3cc47938f0f08fa5c940d3805330c720443cf807a8f3309041558dd5305e37ec6fa8d712f3609ac3268df91bce37bc23e8053034e01ec3cc882330c31ae42275845b08a37c2c2fcf37056a3e5ac2eccd3056a33d2c2dcf81056a3cb2a4cd4991d0561662bc8f80b0af3cc415a8f8ead035a047b8485d9d063c947938579110a2172c2acd9d056e362a6d2c03f1b49614e33694f6b0a33ca41598efeb09f18d4391584d855645041c186410cc661324e5c9cb01aa035c4e049cb93960344526584d85565e6c013804904520904135984b056e3e3c7c098471e3a19b4029868110f221ec411879d089e035403c584b9e663cc47968f0f2e4a11f433696a4b09310ec20158479f1e11f47c058459ee20adc7945843b08637a41568de4b0870ae41578ef6b0830abc794583f85561b4a36ad83d30723c8c6f582b31df2198c79e82ab307e1dacc2086350da960fe155866322823a14c2195a906ee3ce479d913b1e963a14c1f8f40b0873d2c0268f410af2234406880d5164d61061c28722b07f15e4328888511a203548a1583d855603cac1dc473014560e6155983101e660bac1bc3cb06ee60d637f835eb0670e14a1f5831b0620af415b8f22b0633ccc1578f46b05f37ac6fd82b11bd11b5e04c90ce852f0a5c32786d70e2160b693c9190a93717dc0e580d1293618629bec7d3117a1f3c422810126f960aeb2a90cb19f11f7e32a845104031f7c10052a78822554c953582988c64c92b46c1692d196046c08942e9e7f3cfcc13c43b1ed160961978e84b0474d442d34bc7882255545e35821ab261eac9f6450f88c614e4287581f8e761dd293ed27d27e160763fb88489ad71b9c6b5581b838a07ac2178591102620548f8919b25761dcac0cc73f26fd51263019448b02f05cc2be581588224b22c09c5bd0949565620a9594b023212c41f93c2a5ff4bfc3a9580f866a10f21ecc3d707b15a3e2fe968ea1cb213c2e690e48197033c06587851042114ac06c01101dd4e4e08f9392b01718142ab84fc83bb17f40b981dcafb71a3cbed5809a95a4dd2a08c5fd0ae2072c4a6873b28214bae0b985f70b664bac30a5807884a1e0ac02d27925a54a8e3de919b23e2218c9518772b0071c7488b5275a4ea14aac00c1032e695ffe2e0929eaffb11cc22685451bee4f2c7be57fbac12464abfcd27903c5024e04981bcacab03fcb2a57f78b82559abfac03f036d59163559644afe722dc4039594afe301a49d657efae5a1862bf6c28d1e515fae20794c0ac5301bcb14565facbe5e2abf4c5b90c3d5806ac987ab2c01130e35084c2afcf218c8748216afcb16f498255138be614bca8957e381aa37eabf0c19124155f7e2f485d70ac6115407384fcafbb466c91253698c121b2c9b457db8b7a12aabecc51b0dbd5f5e20a841916795f56333970707b55a7607f969c877f199c1df57d38b4e12440df57d1841e082c1ce57cf959e10648f08ab4ae47191cb9157cd8cae1b321d8c36707615f2e20c8cf921961a32be4c09f21d95f1e18d830eaf8b06440be920aaf87510c1768474af830d3420d932b07b60e34bdfd11d08795ef61b1906eaf7712ec08d57b98aea0d7abdbc197074606fc0dd805919155ed60c981f68b27040c2c957b38182046abd8cdeb024a3632bd7c8110f3e01da06cc47d01b1016e0ca805aac7358e477c4fa1856e3e82b21c6252c8558e679182b31bd5194e3299638972f06445cb57ad87fe3cf28f5c42123d55eae2dd93b8af53126422e5177a2ee1a42a23d09f2146429637290a4a61304ec0fb4fa59f4a511c9848ff49f4b3ebc7e882b11f495e9e08894c6a31b463496857a583a207dabd1c0f30c1242ca980c25d04a23e7283fcecf260241fabcdc27910d14b462fe92d0a22f18243658be686ab18fc879871706aa1c021d8c3b1222e0d2abc9c0290c8a11f42bc84512d4b5a94340561585b63b32a6ec3c706bd501e32782bf29b94de60c995689793040c9bc8770907b180c06996db115e1f1441e8bc903c1501629f87330dee221c51dc83f23e25c049994a39832e0e7a513c6052c2927de30196a693cb2f7c43049cd8a8e1862468d77f144e2344a0289cd2f2610744fb979b147227942fb81c5280e28eabd0d203263600f40c4579f8c4a19c4bcec7230e5d5b4eb6988aea80b2344a0291e113ed3b7e1378edea80b501443091f12efe289c3be91a914755016bcd940514715e6ebbf8781144d5e5e1399518af2322dc403979094372014bc848d194365e5c4e688d113c9532ea6581fcaa6f1cec0e684172a6d5e66b6588bb25b95e5ebbf8a270f0228e496e88bb2452501692b89e491a705c4a0248d191a227dc50d977f144e4b6c3c08a3891a35dfc51388d311a25e560c992658b824992acac1cb2b295e4ebbf877d144d5e4639a9594af1f1cd4864502f886e10ec81755138962544a95ad2b5085d5e36b33842ea7bb16149ee524f881e1ccc2fa924eaf17))) (q (ReplayFast.packedGroup 6 0xfc32e8e831b1651b4798837304d2069c53647d585561e643338491045a0114c2244a19e52090402a8f2d0c9a0004239802b1dee1aac155849109421e64bcd961504d63cdc7988d8b1e1e19b4c2586812f2637a443c8e83008a0c02250c02b1dee0154796864d000211cc24886ab055660c4791982f09422fa23c5c03722a912463c58383006e3a0a02ac02b1dee0aac33480551b1634846d2849080ab3c9c0158ef70556442c02a8f0f04d609bc248c4911e4501560158ef7009a0aac334823106c2442c120800108e6014c02a8e830052069c03d87970f1e3c941bb8f288f1f056cba4405580563bdc155866900a900060158ef70002444c7964055a2823ca2000c00100563bdc3c782791e6209ac787866d00aa190c12086ab1e52362c23e802d08960aac3c587991e6e1f54024984d0d0237a443c830190460c023c5c383070a3a0c79b878b22a91e3e000802b1dee1aac155910b1e5a19343c78f310cba5e6ca7f822d308a37a4024838509a23a0c79b878b22851e3e0158ef705561e3c024822907063ca23c7c0551b1600ac77b82ab22163cb423e802d0c9a00043558e830f1e61146f497250f16528c3ea8f368407014c336825504051f567418d8b1e4e06dc0d3837315111e2e1c28f370af21e2a3c7d10b1e5a193402295b304523cdc2bc91551e521e2e1bb8f25110a3c9a000c0551b1600ac77b86ab055660c4791982f008a3ca4000878f221608a47988f2d070611f41338e831e4e06dc0d38a7080030aac0158ef71e463ca40009141094319742484301805a5c8c262818900324602000c02b1dee1aacc18982f008a01546c58e83000259b4796400180520904155802b1dee1aacc18982f008a3ca4c198f370c9615e418088110f3e3c9c0d3888500023c9423e83771e6219745f444918dce3cc2180c029055600ac77b86ab306260bc0228f2930663cdc3259155228611f435d8f310cba08c4793836106ee069c0bd8f2480ab00ac77b86ab055600fc6908f310c860154c188f23305e3ca4248826d1e1e0c0472d849b82724f62248c2ab007e60cc79b9831305e3484798910b04523cb41b0837707063c947418f270df200dc2bc88850f16450c23b84c51e5e051cc1c405580563bdc1558d211e62190c01f86ab1d9a369413b86670cd23cdc7968035308a37a41bb838310b900d60a290ec80570aec15a8f23057e37a40158d8b028a00ec35582ab006a00e4c2d80f301da13ac79780550dca615a02ac27d09363eea01ac2bb056a3c8c15f8de90056362c0a2803b19aa1aacc2e82ab00aa3a0c07680351e6209f47dd9769094212440da85a6879710ec1ff40358d565a0401a82b500aa3a0c1c3985f06f23c941b082111e3a193c12f82190fb6225c35b950c80ab00d41b082111e3a0ad40158d8b057e37a415d8f230c9e1aac155816907961f543ee87e11052439cc2b825f00aa11cc15a802b1b16193c35586b90dca113c797849730b5015602a9158846b0044076405584e23c3c0a2803b01da02d472d8055046945660a2803b21db3eec07650e78c9e0ad415d8f23057e37a40158d8b04223c7401a836107961f74414814500761aac13e90e721da17048ac50ed856a00ac6c5864f04221aac239849b093e53dc79784cb089d439e01d82ab01525da4239849b01e253dc3b6c4c5089d0f2e0a2803b04325214120825f1e1e3cc402c90e7032e029425081ba868f1d743b693e2806b084478e86ab0c9e0ad415d8f23057e37a40158d8b21da00d40a2803b19aa6174b4082ab01e603b41a384f521661d6cc244347856a0afc6f482ab05763c8c0158d8b028a03cc01d80ed09761aacb4084fb0c12612201ad499028a00ec66a985d2d020844155803530be03cc07684c509d613bc00c90b329ee15e48a188851e4a0f2cc1a4035828a00eca4c836f006a3354c2e9681055603cc07684ef21661bec3ae84010e460ed41e586591e4a615c12f917d068d43b615d82b51e460afc6f4802b1b16051401d82ab308d00ae15a82bf1bd20aec791864f0d560844155802b21da53dc78e825d2cfe4f2c741804330ca3cbc23c94db308d61960218149308f3b14076567f84223c7412e86ab21da53dc01582b5057e37a415d8f230c9e5a0415583612cfe1f543ed87dd100220a4bb98f2f02926194227972308e63cc4c338e8300860e1cc2f9847075b0eb4212833eb0d310ec1a1586786c2450c79b865906f63c940ad97491e1e2e6e1398b9ab0cb0aacbbac4c501e5536e091813b0292396c797805129b65dca876c6ab056a6194bba90ed2932069c793585582920cfa876c6ab2d020ad415f8de930ca5dd4023802b00d2193cc3382190faa611c79b838721d9611e3fc81a3308e0de4792818302b20d2ac23c1a303095dd615a82bf1bd2011c015806905763c8c32786ab05566154741984730ce08643ee879d2eea01d2c33c36121da617c1b88f26a1db011cb3d8189030a06448765855856a0afc6f482bb1e46193cc2a836127956156023802b0556615410c586584ba3c9ac2ac7dd0f3a5dd403a98478246011c07993d909d6396c0958f2eaeeb014472d9179816a45e29e5c2111e3a09741b7967f0fba1e7441481a7006a0ad415f8de905763c8c32786ab0556611cc2f985530b6011c9e5800180f60004028812327b2396a9e5c2b5057e37a435582ab0c9e) (q (ReplayFast.packedGroup 6 0xac0278f07000200dc24882ab05623be415b8de5008645e472b8051000a03c4c348273060e3bd2078c043005a193409181491e0a11e4bb988110f3e01dc0d1818280ab081405880510f090016016864d0882081400c815901da04ec0a48e571e0a02c402880052ee5013e01b80350922000415b82b10556013c7a28df9008a01548a083830c5244c413580f12af60612078c1612b9e06041e095de80ab0aac02298331f263d8401680691d2606dc0d383730af201547aa8377151901562bc864d00a9013e01b802d0922193400082b705621aac155865d228203c4c178def1baa5e6c0d38361070a0ddc6ff8ded0af241940ad804e81e30aac32e9141005a193402294ff17d260cc13c836106ee3cec7428f4b1e72069c2bc805582b605ec027c6bb0f6500de01a849100020adc15882ab006e013c6c68d712a82366a027c2ab1a4200fc7a28df91ec260ccb0a81451f260e0c1bb8e93051e3d5201bc02b1b0e00ac01a8f070556000424882b11df20adc6f2827d028a61a201ac49100020adc158802b0556013c239847d08ee00d401b8ef91bca361c078804301da4f647dd8e57060e224a01bc049070600dc6f58d8d1e86051cc23403787060124b0a8d7101e2611a01ac04f08fa11cc00082b7056200ac01a8e7f1af637547428277007e051418040358056000401a804f092211dc23e82b71bca0aac1588ef901e22a2201ac04f08f611dc23e84910c9a000415b82b10d560aac01a8799006e15e402a8deb1b1a3d0c79d814706e660e42629143104e225c35b871280ab00dcb0a8d711b2244c40788be906e645d42dc88d1183604dca5394e8806f3d2cb0a8da0806b013c23e84730922000415b82b105560e1401b8f4b1b4200d46ff4037809e11f42398001056e0ac415580371b223cec6f7803584ee00fc01a40378af212441bb8361006e013c23b847d08e6193400082b700aa0ce46b88df71bda09dc0a588850152114c0d186bb20c90ce602280f1051e363c13b8301814a02a40ca920a851f15e401b864d05562214bba845281e305140a48d9880ab15e401b804f08ee11f43268001056e0ac43558deb1b1a3d0c79c8147110a60e42628452809f124400082b7056200ac15580f1009e3be46f58045226260cc1b083831e961c34742404f81e212440008301056e0aac19c8045226256cc116836107060ddc3129869051e19ec326844b088208140a2813b0292129c0db8435060e126c11f804f00aa36447af8e891e9a00b4bb9815b0009015602a8e991b42069c1348a7080ab1c346bd8e870df2015224dce810e1a3c8221ace670e1a395219cc3391be610d419d4339860a0c246f38dfd29be3742180c0f10cf612442258001056e00ac1558de50602126cbb78435067205140a48f1d1b0e3c14253826929c9126e262800100560aac24880f1056e37941808e570936048c0a28d87005a0144b9188110f3e01e41348efc89370aac24880f130d10c0609d986881e3000415b802b055603c4012802d0602224c24d8de51b0e05149ec83071cad126e1808893056e0ac413b830710b90c0615b82b11df23634136849b060e3c42078c49100020adc158802b055603c4310866d06023be46f58f11008a09b4c198f3b1b1a3d2c02a836106e60d9c74284a11e710c06078866d0c42124400082b700560aac449830104d63c546f3804530663c8402a836106e60d9c7408f13094305840c443018056000415882b7092203c4180866d1126014405886210482193410282ab1bca3c74250844f2ee613146748f048943110441088110f0a1e7c0ac807b0346069c73f804303020d841c380551e190c0633683010942379472b8ef51e1604ec02f94730a361b9478244a18cda0aac1358de70ff23962180c66d0c420aac77c8deb1cba126c7888209008a02d402f885d30663cec7a5805506c20dcc1b38be91d0a3ce43158161004503c612084910c9a000415b82b100560aac25080f11df237ac24d804510ba60cc7a597930d023a1443c8383060103c625087d50482193400082b705561b541358de71cb21a0402280b5027621e407888230ed91b5601584a10922000415b82ab1bca395c09d8a88894309043268001056e00ac1558307094221e443d88230f3a113c26286d51126014403c812319aa09ac0798de499ab03cc6f346d584820004158802b1df23c4436a826d0246545c6c644a184821282544c43b067d224e4498d8904d6361a449c27104ee3bd224dc2ab1df237ac72e803f09351f56120849100020adc158802b05560c1c18287d510ba1b9444982771bca3c040a28435067d224e72e8f492fb23d0a42ec2ab1b0e36346b88d790ff301148bc47d5894221e441186b92e45128632686808923193400082b100561aac1558eff308a3cf40228491048209dc13c826b1b263dbc78b802d08fa19b41838e5f016a04ec07884c52d4a5c8a248c6ab00563bfcc22804500020ac479e82ab045253fcad98f6f09223a2c7ba836105561284386c0370d6e44d2248c2b11e7a56cc7ba82ab008a53fc7b7822906c20df47a78491094311cc23e80351b25124637c82b11e7a193415580551b26051435b83430e1a10e44498f690ff253e202ac64d005a618441388970d6e1c32000cf2700aa3cb4326800108e600ac77b86ab055612843ea8f371e521244114822b0092) (ReplayFast.packedGroup 6 0x11d2505ca0913da282c0c981f703f203e4202945b108a22e43bd87750e66283253ec88b125603cc2dd861f0c0e1b4c3fc8a7d141227b4afc8f71151347841ff4a7d8e6611d441e8b51032607e41978405104d1fe650687f917ed24ae4e2892a94f30cbc7a14a718822224a503d1e1156d27160c9926e92574404303809b111624b44958b51138a2d4c86b83ad2bed27165ac8ab712bf18044aec5310d6a1ccc455d6db1476229244bd44f28a5173e5018a0901e60ffc50686d32bf2514c39a8d591c9222bc2e784b1098e282c2ad909c91274df4080851090bb504c572877b17de2174503832f084a1db42dd883d17d6181444b483d8d6a152c41e485d95ca1dec5f784250c0625744af876d29b22fac36986b51ee2100cbff96db169e5bf4452476d8f0211d43b68893140e0cbc42e8beb0c0a16e444bc61f10ab155c42a48938eda21749b18bea90bb1db43c084750ef62fbc35a885d11262d3c3f28bed0a620c7c3788887107e47c4999858d270d224e3b6877b17de29e43c0847524ba0714572485d8eda1dec5f786b5098a1b4c3c08475140e0cbcac8479981a61e623b6c78108ea1db442e86072ada44044e28885865e215242ec88b14f6290c30086d315061ad442e96db114a5bf452b87e5033e29f429887ba90bb290c53d80f32376271242ac6df067e3d22413d2730ee91db644585b70f0211d43b6956d0c3e440429680f30ef61b4c42a882710ba0cbc8e18bf1103a2d440cf91e10f762f5c40987c890bb180c23a86d3141257e47b896db07fe100c45296fd23d627b242ac6d308ea2b9c4eb832f15de1ad4ac8482781e611d45fb8aef141a034c1978799867e37aa3b6c7811116181c3cc876d08ea18744138bff02e62fdc2e9885510ba2fec2988e91008648d40c1485d88ca54cc9aa94b101ea548c0218e8490ab181c3cc84750eda222c30e882717ee1b4c2e885b710aa14c45fd93552e32548c19d84cf1bd521565ff817317ee1b4c7c48df71d2213447be943d0096189431381831f16057498286d8904f2fdc0798a0d0ff3152c966476d8f3211d444586070da617bc30e876d01e61fe435a91bb1f1237ecbbf84cd0b5e605c42788ab2db51fe623a86070bde2fcc5048173065e5d8c5a891e1067e5eb23b6c79908ea181c2f7888b0eda2fcc0b9976316a21f948f086df07fe3dca3b6c61d0f32222c30386d30d6a3dc47c483ff0a6211d444586d32e3247843b6841116a51e6644586070da611d45778ae70d6a1874ad689d70f322adc7c4853115d24d544a587d5863e0eac95347999116181c3698ae715de1ad430e95ad13ae1f943cc8ae88f670d0ca918dea8f3314c47c4479587ce5f0201bc795251100d601b80348f0b16d45ce40f181e24dac0db476d94fa2d4c0278bf88ebb17f49494471a27211c2389c85529491c3609197128603071407f83008dab183cbfb86bb8aee5182310d0df250507060e083e489eb09d4a8d42738bf609ca24dcf1b04be3bd2248c385294511ee91081ac886b0e9c74443cb8c620d7c1cf43b1807a4e3a1d6c09b24de5e1c0db819129210d1e91092a4867300b4b9143018642034caf7428f9fd6096c7f042738b5a15fa0bdd3011b6105662b18500825701cc97740f18096116201ac03515bd01ee0369188806f05c401b405582025c34af9404f8bfa5c4201bc173179900d60ba817115d500ae34b9356800b11b408e40018056000415b80371bca001478182b11df23bfc15580351e0a013c09d8e5708760c1c77a80550dca3c1a02ac2730675013e0158001056e00dc6f280051e06011c1588ef91dfe333c66682ab22f203cc07684f52166013c3ad83ca809f0f14bb74037800a000415b82b1055600dc0278f411bea3d7402298331f0a01547be814900f63a3c07883771ea210ec0ad8343048209dc1d881a71b2d03c67ae82ab008a60cc7c2814900f63a3c1b98ced19d658546cb81b7034e1ae435b8a8b152213bc3ad93e280f701141c1984680ab0aac1588f41056e37d4aa086e51efd013e01b8001056e0ac41558669009a442c8a0823104820d841bb804f1bd63cec7428f3900aa3d0c3728f4504f609bc6c68f11034e00a43c780530f2e01ec239966c80ab013427593aa809f0134155866904620ddc88582413066450415b8da500aa03c401a8d711bde37fc6ea804f1bd903c67af8f531f1a36640278e9080ab0aac88582790cd23694026823106ee0904c1991410dca3a4c7c98f551b363d84027c1a702b60ec201bc00500020ac435582ab308a3dac79e910b04f23dbc01a86e51ed900d60a484eb01e5001601b8069006a124400082b7056200ac155804f1df2379478e8f07000a39fc0db81a700aa3bd4139916f1cae03c4782814930d103c6028802d0c9a11e4bb9812b2f5d01560788e7f034e0adc6f282b11df200b4326844b0882014c12880551e0a11e4c31977280ab39fc0d38ccf199a0aac0a480551df6056478696f706e62a320acc65901e61bf426f84ef0e461d741a385ed00160f24886405584a2069c0ad836500aa1ff40ac40f19cfe069c15b8de505623be4016864d08820aac1b080f106f6196477d815b00aa1ff441097731e0a052407984c5089e11cc5cd8ef504a2056615583ac80ab015472b916f1dea0944ba440f188965bdc73f81a701e21adc55840f187de0a3454a4005806a))))) (q (q (q (ReplayFast.packedGroup 6 0x35647d88fa7055e382a70ec1031cc926ce59c932c93630dbc7a64997932e24942fe89b6934307340e588fc930312c4ab148f18c164cb440e88f10f0216e46c5893a91e3207447988f10ef61e044d081cd096223bc4c087cb15c5260639a9573133523c640e877b11e21e044c948f183ce182c1da85730042007430281d92ab5207640e89b311e60734b0d481d881626c44c088f3135e23dc2dc88dd11ea072c2b885fd103a2304923877b11e223e444bc4b10e6a225a40ec32f103a10ba4d9c9b11302237c7148944936326cc4d8894324aa42f26c7c40b303d26c620489b12199265e2fb85f1132d26ce4c089af11ea1cec20589b1249a4fc24d8c53b11e526be2e0860f0326562a4c0c981239e1f4c45e8409303d26064d889af124e265c205981f11761dec4c049af936626bc68792e9136d26be39d89ae936723f439d840b1286253492587bc8ff30e9c3fc49b19362250c687924f136d26c64d888fd1366343e2dc8d8a9367102c39a898124b126c639a89af929a1ef48f8840b0ee9265e0078021003a005cab84981a4521f144a690bd124925b60e29223258923ce4b688f31ca925063a18e1c923b16bc8e348f3935e343c4798d8f132e25b42dc8d8b12821044b99891c92db343c47989b10b6639644d9960f10c6466c72e896d135e399c4a091eb1cae2602733cd8f132e343c47989b1302a247272ece591366343c47989b10b66583c43190e9042e26ba72dc3a72cbd396668788f31b1e265c4d8891d24ae6054431886d1282466c9348e59130244648ef896c9cb3343c479894d135d395e4a6891c9cab1dec4d94d0f9a1e26c4714c60b2659343e2e0891d1b1e265c9968d8b1a1e25044b69557135d387630781d327f537f61f994249bf33a74751836506d23f226f9c419279937a630585b92b15363e3be8d8e9bcf107c8ed427b84f65d0a6c7c9af1b1e25b44d98781136216ac453891c9ba35a0477f4d8f9ba2250448e8d8f130226bc2fe8781274a26c26e8c60f1b1e26044d7891d001e18dc01086330db24cb420f88f3030605cc6cdc4151dcd363e1f38d8f0836323c9964d8f87ce24744d7800f004223cc0c18d8f0f0226c26c7c5af02e646f4381834d071d362e307819f2b15362620c92509b0f178c2ee85a69af344bc1d14d7181ce02440ab4d599ab20ae41598ff69ab338a41568e1c99db381c70c82b51c7d33a6b96861499ab0b6c2484c0181ae550a5ffd12724591e2e02483830451194e1b886528c8b191423e878a906f118c226883697f7495c0b893d297f3199cb834bf7859e0ddc1e3958c97e717d4ba293ea824f049c6b84bef816a51e4a3948398312001ca5f44d5907213525f6d60f0b0a497a5eed2d7257d2f5ea6a8ed497a33a2c0d38d92973b1df430e4b9b866e10f25acc60925012d4e0c986d696a31df423a4b4fa3c210545704aef8b824ee2541c53b24f929f618f8826835f16cc2168813102e206c8f8923d245243740d743018a960c0253cc4ab094e11548ab4a71848a40c238cc7193031283639d962a941755543de922492cb1dec30e47f9ad1e605c32896328a2f145c36f47c98e76209a36ac6df1f15187630e86d515061f245ac935d15dd1f263e487f892c7002411847c995de1b549738a828c3b187460046d597fe187460086d508ea42f443692690f911b5636a8b59032625944b1926494131aac9ca46d597fe187460086d5141a281eb8190bc8c43188495849ed8bee507242ac0d32562437c0ed47c98daa283442a831d0f922f7236acbff0daa1c0c0cb861d180227b443190e910ba50e24f6c61d217a300242ec16924151b5642e84750daa1e5420d819712575e841ac839e8dab2f7430e8c010daa2d6496d8aee8dab064c4b28963125604440fb85d70bd217ac36a492b8c3a300457785f710ba11d420e8bdd0326105439d8bfb0eea22ec91494cd24de2fba442d6fd23c92176577861d180217dc495886d24d2218c8cd8861100a22145e8885d17ba072c912840b0e765004bc5485d925621848f0885c925718744958c00910b1874600888510c224ae85e8bfe910b25944b197ff10bb2d642068aef023e47c43468591256521565778a0d063a47845ac80ff038a1034917484da49a42f23ccc53f14e1187630e8a0d0f32504a30ecaef282610a42dc924717ee150c36984730c3a21345fd87e50abe2d647c48bff089a3e1c373977c909b118c9e193a7109221142c887d311721a343ba8b590e761fe68f08bdc8f332bbc09185b9085215443fc832f084a21545068475065e2fdc0798798903b1db440947f9941a187c3028bf715de03cc966476da3e220fc29f96d68c3b1e0420784748b9f03e498c44298f0221743b684750852173c3d9877b0b76187440e895b2a45187644580f3141a1874ab6861f17f614b4538461d911618743fc47b381364c6a2e7c42908ea222c57385cf2202159c3038aef0da61ad47c497190a622ba22e7c9d711162b9c23a84110a96224c574855b067e29e2214c88b08522b9c50385cf0c0e0ffc4268aee8b9f11d449589d711162b9cab68ae90ef60cbca028aee885324ac4458885038610a450489ed0c02074c3bd85ce88532214495888b0852064c5a8883d0ef62d62214c47508525f24a91442981e611d4be484290f660d0ca9881d32f592216445892b14fa14b42ad8a0b110a) (ReplayFast.packedGroup 6 0x29fe2d8967094e30e0c024818088a700e422949b18ee2481428749af8a925d2a4d6c1c52c3d269e01d93d88e8b1d149db428f86f60f240b2910c84cb3f0c12a8f9a849f0aec15e8de4849b093412790d304ca098c6d9424f849a36bc7f082671fd5093614789a7049a093c6e149a7851e36e412a9030851f092c12982511b79090e14782432e5e092c1298fb2851f269c147825704be3f8a4d3cf9b1f3209947cf42438486092453849a58c1e17b42cf81f89343189cc27419d841a002400e80bf033907ee9cc81fa931741a47768365211126066e38d8506ca36fa4bfcf8909a23df24becddd1bc60d9c6ed41fb83f60744150497386d226c24b8c605111634724aec40f2da124fe2fb921f11eb206c914941c8f1302b4082878891e717049d148e1820e582a46cc7332c8d231620c93608f0f034409940fd82e646f2065c0cb11b203f447988fd11c21e1c3bd89488f0f2314305800f0042005c41e893f265a237c445818301461e1a470c6370c561dec4a4860312ba24fcaae88e111e9236646c80fd0c6e18cc4b886d90c164cb44cd88ef122a003c010817303063a5a4b8c78101f9236620880fd1bd20634479879912e21dec46c873326c125c6479841101fa37a40c696c30b721f3c3e98845117a1ddc3ba858d0e661724298877b248e26b2449c53f112507b60e281ec92d71ccc4a9c18f2f95251629f937c81fb03f4065894511e618dc00e8633002e5982463c0011e8d032e68780ca83d317fc4ae40cb819603f48f0898a81fb23cc0f480fd118e032c4a9852f1b1616f4b34897c92a707a407e88c711e614bc2f9892d2982101494580f9127b5cd4900492d8a5e17cc2c2858d0c2a4ea4999491181f24de2463c0cb23c225fa07ec1e901fa23cc29ac53b118d03f6479893f01fa24ec2978535128503f647988c101f923262de84a8918f041c20c948f0a2123062f98d068a6b4fc4430883f261e1634bf541e9919214d446881e9118a23cc0838a8283d307a429a84490ae655ac46c89af118216ccb07886321d247ac46388e7842e2342464c61111e614f44cb8619300221823c3c93d11fa25ac4a141e98a6a032c47988c9122225f43c388e7125a07a449b492d8b7a362a3c3c8f3019614d4464853d125a218441f811f13122f4c3b6927d126e101407c8786925b4fc44c449118c22032c47988c90a7a11cc2b680cb119223cc00e8017023651fc73e45358a6a032c4d988e711e6003c31b80210c6614ec496897d0ac624440c1898902e61b64775492d819614d448888f3019614d44d988e70bee5bb44308863131220fc8cd81732426516229ac6110a6a265c479853b2dd21862494c4192aa514d630891e1132e23cc007802111fa14d446f8943030605cc31b86330db23a5a29ac5c12a924c6c9dc893d00d224a42d88535299a219497888f98cfe466247bc53b2e6923d622284490aca181427e41e9831e040429e948f03d123c6431919b11c717dc94948e181d21b3a45fd1b30ea52076c16933c8c97500c4a6443f8e76102c41341af881606ba146c53b2cd105ae037816b0b7a263a0b5c445088e01a40379709131d032e065881d136605ac3be88f882d723cc47889b3051a23dc29e85b30c362184aaa80cb103a03f43be8123001e005c6c585bd0146254c4c040fd8efa2522065c81d12e223cc14688f70a7a238c4d9873b0246111421f801d002e17d49d288e1023222fc46f88fd134242d4a4d8863125a466c8e883f303c2464499e87531cbe3dac0b9816b0c9603f406548e191ee17d447989b3051a207429e88e3088a25cc46e949b2dda238443183f3233647448c8933d11ea15e47b5497391ee23cc146853d11e226cc40e8123001e005c6c5841f033e16f41cf80a312e6245c03789818ada36624b9c3450bea42d443088052835207647b89b3103a23bc2d9828d11e6266c2f8919f1cb224ea4b8c8f711e625be2f989808a8316ac2a0495391f201bc4d348f792a623c44d9828d1b1623dc4928123001e008400b85bd136e060c05189a512d705cc0378d7a92a723c414688f3128a24c6b1187d3117a1b8a471c8f3103a23c44d9828d12a6265c4b5853d1262238c5f988f4926300841da863b06be4e944b789691bce24c24b7cbf312dd25ae47b8971124a072c43587c1109e085c4db4953903a23c44a9899f0efa26fa4a9c8f311e226cc146853d12a625cc47c8997250e249a4a9c8f3051a14f44d9895311c623d42f888dd039605e472a495391e60a3429e88f1103a265c4a98969250e24524a9c53d088a25bc85a886321d2466c2d981231cba24240e581dd2d1e05cc53f80c912a61c0c4b583f726d1397629e90b510c247c4943953f2dde39742c892889cbb1c0c85a8865247a4f143c2890122ce245a4b7c00f0042007400b9571250e25ba72bceb91d5a0be47524df99bf23a741b3836b1d3d0a364d988f1103a23cc14688ef1cae24ec4cf8e599b1616f44c78535122a4bac4cd4e57936620741468e0b11dd39568ce93f09c17105c0e689570fa622f4c0f46e3882e607a146ce0b0c6618dc371801d11e6005c72a81211caa18dc1da801d05523cd4732828d020e472449683351e91395620a841f1ef5382e72a8e0b1189395647888d713662304714c4152f31382e4d986330c6e1b8c20a88c1001e008420f88c311a2060c0b98ee69ab3)) (q (ReplayFast.packedGroup 6 0x50a4a349659073a47cc6de839d113619d2517c43b285251a444d96590bce0e748f98dbd0ceb1e041cf87290e5606846d5823f007a19d4bae975b2b3228bc7828f5f06c63d4a3d0cd692eee443400587a09ad30124ae78629045d34fe39d982a9a2f0cc4c138d0d2fad344e8398fcb1a260dc41b7909322d23b6a689d0731f960d8c82d480f8396203a686d467033e07f495483cb225d33ce04681b699a3158c36584fe997b1b2c30496b89937040c9924c998326532c98f4839aeb220e264ac54b0d6a1362642c4b725e932062fa96a697e338347da8ff9056638b25f5c47107412f960c28e9307192eee15293e70546075c2f64b7fb06260ba53dcced056e0afc7d1494b8d8a140a3ecc7d9129640ac1b18fb692970dc41b38faa8fb340dc7d6836b20451e4e30187928f47438ca1747a186fe568a388c64d0066113a266c0bf02350b267a18d99025a37da097c0411e6100d62d39159099a169c09f8035025e012c0df8f92825f050c09f813b0bc21744280812f05be444c8858279095504be2e8813b02861784280916319a6131409f8123025e45bc1648fa9015e33cc66682b31fee192413090b085933ea40578c851902325c15980db0f4a1f64b12836106ea32447818c9a825f04fc6418fa90ba204ec0a185e10a02458c66980af098a048c67b87111e6211cc66880530286048c6778ccd0592091c09747119f52458c66980af098a00345f28cd100a633bc66682c919e6091c23f812f81b61e8c0974035899a169c0a1813b027e1c44006803519de133c67a8fa717ca33da10dc54714a500d62d384cd2bb200d410d82c9999a0acc15f8cd322c633d210dc21b19c633dc16493128e2355dc798421b824604fcaec8cd30286338c4a580af1906333467a80270c9e036c3d287a10f521f643f3888304365dac3888361076a45ca4a5c0af2bb25a0cb028fa7001a0094239916f17ca036c3d2879b19a232646898053048e01e201ac1430bca178419a80352d0619840038009116a148c9048120806b0cd419b8143027e57645bf894b006a320a4a5d5d919ea0afc6664035866a0cdcaec85d10286187c09f85e117ea252c29d854d17e22fac29196030956537c025920b197a1ca421d8a7b072600d25bfcc951a1a35a415f894b04ba34fa266c1430b4e133467749a38c4a345a266c5a722b204ec0a185e10ba213f409f84a50c3e268c6418ceb08f213346328c4518ce318c088888516fd268e2d391590276050c2f085d109fa04fc252861f066e0cd46418ceb08f213344d18bbb17d6319c631810b0a46441ca6f800119a233d412a8be519e5456609d8ca08e2b1c5438051578c1214028aac13b28e50d5e1ab8700a28f00046fd8f3305663c2289cc65d04f21a4289ac60909f925fe4bf8df685d3198c1749140a26317dcba781da89b3172c2e692ff09b144b60e593d0a21f072c3019609267943b677295cf28510ede1db8f4e80f705c41d4807aa1cf03a42804ff7a89a036a50dd6a9143622926d8cff71b61437611c83a291c7062c47150d782f205c455050d380124dca866c2090cd2444c98a863ea16b15345f9508982ea2c527dfc58d273a219247ac5f71f7d1ed62fb834b91ea48720adc15b005e1ed41a5507fa322472cbc74ff79fee3fba0dcd26d037141a60ba8a52a0cb1cbc0de827b1dc91f7e23987dea0634e443694ff784c23e727fac5772f713bde2ab84b727064c2a65fc73b081610b48eb93dd103532f665e8247197d359677b8d651ad13fae2cf839e9fc71dac9ab4fe1892e4daa6b3ccc91ade15e46b34fc98bc21744aec9113092a14027e1c20d0aea15cc34e86630c7d3ece8ba863e99cf16742cf859519cd3ec634b865f0ebe1b3a7d4c031005e32f27d3c59d0b2a5a0cb02804109553bde2668ef69f3f09b4a8f43858aea199c1c2912c9f3705cc54c4f9986fe1cba7c9c57703053e1e2bb967c9f0b199c3974f7f80825a0a7aac7dd1052450a5f2c66f0aea15cc32b8be49ea3012c0c14f378b2a1cba79ac0432e7d3c0e3b58f029e6317842e893bb08b13cb601d85730aee02d4b1d4f259986069c6484c899912069c65f45978b2a165a791c2ab0562386c8a08dd69e43410471382b71fe93c76b1e9547055e402270fd63d2065383670682b9057a0abc7d44e0d9c0238341568e1e9c030ac415d8e009a230ae415e8d109e370aac19f4f1386e25ef2788c1c50e6660aa787c5af274135962688d649e07197cb254ef7899e359a42bc5ad10ad3bd62df809f23a53bb6776854b0a8e28c2776ca2d0aa6319a28ec60d0b3a14742f64ee78bc2148a772d07f221e3a841b88ee49d4b31342268c5e9d471b6c8c291709d3f5ae42b7412f804e04bc03c4e9d8f061ca43b74e9382c2060a740d6ff0c3539f6c2196388f0f0ca43c34e67819611142de868f2265114623e84509cbb104490c4e598bfa4f3272ac0b52ea537a620490cc9bcf16d499b40fd8b5603f26b8c5631ae11f7e01c87de9bc716bcc0b47118c9e1c422a0c5f30a81341e2bb8d0688a7195422942d385a6451a329c25d0ca52fde6e18bf69bbb04e4af04ddb8b5e5a3a6e3c03f2e61370e1bb97289b7b55140654db9aab2032a1eec2dd2a810b5e16b83dc9b670baca544d85863a0c5423a4d1d8c125afa687c6092cc5210e198884297a714fc5e9407f8a6201fa683c59f2af9) (q (ReplayFast.packedGroup 6 0x3aa26c4c17107523b3a5e1cb4318e22f0a63bd35d16d931d654a91e118c929965588a6518e317dc6c44c6594ca314620c955310c25c543e8c5870b0a1f443464c3381c24ae25c3d61f0b9a27da593c4eb05ed2aae1f48e8a935703440ed49a9a5ca42ea2d4c9a918a216a4619840b237a31d439d8b272eaa072c95181df02d2480c9748aaa935331c45558c65170e26ac4d4979498e331945c38b27083e067c8de8c750b5230cc0e585b30e760e7c1a2877d18ee583c4308805283131968de8c750b5230cc96d8b268b5331942d488d1237a31d4baa85532e0618622d4c5a918cb47845c345a9a37a31d4baa96e90c26185c8ec861918ca16a4555852d0a76026c63881b72c061194b4947b591a2103c3da51c98b8a599a8ded1bd0f0231428e3c32f255d470e18f977c8d8317040cb8743069a0fbc38e83a1071e0e34397867102fe19749988355045a1b0414d876f0bae579a8ded1bb0ef631da0adc1cb2f1e180c99e919128424b2c0ad51bb8e6629f62078a7ca36742847e782bf1c8d36be1248daea33f542c704519d883e12b28bec39b08e134368f08d0ca2f3118c8b9c419020e4c9247cd2e3114914762da807311f10186030859d0bda1474bd944538c0a4d24bdd85ec8403080422950d7ad162a1a844d0d7211229227f2cddf1dc20adc7584dc5856e3712753cea71fc945c6baa86169f8b51ac25b915e99db3aec81b836d204529ee53d900919da0acc7e2514b9ffa524a822c5d707c53f6e82282ad202d3ef68a58fcc9f573ef47d582bb1e253ef61b183671fb53eae7028fab057a3ef2729ce5306da38d28afc007002203d28acc74307c5454e2e985d7018d452e80782ad2079450677f90e39e520ab479e50b1888e112429180caa1272b1c0838b2ea0b71d0cb4f4ffb81723fea153c0b9054d215ea15822c8bf317e442b5025801a007c0c19596868f07140c7834703b9404e00d95209fe310547f84bdd97ba0e3c11182390306066c1d0500ba08a393415790169e4340b475e83652049386e7908e1b20160abc724500ba026386e15e82b11c353ff600c800b01e93fee01d80f48e030dcc786463d8c7a008c1ae87009f47003400f81889ea73e8c7a94ff98026001c0c44fb9a0463ee415d90569fe310645b74fadafa25e9c06584ac9ea73d4c7d64fd5808601146fc44d78a86113426b4fa182e65bdc74282ad1d053d1e0008f331f423d1a799c0011e653e861568f08849f3e841278f09057237ea7d0cef92ce637aa706c03b134e3f525f8ce0d17e13e4e06181f69e3b0af47f84ead9d5a3abc805836d1ff93ab67568eb706ca4002756c37306ce3ab2710cffb1c420af48104ebf9e3a0abc15b8ebe9e3b37641588de092c70a8c150862712c5370e7c98dc30461387e78e8e1e9c2b105c0274e0382ca07625f8cbf11c060afc7d04e039c060ad470a4fa3aa9a3e8a7fbc00b02ca457a7d1cfa305623f125ebc2bb29aa56bc5eb4ff3857638d41b18e3e9d373a6c7f98ebb06d2408a7f9c36f06c63ae274dcfad29ae3a6a7e5c019001603b27dbd38501413b160048ec49f6b02e48c04d0586ce341268fc2bd1a3d3ea615e8fc49f4f0dd475d82ad1d5d3e4e313862926420a9a7c7c65d22813e263338be89ec300fc1144f53aa963fca7a7cf8f1f0211dc7c44f3188763d1a78ac031087938b63388d17aa3e4c6a24dcd1709363c5268bcd171ec209147834d178492094c77e43059eb6364c1348f6e842b05a444e403180620fcc10a8f291a2e10e419892112fae067c0fe83051ee6537c78b48738aa64fd485d48018bea4e1c37885910e4e1c9435886ad261a21cc1d747db8aa65cb485d4215855600c41b082cb07e637c41638eff042a1f6c4008f5b084a0eba6fbc6052c25345e01883f308723da25d2d0cb24352d06145830c8deb154c37a49fda1e2547a4f5c6df276a4ff2414c1cd1a7d1e863ef87a1249245a426947a18f421f7e7ad8f4f06c60d9c1b28f751dfe0efc7454031887200c233ac631229500c61988d17006219d48f08b3a8ceb0cc4018833513fa19d4566477fab261d4644386f08ceb3c443be8ba4889f557c8d440319a2e4784198843b00623da419a844f059637c433a841913d6034c55a46759ed210645a0444f866210ec7b48f291ee60c1478b94df0612397a018cd1708760cc4018924905ba0b7c163912b089e51ec9cb83e08c9f1d0c1d9c6092d5900c668b8675076a10ec19886fd0efa5b9c7b4803107665f3a018c43b00620cc43be8f691a2e0ed406481c30e0637dcbe786032ff5113e2f485d705ba58fa018cd17087600c416396df2fa900c621d8d170ea20f8416582cd1ed2131433a83b5066a0cc4be78359006237dc3bf8761145e3bfc2278cdf25021b7c7b2444f8e060aac1b78e8b10de454c65e87df1ed500c67ad8eff1be23dc41b794070062193c74587dd22a620a47b5844f08a616b4453475188763da43818d17076a0cc439887572f9e37dc7ad8eff06de0ecc301875101921f5e45787c503b50ece21d83311bee3bfc7ad8703055610943c08729145e17dc5fd8df11ede0ecc01886490ffe1f5c8584df788322d1a517c419168919d668b843b066249dc1ed82cd058e0b2ca3494290cea573451783df0bce1d5c28186650e4528be2f481d522a6140a33ac43b1a2e0cc419a83db058e0a6451783df0bd2) (ReplayFast.packedGroup 6 0x2f3203dc7810efa13142c1807b187e2ccc6f4841d172231fc3998f112352234445b91d113ee2ff41f49117866a42ee20d843ca073106c8f74de980f613142c18c3f23c213142c18aaf16662e440c7877d1b3731fc5e0c7332f952e361c782f302d2594a4c1c41f087901ee3c0807a87ef27dcb03875480f701ec26285831306065c1fb8bfd07e6480cbd0816107950fde03d819713060ed415592030efa10041bc83cb886e0e7a03dc4c50b06260c5c68aaf07e6061459983f707e6306c0b88c7f136e0ed444e8b91033e107c904946703fa461c1cf83a30bd60a3c8c183cb06be017c31e807b11a2525c6cd407b82e2180c0e5807b103a3a245e08371043e39fa6c4c8a513ed31966328f6893071e044c14a1b8396180c50d4c6588723cf24c1c4c50b06260c5c64bcd8c0627dc93c961e971b2ccc7c28bfc93071e044c1498788c6164e1908592930713142c1898713052d0e1909038930f2ccc4db89b524064c6c3be8169007a31fc451889d1721260e262858313061e0419a873b155e2ccc21e841f12a62e424c1c78111a21cec26285831666072c93d841f30562e4239cc1cd3055160e2d4873905422d0c52889830e762e3458a840b25ba22ec45e91f1245249a42c188d1127e2d4c57d92c715b1160e2a9898729d22cb42c18c9a971b260c5a18a511243247c490979496872d0c4d488d096872d0ca1d8b149687260c0cf873b123e248420f94c72f4e12b40fc80f9165a5f7c20a853b30522c7a4c1cac5039a105c2c388d113062c5490395551bd22cd4409853b2cee2d0a2c3d55510c253a42c385852519260e3be898296872cb4b328aea9307543c59a42a18e7216a44c18b43171a0a84994493f8c1e5c3c99697fe85433624632893f076a064c8fd82a10c1e1704b87932d2ffe2d4c901956707f62f340b087de98cb319449fc93f11a136269948d8920cb11d47c2c73b082a5fcc96e4edf8b821cbc0de84f50745362697285f70c2627b46248d8911a12fb65f6919b100e474420a815a97db218c45b841517d92f361da83fb2fda2f326c4c6cb01d259942b1915718ae12bcab14c6981a20c949224b8d8b521ce44c18b4318d22e3496d8b55087f0c9c21f4c69971a31a446881cb0bee480c0b481df2336205490f4c698c221e0c632d70f0b8203a40cb86090d965994b6e8c650ac633448ab85e10bb612e498a8499276131962fb8c690c32218c8cd9225187305a49014b8da5b62de25a1c5a90e72260c5a188d1170317dc2a992e50c312d0e3be85c1168646ac479803d2e1e2e025a1c73b0b821ecc9dc931b24065bd4034816925b62d0a5c0cd8b23392d0e0e585f717262e045a185b10c2619fc2a6886310ca466c8e892f103c61d4c8cc80c90d562e342ac84fe985b026cab04c1d844e36aa558c1cb2c3d260e39c898325ce50ec55049838e724b9c400d2dd18ca105445b819f083e201c1cf83452f1e1df4558473990021ce44c149878aa61eac43088872de6507458f85ef26dd260e584898316122f748e18b14930747845624739983a261c4c185f7100216a46c48b6d1872309c616861910c221b443391f124d2223418f840f0eee2574b3b87750de61bc439287270e72190c89f4c399b123b6c5b64c2d8aa6153429d88d1185a2e7c61c4edb93122614bca4d898bee3622767c107268d362620c955310c218643098553185a1ecc4684c1d983a31446c44ea981d6567a6c4cd891be717dc18f840f256936268f08b788c9f0fc432748c78ece231a63ac65d1f0927962e0919b23a22792360c6c107de33949964c1d97ba20025f3c0d12fdd2f7620d892b832e47a449549e583be464c0b4870320c920062d488011612307458a8a510b662f7459a960f10da49a44f291eb23be2bea4f2ca5116122f744f28b3497bb307448f892117ba2bec8f08a51162a16cc562818f082248e463a4bdd8e8618241a683ef0e3a2f9c88b8d0f071a1b145ee4c75ae2e2c5260ed1e10efa2cd452889e5958a23de2d989e52c1d200663a880111ee3072640c3a71d9d30766138bfba4ae2d7e43692691287103c8ea48f7a3c231d440088f7128660549278b9292874d745bc48f78b52478430488f7069a1c641f7871d204a2f9c32792cf071a1b142028bdd2592250c86248f78bee2fec47b83a7302a2d7a5fdc5f7244e23de6098df316f1200663a85a90efa2fec6208c1d190216ccb078867111a21b43d8886111ee234440080f90aa60c849c4936721de21cc33d8c2d187201a4b6448018b66583c43091f1107e0d842128321270e20042a9858d27e630e2400c5b32c1e219c446886525e221848f88733130e260c86d9701185a153c03784850cfe200247bd7a7298e30e407c88f6990330743be8bfb188231d460385b32c1e218c8cd8c7790d6070c9044c1d97f631dc63a4bfba3c21df463a8bfb1787106cbe8834d073a0f9c1ed93bd23d206341a6925710ca48f443191d10b664d745c989430e6627dc5aa829b053236ac113838d071648540b4804b007a08e433881ad2eba2f0c0398b8097f731d43be841b05ff0bfc1f48bfb183a31c45af4bfba4ae218c8e8919b0bee05c49ae92bb17265a9c5aa42ff830a495c43091f105fe30748d48b5e85ff495c43191d10bee05c46c48bc326ba2e4c3998bfb0ea6320476d870316aa3b9417f83311d790bfe17f86e71dbe)))) (q (q (ReplayFast.packedGroup 6 0x158cb78526da24e1b3a932c2a1155d493e2cd81f6a3cb479430f524d8b221e126c3cd870719492e5f583a2a44f10148f44d9b87da366a3d1c0d30f453e8e0c985c103764e8c7d1808d0312008434a5221857e37c290ed0bd242721b49348b5e928f064c30788a918f6251c0114b5f881e48723d1c7a303b5282e1d5929c8d834c0c07e409381261dec360406180c24c623e4c11126f11b062fe86c1244e0c7c20792131416470c5b046958326183c2e095670d2a073ca1846c18d8216ac2fe92208d83024c5af92270d823fc418f87c923862dba76fc1971dbd1b06b8786c0a44f489c5af52498a965292913c19310ba49225afc5fd244e024c9258b5f07de1d0c38e831f069a0e3c1c68049030607540cd95e707424474b728f48a4672fac1d05227a496489c5058a8e96bf48cc5af90bca46750ec54b521f81d24da28ccc82d2331463633990f69def05fc77b50f5832a02040df50e596ce11345b44ef787f2089c1c942078c1248ca049c093040e46ec77b943b143e4a44924894916e13bdea1d924b153107e60cf81f8942b1cbc13a8e2c929305a48d54947a3e6016a3b6d7a500451d160e2829fa31a5952049d1bb012647849298a0b16c5024e1039807249a46ec50a832f084a024c1a085b90c16065c1a683a119ae2faa049ca1523d616e430585fd053e0714208876d07da065cb87932d069a024c1d09535047208dc38f9215229e57d214fc1670b7225244a38197069a103c04983a1047208dc3a28023229e189c14f90f507da29f42e6876c98d3181477b476d98d225923a8c53f0eda1d4250ad0e514162852872d1eb24a627ea6cdc21d2a6a361e960838a986f161445b938697d7169c8789788941705e492448158bfa20524a6c5b9144d1f5e06887d713ed205644790e51bb51fe60bc921e840f17f46c38207300e53648dd81972f56480c98d877324de05a4034924f141630dc5d6921b18611dce30587e50d2b064c2e0893f24065e844e2857702c22faa103cd872376081ca1d8a98840f46ec6cd81cb129a102c39d9411111e1ef43e0919b088620148f8884f102a0eec1dc82070d2a1be42d785fd0ee610b439387f89b3705cc6c39807237616e42fe8d9b2ec62dc26cdc7e5187a491c36f91cf1b3630da92cc7752bd622da928c5652c2d361ec0385b923c246ec926819729b25eac0df920324de24ac0348169080a493c18f981a8cef453c0cb834d02ce0e84011951f053219dc6c383e2a49f2e2c5a3921b1709493692991e1237629a4925c17324930c7c2078a7d2cba10ba922d42d0afd48e633f86eea46b08e4140522f8ace3e2a913c5ab24430c7c207978ca43f1c2c3c9521b8cfe50da438c5ad10e10e468cd88070721486636494eea42716acbc6409382fe024a767c5371d9d481e3028f938aae4c2a7bace8b1ed615e47ba46e18dc253b47c944df89be13bc2f64391a3a20e42902d0f1225d48060b497f0a3e717940fb51e58bae07da8efc3f10675476e0bc9464834b1e142a881a4a3ab4be413951cf987a30c4c088c369f7f04449934edb8cfe1bca219c3a7086534a639684708a3b14dc28e4745a42a1d147d94c7b915204540114391af1e0e448c84921896214c430081cb25ba1cec63d450f8206143a3e3c1cb03c114ce19085328a1b14fc08186f10a1a04cc3558d2885ff47c44ae406180c2169a03dc7c700f62b1449082fe8d5312f4354407b8efa01ea636c6b50efd01ee03d8bdd05fd01ee03d88d10f8e2c243c08587166501ee17f87c71612170403d85a9166a17fc3c087b326364ee45998b1f18da01a456c85b12b0e51c433f8fbe99e722e444696a2993316fc04d96028f8f0bfc5ee87c69377520417749b9ac220552479c6b90c3922fe0bf8cf291474cb464c47c78f8e22fc76d82fe8f8f1df48e788bf00f60bfc2d488d10a96034c8d588f302d200f43e389bb1372228a3e3c1cb0c021ad43e381e2a39f0bfc45f841f2f4e5f440658c9898ff5c0c95848bf8efa01ec2d4860118fe2db46208733117d31fe03d85a90c021cec63f8b930d6a23e43a94c7f80f616a43c08c7ea3971cec30088bea37b1d4c5efcbdf114931fe96d873b0c0231fc45fd1a90d6a22fa636c5470a8631b23bfc3210efd460e9c987bc91b3071446c4e81800e60326f4c4190601366e2b385311f1531ee45b88b90f222114af14c77807e0bb217fc78105fd301e1f9913e97fb1cec4a942ff8efa0bfc599807b0b5229442d98b350d6a151c3998e80935f034c4d74ba9ab3215aa17fc77d05fd29962d4830381a60c844d742ff8606478417f8a6517512f660648dfc9787179c2f483de85ff0c0c20d8ba905fe2ea45e1830297532abc5c8818f1b350c0e1818b3314a216cc5848b3300f616a4400d2e529110c0e3be8801152a2ff492b8863233601ec6208303175231dc6034ba98b521ccc54a925710c64744a248bd907e621b43d885b30c0244fc4688c7b0a92505c35a81690e9a1c0c1c9821d1bd22ea2181c80118822a545fe925710ce22342d9807b0b522db4964818f26b2151c35a83029003460c4008bfca3074b9c5fec77d18fe30fc0e58aaf00f616a4a2988a5115e047c41f87c5250623445fe8ae3172137a61968de8a27f0cd44c14de980da5292181c3030de131ee2e685470d6a3a025fed7a7298e31ec07c9550979b2014aca45838e66) (q (ReplayFast.packedGroup 6 0x53647888ee396862342663c1c512892f4e01b8aa515421c2c5ef92d2972322bc0b491fc969b0eb42524b438e1660149684945928a2d345e98591108a22e49c342718b4606fa055c0ab0efa02ac01b827112d31dec60a48ab8bfa15c487487911bc612bc9f24271806e09c4055877b02e211d40d1818518ba3a2c2fe83f113c921ae42789ff00e62882427c06f00da2eba3dbd2df250502ae13880ab0f021edc5b08c1f083e067c1cf834523c2302420a87c320fd205620f8d0c8f8705cc03d47b781561e043db861d172a107c3e1980f147a478462187a1066210545a147c3883e067c1cf834507d2310c0e5873b082a2e441dc47b784e21edc05547b987d242ea3dbc7330f47247403d40ab84e21e0c01b80ab16ba2df4399891d16f10ec62c89386815716e401b84750f46305c3018733015628443f292471822303c29886b5115502ae01b8c170c0602ac30c8c0e8157048c01b8c170b72068c0cf8185182605cc40a87030762459c5d0832d00da02ac29f8c1121924c12055c5611dba331c7428d8101560b8c7db43b1806e305c6098173034606140cf86050246259c4b485b90c163034037855107620ff40e9931901f21edc6088557022a360466380a3270a1b243e347b78aa21ccc87789b10f6e49323d1c5b9006e11d40d18171030a1ee462f87a314561f949238c5b18aa14c4a2b8c4d0ace1b7c77547a3806e11d43dc8c5f02e221ac62a80d30f46076c62687c10f86213c3d78ddb0e06459c5dc832d00da4922435c03708ea1ee40d1818502e216e451380370c0a067c2dc860b18b614fc77185611dba331c4358eea9dc700dc09181a31f3d1ee60d1818502e21ccc48e87b911a21f948f083fd0dbe3b8a3dcc733123a180c7d9888b0f7143261a08cc090d70ff498a81d321ed1ee6399891d006e1814091819f1332266c0d1818502e23124037855107620ff498c87b918ae155c08a8d81198e028c43586c927091ee623187b89f6718642d44f9f989a01bc1d88d4ba3c20ff21d8cd9307623a2a61bc415154d21ae2dc860b03a61f1a3dcc55102e230dc2c887850f6e1ee441f919b10d6142261bc733273e1dc42e5932f116d0d6e2d788a684e309c43be82710ef610742e0803708ea30544ce8b7b133e064c62e86950bfa05e41ad89e5a4f630a21adc60f006e267c4ce874303a60fc498c842125c20f841d196fb06b60a6414d805f023635745578beb234a3eca20ec0370efa2a8a138c03704e211d420e8a8111462d5a20ec271006e504a138c271083a30dc0cb89e511462e545b78ff10c061ccc2e0931b25ba22dc40391d12192464c1a2870309eb0e8427a872e9147107cbe8860f1145279601b8c2907fa00dc6308c150396180c0cb89e5113d30de01b8aa3152e2acc5338415033e107c1cf83452f1e2e46403889f916e4b7220ec89f0f0610745b08b9517221e4e0bc870b114e1e4c61b489fa3c2299a138c89f250e352c3c0803704e22d726a5c781032e16ec305803707fa09c45b28b7d084610546a5839f068a0e8c689880f17d609bc981427187fa065c2dd860b006e4cb4b87931b24061a54bd0803d1d8a15dc0b083a12466325409482711f3e03bcbab97c2a50f00dc9438781150d4a1e44f8781006e2a4c55281cb0c06105496e88b72336201c8e8978f2596464a44fc03723c2227c3c08b5c913f1e048f0803716fa1ccc8f0803716f21fe645387f9113d49ee96e97dd116d499621c902ca4ab4c5caa8525381a62ec286cc21d07f243626cdc34d1b35471606581111b7946560be834f268145c61c888b68e7b0aac15682af1dfe47146f842958e7a0a541dd50f38e6627da161c0d70d720b0a86ccbe52d110556b16815492874acc8ca89429f6b12dc557938a8b2714fc2c94fa3a16251da4a5c609129533460748cd09c030af470044518c8e114279cc14328bd1e3e1b2878e9be70b547da4d6986fa35a2388c4d10e21269e09c89a69bc717f46f14b1580f62c52066c02701991c1e22087068e1b13143864cbf8b7e5f4a64ac6312f3d30fe31297a892e315944b843ad888a0eb25cbc2752ef1168e2d18b96935b0f9cb9b478f84a21e3a238c603135904a6305888b144e11c2093d41f2f6204a40934bfb820257ba03ec07d27852e4e1d381aa955f1834b4a4aad8a7a24f228cc5190b4d06e60c991fb03712a5617c8f1690d7172c4354409881207aa546c5472e9e58c2539c11121b1203e301880e936b0d9c79c4093813a46b201bc9b50ef6024c01b925323762e4a4dac037012626d24dbc33b190d26d66f992531721188646886210541131e2d893de806f00dc3bd809323c2131a4c4c67b130d1ed623590fe806f00dc04991e10f6a2ab24c2c4050ee901860e9860f00c124fe03683ab03611f1e940969521e518660698c9527a100de049803723c21dec26345818dbe3dca263d1bb2876310201bc093006d0bfe17f8860806f47845fd8037098e1604205873b054213142fb8cbf1f462a341d292552a2645c42d88a728b0326144c486951529131e4db89b50d2a2aba01bcbfb23c224fc54a9265155e072c39d840b098a180495187c724aa45c430c85810b0a131c01b4bfb97f630fa93cc3a723af475c21685910b0a4ada61fd1e1155b50ec61f4aa7a8fa1dd2496c92d2fd529ce5568a7326aa2a9a82cc52501951b0e3619058a4e7) (ReplayFast.packedGroup 6 0x344e2078d129dc70c8418f89dc9dc35114635854318e53a362a18a349c93272454d807114dd389e71380ff020e2892713c9f302062dda705c0ff020e278a204c1cd08112db68728b6c9bcb2c2c5638e0b14a50ea61d48b609b131044689c4151601331e2ff96da990f2dd435a8b7c9837105c2088c2a98132f3c23a4bd38822105c6114a05940a259435c8b2a940b1adc50246a78d4e4512479cbd311e631e25facb370d6a2ca25e9c6b70d6a2fd25c8c6290c6a1b3a509c0370c02180c62a4a0d8fca4e6a46cc03718be16a446c8b78915705cc2fe919b2ca622aa4fbc09b0ace5902420c7e526c6316c62a84b10a622102490c7e5006e16a44908c5693cb30944dec531147520ae7e5964c899304a41d041e382e615c40e5860328a62294457882b0f8a214c0f184c91bc526de01b912d16e921063c88841116e5c0428448d5806e2d9450b8c2b198e30923dfc8d5015600dc3df4969855643543b786a51f4920560008f708e1b0ae477f43cb9ee2488477f4131a76a4542055c213026202ac1e588d5183e1ccc3018c1b02e627dc3eb88af14261f143868037182a205401b89831829235610988d50261205619b881487971e0446a81a3006e25a40c28c1302e64d8c1e54969806e235460b87331422304c0b987d691ab05c40d181851d150f2e1558bcf1419084e01b821307961efe3be89688e1b1efc5b043cb81560aac20091e1042604c41e58c1f12d62d821e5c2ab0f02100a109c2130efa02ac1558401042604c40d1878100f6061420d91e102e20d6c746841917290a7e399891c84970af46f74213826202ac109817105560fec01b91e107962dea109c2ab0ef6100a0f2c2b91f5104c6055829f026223547c28c08826304c40f2829f01560aac46a870d0b8226dc45181970efa4c6c90193b9011a3d847f8973f1a2610e41098bab14362f12109c21311ae3f0412589bc937f3d841148049036d26f668984391f5d26de0f288d501560aac3be84008497092c7ce48d583ca2f7446a48d7990e2faa46ac1e5053e02ac8f08a670efa160c55947f98e661adc8de413183ca1df438681e5053e02ac2e087f9147a23545ca8197026123564de89bf24cd1fe605585830e1a17040f2829f0ff2235446b926713f11fe638681e5053e02ac068873317ba480c0b488a30c062dbc0e597f913ed1c3614f81e50e1a1df4559470d853e2a3c0f287330ff201ea0f2c29f015600dc5518c15136e314c38689e516f600dc62e8179038a2f4c0f249e5806e267c4ce86948e1b02ac14f8037136e314c06b82ab145203cc6f884030ece1ae438649b7853e00dc0558aa313ca0aac2e08037032e4ee498d92032f422edc7b0857702c226dc91949e5853e00dc4f28b7b038a305462e92d117221ef2098c0d12b260c5407f87ab0f7a04c4b0c81da93cb362414f8037133e267455180ab0d2a00dc60a8c5d145203440bc85fd0c120aac1948de513ca183c3a1833f1a46389ca4e8ebc9bcb47841fd4d898f060a7e3c0829e99ff29644538a688e8b0d8c711429f81561d143bd829e968737946ff914706d60f1c6f6429f855600dc201829f0da62f3c67f8b43181e035c7248ffd2f412d0e155840316865eac98d92032f4241ec7b081611fa20d8c8304cff806e2a1c0c290891dc12d0e155803719fd0a7e01b829f29b21e4e55285838e6627dc49488a4853f071401b829f14223b8c515429f838a00dc14f8583182d0a7e0e280370b060a7c62f477382c2524a3a2c0ab16861dec01b874516ba2df43c98b788e8b1dcc1558403006e1d1467fc0f3083a1b4c7248bcf8d6e1ae462a47458556100c0c985b90c0a289c30f852d179e034498d8e0d0e892f3e01b8a2b144a1ccc3dd8d8896870aac01b8a8715420614844877b154a100c45385ad1536222c35b8a0d8da63b8220ec03708391d1636f8e4a883b034406b8a22842b3f4c72582b3202902ae3a2841d015608543c0841928aa1f4c45e877d2352307a20ec0ab083a08523a2c0ab042a1d1401b841d18291d1601b841d12d61dec60b441d82e20f2e0c784192f9617148c7421581561d147cf8215179e2a041e58bdb082e1df4506861c8797065c20d83a30b82480c98d81690efa18741e592d30e0628521e5c603038a47fa10acf9f0e8a02ac5a1841d03ce3fc43be81970b8207141e5821518861cec901931b007a33e4b9f88b71176201c8d183b908260d1451e83a1066a4ee45f58cff178908561e58fb3042a480a7d9c7330c06065c2e081c524064c6c0b4803d1e2246a4b9f8a1d116e0cd49dc919b23a22eac0f1875319fe032435592331ad20bda1e5c1971f66480c8b483ca9f67065c2e0872f086e3ecc1d1827526353ece0cb85c10e5e10dc71683a2883b02ac3a28b43151e107454b8fb315652d0e0558b431f3d3ece20b8a0c9687106c1f48b429f3f1d14055803718ba30540e292d117a724a43de4b91806e564c5144a0d913a555450688a506da4b4a3a2c77b0e8924c6613893118ad2d0e20c8f688e8b02ac3c087448b2719ec2c94745806e1d145438c13032e2d0c50894d92f5649bc607920326362e84606816917212d0e01b8f11182d1d1601b8bd3032e2d0c62f81790e8a28aca6c97ab24de315498d8bb9189a2e46034921a8e8b00dc3a28c5e968707147cf87330c062d0c2d486b50ea62e449014f9f838a))) (q (ReplayFast.packedGroup 6 0x2a744a28a27153d20ae19480d11d0a20ac6f548ed8e7630da474cbff26ca49b2455d09513e51e265bc8417184d04a68fe87810f124c6c524812915e61dec58c888f8e66247458a4841a3c22af23c4c1290b1718441094347a5063152094d1fd02521e043bd8b19068e4c6c3c48b7d26c61f9462a8c5b096214c44208c2b0e761fe42c4c5890b164e7a420d36307da302450647f9a6c6284c0e5873b10811e265528c5f031e07142fe817324464a921a3c12923fa1e043bd8b1914561204552834716fa08041f68c2b18be072c2fe8173111e4624381806d00de2ee48b38c4c868f2a9458c834707da1b8e6158e1518bd0d1e5528b1908ea03441a38c5e890316e49eb42c3867e3a12094c78105864d8c0944177a9b2048c3018605098a1d2c1ff8a9301d255544528aa12db605dc3558f93153d07b61f6858308e905de47688e90e960ffc54982ab113a105caaa86e302ee05b43de88bb2842468c3c481ec825316e43fc82c30c0a47f409483f791165fa4513852d2636272454d8a9f0e660fdc23a83ed1526072c240894514b912060cf87bb114a4b4c38189890e5d04a63fc82c323fa04a4445896b0901164e0378945188d12064f991e316e504a63fc82c30e9604a4100d1eb07fd04a630297e923fa0fb439982ab0a5a16e4513888b0c061814262819f0252285c5108a25039616d423187bb105a229428e92d32db627fc38186ab043a1cbc36f867b25ba3f1c24088b711560802094c19f0b72289c445860b1b22337c037884f0252169c623821d050a11842c947f985864d8c3fc4bdf97c22c023fcd1fd0e6627745ef8a491b8a2af458a85fb1dae0fb43fc84749daf1ce45804bdfa3fa277444591e3161d0b0e16191fd0f022f7c76b931b15393b5e5ef8cc7038a1ccc91088a523e239d4b2384749ceb0fb473a931b152539d639984170ee9331e4fb8b1097bf063c4fb8bc116212f4e5e9804f0b5127de5ef922085870b0c8fe87810b72331c6a38a5d16ea48840db88af16f205a40bf8853285e27dc5b94d479b8a1f9454e81e9153d331e3c091fd2512180c4db8b750c3227ca4dbc6031b8a2a7430c89c885871d2c8fe8781136e26f46638b75190e1ccc91088a5115a47c43f881e316ca0fb423a86d301ae38fc18b877520660b0c09d83091ce9078e5ba873303c62de2506c3ed0da62832663c7e50b72182c8f0819f0dbe279461185a9082a05cc8408d471dae0e1c1bc92330742459c8be49e58e661f9430186b50ea6229466389e4912f15c444b4cc783c624824decabd16221f9435a8cc70e662c4c4de88a4936f1e048fe928925260fb49488b65136e27ca949c74b08ea1b4c07986b7083a38fa948d1eb251b4a3461192dd116e466c8c881730b514a3639986030d6a18643a988f9142d4a263c08abd1622488445291f123d64b74580528786f20e7a93dc455302507ae35b83272cee07ac2e395e8a4cf49244f0524d8da603ccbf148e791ce27628fed1bb23f9492690d88b712b931ee0cf957f18f607da922c53f0ea9488635a8cc6a4371ad48e88cc6a3ff14fc98851fd8ef600dc8c7d1c31592478401b916da8762c3284dc77b14a9425620b8a169dc317fc2d44db58bf649126b9cdb51ae537162dd93a29b6b37146da4b5fab26204c5af4db78a8e288a172c4f105c911e623c8db69cd31a5c8b64da99cde0acc7344d759b5235d2228c02d08a1372e8c78922827304e4baf4db7a136372c23e909498c7318c7704da99b6e0acc6d451bd807e08ba8c7c03713394166223844920b13f3e34e8fcf10bd451600894148547106c15150119a12348c15c8ca89f9f1d0c5dd4e439bbe390c2bc8e4c9c8f3f3c72382b3202144f6c288df080cb09bc32e806484b309647d78dbb04c240fa72fce5f1b253c967fc93ce80cb19c4a8c80651e4908d60038234a26f0aac152511581720b44a0750fb80de364a87bc2dd281d4286239856e9cbf37c40928e5ea13b00fcad15097855603b203cc05300f109467098e3904a235d2123d3e70dbe46149898246a0f308ac11486272855403e2de91129133175444c4fe98baa4e5a7e8d089150d3f062eb93c89e4b018c8bb4eed8cba44da6e7cdb71b9e0adc6ba4d399e4a34e2350c66f0dbe1b6c9da86a126da44da123c6730a4909162a88eec82f709140bd8fe8848b091412393011f8109166d482451b8137260038fd088f311e484b847f1b9111e623b84791b993fbe7f790a081b3036484e4db19b623f3c6d482691f8136c66d8825d04be37326d8d07904c23702124c2491b613fbe7e782b5202109267f7824904aa36a27f7cfcf1b9a091c7f74fcda13a3f3415f8e4481b3403c15a8fcc815b02b409280d8a1df113448b50e58d4643ecacd82a8814f004400480a6a193183cc114d619b560e82661c4d11539099e022804d0a05046608c8267227901e6013807880b7029405485c100b5099e02e811884b735846a685791985096612c8da904ce3f3a12cc25b04b2373222dc47308b50b3634b82cd10be2eec3a193b50d9d42ee351906185964ffa7dbc0571f6d0b960a482e501e53ff624a9114945b154c5164fd18c4a08fa7e5c66305be36927dbc141014928b62a38a2c9f67052c2b740d98c86134406c4a2d8a9a28b24eac9d5148201bc5694fa9864227ca7cfc41916e53e766298c5d089a312a7b0c2ab0685) (q (ReplayFast.packedGroup 6 0x1e0452e91eb02021e0402a8a5d0c061d2c54983ff039604a43f29363153e2a7444b892082531e044e48a930b7203cc305819f174a1cbc20a92dd064222dc8cd880723a20e448c8815b05b608744aa80a880ab470c3bd81010f02015427a838715e6223c524405582521e0407983ed02ee2834663806908ea1adc2dc924708ea27741948055249a2c4202ac605144e5fa4589852d00a905de09481010f020714079806902ee2a940c78c5f0b5e1d740b9847a82ef1e040f6412982021e040948a4917be2832094c781020204a43c08101068e05dc0d28aa5153a472c54941a594261b8c0f38bd3034a48820bbc78107fe040407481770dc62a920bbc5b90aca079c080878101e6180c0bb8733034a4b4c3a987030d5613fca68872e868f194c49889c8825304a450685b9123904a60e2812303ce16e41a389450b262a7c513812882031dec1bc878107fa132407980690202026404d94d9006e114c57f8b2b0ff22b745918411074a0cac2a1867f0856205c9788b352c6e16b42434453a9b200dc8f08453156a2afc56086b50656150c33f921b2bf5114ea6c841108a6157cbf485ef249200dc57b8ad50b520e94195870b08564a3c8c944538e6600dc22981e924422be456b88b1074a0cac94d4453806e2bdc56a83a525ed04061bc878107fa132408084530f761fe601b91e115911eee8f0803724922b02229c03716be499c4f443c5a3762b22080c7810c0a0de41fe84c9006e16ec0798069144e187c29683c523762b244f4810116610f162dd8a2701e6182c0c981d312c24de436f83c500ae046c22980092e7e482a080c32f020204d43d5840d23fd13263bd83790f020ff430884f50992084c5889221114a47c48d4884089931e041bc84f507fa478426444f58c221efc58c44c986f21e041c38abd0e6618142dd8a271116187c58984c9161d0e1e30887be86f30de42dd80f3234e065c1a68387142a0e821bcc5bb01e61eec8d5819306f20e1c27a47bb8f0216ec4c491a68f6f264401b89188f272de401b8ac48f1300dc55d4653942e00dc4ed461993e600dc4e945b596e600dc55f4589944200dc4ef44c98a5a45e2238c8f92d5110768d38197250d04a65498aa5083a2972079d1fd02521e04079877b16324d8c58889f713790e0e61984fe869305cc46c42e38c1605cc6f181df03b6112c0e180c909fa13fc2f088e8834b071445288af023e1f14a2a81df02e61e22094c1a50f0203cc09491fd0c221dec2dc87bf248e0b8c1da83ed08ea1b4c5e795b107060de41c385b9248e11d45e786d30c221efc1b08f571e1236747cb86f90692194a171c0f30b72491c3bd81a50f0247f41ff82e30fca11c46158c5518b61fe439d84b10a621622238c0f30f0206943bd83ff05c616e49238a1323fa279461185a9039605cc93192dc85c71dec2dc924723fa078c37181c50ef616e49238a130e662f4c35a8753114a22bc08f87c526b607840ef80f9019205a40a682e32b69078e5be81e316c906963c080f323fa1dec0d28dc526c6351c5524177952605dc20ed555153a0fde4529220834b18443df877b0f0247f40d283ed08ea4c6c3c98a5c834b03cc2dc92470c221efc3bd878123fa0ffc98d8a5d154a2a7491088a523e239d2079d1fd0f0211c40f380f3034a1dec58c92891a95069607991fd0f0211c46e28a490ef62c640d28201911e2bca0d2c0f30f0247f43bd81a513ba0fb458c81a98e6616e430297e91116289c2968b0f1626118c6898c9a834b1e04238877b151103ce2388781025247f4308877b0f7e37140d28a2b139206a451186b52442229445791f10f8a03cc1f692dd142d03ce23a80f30da610746bb81a703b506a68fe8781034a18443df84710ef608041f68a170252067c30286110f7e37144e48a2b0b725fa44458a27035214b45108a250e5e1eec2da84630cf620b43de9648834b18443df81a523d611c20d2c78108e21dec1fb85b923fa069461586030c32308c4458a2711aa30820d2c1cb0f0211c43bd83f723fa069426487b718a913262dc877b23fa13223e0d3f71bc513264458a2711aa31320d2c78108e20fdc8fe928d025247f4302819f0c221efc2dc97e91116289c29681a90e5e19ec0d241a98e060dec40e84c9034e320a0d2c1a502e606a40d38c4918ae1eec8cc41a5a3221ef43e087bb25e248f40d28c4687ef37143bd91fd154a0fdc4db4ba58e0623e496943f78c0a18443df85b907ed20ae7c28a9288e31e048fe8471105628363bd8b18905747f43c08471157a277498d8a490b17063c5d291a888e3162c3c091fd08e2277455e877b0b722c6448e83ed08ea283444388a5248a20aa506d59313b924765808d892aaa224c452882b962648845138b1088e31e048fe8471141a11c43c0891d23fa1dec2dc8b7d068e0fb423a882b18bd0d1e0e28c1b1856224caaa8c5b0f7a289c1a3482b834605cc19f882a88e31e0448e91fd08e225ac4f949319c2a2342238c6030f0224748fe84710c3216e45ba888b144e2dcc46ac06f0dbe367a418c67f10621472238c91d0f0247f446a83ed08ea460c23848d5923a1e048fe85938b721d2c41e8bd31116289c46a81c50b26063c49885af02e611ec8c84be1838a2d92506c77b145526260cb9502923b1dec3c091fd123a1204552491d8f0247f42dc8603090229744e48619038a) (ReplayFast.packedGroup 6 0x6941f783371e790fbe15581a51306478420f8fad298e5e9c0cf81fb000e45541d1912f03c3590cc2241a583c2231c02a81a507ea2c5c1fc8aed07de10fc5854101882a0402463c05503c20fd40d283ef006e30a41fc9064902716ac2d98a5088a716fc22941a583c2069418f803707de103c2178813103647c491490bd25ba2c22457c103061906960d28b1503c206941fa83ef112e2c0242ec0011ef106960d285f703c20fd41fc847507de21745b281c5115e2a3461148af834a07841fa83ef16ca07142fb88c7184e42f4431919b115d231e26281a503c20fd41f78b650bee223c549485d83c20fd41fc8475034a072c42e92db16ea1e4c2a38c0090bb1314150818b10ba072c2fb88af9872077a42ec1e1034a0fd41fc847507ce164e96d8a5c834b07840d283ef07ea217461385ab032617dc1fc84750b26194c068855306521854431886d23361ec40ed9201026d164e0f083f507de164a42ec85d0396225c310485d83c20fd40d289c5106e072c0c985f70c2e218c8cd885d03bd0c56474854d184106960f083f5034a0fe41f78475067e22bc3298329062a542c46341a58bee06942d8861710ce2234431919b03c21c741fa83f908ea0fbc4578a93062e1534ac486f3184619ec3978c270b321d747df85cb0b9a531461241a583c20fd41fc847507de23542de81e10e3a0fd41fc847507de22bc5499257062e219c44681a511d314ec2a38c25173e308a457c8af07cf1cec1f348d59f0a30823ddd4890f7522be7c28a4889eb104427a48518e765652423d35d15311f6e7cd8b0c8edb064cbe2876c8f8b249401b899e8dc731c452d459392ee25ecbff43f3832638349c081b687cf495c5e6886086ef16ac46a41e180aa07841bb83f318860f9c37143f386ee01540f083f3287631821f9c05503c20ddc59b83f31f0a187220ecb7b006e2b1a1bbc851083a0fcc1f3837703c201542c98a9716162f6c5b790f3038a22bc3e2875d00f50dde02a878311460ddc0f087db00aa46ec58b47db80aa07841bb80370fb647ac61447db83c20ddc02a80371546227c0e5803700aa466c3ae8c5c86ef0f9c0f080550b262a5c585805507ce0fcc1bb8bda8b270fcc0f080550b262a0457687c32815164e96e88b723a25aa42fd807a89eb204c72e811f23e2171c2e291ae877b5ba485e41e190a210740f0437ba74a2b220f0c84703c20fcc30e83e706f62c345b88a990bee47640e28863233658c4447437b86f62b24bc2859286f717dc0e592db14d2495c431919b0f86077a0f0c84707e618741f381e1161a2a641bbc41f033e0e7c1bb837b250e0fcc1f3843b03fa4e6427a41e18e76107c0cf839f06ee0dec1a29287108e0fcc30e83e7087648240fe81c301f24e6473e8f4701921b4c27b807b11d25bdc2f890bd10c2218c402919b077a07841568a550fb627a246ac17310a5211e20e88d500aa1e0c2fa83e707e623c45238ae10b66211a478c7330bea23c447c925710c6474491090f3111e2d2a47cca75102e01ea478d209038601ec40b90bd11e229d220ec5c100aa107421b878291d3107c0738fac91b316cc3e1885291ab2144458c07b112f4b9485e488f838a4764431919b0eba0a82429d7472c1d214602a87828f772a743dd8a9a908f1adcb6996da908317c41a5421b84362932264c9f109922dc241bc5ab2a21205e2f886b7108e42f23fcd1bf2b911f5e039854d0cfe29aa359c6b701ae151c35947bb93da18544e4853b173e2a7a38bc71726fd1b8e6308037166d132630184c88b27015459b90bd00f513d67a38e7d00f6117c7d044d5862e3cc2264c9ed10c6466c8e88b8688f70cfc6ec4453832e05fc04a81bc87ff21442e584d4862b034418a43ed87da27540388a4a862b0c546f543ed834601b44ea43c58e661cec5864391806e05cc7e84379839a2c021a4cb31006e316a1a3cb7d006e2b220d4c82d105e20fc87481a90a110b8e33f8a40840319fc6c141ed96ea2dcc5bb8b79106e2df20f1d2dd152506a62e1857e82ef17ec7704129a39e3102080c73b077503ce5a48a57053e2d5202ac77b02ee04a402a810101e646ec01b909b15921f949b18b31165606a48f08b0c835314c401b840b0e76363c51d88b9102621149e18b23013a2b741d5929882ef078c3bd8129006e03cc0348177035227a457f83a724e2205c91e81ab02ea2cd20f1c77b025201540f191eb006e0f120f1c129006e45b40d4d1bb025106969a586f282ef0404094803723762952094c78102522834308821302520154080878102ee1dec0d291eb185506963c0877b18be072c0d28aa482ef1dec5be412980aa04043c08129149206a40bb820083534d8c4de417782521e0402a8abd23d604a402a8781251206a44ee41298c22084c02a8781025205dc1f681e30e9611d430191eb21e622bc3e2885303da2dd406b834903b507b68f585b90c0a15941718b7883c71e040bb83ed08ea04a402a91eb13e61ccc3eb817316f105de0bb81290e9601543c0936303c6279461185a90396069696e92610eb905de0948781251a04040798177111602a20bbc7810b72040407981770ca6222c5138c252e761b7c70e41778f021d2c1ff821d0b721ccc08080f302ee067c4458a272e7607f420291710ee905de4458a27228a538c2118e27082a39820adc5af02e606b2094c0550202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc5118609250215dc0bc85ab1196064c2fb931908420e8c07c9487046642f4437802510c2218c43387030fe647c48cd90e9111a193c2be829108e91f5e1f389bb127a1f5c01b81e3144a234441c8a230a5e173c93e4839806e078c4688a1102f2023c30480618e86170498c806110721b7c66549bb811e015c0f186950ca524f602b81e3011e00dc38391eb142d21ce0818aac8e0f17048e2929e82db05b4b2d4621834a3aa213ed6b72d79021e2a98db680af1f5c02b83b50396078c01b80870c4205e485e870710c1015e3eb80568317083c104838c827326ec17b40878bee077c0c5862080af023c0f18193006e0f9c38e80572f925e1c2e08193037e482c01e97c5034a183c996970f0e5e251c1a0876d2a3204e426683a106fa5f0a02bc71d0b82064c0df920b007a5f140d2860f265a5c3c397894700ae021c13e93310eda51cc26697c280af00f43078c8b00b6015c8f9482b8c26153433f8b988faf023c34ac60f265a1a521f3c1e326510c56296815483c7228c047c08f062a478401b81e30fae23d41f38a170aa6495c431919b10c247c40cf81710bee06147488e972fb220aa0f1c08f062a00dc4e489ed10c247c48f081e28faf0c5401b83e7150e495c43091e10e0f47c43eb43158efa0c52185c06d065a21ca148c31703b64aec1858771056e0a4439386f10a9a1c1a18ad1e106290d6e2a98ad4862b24f42a98a85062a495c433888d06b60c849c4867b00f623d492b819f02e221b43d88863233621848f885f701fa1c0c39785bd186254f407c882a86b72a141ad831495ab4d2c9c44a85927a0f9c18a807b150a26a46054a8581fa1c0c0b9855324ae219c4468865247a21848f8837727124e1c33d85910e5e1e142de8c04927b0c5492b886123e2023c1f3893d11ea287c1adc35b00f524f696e8a0e862b478418a807b0b5624f4453877d153124f618a87bb82f217dc0c59224862b0f9c18a8a850efa2fb45484315833e107c1f38a850bee16ac30b8861100a1cec0e5839f068a50620ffc4af2269023e8f083e7011e1eec92b886123e200dc3eb803711ea0c540b8819f24ae218c8cd886123e220fc2fb81ff184a0444415c1df2576070c99f877483ff067c2fb893d01f25b5c20292ad03fd1f5e96e8c028f7700dc04785f70f762a4c98c80f902221f5c54f408f8efa0f9c41583350c1e107c0cf97a72412260c1cf85e52552231c686828f043e023c8b3897b9a520a22415c3e707dd1f5e29d893c87df107c8f08401087a0cdc68643e7a3d62b5438e83e707de069401b819f2afe2df45498c2724ae03f40b9886310ca219c87492f1247a22346f1844b0fae2e9cb44916721b2010c61093692782308a3ebc97b0e3a0c6c3eb8c210b7a1cbc33d86890d061bcc97d891910552e0632d97a896fb4b9c1f787bb8bee00dc96e88bb24521eec2d58aa096ab16f49a547bb8c261eea504d1c5119d20ae2a38c2287cf47ac5aa803707de11d441583ef034a2b5438e916724ae219c446886321d2466c01b83e71842309c18b854d02e6378cac48b7d0de2076c2258c230baa179c504482b87de20aa5aacb5522322b525bed5890de24a546114b5587de00dc23a882b067606941f38ba706363cf2415c03710552b561f79328958b0d441cf4a8da16e529c53a4a6b8e0629aa544c21d0bee5ac4b6d87030d560e4cb468dfc94eb1524a5243bba336201c8e883ba94d70d141c74a3b8e0605a41c948af864222ba50cc5ad25a923a615e88e8942b01547b84225834a0892122c1230489084e0d2821283430684b3c4a13886e4992506c1a52ba9280e2de927293ef069481249e59f8a08d24eac1a517351e4e03d8792938b069490849bd834a53724dbc1a5191d0e3e0d2838e872706941c9438d834a0e321c5c1a5071510060d284008807069420143fb834a0fea1fec1a507f91c5639f8714933f06947814991834a3cd24c4c1a52c29261e0d2959692ab069467247c78c1a1f1a286c3210a1901860cf8060928b1114866493186223eaa490c0191fed24760d28d1c9233069468748f9834a579a03ec53100f91d1e0d28d868d2b5c3c34a44d98b8e13620e0c747038123c61b88fa691d33c8c70048d9898a5ff231ec551130d18ee31d863c918f107c7d647a186c21e8221fc1a5044e0e4c02182ec87df1df41f7831107f306944c143bb8e6606940e5978f23265b6c1dd83450e061aac1458b8c87df0fbc1fc861d23d6301c21f925707ea2184436886723e21ec444692dd143e154c9c486f10cf61aac39785bd186201bc33f813717b22eb221fca99170227421fcc3f907de069420f91eb087e495c1fa8867111a231c46c88e9043a448c8b3839326ea54ec33d86f30aa6153450c48e980f605cc92b8865247a21848f885b3083e067c1d193870b224a940d6819f083e06944c181fd0062537c8b788d584d23e42463d25710ce2234432923d10c247c496e8a030aa64e249c3867b0b221f0c397878517a910fe20f91eb087e107c0cf83a30c1e06944c1920903fa0cc401885e5060b48148b785bd01520c1221fca75082a3cfa1fcc1a5083e3eb4a6397a7033e260c6038b9b000e050c36f83a3047e5464b21944687df0c5c1f743f58e0603f403d43ef883e067c03d85ab03fa03e490481c305564dec1f788e307ea17dc068855319d10fd67c289c687df) (ReplayFast.packedGroup 6 0x2d8a035c07b0b5617dc067861710c247c403587330eea1014495411f90e62e3a079c06b2072033e032807b0b56015c2fb861710c2047c06780f31816104c5b140f381e6033c03d85ab00d6041461c8852819f03cc0674113887203f60cb85c114720e8c90191691c5a1cba06bc5f72dd2185a067c0cf00ae2dc403d85ab0bee4b9430b40cf80d6019403d85ab0bee185c431919b01ae21848f8805727de1ccc03d85ab0bee185c43091f1130a01ec2d585f70c2e218c8e880cf02d25b6476f406b80f60194503806a81e701ec503806480d701ac02b806500f616ac2fb861710c6466c079818514b205cc4d58aab169103ce2fb807b0b56185c43190e907cd01ae03d805700d62d8c52c837716b501ae035807b00ca16ac2fb861710c6466c06b8861100a03cc067c06500f621bc2fb85ab0c2e218c874857d0ca2219c44691d12336015c42a81df03b6072c0678b7112661c14b6d8a890aa64e243568b3d0cfe19f45f140f380ae044c5a540d78246015c2fb8ab1099101ae03d85ab0bee185c43091f100ae05cc96e8a5a80cb01ec1de806180f6019402b806113de16ac453816c80c301ec1de877d00c201ec0328091030a16ac02b8cff01fa1c0c035977716c501ae07e85ab0bee185c43190e91bc61944220817310ca48f48e8886123e2015c01b91db0e0a24bc47181c9038e4e1c2c88727254a06b4016806b0d5a5b6a030c07b00ca018404883e90b5617dc30b8867111a219491e886321d2466c43091f100ae33fc0b988e31bc64aec0ed85cb089603240798b630c3a531418b80d7171e2e2c3b8855909fe164435581ad24861bc4377806908fe2d1c8d68b8481e7205c07943f582fe085c0db43e7834a0d3420d932b138a5efc3a3435b81f22a0a148c34d0e8e106c4e28d9b135a0074a974217807e00f41c9416d8efa27ea032c065077a01ea032c06500c1059e38e818a82533a4c1c9406b90761e343ff806b075d01960d2807b0b56015c2fb834d08365f441ed91e923de1df430b886321d247443a38065025229a2032c41b069a3fac4db932b277a0194360412991be43cc52b82991839044e02b864b10a2295a082c05716b6476c5b8408f86e239fa030c0611162023c03d85ab0efa01ec0488a0f114e287a047c8b100c201ec0828057217a21849ae808e820b015c85e886321d2296c5ad82170efa2dc2059c4652b362d32048c5c121ea4ee4b8797a124060064005802102c2358464a823e80c301ec02b8061116202441de89f081231df4be288bf034a170487a85ab077a015c2fb893516e224dc39980230122218443191f123a243cc5a58335130a10f2048c6150c2614ec5b3959b16d501863be8060811f24a452d406180f6015c44b8061108e2dc2030c07b020a018444b8113011e0fd49ae8057217a218c87489f7011e378c225817310ca48f430685ab126e02cc2628b6d0b7a1194acd91670aba604c04884a300d2021401186830d1206b42bb818d22ed02ce02b90bd10c643a40478de308961ccc8e885f716d2156407490c709fd023e02b86e280c301ec2d5805700c242f4431886721d2223404780b3098a14bc4608b7115321f6c0e283f51bc6438409484d116aa1bb2030c07b0b5615c40e5806101661cec88d410580ae04144e3935d13e1041602b810513a227ec20b92c8820b015c1bb92d9138502ce03d80570bee225c14881670e660aac85e886323a2466c43091f10bee14ec54194c5270e02cc2e5844309661c9c392835b11c6015c4728a5b020a216c3d3816d29d64a8401980da86b71c249b8429180ae17dc089816796e2223c54c411380f6015c85e886323a221848f890f323522d2a047c057217a21848f8806116d646a461e4061a17a218402b806106ee55545314061aaaa2e3a02bc0570522018404785cf14c9023e148808f00ae0c842e789ae811f078c030803700ae023c08983e702ce446460781790fe5044e030829100ae17dc43981e3006e313c0698549024618442b586df1ca23a04a39931880c3059c02b81d3011e0f9c3a1860912820184b87811280c317dc1488873098a0a841f386090246015c0f1808f006e4464030817918210c0e0bc89aa82cf015c0b3931884fb05e49e0416783c60a4402b808f04fa15ec07c83030bee00dc41b86170c225c6c1ad81230ade1b541f38867111a059c53287c90e06170456a47c9806e4d0c2a08179181d059e0e9874307e254a438e81671dee521a36ac6330c6e1b6c8584303806e0c0c622457b806e078c148827d00ae0f9c36a84c5054220dc98c874303a618249408577096e165c4a085f70c2e218c874808f0326078c07c835b0c9e1b2c1f88703268615ec225952902d2140ca43803b03791b56308971a86b717dc01b84751b0a2f9a13ec29103c6048c01b827d0c2215b436a429180ae078c047803706b61f24466829086b7015c0f1808f006e0a444ca899912222a0a02bc05703c600dc61389bb011e015c0f18037217a218c43390e9111a1f5c601817928721c0c2e0835a8faf26ec85e808f07ce154c433888d0b821c7456a4291927a0f9c0f1808f006e26ec3eb87c914122344508817905221fce2e08193263210841d1811510de1c0c8b395190e5d044e23286090aaa436c9408115022615dc011809524f50a460bc808f0f92078c2c493c10e86074c04787c903c6)) (q (ReplayFast.packedGroup 6 0x39a4b7282ee86ef017c1d8803106621ee40678c4306ee28f21d8c78100be0ec458689e9166e188c59b88a300f6541456446218f02017c310857b166d188631083b100be033c4f48b0d0c4726a452a46218762017c1d780cf161a27a445186e2887f281c03d43af8f7e2cda13acaff00ca307a0f1c6a70551077e10e8331072603eca578be52c9a10fcadc8dfc80bf1e0402f416da22613ec17593ba823f2f0c0b683da8227111c22284a28117022cad5405f80be0ec4067803106621c14089819f083e55fc86e857b034a0874562811f2a7601a403d81df0e061cac38f81e3221e362c31f862101921a7417641e38e06180c54b87330f86188c6ed85912811077ea9d9167042e210a08fc331043a069406783a30c061a3c3948275072605a433e8a1d185e2a5c19081e282271c1402f83b1019e00c47f8857b043a044c08f83af0f86077a382c05f0762033c01888a31fe215ec10e8113075e05a4506838b0e060d14407411382262872356c0650f7d19f639a86212c8a4642311c703236201ea310c735039608740d283311bfa0bbc064828b221e508438187bd071a2014ae143afa0fe20741a287030719078e0378dba81f70e4c0b0838c80bf00c419883b10c42107c0cf97d121ba19f402f892516160c8420a92dd208e22e433a888d073e1bdc89183a3165208cc3ed80f9033221d40f1835e80bf19f401883b10c42154c451803104820aac212832100be2184432886d10ce47c4978923d0f62223496e938727121bdc378890f1216291c2c885850b1a1c9c39286ad0d62188c3fe88770d024d9c03796291bce1e1407d848315960eba33ec031076218844f389db25ba22ec91488a32d8a2702310c6210cfa2b1c58587330e7119f62a996ab10c247c4ac987d68c43274c4f387c90bea46a44e088bb12b648a430989de87630ec401843b991ce27021d8c3310f710ea697293f0860b29ac99e41e3a43218820adc5bd2629044e7888b6e80bf154cb55403182b61b040ad81a500be00c43dc811314822b745678acd0e6a1e8a0adc05f00621ee421e841f02b61e040678bc514023c445a2415b8f020ee2030c18f02b61f3202fc78100be044c030860f083e067c90481e303fa1794109867d060a0e8a030c05f00c2033c1098ff1063631921bbcb95039634fa0efcf1114cd047e50e89cf13f21cd44a940618226017c3dc831100c20ea40ef806d06ee2e542fb830b151a047c07c8b8b1056436c5c2437788360dda0efcab314d2077c43089ec8753044c02f80610f72180c1d8806d0e0a01b420d8377019e0ea4b8e4705883647a43ca807b031a1c0c3e191b086ef106407f8d9506ee39821d8c6030f720c441f48f1114ce154c4398a631056297c41e8f6d0aaa29820add23d02b501863d08061147a4d744fd40618f421ccc4a9806113f1017e3c083b10f761c1420f819f241207f42f280f907461c2402f830b166d017e20f819f074608cc0fe80f9241217a48c3805f16160cb43edc415252e4b7202fc06d0b6617d430b886d0f62017ca6f80f9063644bc08d813508d650d2384c60f13d2279c2fa831b17d616f441589de8e0b162c3ed87050e111f6e563882916151c1603685b32c1e1c1443045498a922bc2382d1f10e0a1f5e96e8aba8b17276c4e989e92a1e279a1d8c7bb23c21f2403683b1166e1c1456443b1a3c20ec42c58ac6876347842d985f52c1e218c87483b107ce01ea1d8c5b32c1e21b43d8886123e217d42a987d715720ec49e247d78aa601b49f647c993a627a447b89e68f77044c52a8a530bea1eec5298a550bea291c9d28a3f083e067c90485e50c1e0e8c26485bd17d51eee52989c10836478451f8873099231fc20c8a4f0aa629342aa8f768f43273c4e88c7113851e3620a8c648cfb084c21e4113822600c43c088a324061ee40b483b9019e2f145a2889d17550ee656d8add159e543c55a41138f02044a08ed551303a5f1a089c11d17ba033c3df831b0225047698d80691146065c08e83e9063619f41dc89e90e132b242c38b0c87730c6c0d283b90e0a2ae455d855317e601ea382c55330410ee60d289db13a610544ec8735039a4b7481788b7100e47441dc83672d610476451819706362f7408e867d96163fc44f38b37158e1cd40e692dd01fe22dc45c88070fea0c3c119962f074104764518bdd0636480c98d803d032e170408e8113aa02044c66b9203263600f40cb85c117d648cc02d8cbf06fa090a08ed73f0cfa04744f486e38b0e2b2208ec67d023a4b742a988b71172474444696b12dd64e2208ec7350bea0c6c4e9841513b207348d4882b116e277c40391d1260a0ee4b58811d1c160d9c73946c1819e084a33ec7a115e119462cc85a5037d192e5ca80cf159115f63758f6e8af7033c3df4549a74a2ae2297c5250a4e11ac8c244c9949612ce18d882a88ff2e8c5368acd26ba2cea221c4e9164d110663b95be86ef5da4aee4303ad964d7a0efd59313a1076e29d855313c507266ee814720b256120e3c5b3031e48fc8ec416d89f6509c27e41059df60d9477e40f3857a40f2067c77d00c901ae5cc861680cb01ec035955700f617dc03581790b56019430b886323b6466c181861d10ce223443787030f760d8402b81050aa60fa41909389083619ec39785bd170a20ac78a406b80ca01ec2d585f701e6185c02b806b2e06) (q (ReplayFast.packedGroup 6 0x413a185d0ab0dd242ba181c6eb21590a4602b87be83fb106455e41e18472571a047c08f1d1105b61b58efc80cb1df40a980650062033c2008b0d03c205b452a81fd052226a44f44291866e260a0fec06502a618443c241e18c2205b40a980650f0a067c20f80cf00f60784bd394c706b62cc20f0c0cf14aa2b744f4830b01f207f20b6c07b0be201940a980cf161a228c1bd41538efa01948f08bdd019e05b2060c0011e9d024620c8c6480cb0304018874b00ca054c03d80912f4e531c1ad8ae88123030419a80c10e96019401891e1156e024481c830281234784018874b00ca030455b815300ca00c404883028183030420f819f02a61d2c01891e10802531c0fd829107f2275409d83a303c210fa148c74b0062054c1f780c18e960a4407e80650bea0302148c41b00f616ac2fa8031217a218c8748441069a2714995829122221d1a07ec74b02a62f740188401032e01ec2d585c10dae482c98d816901fa10e41f3872f0e0636d21f3cd21075e0ee6b2186571859054e1dc874b00ca00c40a991e115c2275c03d855307510ee63a5806500f60ee424290bd10ce22341f3443fa25e07f21dcc74b02a6228c03d806500624dec85e886310ce43a444683b907cf154c3aa41538e960194018815313ae10fc55b41538e9617d4241807b0b56110485e886321d20f9c0a944858ff2276a241c07b217a219c446886323a211043a580650bea18442e090390b161adc19486f50cf61ccc890872e888301ec3a58065217a218443191d10e9e24a455c43e98e66205a19ac0310bea0cd21ddce0922fe3e921d7d19f1f490cd60678ae1274a2ada18ac5b30b62292a181cd25148500c63be8030851f1d7c1c640a783ae0a648ac4031851e029c1098303051e00c405383e900aa3792147c3150063029c0d28031066a183c20f88c7033e4824bd397d128ce461c954800f073e17941478d0d28ea459c10f897a862b029c1f4830302a7033c0a94303814e069418140a7814e44fc01841cd86363b6a0bbc1c514ee51520b6cac91a4a29520aac9292cd5054e06085f502d9030606085b30c2e21848f887250fad030652393a5147d029e0e680c1014e00c419a873902a608740bb80e9295e05520a9c739039a03040bb8031066a10f439c81cd018210143c080e909b615240678031066a1e0420280e902a6540403d84410f0907360608185014d0726005802102c235820b6cb0d039a29520aac6c305ed030601883350e72030406787810f7e22fcbe2950100f617040538169087a10149dc970f27ae4cb43d9806902da192c6378bc5063619fca1b965118f231f49df855902a905b603485fd02d205b40e485ad062a20bc45b925f075e1634226854309050ebe8d48b88862b17f487483bb285e30d20e4cc67185e472c5c1416da1ea008c0e481972772540425d8315220605046b4816d0ba248ca18ac1550ab20c543998775116e22e41dd884516de3b3c61d43158dbe2e0c5df8c6b06365e02060c7390b8200c419a8781087a0c0cbe280c116162cdc39a8923124a2b1c01888bf080a0cd49dc87b315b61dd4590831b117219fc446870b0de64efc18a40c1860601ec39c85c1014e00c42f883c5277203043d98add09662c8a060c031117e5f14a80807b0b8243d419a843d080a1e049dc970f032e4f5c99687b300d2072401183af0a5a055488193bf1ad248cc0608c630ba24eea1d7d501265a065cb8785c1277216ac2f890f502d24fc4459886110c621942c6880521d24bc4a1c87030e5e19ec716848507422c0c55f837d0e110c0e048803083bf17dca8341cd9c522b22053c739014e480c264817780f600c419a843d080a1e0418183af00620cd43c0843d080a0c0c03d8a53166e2b1c5948bf516160f140bb818f039a4e3496e8b2f116e22e445d91d12ae622348d1874d095e07c438180f903be55bc56d8b21063648e2181c07b019e204c2f8878506064e944008ac08993480c053873900620cd421e84050f0213242a4c03101d201ec19a8153075f0ebc3258c4317fa2aca1d7c5fd0e660ebc1dd889e875f2a5c4a98b6e82a7294c5638b0b031e073496e88bb234607c407c8107075e054a264c03101d2480c05389872a021ce403d8335087a1e0406787850882077c10e87292b420e2a220c4050be211041818549099229022a4d2e523b10c0e5238303157511062f885bd0ac635c436a815301f211049df854915064e94561454995765b5458344418aee066c1a79232875f156459740a78e7201ec01883350f02480c1d780cf0f0a19f42a484412d0e029a2a4c5f10a911e1603d85f1019e2c349d2864a8cfb17c433e85498a925f9c8ec467d948e291485a8a4a875f0ebc3df867d1616512c57e4441948e291410d8bf2814f03a43c280a7029a055c8818e550ab254b4ae095be814f029c22082a90d3a189c8de82f68f0b03a4ab285630882054c05f94ed2d4253ca39cd11700611c96b7491d880c30184a2a470b965e2c84b278ada8e1303ec1c69585068a0bb414595c4848b09145168e8d14611c1634295a48dc71a1414346a781fe040c56140318efa00c233ec7bf14a5188e96e8af08c431fd45a043b1a20a5b1a1bbccf325b90cc638581751e1d017e2fc8a3b278100c63c0805f076200c419886210f72033c10e8c43147a06941bb819f083e0e8c20a8321208e) (ReplayFast.packedGroup 6 0x5ac29d853f146905ae51b8a330aa631ca00ac00f02b64692006c16b002a259c1778209003e0034107970f11d616cc48981812112015c2fb89391d0e39fc1b1896c87cb16cc1d391f6835700dc486401582d60bbc9948015035600dc17788fb09ea1044b87971711b5005601b820d041e005448681d30e8610841f2401582d610fcb87803705de007c006801b002a236c72d95708687471ca7442ef82d60bbc48982c30ef602aa177c2c300aa05ac104801f001a083c01b843f2e1e060446d83a720a50b0e0b58dca8403083410484db28860cfa0e3c2ef1f4a0cfa0d5c43f02d705ac21d8031067e08341048f470c7218b4018877d0d9d05ae018833f0c720834104862d0efa1b3c6e841138c9e0cfa077c625183103b62ea946e81a345a4ae786ff0edd032e3be877b00db305401b8afc80431df4200401d8876028a007c0210062007431b862b001e1b44a55806d0a91028e018824f067d003e00780a30195008600780cb0042028e2ac86d4804301b401086370c661b6c18f8f48804300843e28993122a266c2a3805727e25ba449d406d8daa003c0a18dbc804336e4007c5f51366003c477803711b9005e0ba8b92801f17d44d98445001e008400e801701da01b4089957101a216f4051891700de365c39585791b4103462fa80ed00da044c0b4953f1212008400b800f003a55c42d7891501a203bc0d5816b10ca48f46c588fd031e24fc5068900835703bc2fa80ed00da044c0108017001e0074ab881c71236111431b862b0ef6249c36686b530b23e5a077c5f501da01b4089953f1212008400b800f003a55c406584450c6e18ac38e89270356071c077891b0d9a152c35a897f1f02156c87741c78196155c36a41ab8bea03b403681132a7e53c44844113806e05cc4cd40ed918600dc467406d8bea26cc0658445001e0084319862b002e03b40508113122a24041d5806d035648f4432816b2bee060c48b8691040105ae3e289970b66154c30a4113802e003c4d980ed014217d401b895100da071a076c5f51366032c306800f0ae6111c00b80ed00d2028c2de868f022614b42ad87c5132e16cc30a8865247a06b40c685a681db17d4076803702d6071e16187c5132e015c0e3893a858717d44d980cb088a003c01095f70306263c6bf85512a72155c6c040ed9366032c222800f0042007400b80ed0b72289cafb81832ae2246c9a7891681db26cc0658445088e03b448b85bd07f21292076c00f004201bc0c18d7a81a317d44d9800f00420cfc29c818301a200dc1a180ed05850d0e46e88c3067e14e4007801701420d0caed890081db034401b89b311ba008400b800f003a55c40ba8909034a230c2fa818301da265c3e2941d10da1ec42a9833f0a72112409b80d51236399c0518d928893034401b89b311ba008400788c30bea060c07687c50aa6032c2228069034e01bc7af89170b7a0fe62aa83f881db230c007801d01da0cfc31b862b00aa1124368891b0b1614f435c80d51b4a378471f81a71aed03464d9800f0042060c00e80ed0bea0cfc29c88cf11de24544cd80d102e611ea2fac77d0c5600c431b86cf0bea18ac0188637003a0a9400780ed04620694c22833e8beb18dc018801d054a18ac3be86cf0062003c00e80ed228e0cfa2c5c8c32b96246a2a4c2a500620cfc007862b05e62fc40d282308a7b18dc00e82a505e90bce70d82f3067d112606584450892602a29cc329064e233a16cc2d9267512c60008f711e521cf479e42f585ea528419f44758832103c5b244298e3e31d41c9441788221ccc231877524ba22e42e591b687f31a3c8b0433f867e00dc23a80cf07f212c419f803716a10fe619f803708ea14e406782130a92105c9bd83f917b60c443c64417867e00dc23a8b9d0a722d5c19f803708ea1ccc20b84292072254c54044178a720cfc20b889d009e05a49018a80896302ac19f4429806e11d40678bda867f0cfc2148b4f156d10a620c833f867e14f43c0833f88522bb419f85b9248e25943a586d3140a2852214c475085212c455b88850a9112c619f853b0a8e15345748ae7173e2b92214c33f120a240c21484b1156e162cbff8a428b1716cc30d886123e21dd4399873b0c3a4464570442988ea2b7c2148ab7096312c42d5854889635ba430d4429867e1a54bc18a42867f0cfc57289d70a722bb4032847524265bca19fc9d70962218419f9593156d0cfe2de858b13ae361421484650c1a067c2d3833f19ad162e29c853d80ca2bb2258c53915da275c2a984b08a73504c8dd89648a1b1ccc45044b1a7e21522214cae913ae12c4521842915da1de4286442993ae14f429c84288a2333e486585108a7b2594399842913ae12c4521846322e614362c58ab6896314fc081853d15da185cb9a87ab110e17d44d8877117922b9445c84b1108a2b9c30285610a1917d62fa8ab70c2e16345a78c9a8a7b14f42d997352669185e2e2873312ca21cc57645f58ef2063c57688c50e6625922c5c58b114611d22c5c9d70b162bb429e840f10e617142e18c9b0b1a2f222c5c965085214e4231840f0e66326a2a4c07b08ea00dc575430386060c2a264c6b9090b314c01b8b28890700dc5924441933a015c489443f92ce00dc48343ef929e00dc47f43e7841a508a1bdc0e10976455a1adcb3f006e2ad216ac2d527fd0cd682590490dca)))) (q (q (ReplayFast.packedGroup 6 0x3ac42bc900c8b0700c419f8a531f0a2a5a20dc41b138a5efc995447186ce3c3220fc21d0715086668c821887cf3dc477f82bb1e790b0635182a4826318741d1409180561064048813101fa1e04559804f00f504c60188583067d0246015878101fa2cdc3998131034a0242098ca530f462bf2048c031067e0c5c048402b8f0200c419f802b02622cdc8f08b0b08e2105496e85c72f2104c60158781158d00ae0158031067e0fa41098781066e0f9c35b8317208204c4821402b84261e04015841f168900ae018833f07d21e0401583e700620cfc3df82130f02107c87986b706463e144568b6f0fe2223420d89c50dde0a2c12f82c0883f00c420f819f298e48244c1814302763f04b218d7887cf307c5ca8f8523d6310a015c031067e1e040158b951f0a4784621402b842600ac018833f064640b2015c7bf04260c443c08031142641ccbe8802b0cfa067ca63920901ce0e8c89781432c863f02015c031067e3fc435b879520f600ac83e400f801e0f9a36bc00f2ef51b5600794868da7003c3b646d1801e31ea366c00f1ac11b1e00790c88373003c0dc46c3801e3ed2360c00f128d19de00786768d67003c90c46ad801e1f1a34cc00f186519f6007919c8cab003ca3a464f801e4efa325c00f26a1168e00785a286ab003c1aa4641801e4f6a31fc00f2ec118de007891c8c67003c48c462d801e579211ec00f047918ae00795848c3b003c6d54225801e089230bc00f276517d6007938a8b17003c8a744ad801e12b22bdc00f25f515ce00792148a93003c8d2453d801e21d226dc00f21890ee600786c6854b003c31f4023801e008a07ecaef0efa03f43c082a50af640e41dc40fd854a00c419f8add0f0203f456d43b980620cfc0678f8517550a96152931a875b16542cf81be854b0a941d683b91f960904018877d0a790ee61d680310efa0ee21d6c031067e136c152814507960a9401883ad1b4914f6b21951f0935136e21d82a484e3003c0a280e704e110de281814909f50a961208031054a26fc45f822d075b170463a4383801e0e0a152c4db00620cfc29e81c71c1202e415286270c5e02e410682410b8243d411f82430d2230b493783ad036e10dc8c0453d848200c43be96430a7a345c121453d801e1b4cb21922d0772195c34885c10c7206fc2b197871ae206444dc802289b71df40188bdd08010ebe01883af067d06063b38180886f16942cd930687d30d843df43c9a20e0bd21b7cb75006e2b02174d699189614dc62c408f811e0ba41b7870085d33d9c1ba8efc820b0ba44b9810485d33a1c74483631cfd023e0478e98853f5aecb8d8a28849f093c6828d14849f0d8c1b88d36830301543c1801d834a0154018833f087610dc00e8181245a1a74127803905d2356403291e101560fa201cc039034a01940559203053e01ea0c0c03900621b041e4818100f6019414fc055166e0a7c52943c98d8200c420083c9003a10dc21d833f00aa356403291e107d3106456343c980620694169869d26ae10041e380391bf209d60c282578b821cba01cc07b0d8200c419f81a500aa09d41f48afc80430084720836b1c6500861b183711c6d0076a1381a52866007427b84f1087600c40109357245a1b3c32083c9003a1314018833f00723d0477c8f431e76095c761904d06de136212bc8f109b23d1201cc01d098a00c419f84db0a7a0ab479780390dd6401a01cc2ad04ae00e47598eb711e2136201cc03906de136410c8f55203d14f678286eb1e0d136e26d8fd90dd63f5a26dc2ad20361bac80c43c98062069421b840112560612010c1a500622e44b70800f0d320074018843b034a50cc0108401001a136c1e48043132245747fc914e87930694a1984f700f614e48ae83c91bf21ab40d2805500ca2bf229ccd27239a330226dc03119b20cfa26cc6550072097c23b94632ec907ce94589a503e64302224c40f1f3d0fae16e826b2419093e01884008497092c79d401d803a00c40d283eb12c600c419f8001049d1116222844906ca23a475544499e3a385a222cebf05620adc1b28e2287d7093c01883eb00aa0194479443f9c3e11141b2843e85730ae4224905706da424223dc1a51b85112615c837306ca41ba222d0271c6a0abc7ff424f85de3d8c018833f0efa100421d824f003a0bbc0d284451f1251045bf8e95078e0d947ab444580620cfc3be84010876093c1778f9706e60d9c74a8f57088a0f1c5bf4445806206948a5443f9d7e3ad215ccef31d960d9c76a424f80620cfc1778317006206943be8bcb1e6100860188317067d0076177801d05de008415c843f00620cfc12780c90062069419f877d179648dc22295b11ff63d1a222c1a500aa2a3c5228a8b1522151c26c86b2887f008401881a50efa2f2c17783111e610ae601082ef006206943be8bcb1ec50086010843b05de00c419f843f049f3d1c6f98ffb036d008621d82ef00620cfc1278031067e0bbc010843b08920ae41e38445034a48dc73f83651df51126177843b088f00c47a3833e888b10ec01082ef00620cfc7a98efd05730f1c15c415382a628ba21fc2ef00390ae621f8df30572111415f87451c491116813836320650ae615c8ff2887f2f5c74d43f99a0234446514021806200820f2c7d912623ee40f28e4106d6381a177c0310efa1b4a0c0c1a505d25fd4ad4416b946e) (q (ReplayFast.packedGroup 6 0x4d1c6c785c901f24ddc56741b985c6292a0adc5c10371005e2e782070126056c00b8a508b9f2bd433f8acc82b7056c436926901260e9cb0e889d0e06479c5968b1f10622b62185c04d008a081c0498b530446173c57d8a51061610ca2e7c093002d170e527843315f1005e9f88865247a218c8748861107e182437886ab0a063fa4257876f0e0650e4a4680172cae292a00bd45908fa293c00b8af8895b0054024849901062ccc590867f15b62d4c1118a530dd2320457e4499827a00540268045040e020c1c180930de6126458b83270656087c56d4499809a011410384990706024c304831f039e2c3c9f88463275248aa24ccb13064e0cac10f8ad68707024c44391f106ae2c5c5978d8f2e6a173c5854357912248a4443883f27e22cb458f86130b8651620fac0930412088c383815b14a24fc4529415b81260c540a0c093165e2c844188ada8127024c59785371641024e2a6853b1639020e09e8015009a00fc00580070412158c41b88e70706129c33186830d1e136c38b822a802b04f404185630b7a0054049871d0282459439e41418ac6024c38e820906ae459c331822c81271f6c0498228802b158c30482090c1e1b2c41b80e91072231c1bd88990bc212e4325801502b612641d986d905b60c0a09ed3630f05020e88982090c1e18240fa80830d9603a441c83570a0613fc7f485e1095e17a425c84bb0c9604f43b795a30e56152419990f10dc619540a08198827b082429682db07e20a44256813d0cf61cb43208d130c362c2c5298afd074e206230dd27f062904f61488209027a08bc31281e101f204347db823f049a2b5c56d8a8315b112b60e78b01162e2c4c2f89562862b0c5430d413d8412192c5a9818503ee04340a08023095a04f49a0430b862a47d209ec395050d020e88986090412020c642835704621f0431286270cba1b6409e84bb01c2140a09ec30b0c12192c09e850309fe17a40f08143226e2dfa319ce2120a20adc718413d87f6074c9848303027a07da185c60906150d5e30481a50e3a0c2e3b792f301da3fa409e80e103c3192c0fb40838412198c35f875f0eb21eec1168335010612ec0f080230caa043418541e184121eec331822d0d7e0cd4041870706ae185c0f0872e839f2c5402b8c5c8107182430780830bda07440e78022866b16542ba86fe81070434041830b8c6611bc0d041f58c1208242b2861f29b212b42cc859b23f60c2c19a86630ebe1d6411681e10b2e1aec0fa808303410786331822d0f76166c8fd82090bd207dc086802306ae136c9a28e9303c10cd618585650c12187c2cd8055041213fc27d80ed0dde17a4428874f06fe07dc9a0810d0d310c2e36588c486070cd418186e7061517d631784b90be923be33c82a491d700dc02b8c6091d31f6c27d438987122fe49a046bb8c1e1aec472c20900461a6447248e78bce175402288e5809a13f238fc44b236a523220fcc750e3e0e32155c9c505321872153c2ab054d0cfe20f833e87930aac1e448df8556416a46ec2ab30a911ee155847a91b70aac8a848cf8556527a465d803067d029e053833e918f439c19f400f801e0cfa1ddc2ab07752316928833e8daf1b5c19f413982720cfa221c443067d00c6018833e87e70aac1f948c38556590a123c2ab048d23061559078846b0aac11a48bf85563f3a151c2ab054522d61558d1a91670aac90648b185562e42456c2ab2701229e86c833e9147366c19f48a1941a0cfa33bc677067d1ace359833e913f57fc19f489da43e0cfa447c2ab24d921de77b833e83670aac0d948578556215a43ac2ab202521ce15589e490d30aac8af485f8556268a42dc2ab2f452156155949c90a70aac7c7485185563e22423c2ab12c5210e1558bba90770aac4d34839acca0cfa41bccd1067d20be65e833e90530aac490481fad120cfa0fdc2ab03f52076155922c902f0aaca85480f85563f8a402cea3067d1ffe1558fb08ffb0aac818478b85561e2a3fcc2ab10d11fce155983289230aac24847f1855645ea3edc2ab26711f5e9b4833e8f9f0aacbcd47c98556528a3e3c2ab17d11a9615586a48f8b5d4419f47c385564f9a3e0c2ab287d1ef6155935684ff09fc19f47bb855656a23dcc2ab2bad1e8e155885e8f43563c19f462b8c560cfa3cac2ab1a411e3615594fe8f0b0aaca9547798556441a3b8c2ab1d991db615594948eab0aac9cc474f855651023a2c2ab26451cf6155910a8e73207c19f4725855622d2385c2ab21f10ee61dc833e85d70bac19f42df85be0cfa10fc21f067d089e113833e84630aac11842db85b60cfa173c2e7067d0fc61f8833e85a30b4419f42dd85ba0cfa170c2e1067d03ae075833e859f0b3c19f42c7858e0cfa165c2cb067d0a6e14d833e853b0a7419f40e381c60cfa10ec21d067d08ae155822a845b0aac1164229855608a219dc2ab06750cf6155833c81eb0aac07a42f785ee0cfa178c2f1067d1b26364833e8443088419f42ed85da0cfa367c2ab0d9d1006155840088070aac20143fb85560fea199c333067d037e06f833e81cb039419f429985320cfa182c89d2aaa54dc0b488a506090ece1d9833e8d971b2c19f4709a1d21f02074c0e9067d188631087ce8e035e9401146ff8c2e1cba37accd31a460ab468446ef8c0e1dba374d06915f919f61a6838c8b8f402cabc8e43055e) (ReplayFast.packedGroup 6 0x45321c1c03108721e14032822505160c443c083830d7228d4b4e8b288f0b47840fd42258062089420dc3370f0a106c46043158f86105c18a477fa1820674325440792aa22fa112c031067a09dc13c8225036e1d3c12b4225806210ec21c9115067a09e488e8225080e0e7488e837f0efd089603d8031087610e488a87c3044a105c0c287db0a06182493b8bf91ee9089621c8031044a0cf23ccc5970e5d1dfe282872e8d93076c4f3459b97a25c7a033c5990b36019a356cda91ba51446acc8ba902d633c226bd83d212e13e405b90b309371d64447447f83822bca212c07b1825105e0d980092e41104624d847e880f211c3d183ca83d71efc57e412b875604aa0e1d42f269a135a0e0c1c3006e07ac43081c083d7101c01b96fd1571070e01b840715722d7c01b81c3084a2bfc3998407157210444ec81eb082e144457c4417806e101c55c93550faa2b320f5c9d90f6629120e1c1c3080e00dc57e8ab913b21e6457c81eb15ea154420b86ab240e0324b004417806e101c3bf8ab883d700dc2038ab9038627642128aff15ea15446368af6838700dc57a842515fe1ccc57e8407157210443ba88b723a2070c52294d924422bda0e1c037084a2bfc3998407157210443ba88bb234622dc8e88afd001a063c92e8ae32d8e07ac0e18af101f2488457b80e90d5a2be429b84168d5b18142dc90ff240e16942ce86c90d59109601b877b15f9101e21291e102b6101c46b806d1ed117ce2f989cc91af1094210943b02b5188e07d86228beb189c2fa433583160cd2469d7d10261072600c81c8918f0d8487641fd881e07f2342c6852469106e0d2841a8583083416042a3854600c2377c0550ddd11ee23d82ce814f0fc405348c593ee0032458cbf105e1227689b803085db510c176418b83160032435c20f0dfa0a9241bc24111ad20c65a1806c8d87183436147c592d21f12414c5771051144608385109033102c39d83a702ea475a17bce0905ed203e2ea90448e1b311c01b8b1c8dcf334c69182b11ab519be075866e87db048c373803707d902ae1b080aa8dcf21ac72446e399a6356c15a8d088d7702ac587446d8f861de4236466f843e0bda320c19323c9188e876835d2851186e79e870d1be1144e36584fe8923015c568443f8b160f8a1e7c74f034a0f3c3b18bf92dce18d43f9800910a201b4407843e888b34d41b28cc8887f44dc21f43cf8a26124433386ab079e1d3c03681a510a211143be970489231fcc01f8491223e1fcc0048bf70d561244036874f04de1de428444f59a5a34bc2f643cf834a21441e784f48a271d8c20144f584963d8a261cca71a3e35121e7c76b034a0f3645896e0858319bc160438b8e3a0e4a1b8c34d07150d8e0cb85c124950b5e514805713b90aee28984c281ef0ab41b380f71e1904f61e6813c855b03dc77d424f91ea084a07bc36306e23d62010c36306e2093ca1480211faa13d43ec82bb055a41bc80082d905ae03dc1e7915c89eb0dc41b180210c363c4c15a9001217641c2010c36306e2008415f861b20dd008601084f48c370604a1445c9838a17dc469806c8b87333c670836319b9147666f8cdb06ca32e2284c509205240d41b28ec08a1314243738eef20d60d948464509a11e41b41b28ef089eb38141b38e0e87fb00c41fe449980aa0a7c8e184990839135655a91c315a10a862a18c4a82db3d9c0b68f4c81bb00cc01891430af220443d480dd006e0a8462e44af8c1a5832043c4ad010e0a7a256c5470a9628a2043c4ad05d25a8404344ad98a65a8417444998aa615344fa43698a8e14ec241836885d30ba462c853f14510ba62a9853b1449024e174803701250da62a3853b189d0c8e6668cb906d2336a16ac1a50f8e189c16a42e185c2069400090610c4e1f1c19143838d722e22191c2e100da000408283c7102d0c2e803908b056e38f20dcd6e3074106a601f8c75046102ce04d85c10aba02ca036c1a500aa06a403681a9034a0154018877d183e1adc00e84d4835306940dc80650616015c0d483bd18250c2e032830a862b1f6c281430b8372069457942e38e0607d633d8256837307d40f381b883eb069401b81a903ea2bc401b93a50be22bea0fac1a5006e06a427a8411085e0c9c1f88aff0e665bf491841c1a17a2bea0dcc1a90372015c0d28afb217a21848f88622837347840d4c1a503522d7401b8ab88353069402a806516c1056e5788037180505066148037161504f60e088428107198c46d402b88420f8200ac0150efa079c032802a802f1b7c7a44015827a1dec041813d002a013402282070092002c304820902b6005c0d28767052213fc281852d095e06a418f81b9165e2c845298afd0282118c1d3821f0a1259d442441b985220c5443692690b86530c525843315e906a60e78b1716262c3ca6193f0802f082400a800b0092056c041813d009a01141038017006e015c17481cf1546312c62c8aa902e6118c0dc8bb70a3a20c40d483230e0622720dcc03704460fa460a4017827a0054041804d008a081c0498017039e2c5c5898b0f27e22a0c231886101f220fc8f885c92632344a00bc4990cf604f400a804d008a081c04180490706024c104800b02b60c7c256830b002e1c740fa886110da20fc8f8926903720b8c2e7c59b0e5d0b8e1718ad30756363c218922716050b8e33f8ad708c6))) (q (ReplayFast.packedGroup 6 0x11146b3837f221a356c0dc826b19a911ae42882dc888b15dc19bc04906fa0622175c2eb1a8a34d419b806d05b611141b3874f1add0cde6ad82eb88d60cdc175826b077e024479b867122710bae88e8cd304d60bac21d85e10ba202448898503098612c465444c3812256046e344b18062024488995830962353469c96208963024488980372b06353469c8cc285d701b416d878b19aa0adc175447184f23bb2235c2dd07ba1654235874f0e5d11b62ca83dd0e5d11ae16e80450122444c2368d670fe611aa236c2e108d70244889859f04b6199c1f583a0888f01ec61342fd8b3a0bf221dcd5b056e32a21cec1a50fb60b6a048c091009a15d42bb8ce3034a01b43ed839d07e20d7c0c4851c873b024467181a50fb60b9c0c08fc90cd215d42ca979c870b001478d4361806e2caa19bc59f07410bf633c952681230cdc04841a9966a00dc62f40918b2a0e740d48090830f130c1b082fd193e0dcc65940918122338c1678cd303020e1402a8f87030d0e761ce8f87012210ec02a8181059e334c0c3843b0b2a1674254865d2c960fc4347822f000e5464683443b8b2a167425487291f0e560c21d439d8b2a16741ce84a88877096c69c8356887317942f1802a87d31fec58a439f87823fd21cec68f0ff10d862618cc906e635ba17ec6ab057a130c66083731a650bae64f8cb306da3292166c0310681061e6508cf519d613441ce40918b3a165404883dd05ba1dc42544091808a16742ca809109521a3cba640918b3a165413d84a3028e0244c1e82e72b4e334c1048f2d1a460b9c17e8cb6812308242bb859d0b2a0bac2b1836101220e7c022943310a2233c3e3865d095256dc3b8809f0046061c05c8cd307d201ec16643e99ace0ac429c439f81220d842f0859d0ba2165428187bb0eda00fcb84409186c20bac2aa85630bc216742e88595034a0fa42818663012212a47e588b5073e09b46698fc308231b7c33c4091834a104413c80908823198c1cf8cd31f861a74343885687d306941b082eb0ac613c41f4878d04f2445437343e985d613c402281a506c2158c10485770b3a165425483f30dce02e41f4802287e709dc048c0911ec10fa6adb951c87ab334c1cfcca9055e348a1cecca119d633ec65c80af01b90d862f085d1073a140c10485750d6600c417585630b3a1654341836109510e761738ce286c3082401f8361073a445416e8f2d19a6335c17e8cb4873b17842e885030302338a1b0c5e10ba20b342818ce3034a1eea175c5e10b3a17442ca84fb09fa1294251879505d50d5e03d8aa1006e2942191c1c1150d0b3619182cd28660cde0d28ce286473334671806d13220fec201832319720f1c1ba800119f61dac67a42cda22a000467a42ad9d620acc75042498a8e154c4f040218b86008423882ac844b171c03d41fb82ca057c1c741eb911e236c69841db8f7623a2067c0cf02a6067400282ed0ebe00c4c1f84f11f7a1ffc39494b70dd6410a0cec0050062054c06782ed03d6067437a8d0b087a076c42a85eb0eb207ccae883d5071a12c20f9c1eb224e223cbb8875922b9076e1c984b0833b06741c9800502a60bb407e804317c906760ce81da83d71d9427c983e83b71e040f5419d81fa00140a982ed06c250a48ad8ee482a71df400e80cf888e0016018843b044a054c6e8877d00620014c1f843b044a054c89e81490276033c2c04153887200c43c2877d000a1e0419b80fd044a10ec0188153118606cc34e8011103a1ef411f94af1dca0e4c2084153844a10ec01883cb000a1e0419b80fd044a10e421d8031028a42ec40b90610c5e0674394815303b6039c5f28ee5072607ae03281ea83b721a411f817a833b00c440b80fd02a6092411f806300ca47a4a5684d303d5054e0a98f7a819f12dc0f940b58a4a149c23586da800b076c30680cf087200c4c1e8235096e02d405c90bb102e1c2c00295d308da4ebc27785a50b3a17b41eb839e800b205c0ce928b09de001205ac065006210ec06781fb016a22b416682352ba60fcc41d87810622166c2c142cd819e00c411a81fb23c2574a0fdc43b0062089406781db307a374425b82e503e71494b5786732249076e21d8580819f1e0406781fb03e600c4112843b03b644f48b182cd21b61b7a166d13d0c12357c67b88be83b7033c018833d12b607cc112843b006244f434e81b30d9e1ef4004866100f62f947ba40cf8062089421d913d03e61a7401882cd0eca207446181fb09e613b421d91630f86131435582250622461429780cf06ae076c7b78f0b1eca3e0c1f484d886af10ec7b640cf819e076c1ab86f0859b07cc8b180310d3a1f0c0fd877d103a1ef43fe856d0c1a0e742f182cd275e106e2cc872e873b07cc34e80310f861df436787bd0366030c19e859722e907ee0f98031307e1d643b28225087600c489e885f0f8606cc8b19185018614420f9c031044a10ec1e5419d8f8607ec0ce870b03e500163e1820d0eaa02fc002877f2182001c2d2852309990e0e83d82b71c7108961c180310876089440a4383887600c43be80831ee5076e36481db0a7e2cba184c0012b690246032830900620cf43be80908613089421c843b0efa00c4c1f833d000221747999845061204ec73142258062106c018833d04ee0894ad394bb223a10e41ce850527ae0e0c3d995b5139637ea3d9c04906fa) (q (ReplayFast.packedGroup 6 0x694ae781851ff208fcabd43c18c5201b40d2805507fa13541e095cf0fb20fa41958b17157a541458043c187fa135403683ad06361f621d6c3ad07820f1c0cb83a31162264441b43fd80da06940c283fd0d2a3b8c3ec416d834a0a4207bc0f702d90eb60d283ad2b9d0ff6ae78773078e22c21e1c08f00d90eb61e3915b11610086018802102da01b21cfc3ad073e18a40d283c3032e28e4ae7920a8427084c58b43ad800a01541d68005073e108c002868b0d2a0d021e1c00500aa0eb63c1868b23bd0e7e0d2806d0cb219740c2808e81bb134406e439da4a627fa1c1cc110a7e284217dc2fb06e60d9481542fb9d860d9c75c42b18c660dcc75f8eaa855f0abc71b83651c810abe1b9836d1c6503361e7806d019a0abc75f82b11ca60f0417d8e4e855f0f3c066806d1c42375c1b98e1e819b01b415782bd20420e0c75a8853203a03341b38fff02c2214c12b8a7087070dcc8044381879e21441794339976e00dc56d413d87860f1c09e42e181a60b8219bc0d30c0221c4a17844d07fd0c9e01b908921ad0c4e80b82b31c990c2e1948327009d0c26195832d009d0bae86a80d084e72c442988b1284d314fc2a88c46809f23444ee804f1452015c1de89f2809f09cc468877b13ba18440558a110372013c515877b145209a4175404f809e0c2450b404f837247ac4f98419009e2772184c269076a1ccc0dc89f31156496c57142738ef6234430889dd145602ac50885bb0c164f5c8d3819700d205a413982570cf60c24bf485d10c0a4bf4511943714410c2633d85bb234e05a49eb8069032e14b424f8b97144255ec1d185ad23820d141a684051446285c513978f144a340c404427394561ccc13489f304e622dc67c42738b7618444ee8a2b015628449eb91a7070255ec02c870302fe05a402a88cd21d2474413990f3267a162450b895b0ced09a613489dd05220b5c2dd91a702fe4f5c8ca88cd00aa1b042c0426984d20c2450b426984d2277402b80ab23d62842184c1b925ba22dc8cd89dd03961d7446842eb9a4a27ca134c77b05ad08ae38c83b8845310041fe42038e861a920b8c7570e9105be3df8b1681ab1cf427f40ad89222eda03bc25304d2368a016ca7b0616387c066802d1ae6262471c82b7200500b6066816f1c3e29ec016847d01aa080c15b87111fba2044801826b0f3e0694036878b04563abc312912f1cda049402880ad02e201da101ce1104d638e40d2822b1b9208a206ac0cd02de0354101420582460e120b7ce1f14f605bc15b9005073a400a0b7ce1f14f638ec70c839d070503563f188230d720ce2066ce1f14f6402471f820520f601b44c4839d1ae6420c23e864701aa424466a874f048209ac76a8fed00a6080c3f180cd104605bc22840d5a0f60e748418647034a03543c5822b04523b5431280070c8a20843f08203047e3fb206ac47d048209ac7f6866d0d0211f443c887b10461e7419c80d500f10b8635a954e84b71a8c34b81c683bf21842f941b98372077c3c089ce83bf0b844e8873304b6270c20c81df13810b864e080370efa272212dc057138106e64e48037138101962e08429032e4eb4b87834d06e255ec136803f116a016433b4035837200d402b806d00ca1864aab88d0806b00d40dc806513b900d60dc803700da00d44f4850d11a100d60dc825b07e2103c189842f006a206a12dc25b0ca6096c0dc805505c2277416b92db13e50b86468840b0e7621340dc425b80ca06e602a821313cd06a693c806c806b4fe44684003800601ec0488035035209dc0a28fbb21ed06a601a825b0122444c2f0859d0ba216540dc84fb0c3e0b840d494b118c633ba170c03505ba1d3c23641b9875a00d42bb81492c9a06a601a82dd008a096c00183ad06ae43f4184403584b6000c04891130bc2174428185a9006a06e4170958306ae56d435a877b03510b862e881b90122444c001825b0bc2140c2d482e104ee052cac080a883730244889800304b617842e885030b520b840dc82772c6900d604891130006096c2f085d10a0616a417085d90b3a167c2ca856f0ad200d429584710b2a0244889825b000617842e885030b520b847d983ad0e5e1e0c38e8357030a56d467584d119410b866b28cad1962132c657425b84b60b7c17082fd1a810b867e58c8d0122444c69e800308fa312401b8b1e84b7096c7e580030122444c17582e104d20cdc0d38cc508fa11445de882104d61f84c298c88866f3f2cac1800306ad0b861708fcb19210bae7e582df05d6325c17ec27906750bae12d8fcb2b06000c1ab81a71971000e671800305c3069416f85950f9e267c397425b9f9606e62bb8049075a060a001c57705d60cdc175809122260b84001837f04b5000e17080912226000c235825a80070bac17080912226167c12d800308761f24669826b0e8a0e8a001c1b90122444c17085e10ba2140c2f2825b0e06178c1758bf90cce1df43bd839f1a9a19347fa87290e960ed410482c719a60f8421c8693072a0bf422286bd090a21f443f87e7104a5dac00180b1015e42fc64e8f39195d11160488445089a00dc2da8885164111160489113088a2c3c8dc8c4a888b11346a6439f83823034607854118290b860dc82eb0122444c2ba85770b3e069416d82e1137a0e7c66983a3056e09ac6568c9f0f9215e465941b985d6024488985770b3e) (ReplayFast.packedGroup 6 0xd43be8055042600d400083f10efa01540b580af149206062c98a9282d700040b580350efa0fc40b68b010b66060407488011621060600080350efa0fc40b6812d160201544d482d682db01b40d2829111ea060201ac0dd02da00d4207877d00020fc40b7803700da061c52383a70b660d0a0c3c73b065e209a0b7c03700da01540a08a5310322cca0b6c16b01ba00041f8877d01d200dc036840f02da05bc3ba981f0b8a0f94523416f806e01b445d88bd245249a42f9842d074e29320b6c055287605020b5c763004205b40b7816b04ae00dc000805507e21df40a0873b081606a4529416b82de05b43b3800105e2037400083f10ec600840d2818502d6609401a416ba38601b40ce818702d6103c8fc419d806e0e9c3978a3f06ae16f400a8a4b278229320c3c1af2cbe0d5a0b7c0dd02da1d9c00082f102de00043be812d00aa2c5c3b18021039e1cbc2de900f161e4f045888015105d04b6000877d07e22c0402a812d162d05be00083f10efa01540b781411526015c0c0c5c916c905be036824f0efa01540578a5d25b62a8a0b6c76700020bc43be806d01ba422400083f100da069402a8037238605b437481750be228fc523840b069606e400a821b075105b601b8a5100020fc40b5803700da01541d3813d1666204c205834307ca00d400a975482d700dc584413d80021df41f8806d034a422419391c30f262aec40c8a3e81bb1d8c0108256819b151c1504049881e105461440018efa0fec00080cd0ece1d8c02480dd0006333206ec06d034a0fe47c3818680931d8c01081a504ea03741e3875b0ed21d8c036816b027900063be83fb0ed21d6c02480cd000205b46668ccf027905b602482d5000105ae66e8cbb06da33f208cc01328e6066206ec0010091036e1e3847a819b012415a877d0ece0fec06d8049056a1d9c79980cd0efa0fec3ad87690ec608440368df9132204f467e836b19b9036e1e38f32819b1df41fd8049057e08443b387631061012602487670ec601b40d28f971e120dd41b58e951eae03343b99146819b1df41e383fa80931d9c3b18f631f2e0694036837306ce3a547ab8049094102be5248057154500ce01981cb17c100ce1bc8abc805f057ca494021805e1ca401081a5078605840c281a52f4100be394802107f9009e20e854706dd00860d2827b005e5d0402480210e5a4af2010c729034a00bc89597410092009c0918025019a0b6c17382cf04f600840c0806d00aa00cc7448f271bde3d8c7ae8f67015e0372019c0331d3236847a5908904c6069c01b8a4080670dcc6ea8e831d2a3a3c057869309a2036c3d287a9104a220c8944027834a00bc89597410e5a002c01380cd05b60b9c0c0827b004205b402a87830ed20fc47fa835f0c621a44019860f033e1274bf2803509fe05ac1644033801606941af86351fea60dc004827b00aa0764019816f04ce15542ed8119024e00d20b7c56b0c1a5f942f683990576145478f403389fe604c2d0846528a100be01380cd05b60b9c0c082cf034a09ec010806d00aa09bc10f868f0e521cb43c187690eb60fc4019802f030a444c0b784991d3e3a447af83731f1905be02a87830ed21a3c0ab814d0846234c08593e10ad100be1f8802e806706947fa860f033e169c0d2827b001a015488980330a2e05bc1ae8e9f002a15a425f862c8067015427f8157048a0b2401a402f832e5ad2013c1a5004e0124ba0826f034a0034abd81c914e1009e06682db00da00bc114874b0ec6009c01b8033063e0bea019c06d05ce07940c082b9059e3ab4057869300660ac40ce868f222500ce01982ae856301b40c082b9059e3ab434982e703ca02bc0d2912b2e8200940ce82af8c9a1344440419da10a3b441b6905482df069400680550d1e185cb8586a90ad1009e01081a502de0a44066802f04521d8c0138055039e225c58b416f819a00bc1148763004e0694010805502de04b60968abd2a0a2c52096c06d03964b6c5bc90bd21be4b42017c0cd076a1ca4013c2db05ce060416781a504f601b40f282b91d5a02bc349976b0fd21fac3f687e7104a1e6c3d38883005e06746be8ed91d76009c096912901b63b4426284cf1ffa3b4a0cec06d03020ae41678ead0d260b9c0f280af05b6069413d82fb033a0d9c8948ec9225609bc72b419d9302009c09680db098a133c268898b1ffa3ba2017c06d059e3ab417381e5015e060415c82db034a09ecb93802f033a0bec1b983651b7e419c131812d034e44ac03a826f00a63f9a0cec06d05ce0794017818105720b3c75680af05b6069413d819d130240dc842812d01b613142678ffd1315067616d81a500da0db48119055225609bc17c8ea6819b00840b6806d034a1f3c20183fb10a608c43e383cf0ece00240668bf70572079415e82fb19d903361e780cd00d900860b6806d034a00c43be80050452067401083c7055e214c3e383cf019b387c06682b0855f1df411483c702a50086394819d000a00c40b6806d034a008442987c70572079415e82fb2e3d0796157897c80430084036419d8efa00720b6c06d034a197432b8659073e05b4018877d045206741e38df903ca3f5405c9097075b03f40c2416d873e196432b865d0c52189402a872d0d161a241e18169078200dc0b683e907fe0eb419c8baf098e2cfa1ffc65d0cb20ff607b806c87d3))))) (q (q (q (ReplayFast.packedGroup 6 0x3da217ec0011db90bee0008ce285f3000464842f180023522177c00119250b9e00083e085b700041ef42d78002373216ac001207d0b3e0008df0859b000473542c980023c5a15ec0011b250aee0008f5a857300046dd42b5800239e2153c00107c50a3e00083da84e3000480a4245800239ba0b6c001202d03f6000902c81e700046e0404384ca00040798e4480631adc132401f81fa0a9a00ac01f0042032c00a828e803f008438e80fb0002007c021803102da081c0b7416d8002007c021816c8063000400f804305da3c6c010871d0726012c065875909d2062c35f82450c9e00c431b42458002007c0b7804380421c740c580210e3a010c12b964d0725010e000801f0042032c15a84f10ef61d6438e8b390c121cb41c9964d00860914456802304e221cc0498fbc848b1afc12280e110b60cd47b042b589ee13c43ac871d16721824a6786830726136cb2680430aea42cc31f42b19896015c5874297806e015c62c424b80021ab20ced3750509032e00082b0806312dcb6740218ef6000400f913d0002032c01087430e7e1d5c4634021800200c400f8021038e052406c877d0c123a740ce8fee8063000401080e70196007c362875f0eb200c468586f503e60a5c0c48ee480631df43af84e509e21d6436280210196003400f814500621834a3594b10d32167414b81f2806313c4006803101260ada018c4f709e21d643af80e101ce280c2de84a509b611a431d402181961df400f8609056a1d7c3ac803104960c2c0008faf00423f6a15bc0011ed9092e000824b05d90ad600081c700631df4018421384d2013a065c77d003e032c78d800101961dec3be801f05da071c2788fbd038230542a98a108197007c1098001003e0ad409d8dd100021df427880cb1ed90ad6000913d003d0ac66e8801e852f0004414815f1d8d032e06581c10a9a14ecb668c0c8473000489e40319e36007a015cba7006e2b3a00fc01f07160004015801f0d960bd411c80e900621dec0ea81c11422056c5ae8587182908e600f80310ef602c40eac00109a50466843908d0dca423a015c8cb0055018e23785a700c619e2015c0010e86007c36581c706220bd407480c900621824015857703aa0f8494084050232134c23f81c114222d746088383038a2fea015c00102261c0c00f86cb05ea03a4018802b0472134c23f8323038228445ae91ed182508e600081130d960bd400686d7003e03a40e380310e565acc1a0419d8dca09920b3c00120ed00ae000874303a600aa00fc001003e1b2c17a80eb02ce1b5c0ce83b30bc617740c181950b824424867419d80021b2c17a801f01d61c740c4416782ce003208bc6df1ef502c623f81c100ae305200fc00102be1d2c26286cb05ea03a4071801302c24564058800102c21c540af801f0aee183c2fa815d00261b2c17a80eb01c603a40e38031033251ccbf283410c2e067411c90eb0a92433c5f240b1800200c408b8423076e11d47958f011ef2398434980b1052d000e00186630302101c18a42af8002384c15b8fde854700dc59042a188e659ea13dc65910d509d601b8b1a84cb00047b842638002338c0008f1b01b622fc051425fa636480c12b806902d219ec8e0424f800216843068d532fb6318a125c0011a161bd442a4245800202e405b8d0b0dea457211ac0011ab9019e09d814500cd08a619e82cc844b00047b7421b80022052109c0012281083e00083ca83d700041f34005800a0cea0f2c4b9086d00d601a94b503ca36bc6d341e584c209920ecc4e12d05061e00481868393182418a41b98c6218a42bd83b2835f15cc1a8838c83530bf416f41a58e2e0a9208dc12d02350676366803d0509061e4d0913683031a74367416f8dbe08520b6cf1b05d905aebf285e12add054e6b68d6b1a6103f631388b2808b011433184d681bb000479e40cf819e037405c8001113a1a8c7b940dd819e00140188001102a0bbc2788f3d21c63bfc7948db300023db454a800104de15f2067c0050062000406780db9be2610479e40cf800200c40028ce319ca028c30d82d300621d9445f40a39ee23cf415e8df080f7576400ec88b222500560518165003a01ec022820f016e008c01882ef000a000411a801503b20f4c21e40a3803a00c4177807b09f2198c00280010efa020c6af831703d501ee3be8031003a01ec39e80a322ce444a03dc0cf003a0df40518001000a00c403d82d30b8d033e00e803101461ee43ed80050002089420b803081471bf41bf875f2dcd01b634e875f0f7900e6000861a803b00740028001019e1a74151843c80430dd475e401d800200140e3801d07a20004002843c803b00141d7800180720084036815300020014018801d017222b407e81a50309007600e80a280db00e401080050062000400e806d004200c40d28ec5075a22b2036c3cf00da2dfc06d80dc807300840008038827b00fc3dd40dd81ba04f415e824b1bda0d9c6ff413d9eae3e5c1b38f62825b183428c40dd9e9626d479d40778b66490202ac59d0aea23ba01ad4b504be01da010c0550f06000606e8763000200840d2818505b60f0a010c02102d600041f8877d00da037401a91c302de2aec51f813d074e06ba01ac02102d604b2010c035033e00041f886e10ece00847ca416b834a0a4401b800107e21df40d280dd0f7e05b40c0403581ba) (q (ReplayFast.packedGroup 6 0x33c62b4581819e30422bec0cf153d15e60678b768aeb033c62c456f819e31722b4c0cf18c114fe0678c5e8a73033c62a451d819e2a7228cc0cf1549145e0678aa28a2b033c5804511819e25e2286c0cf12e9142e0678c228a0b033c54944fd819e25da27cc0cf162d136e0678b1089b3033c52444d7819e2c6226ac0cf182d134e0678c14899f033c3c14423819e108a266c0cf1579132e0678b7a898f033c5b244c5819e2d7225fc0cf14b912c60678c2a85072164141802a82bf057cb26447b8fb6113c4aa84e088f316f422e444f8122444a220c0cf0881112604d80a88857033c5528c5f28ae316a1fac5730e5d0fbe23c84a701510f360678b07006e30921cec09f015107bea1785f906e610aa083c40d020e14eca4781ef11c25a6c2c785cb0a150dae44580a886830734015433983a610841a682da8613033c184940c8487090c01542aba3aa4cf214bc21d051109fe93a852884c7033c14b8b128447089c17b41af855647a2078c43123924bb2059c1af054902a605480f1016607a6207894314fa0c7c2c285c52f1903c63bd80a9006e03c20e1c21d04fe1a1407d862b07720bda078d1bb164502a6067898d01e218440f4858906722a6c05481c30e0e1aea054c0cf01e2098c06787330e962c3c2da81c5089207a42c480f106722a6ca6c8c450c0216ec308898d01563034be28c4921ea496435a91a9015222dc2af91d12c26514c879874d0baa175c610870311f20fd41114339819e0ce462280f103d216241a08b730fca02a458781c312be31321a0c0cf031e2c3c0e18bc118990ce606781e90b124d8c07841e9819e03c430881e90ef61aea0f4c0cf01e20ce413480a902065cd444393890cf6229458781e916e616e43bd8c4d019e1cbc8f58703267a308219cc339068203c41adc6052fd10d0606781e916e631140e18c4d06ee47ac6104339819e07a45b980f10aae311413180cf06ee478461042a38dbe0d5a131c77b189907a60678b0f038a59543e988bd038646a462641c38ef603c606780b304c616d44948861217a3122059c0cf0546312a056c9292be102a6067870c80b742cc05c809108f500ae067802b06b6016c05480370672221456c402b819e02a48f0943b005502a6067805b015a2cfc19c80cf1252218485e8bb480b7016c44580cf0ef60dac01b8bb9016627fc41e8bb080b7033c059805b034602a41b5803713fe213c1a083211b19016e067836b006e29bc02d888b019e070c2dd836b006e02cc4ff8bb106820c840788de91c56119459f94830c81070e2ad856101e3033c1b58037176602cc1ce89ff06820c8436f81031c5e2fbc738405b819e0dac01b8a6f00b6033c1b58037016627fc5d785512fd21814078405b819e0dac01b80b313fe2ebc2a88a6f00b603c61ce80cf006e2ec45d786110ef62ee435a80ab17422ed4078844d12b2070c7c08df50e0605a46d9839280b7033c1b580370c221dec0558ba10aae2ecc2dd80b30c16033c4ff93d7234e5edc0bf840500b63edc44985e52f6a2cfa059c77b26c6033c1b5803717720fbc5d884bf176a113c35a81e917661f9459f83cd14de02cc5d784b12316150c22697cd2151113e067836b006e2ee40f48bb30fca2cfc35a87330c06113c38184c38b721cba25fc0cf06d600dc2b3855f175e48ec5d943cd819e0dac01b896b17710dae3bd80cf15a246ec56e42b1807600fc17b4275819e23ac58c4263819e0ac2111c299004507260678b1100ae12120c3c149056d056606796850a8e153413a4093819e024a036c0cf030e01b43338159045a002418b877906d501b6176806d05ed05660678159030f54241794159819e1e0c06781c90f86061c4aa82230cce1d7c281845d02b2098a0e4c0cf0ec21e0a0c3c3cd0392061c3e043cd85e61d7c1e644b18c4e5db2097c12f09c1128610480830dbe19d43da84da893f1b7c18141b98c2e095a000c001037111e6000847882df00040b740db8002036a051c001014512760008dce87ab00041ea421580020852156c00105590bae00082ea86270004189425b8002096a032c00100c912660008e4689230004337447b80021b8a23ac001214911c60008d7488df0004311446d80023fba06cc00101b11146000880e887f000421f444580021bd2128c00104a1110e00087d6876700041d943c980020f2221ec0011b61034600080d0887700047e64439800243ea100c001040110de00088c6877700041dd417b800205ea08fc001023d04e60008138885f0004221442d8002404212cc00104b110a60008e5e884f0004979441780022f0a205c0012365101e0009158880700047f2440180023c821ffc00117c90ff600087de87f7000440242f380020bca1fcc0011d390ede00083b687e30004c2843e980025dda1f3c001288d0f9600087c487c7000486a42f780020bda1f0c001084d0f7e0008caa87b7000483143cf800252ca176c00105d90f2e0009276878f00046ab43c3800235521e0c0011a9d0ebe0008e76875b000483a43a9800240ea1cfc0011ed50e0e0008d4c86fb00043b74379800242621b6c001213d0dae000904286cf000485143658002392a1aec0011cf50d5e0008f7286a300047e942f580020bd21a5c0011dfd071e00081c6868700046ef433b80023a2a19ac00120bd0c9e000905c862b00046a8430b8002) (ReplayFast.packedGroup 6 0x32c01b87ab110e1bc435580ad01b204dc034806f1b8a146206cc0370192034c9038538815b032c01b83471bd202b429c80c9240d019605480cb006e14fc29b8507019600dc032804f26c614e49e1842b107e5eac443834080cb16b406585fd0a6e16e401b863d0206143c33d9735108a212c45c92dd09621cbc3818ddb0afe14640b4817900ca1352030c1c512ae1f2c87480612bfa378a01ec1932f8a433c905803d0da9032e8c784d68173156c05440b58b7e02a2059c67104160bb417b869d0cae02ca057c28904b200aa045c5271f4612f42b980fa80f302bc03ac037147d016e1408242805b232405440258be24d4a001c025062e000c02d83dd0059016e18b800306ae42ec03a821b0cae016a03ac02500060c5c016c60107dd000e2548003005a009403c83ef0b3e18ec03a983f0eca020e17d88be80f3000c01684a903661e8c34e8025103a1fc43b288df040e4aac11a8b39258501d601284ed0ac602a417782f9117e133a001c2cf00060fc202dc725002a236a016c20f0007016c0128317000600b41f7825104f200aa016c52d062e0c44108802d0d56000c16287ef11121bc2001c317057a00b400181a9004a0c5c1f780750952050c1d740758cc602a41c281430ac61c941ae4003857a00b4331805b004a0494027800300ea0fbc03c80a90ac61c94164830704e101e6012822480eb00b40d48316800700b4331831705a6534c3b28002805b0af402d8025005a0c5c13283ef044a01d41c280a90aba1b7c1bc407581520e1409181430aba01d438888110f3e020c15a82cd04aa01e2041c71110221e7cb9e8241000901d636f8364805b00b418b405b862e09ac002402d84f20012012c025095100a605c8202804b009418b8029008e0524016807b00b6196caba84e312e100b618b80290292009401683dd07ce42ec10d402d805a133a02dc26507ce42ec06c86e508d900b618b802904ba04ec0a4802504ca01d4016876100b60dec00a87790e520f9a02dc047004a03d4401824f00b501d62f3874111be02d406580d906d21322016c04707820df407a8dad2aea1164312862707ce566c36e4029804a0c5c014802d00ea0994041837d01160f2400493b51b5901d639e804d0cd209e4029c4790e5d00b6267802504ca1adc35c83610c0a159428087c300f60bd2014c025041e009413286b70d7204841b083170e7a09e40148053005a0f9a029c247005b158c88940298e7a09043ed837f0e9e0c5c13c826b009a009413286b70d7204841b08123005a127420182af034e00a402980750f2e4f1c3c78563064e1b9419a41218cca009418b81210e7a013413c8dad278e44ec2b196270dbe0f9a090c757004a1dec17a82650ec20fe421e802b050a5b94045c365057e0d42041c8df05e90146104814f00f6193c049402588be1984012911308ba115c00481b30241009622f8661010613a424a96832b3a5764012834b307e0c5ca698471093211cc324826101160d0c25481230286092c3af805106260dd410c408b893211c4c1f8473062e0ab4159808b0ebe05b2045c2b304c25d9c3ee879d2e7a09140a1838481070c5c1e78083000a117c18b866109e60e0c23d821521b605bc2ba81808107020c2ef85e50cc20f3c279838301161afc42180148117117c33080830302022a10ad16302430054045c8db0429020e33083cf08aa117c18b8209045a08c413c857501065a842da80bd08f2459c0458a79071204822dac317029e0e122bac75f22cd12a61c283168707178c2ee8382879f117c33083170e4a60fcbb894d32bb21a6c1e793d50ef611f224dc4a9015111f61b484850a620f1e2ba8037165d076e2ed895503b502be05784be878715ec1e04317862e0372101c203099d0f06304837c86c30d842da43838bd6126a177c3c7078211f417742f985f20e0c23e83c28c7f1d941ef463b8aca1decc1f462d8c12080c1be439f8e86133a112c2bd044a11f41cf43af856a11f41d7414d85ee197c3164127829a049c027425d828a0af4015863b04ca052415b86e5044a0f7412e463b9b6609761a5825d0575111666c84450eb242ca31bc1990e0118d60a2813f02960ccc11c82b70f8614bc049442d8bc6078a1efc2ed07be10b445f46338e620eca316c2f72b7a0bb2311d26b2171186e0c785b3075654920f4c4650151013e027803703d21dec8dd89e88b6f227c01541e9809e00dc0f489e68b1316dc05444ad895a163c2a98588847b0a6c14c823c84df09bcbcb82f68a3b1624037851c8af315e401b8ac28c33293401b851c8427071c0a282f4819f033c10940b1819e02c2066c0cf0199009e06780268093033c02441a9819e06a2019c0cf006502be06780ae84d3033c1344273819e09ca191c0cf0645013e067804e87db033c1f6447f819e11fa0e7c0cf039d0506067814086df033c1b7441d819e1072256c0cf09590da6067836882b7033c0ad42e9819e0ba2043c0cf010d0a7e067829e8c03033c46e4485819e12120fec0cf03f9132606784c88693033c1a44347819e0d1a0f6c0cf03d90e4606783908bb3033c75245cb819e1eda2e4c0cf1f51171e0678c868b8b033c68945c3819e3e722dac0cf179d0fe606783f88b3f033c69d459b819e24e22ccc0cf133916560678c4e8b27033c607458f819e314a2c4c0cf1445161e0678b128b07))) (q (ReplayFast.packedGroup 6 0x13c190800501820f1c04393890cf6031407c8115061e08cc06580a9039a1c7401580cd84ae207c10e819c8197015c01b96a12186163a062c03700ae133c88c814125ba22e444680c3009e0c8404393890cf61fd43d788b7009203041e3819f019608a4048867b0189032e69897e5018b1c7420d827e818700dc26780050882030402b83c7022220e498c858f02820a4438c80c514e602a496e80cd117222340e6802b0e3a030c0e140c580ae03041e38111263201240a08037303e22e444684cf000a20e42c7819f052205ac05480cd039a00ac061821d04b61a1436d40c39f0a0cca060c507054502fe34780a8816f00dc0e4836e816302a42b3804e81474d8c02740998132013a04fc03708e6027c3bd94d903da0dbc2af85431eed027e2398037009e17242a8850f0de215e4355809f0aae31a49da90a6813f1dec2e3409b8ef60182049c1cb2505024634785bd21d200dc02783210122072425685330dee5294131806100d2474cbad844b2bb220d40b4838b039e05e40584091809e0c8401b805701220f1c17481030ea222bc3c381330d560a2c06482f5043a0a42048c057006e15548998ef50896145c6f181ce80db24a40ef40558ac202a2022c0611e22013a021c0050af60ee41be404182a2013a01cd5d9007100ee0b382fc80733dfc01c803b01364daa01dd36b000a010409c8039013e08a201cd4bd008201a422580052bb23dfc01c913b08b23f8431286270c5219940c2803b0086013c09c8311011e11fc19181c1084a164c6f1854b0e25010e0c282132b360a6439c8df908fe070487284250b2616041c885311dd500ee01d91a1013a00acb95809d0056084c09f82a92a3e0f8c2e980d91e3100ee027945d05ea010c047847f0382048401d4043884e182c30386ef07c610b201dd2cd0b2500e6aec804122761c84014c12907190016002803b0146000c002803b056200e41dd877b008600ec022837d0052086a022c003000a00ec158871d0f8100ee04987a3008a001401d800300861d0c048813d0cc6255405b805507aa4b0c260977080ab075c09e89550cc600fc116826d04021a7405f80c50bda015439280c100da1e62060c66309421c9205bc1b30127001401d80da8123001401d863e808b001401d80030086024a01dd427000600ec01c804f000a010c05b8159002a13c427b84e503b601143ca859d01223cb429280a901820c941348314818317942f18d271a5611dc27a40bb8eb2226205bc0393079024e3ca83de810701342c581d88073020c10d80830072024c00294b903d5024e05b80830072024c070871d0c5902de041821a812700e400280e70106038405b80930c5902de01c8083000a010c0e383810fb60df406b80ec81271f040f540838072024c07081b3012600e436280e1000600ec0a38083008600546d9943303b619542bb875f03f607ca049c039000600ec07a82d901261e5405b80bb00861d643af87988127001402184448107056443a4039800a028c01c80050086024c04180da8127255409e80028073001401c405189d644ea002c051000a086a028c0511f96000a028c05101260b9415b4093847200160288385030e010c46f809300061f0c0d980c30b2e00141c2814b04ee027430f8634812700141c280510006052c13b843a80a305b405480510aa2013a028c05102da1dec056406789061652028c52d00a20dec03380930ef203040658475081503062968051012605b4021911309fe0794830409380ce14b4028816d01520054060816d2225019e296805106f6019c00a827907ba0352033c7290c590146362804307061d7c028800302da14b40a280670ef6024a033c60d025e081a028c0430bca177c0288fcb117e0052028c16f00a206cc00a405182de17a4362816d0a5a010c028943307d607ec472887300ce491c04940518bd205b429691350fb601340fd805082df177c2f280430a5a02f4859814e82db0e14002809d00050566104820d002901be2c3853b09f1010e2e986090c0e010c296815900de11f4056956f08ca04fcbed800480df1d9403780a281b355bc23e406f8eca182403780d882b31d9430480d92bb2010c2968607009e60f40ac80a901460cf413b8279094d05662a785450909048602784ad0a9600dc124848481b303643b281ea81b31d9402186070c12174c1c2852d08fa02b49ea956f2b3604ec1e440ad815205642a18484808702b40648765041e010c06c8121000504962e781f68243052c1f940d9815a1d9406480a280871d9405680c9008610ec00182770009035e0a380028197051400140ad8c1202b4c1e80cb0eca028a065c385015b0b3c0c3831680df52e410d4065869a108a030c0cb006e01842b48275068e035c065803700c215a42d5853e80c3032c01b806f0a7201841a480650a66013a032c06106921b7c065803700de14e4298922f00c90186032855b00c24f542e9956c80c34ed4032806f13d60194232860b019600dc34786832ada174429f9177033e065c1a3851908320182037c88b00cb032c01b8065069201bc3f2855f068e02b430284b729b2146420c853f02e617f4a2a81770f96032438440ad80ca0d24037855f019600dc29c85d90152150c7c593b508ae3df2037c06f019600dc8f892dd09621844494834723d61efa037c04f064202a42a880650692) (q (ReplayFast.packedGroup 6 0x1d603a84be815b142c01b8b048157141401b8a46813f1e2426340938afa00dc527408b8a1a00dc4854087835613f203cc511006e243a024c005114d01160ac86c2807b113c4a2400f808a00f43c98049000a021c01b8045007a01e42628179001e132c2fb90bd10de218c381919b022648942634087806e011401e8079098a05e400784cb0b5602dc13e90bd004a21bc05488670e0622348b3802b004e0c6c37884d1226101e601b8045007a022c263800f0996021c97380788117003c022808b0b9a00dc01e84cb010e01e4471879281170d340248005001e00dc01e80450996021c03c925710c247c42cd871d071a1dd4113808a810f003c267800f008a00f43c98037099642f443190e910c247c42d585f7000a1c7412b92dd0cf6131c46588a3004e00ac18d806a808b10643e88c510f7e003c267841918a207140078037000a1c74022804f060260ac319858e808b021c38e82570cf6001443b8037001e31442b78197008a20e464c858f015202b42e18929105a212c2439201285d021e0078037010e145c0c7809317820182049c00f006e021c20c8517031e1a343e988bd0f9a48f42cc81c5000a1ddc96e85850282024c269834d0e3a029c33e889f071e089c01581690d9a43440d694ad2a3253ec46a40938832003c01b8e590add021e9ae804518e20184002892910c227b42f9804f10721862024c00f099d0116060800f18a20f1a007c77b008a18440078061060a1efa022c00f007a00dc20a83b5084601841788a1b0c2202ac39a8603008a072c06084bf25ba22dc8cd880721d247443c8978f02020a54a298753267a0a4c25a836f0d621c0c37c889501861c3a022c09b008a003c1da803d084628e41a28197082a182cbc78ce710162034bf28363108a22348d180a92f56027c209804e808b003c1da803d0846105408b400f8ef600f401b8045070e01242af800f010e131a045c405035d021e01e80610e660d34301803706b65fa42e385d3079611442978405051603e4b6888b7117247443fa90f30e9a0c34381831b0b6d003e01e8045070e0124043806101260d3401e8087038a157c305835b2fd223142e885d30baa175caf685b90e2e0b6c153841f0a5e022c1cd96e521e248cc1aa800f0d3a000c41d826f07cd022e2e9852f021603e41d086cd031a16940cd852322921de4045872f0c56089c188814c812700dc4b58504811717442028397084607c43108450810f157c30581970b765eac24096130ba227f41d180652af5012602280c1006e01242be81970b765364bd5859524de00ac05485830cfe5a5a024c061007a03044b58578808b0e1c024803d006e0114263803d009e25341b7854b006e171c2e480610e661bc444394e7069a2714942932b082e5be4b72852a80930184027803d01823c442bc403d81820a4401e808b018200dc01e80870b2a012420a981f116e4744a29809a812302a4880804e810f00f402480c1006e160c043809101260f3496e8f85116e22e48cd90e9111a030c2be85bb29b2013c0678ad48187378c2258173039646440ee80610192110a049d1eb05210246060803d006e160c024860505221584b09857d012222dc8748de30896024c1e68421069a047a049d0e91bc6112c8cd81730bfa15c40e5873b232207743c88061019207fa043c0c1007a00dc2c180490c0a0a4438180870ac2584c2be80931bb5021e38180c1007a00dc2c18291015216b40438093909647c4048d2dd011747ac1e640878bfa00f406080371bb615fc4a4857c807b0124148803d010e1f94027819f0c1e00dc2dc877b23d60184190809101521544062808b0ba218142d3809308c216b406187030e5e19ec0fb80f9019614743d640cb81a62362062c0490fca013c1488091015215443bd806123d6067cabf85b9007a021c2ab8093115207dc0fc8115023610142bb86d501861c0c10b8003044e0e4c1c68169068a0cdc01b907f0a15030e01b82e10a1618640b982aa811701243f2804f052202440548551033e55fc2dc803d010e183c061808b18ea33bc55780c50d3e149a062c5e7097a0692045c0a90aa2067cabf860f19de2abc34f85270116179c25e871707ea15cc30b821707da3662061c0490fca013c04880a90aa216e40cf860f06da148418a85a68123067c2dc855b260a1744bf44087833e16ec8ca91a703ee05fcb8786d4807b0124148860f0bca021c2dd91a727ae05fcb87803d22121b4a043c049012217943f2819f010e057cc0480c30b7204b4214804e818701242eb97e8810f01240e985d70fca013c04380612fd2155c049883d0c3205cc19d4093806e16a489684468123175cab640878ef6012202bc8a10055012614880c3009e00dc19084cf00ae44640a092dd117222340248087053e4e24378867b0d561c742138124810f012401b8057099e44640a092dd116e466c061804f01820f1c86d80930b1d0126043803700ae133c88c814125ba22e444687f5116e466c0e580490186013c1908005088203041e380f9022a146c28f830f046603140658517012204843659157019207742b740cba32a114c36a4091806e015c0a092dd117222343fa87af116e0124061804f0a2e0c24048802a818b013c002803701520a7c0e69389005619ec38e80cc810f00dc02b84cf2232050496e88b9111a1fd43d780490186) (ReplayFast.packedGroup 6 0x23ba093c12505e60a1c6a181268247182409285e1089e140a065c00b0eae010c0808125000a11ac01487291672137c36f8152805303ac071800d0bca177c0b280290dad010e0058609024a003402185e902ca44340eb83d707a6008413395a30b1608dc09840438016010c3a180458e8204f2021c2fb00161ca43bd812516b2010c36f8f9480870484002816d0dbe00ac00cc67f1f21004e0ea847e8017003c3048005001a0004089835f0026002c23f8045016e006402184790b8204cc21b80e9045e0b740918704808b0034000811306be058c3048125025217747fa8427000a011408085a70196034c06081670266051433580a585ba3e52022c125001a0004089835f02c6002c7fa84270ef6001400c8045023604cc09080e88033003c23f800b0032004c08980a50cba11ba052c00502fe0884334802b026603a405280710cfe0b5a0bfc1290e82044c1548020812b02540bf41b385960b7400a40e581ca088a0d8c61f0ba6044429285a523c906b601581a182ae027a0bfc089004505f60ca8081219d05d6be2802302fe02340db415b8ba6179c1be4141832a06b209bc551056d04d606d81c282570304054411589d2116a083c32101b9032600784f881670d6c26740af801e136a056c00f08fd028e015809f86360372045c17d032206ea03cc00f03f901de1db828f0049017e0f480d9020500e68b581a0806f045401c80a8805318740d640258146133c01b808b014606cc002814100f229fc43190e9004a068c0598077074e056c10e871d00be00a41c580ad009603ac09940378146050403c8a7f10c247c40d980370b2217143bb40778146050403c8a7f10ca48f42a680250b6647740d8807700d205d4057815a811700940518141036601e4015807380e629fc2a6867f10ca4bc491e9739025501e6051814101160f3429d8078811707a4064809f0116028c0a08107016e067c30785a6820f178467785250aa60442064c08b03660c7c05180250282041c20683cd0c3607a401580b7017e1cbc08a87030e3e02ca045c52d00f3028c0a080252172219c446886d24d221848f881b3063e00dc03c808b081e1dd41e280c908621cc405683a702521c740ad40c9863e103c3ba8a0b0e6e4acc37986f10e4e190c3579216815700140748138814747f40d940878182169a012c0ab004a050405181b3006e021c05680c90a5a01542ab83cd08c61dec2e283c51935032601281410156021c6fb80ac810f06cc05580250282028c043832f019202e41e69405013503260d980250282021c29680370ef60f14055802502821dec03086b5240605a405985ad04be1c0c9d040878156028c2a582b6804b02ac98d80b3004a01840d985ab05fe583a012c1b300d2028c2a985ab0be2185443292f1010e073c056886d0f620cbc01240878b5617c405185530c2a21b43d8886100d202241ce809500560cb40648a750a2a04d407c80872dfa027a043c0a3032e021c29e840510810326051839d00560cb42d585f10aa6185443687b100d202b4012c1370192480c0b48024839f16c42a0844d0e0607d424340d7a212169c05280d6838b07a406c8528815f02bc059cb09006e111a057c1b30006028c0558087015e05043bd80610bf6257445b88bd21d249a4059816d038902ce2d7800301660716505802a816708743d08237039e1d1c059834f038902be05180ab217a21b4934886123e2000c505895d005601840b6821d0f421c7401480af01ca02ca0e7c16d052d072e29693f110c621b4874926901b20c7c0f7415582aa03620e4c3730759071607280df0045070e074804e8147028c98d41c1800a03a409740a3814606ce0078514814706cc2dd91a702ee026401581b30cfe00dc0348169161250dc05180ac8373042431b41b3813200ac18c8177013200ac0a08037161217c441541af8212008a0d6c0c30b4d009643780250e06112c09941ab8132433a0d4c0bf016e07a405441a5815255d4081405f843a017c0cec0b7017e1cba0c3c1e90a49048e091983a814b048c052418182464282090c1230241028609180a082f3048c2b54157824608a2027c157009d053e0a7804e81b7036c02740d981b2013a04ec09d009d0216042804e82ef112402740e981d2013a0b9c565009d05c62ac804e82df157c02741438286013a0a4c149009d04ee09d804e8297052c0274147828e013a0b6c333009d0436086804e821f043c02741118222013a084c109009d037e06f804e81cb039402740818102013a046c08d009d042e085804e827f04fc027416b87a208f20b3c5a12319057e0c581b882b30e443744151800a08aa0a6c26f2a3100962d58024828b04941e1413d8df605c2028c6390be9011e0238050803f007c1684001800a000209cc0050a2504ce0028442825f04948ab4113800a044a096c005307d04a600283b2814f00140534125800a1b2a052c47301490486239856c823f11cc22b411b88e6117208bc47308b102a625580a8822b128c0544103894a02a2080c555015103d624a80a881cf125c05440e188aa02a206dc563015103662ae80a881af123405440d5891602a2069c4890151027604e80a8812f025c05440cf8d0e02a2066c6830151032e24780a8818b124c0544085810a02a2044c0890151025604a80a8818711a405440c188ce02a205bc5bd0151)))) (q (q (ReplayFast.packedGroup 6 0x182430284ce810b19a4026801f01160212038c669009a007c4aa844f00e20502042c669009a007c1048023032a06fc08d8094809f013c041c21d014501c6015832d00e20ae2027c04f00bb08740ab404f809e0134334805d00cb046c06d405d81d2020c0a7404f843a00ac0278143013d013e04180e900ba3f0416f804e80bb020c0438955009a113c10484e100ba0214173843f06a606bc032408581d20b1c027405d92aa0134334844f0412017408788f9058e0a6c24f8c3f06a9020e074808712aa0134334844f0412046ca6880db010a162c04180a1093e481c5ac84ce81430b1c47c408780de0dac1cf406f8cd2013408d4063830202fa007c00f00dd016e007909280ab003c1394043801e171201fc00f0b0d00ee0078b2c8073003c599402f801e247a014c00f14a500860078b14802b003c26c4013801e1332006c0050365002e005877b000a005401080290e360034009802f02da027409a402f801e11fc15b855309f22ccc52981590869004e09b8125000a02ac0b68491023500360078015004200a438d847f00161dec3048125000a003479285c1005e17842ed85e70bd212dc25c84bb07f2152401c803f002600ec17b855102d900fe3048125000a087c011811b032204e42d382dd02ce0c0a01cc39d025500be3048125000a04bc27d80eb0dae046c0c8839d275900a6007847f00161dec092800d0002044c094815b004a1d040e0815f001e0adc2a98b3309f220645294021802a0034010800102521d040af81848043001401c80eb2e7e00540058609024a1d5c3958729030a00bc0149281007e13ec2ed85a702ce0c0c23582cb004100fe27182a10bda0e742d080a88073002c092800d027204bc76281851ff2012c2f085db0972056c2e080230a920a840c88086802b003c23f800b0c1204940068015007204e49858ec51ff244ac025802302c2015201cc00f002a11fc0058609024a00e409482eb007e03b201cc00f002a0014075973f08fe18243ab920f0ee600bc9408054802b003c015847f00161dec3048125002a04e405d930b22560fe436f803b00de0e9408c401580160494009920f225603b40944013801e11fc0058125000a008404782cb0e520c0cb72805a8017003c09280050016004c00a847f007200ac02182c7077e427439485092dca0932021c00f0142018c01c802b08fe0054009800b065a00143bd872900aa040433f804305960b52050c00f08fe002c0b8805480c7002c007810508fd0166007847f030a041201cc00f002a00e423f80130016182400287570e521dec082818500b203a407582cb005e5cfc144928102420e7202cc105024a001417b816d0086040402ac6df07b5010e304812502420a849f44039801e11fc00a8013001618240928005001a0b4416386670246087c01c80db02e2010c08d850327c2176c25c872b0e521524143931d047643c4284804582ba008a021c03901b6001410f80150cce004c168826d00161824092800d02364f843664039800a00e4009401f823602d200ac013002a010c089801f225604ca021c00f001603dc23f403fa25603da00ac00f0026002c23f801501ee036c0028039858e041a00ac00f08fe04a43a085dd0bc604942138113001a0004009800b0c1200e46fc801503c500e6092815b0026182400282d104ce088408d8132802b057c8694013801618240928005001a00540098043000204a40ad874104ce01141108039023604cc16e815f007d01163048125002a010c0ad82670026001411797412256252c07482dd005619fc19682d48087004c00a8609024a010c907912b0a0600ac25b867f0e521b7c1b34043801e1cac00a86670026001410f811b0072002c3048125001a1d5c394877b024212dc281847f08d600fc79285a30dae15dc94084af005e142201fc00f08fe061419084008073049400280e902da0bca009c0b70202036c0058013080e074c00786df29ea1a9c732402982ba0622009c101007e0114092800d0072004c00a8055020200fc1df80450c1204941fc80c100520bcc275849b073a061201fc125001a00fa009c101024a0034009803f800204a40ad87410dfe1824092801504ce00141179741225618944a586d90149004e3ab8101024a003400980398a921b7cb8540138e5200540608013009a00fc24d401381821ca408080150016568c009802984d61042009c00f08fe049436f85088017010c05b800b0eae010c00280390042004c03180291672137c7fa80eb0dfa1ce400683590dae030c1e8813102d6016432c849a80c7004c002800b0dfa00e401087390086036c304812505ee140c25c80a100c60e640ab8097050a033c13d40a1824a182400985030972176c2f0800b008600342d380c10a91018e006861c802700e4010800b0eae010c00280e10cca1374069801302d63fd2009c00f000a1bf401087390c120034363806300260f44a7081fd1ac5004e0078609024a034400940638bda0f6470140398086002c3048125001a032c091806304ce140c09395a301a6039c2ef8165221a00e42c540638196048c00586670086040406d86fd001a176c26e84b9054a030439486df0b4e126c33c8063032e00fc13680a0824f048c00586670eae010c08086fd0c120494002800d04ce140c2f695a301a603d4073860f024e09ac16394e12e16) (q (ReplayFast.packedGroup 6 0x46a445b88b923a222343a686ed0e0619ec261401b8ef6003e00380131a4a0322003c009000e03242a385b3291621848f892dd0031001e00c80070036003a00ec0b90c3e174c0c3400f8222003a00dc00906ee026a007c00f0bd205bcb3781b0800f002400c873b007e067c0218007003603e40fb85d7154e024200dd2550011003e0b78111249e06c2003c321000e026a005c0af056d002600d80090016003a00bc0b50151003e00b800f0062008c033801925ba22ec914801d2f6a17a4033804d00a64fc4309852d0059007607c8111004a2a0c026400f801e008c03385b30012018400e83a7075602b4015871d0339003e01180670b6600240308017007a532443091f125ba007403d83a7001d005e00b80090175008e004809a803b0c7c20780f0802f02141de804c8013006c00b80090346000c011816d0056007415d402380360c7c06e40098062010403380510036000c01a80851b8a002404680810132013c01140358b76014400d8003002e065c86781ab011a0204015804f00460cac04f80df178e052c09f803522a6187a020c01b0c22000c0188197219e06ac0bb802b007a027c0a582b6801300240c9805c807b150c2a68066805b061c0524003a3fa00b42a982b70166000c05a80ab03d2001400081ad073a0162001c041035a00b42a982b70166018c2678003012e09dc01e871d015a06140ea404faf8a5f840b083fd01590016002801700c100b6033854b065e013c20e82b701fe10340d680b3017e000c034839d076200a2001c0b3000600b2027c0670a960cbc307819f056e02ac05981e9016e169c2f28cd719ee013c0fb402d815600040f4802c8177026c033400b80c2002c3bd80668017487402640078016001a00ec00b0039018e00580628167002c0c040af80165452055c00b02f100de00580368153002c0d240a780165762052c00b08f9009e005802680ab002c02a408580160dba033c00b0909014e005975480a3002c2e5404f80163ce2026c00b0b5100c60058618804b002c033401b801602ba00bc00b025a00c2007c02501590036202808500f1002e00580170165002e00b800b0c120494007800d009e1402007c00b0e3a001400b81250036038c304800b07ca0df400780ec802f005c01581a100a1005e02684cf002e002c10e8053001a13c427780e30e3a0f92012c339004900ce1da8032814319f40124095887e0092047c89f0049022e053802480870ed4021408991f20092043d569004902164b0802481074c64012407b8e86009203bc34d004901c61da842280b302fc24d4053809a005c0008053099d005e0288205000a133c02885570652005a028c05100e2001402c407180a205cc267406f82fa05d2032c31f0191016600080e900a704cc38e800a80a30d6c26781c100160494027c71d02b5011e05a8177020500f61ff80108037006c27f40358532009200dc03d05ed001e0579405007d0006000800701ce03149eb400780360c2c59c800101ce03d4003802b007a0a1406980c507360e542d3857700b23d4419f401b80f247840214019a3c20092003c007003200f400080e701ea096200cc24102ad001e003800101ce03d401e8019006a00aa003c00101ea031439780190002036c01e8665113644ec02380070012006c0ea871d0159006e11f862f0c6256ec39182f506e20aa200cc00101ce00f407a816d051100460478393015900060008019007a0754056838b099d00060298051007a012c027806509d60bd414e842f00360a8400c801102ae133c000861704ae52ba008c05300a200f4025804f00ca13ac217801102da052c015806f029a05ea037c04b002201bc312811a80df00ac11f803480cb012c08b40538096139c08b40518542012c027805107c600642674051807a012c027801900a60604275805080a7012c027803d00a613ac0a4845b29fa071a029c04b009e00f4028c2f50552189c08d404f8cc2045200cc77b009e05cc0b7811f007a198432d805102da00ac077801880a30bdc0e38f95028e4c74141404f809a3f84030804d0872013c13286b509021862027c661023d01362ab82a2807b01ec01e84cf00165762020c31d01b900f600795d8803b02bc1d58618801f01ec01e80e9003a013c4aa804d0cd2020c16f82c70082003c23c806f1f32108c03b400f862200940268209031a18740cd84bb00a2031c09f814302160adc007818306760aec15e8409034e01d2028c04d0cd201947e0404181060b1c01e80e9009a0824020864b03a20424b60404181060b7c01e80e9009a082402e8041029604fc7e081e08083087401e80e90412013402e866900a60144011810d03c2046c020405392aa014c037c04d089e2e02029c04d0cd2014a02ec011037101461df837f268100f610e805d0145007e39780d50b4d007610e8955009a19a4227801f003a01bc0bb803d036a035a01ec209003a01bc044803d2fc21b5a01ec01d00de039c04284bb025e02ca00ec01d043a00f41df81b6807b01c42f5806f041200f40ca81910dae133c05d80f504ad00f62678669009a007c4aa844f04120004028803c80e319a4026801f043a082404380e905ba5a4403886d6810f01bc0438669009a007c10e844f011606540de83bf0252133a045c95504125a4401184bb0bda02f4214804181b6010416f8fc0810f) (ReplayFast.packedGroup 5 0x24c08891f125ba020a004c01100420014007800b083a005453f8861107e009c00180350af200343c98033008205a438180790012016402b80ac802b003c005841d000600f403185788017000c0c980870222002c00a400f801e00fc0c98023005a0f1c00181ab00560c6c33f8054805b000c0118193001a00b40a5931a805b00140068001000606ac0158039063600b41d440238326000c0058111009e22a40cc802f00de5e82005c0230015013e029804f096600aa027c03302d2000c04c81b6807f0014007841d0f2600b40198041009605a43818579001a000401f802b11420724056403f80a612ca00ac0030029003e001803d002a003c20e4015816a0052007c00f0af100f606c800c8023013c0108011005214d40494011800a004400b800303ce0144015809902da017c02d83c7007a00fc424867b0fee0c3c119828680a300440f3805100bf5ba40094051802e000c02d83c700be00fc12982550cfe05dc079404f8006008400680d90a5a01a40088017009e014c2d88050809f005c01c89291096221c02782e30de5016633f81cd110e22448f888330eee163402c4069804200a400181550019001e0398006801300240e5800680cf188c00340618866001a00dc01b00c1018e003892d0011017e08e800880bb23b400440599432002202ac07d00110146bc68006809f17e4004404da5da001a025c28d0011011e1f08006808b50bc00440418a82002201fc07f001100f6aa88008806f465c0034035a7860022019d3c1001100c62688008805b113400440258756001a011c5430011007e2a38008803b0e9c0034011881a001a006c009001a006c0018023000a05b4030860d03d202dc01b80cd004a04fc085810f0276017c053802d003a1ca40c58011003e012c022402d814e00141fd4025803601840f480b7006e1a840e240238146008c001809d0351008e00680088043006c04d401d8b3a3b9a00dd1bb000d005e18f80068007000c003401582ee4e8a009c5f3001100362a182b6800f0024003800d0192151c96e88bb24524fc4010400d801a001c971800907ee0182007c96f0011001e0048007019200640368012800f001c006c74b0135001e0048007002a018435a85ff0e66133c00696d1116e22e48e8888d0e9a1c0cb518007002a003c0bb80b1036e1944023804b002d003e0048007002a150c0fa86ec800f00240038013031e003c00d852d0a96150c02a8589012200740f480790042174c2ea85d70bde181c07c852300c24ed433a86b50e6646a419888b7117602b48e891a30e9a07c4381803301120b04397401b8012003c00380130036018435a85ff0e66))) (q (ReplayFast.packedGroup 3 0x460028009000605b400880ad003a019407e40118036001410e800302da0b0c007871d0d0a067407d815100ba109c07286d1078d003e002800300020044007802b02da01c4023400f8012063c0074011883a00049728012801b002400f831b004a019a000c00d002e0002006c01b000a002c03d871d00ee0284047818b01160e3c113802b295a1b3404f911d01290006001800d056e002c004801b015a00740c280010ebe0fa2000c00500023d8c79d8f5d006205246f7400d8a5a0034052400f8636009401b400b8346002600480210052000c005803d00c6024a005c009002201d40018021005229fc430883f006a) (q (ReplayFast.packedGroup 2 0x1400d800302da1c7410e80490d0a054407240018012006c00280010022004c4369269002e018400a80ad02d21c74450802b0086003200ac0090022004c436926900c202b4004801b0e3a004c43190e90b66014c00f806b0cf61cbc05b804b008a00ea008c00f0032004401580430e760024012831b0099) (ReplayFast.packedGroup 1 0x8400480030022004c4369269001e067cabf8001007a001c0158005015a005c03040058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37012 : (runProg 6 (evenMask 217) (s37012,get4 s37012 0) p37012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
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
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h56 h63 h64 h78 h80 h87 h91 h92 h106 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,Z7586,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1570 u78 78),Z5501,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2338 45),Z6933,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z172,Z3816,(R (R Z7745 u55 55) u92 92),Z172⟩,⟨(R Z1037 u92 92),Z4961,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1858,Z5962,Z1858,Z1858⟩,⟨(R Z2652 u60 60),(R (R Z7174 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z309,(R Z4128 u78 78),Z309,Z309⟩,⟨(R u23 Z1154 23),(R Z5138 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1993,Z6302,Z1993,Z1993⟩,⟨(R Z2942 u123 123),(R (R Z7299 u16 16) u80 80),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z506 u78 78),Z4528,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1343,(R Z5279 u106 106),Z1343,Z1343⟩,⟨(R u43 Z2210 43),Z6758,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7379 u16 16) u80 80),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7628,(R u65 Z32 65)⟩,⟨Z922,Z4859,Z922,Z922⟩,⟨(R u91 Z1610 91),Z5708,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2496 49),Z6969,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z188,Z3866,(R Z7787 u30 30),Z188⟩,⟨(R Z1089 u87 87),(R Z5015 u106 106),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1883,(R (R Z6038 u16 16) u80 80),Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R Z7193 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4168 u78 78) u106 106),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5160 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z2041,(R Z6456 u92 92),Z2041,Z2041⟩,⟨Z2990,(R (R Z7318 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4584,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z5342,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u107 Z2235 107),(R (R Z6777 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3372,Z7411,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R Z7656 u30 30),(R u65 Z65 65)⟩,⟨Z989,(R Z4905 u78 78),Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5741 u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R Z6999 u92 92),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3976,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1117 u30 30),(R Z5065 u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u109 Z1936 109),Z6186,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2769,(R Z7235 u55 55),Z2769,Z2769⟩⟩,⟨⟨Z386,Z4228,Z386,Z386⟩,⟨(R (R Z1252 u87 87) u120 120),Z5200,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2060,(R Z6550 u92 92),Z2060,Z2060⟩,⟨(R u109 Z3139 109),(R (R Z7336 u16 16) u80 80),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4733 u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1493,(R Z5403 u106 106),Z1493,Z1493⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6839 u30 30) u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3454,(R (R Z7444 u30 30) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7701 u30 30),(R u65 Z127 65)⟩,⟨Z1005,Z4929,Z1005,Z1005⟩,⟨Z1784,Z5781,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z4064,Z277,Z277⟩,⟨Z1135,(R Z5091 u78 78),Z1135,Z1135⟩,⟨Z1975,(R (R (R Z6256 u16 16) u80 80) u92 92),Z1975,Z1975⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z7261 u30 30),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨Z2086,(R Z6594 u30 30),Z2086,Z2086⟩,⟨(R u128 Z3196 128),(R (R (R Z7357 u16 16) u80 80) u92 92),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4760 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1516,Z5465,Z1516,Z1516⟩,⟨(R u109 Z2322 109),Z6913,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3498,(R Z7502 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7593 u92 92),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4805,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,Z5603,Z1575,Z1575⟩,⟨(R u109 Z2363 109),(R Z6937 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z176,Z3827,(R Z7757 u92 92),Z176⟩,⟨(R Z1041 u92 92),Z4982,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1864,Z5974,Z1864,Z1864⟩,⟨(R u124 Z2668 124),(R (R (R Z7178 u16 16) u80 80) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z328,(R Z4140 u78 78),Z328,Z328⟩,⟨(R u23 Z1162 23),(R (R Z5142 u78 78) u106 106),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R (R Z2017 u47 47) u55 55),(R Z6314 u30 30),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨Z2963,(R (R Z7303 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4532 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1353,Z5287,Z1353,Z1353⟩,⟨(R u43 Z2216 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3321,(R (R Z7384 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R Z7640 u55 55),(R u1 Z37 1)⟩,⟨Z930,Z4863,Z930,Z930⟩,⟨(R (R Z1646 u16 16) u30 30),Z5712,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2508 113),Z6974,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z192,Z3875,Z7819,Z192⟩,⟨(R Z1094 u87 87),Z5024,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1887,(R Z6066 u30 30),Z1887,Z1887⟩,⟨Z2731,(R Z7206 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z359,Z4192,Z359,Z359⟩,⟨(R u56 Z1217 56),(R Z5167 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2047,Z6468,Z2047,Z2047⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z581,(R Z4626 u106 106),Z581,Z581⟩,⟨Z1427,(R Z5367 u106 106),Z1427,Z1427⟩,⟨Z2242,(R Z6784 u30 30),Z2242,Z2242⟩,⟨Z3380,Z7419,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3688,(R Z7675 u55 55),(R u65 Z69 65)⟩,⟨Z993,(R Z4911 u78 78),Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5755 u106 106),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7005 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z4008,Z247,Z247⟩,⟨Z1123,(R Z5071 u78 78),Z1123,Z1123⟩,⟨Z1950,Z6218,Z1950,Z1950⟩,⟨Z2779,Z7241,Z2779,Z2779⟩⟩,⟨⟨Z395,Z4248,Z395,Z395⟩,⟨(R Z1276 u27 27),Z5209,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2064,(R Z6569 u30 30),Z2064,Z2064⟩,⟨(R Z3153 u127 127),(R (R (R Z7340 u16 16) u55 55) u80 80),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u45 Z627 45),Z4741,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1498,Z5433,Z1498,Z1498⟩,⟨(R u45 Z2309 45),(R Z6849 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3460,(R Z7451 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7721,Z141⟩,⟨Z1009,Z4935,Z1009,Z1009⟩,⟨(R u107 Z1819 107),(R Z5796 u106 106),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R Z7073 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z4081,Z289,Z289⟩,⟨Z1139,(R Z5095 u78 78),Z1139,Z1139⟩,⟨Z1981,(R (R Z6264 u16 16) u80 80),Z1981,Z1981⟩,⟨(R u56 Z2856 56),Z7276,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨Z1315,Z5260,Z1315,Z1315⟩,⟨(R Z2096 u120 120),Z6658,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u128 Z3200 128),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4766 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1547,Z5471,Z1547,Z1547⟩,⟨(R u109 Z2326 109),(R (R Z6919 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3521,(R (R Z7522 u30 30) u92 92),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7600 u30 30),(R u65 Z24 65)⟩,⟨Z883,Z4828,Z883,Z883⟩,⟨(R u63 Z1582 63),Z5610,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨Z2435,(R Z6949 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z180,Z3831,(R Z7764 u92 92),Z180⟩,⟨(R u23 Z1046 23),Z4989,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1873,(R Z5994 u30 30),Z1873,Z1873⟩,⟨(R Z2677 u120 120),(R (R Z7182 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z335,(R Z4148 u78 78),Z335,Z335⟩,⟨Z1201,(R Z5149 u78 78),Z1201,Z1201⟩,⟨(R (R Z2022 u47 47) u55 55),Z6334,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨Z2971,(R (R Z7308 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z542 107),Z4558,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1357 u92 92),(R Z5298 u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2224 43),(R (R (R Z6769 u16 16) u80 80) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3327,(R (R (R Z7389 u16 16) u55 55) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R Z7647 u92 92),(R u1 Z41 1)⟩,⟨Z934,Z4871,Z934,Z934⟩,⟨(R (R Z1650 u16 16) u64 64),Z5723,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6980,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3879,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1099,(R Z5045 u106 106),Z1099,Z1099⟩,⟨(R u45 Z1892 45),Z6086,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2745 56),(R Z7218 u30 30),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z374 u16 16),Z4204,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1238,(R Z5176 u78 78),Z1238,Z1238⟩,⟨(R u56 Z2052 56),(R Z6482 u55 55),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z3105,(R (R Z7327 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z590 u16 16),Z4656,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5374,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u43 Z2247 43),(R Z6797 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3399,Z7426,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,Z7683,(R u1 Z89 1)⟩,⟨Z997,(R (R Z4915 u78 78) u106 106),Z997,Z997⟩,⟨Z1755,(R Z5762 u106 106),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z7024 u55 55),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,(R Z4026 u106 106),Z261,Z261⟩,⟨Z1127,(R Z5078 u78 78),Z1127,Z1127⟩,⟨Z1962,(R (R Z6238 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2783 u120 120),(R Z7250 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z402,Z4276,Z402,Z402⟩,⟨(R u91 Z1284 91),Z5214,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u56 Z2068 56),(R Z6578 u30 30),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7346 u16 16) u80 80),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4749,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨(R u109 Z2314 109),(R (R Z6885 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3465,(R Z7457 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,Z3767,(R Z7730 u55 55),Z160⟩,⟨Z1021,Z4943,Z1021,Z1021⟩,⟨Z1833,(R Z5817 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z7115 u55 55),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z4092,Z296,Z296⟩,⟨Z1144,(R Z5116 u78 78),Z1144,Z1144⟩,⟨Z1985,(R (R Z6272 u16 16) u80 80),Z1985,Z1985⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R Z7287 u55 55),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨Z471,Z4452,Z471,Z471⟩,⟨Z1322,Z5266,Z1322,Z1322⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6715 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R (R Z7366 u16 16) u30 30) u80 80),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R Z750 u47 47),Z4773,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1554,Z5481,Z1554,Z1554⟩,⟨(R u45 Z2330 45),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3531,Z7567,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z7612,(R u65 Z28 65)⟩,⟨Z907,Z4850,Z907,Z907⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5630,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6961 u92 92),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z184,Z3848,(R (R Z7779 u30 30) u55 55),Z184⟩,⟨Z1076,Z5010,Z1076,Z1076⟩,⟨Z1877,(R Z6018 u55 55),Z1877,Z1877⟩,⟨(R u113 Z2712 113),(R (R Z7186 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,(R Z4158 u78 78),Z348,Z348⟩,⟨(R u23 Z1206 23),(R Z5155 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2029,(R Z6364 u92 92),Z2029,Z2029⟩,⟨Z2979,(R (R Z7314 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z551 107),(R Z4566 u106 106),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1400 91),Z5317,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2228 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3352,Z7399,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7652 u30 30),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),(R Z4889 u106 106),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1660 128),(R Z5732 u106 106),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2517 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,(R Z5060 u78 78),Z1107,Z1107⟩,⟨(R u109 Z1924 109),(R (R Z6170 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2750 56),Z7227,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z380,Z4214,Z380,Z380⟩,⟨(R Z1248 u87 87),Z5193,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2056,(R (R Z6534 u30 30) u92 92),Z2056,Z2056⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7332 u16 16) u80 80),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4686 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1489 u30 30),Z5380,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6819 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3433,(R Z7434 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7695 u92 92),(R u65 Z117 65)⟩,⟨Z1001,Z4924,Z1001,Z1001⟩,⟨(R Z1779 u106 106),Z5769,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2550 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z269,Z4044,Z269,Z269⟩,⟨Z1131,(R (R Z5082 u78 78) u106 106),Z1131,Z1131⟩,⟨Z1967,(R (R Z6248 u16 16) u80 80),Z1967,Z1967⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7255 u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z406,Z4330,Z406,Z406⟩,⟨(R u91 Z1292 91),Z5220,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2079,(R Z6585 u30 30),Z2079,Z2079⟩,⟨(R u128 Z3186 128),(R (R Z7351 u16 16) u80 80),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4755 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1510,(R Z5458 u106 106),Z1510,Z1510⟩,⟨(R u109 Z2318 109),Z6905,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3491,Z7469,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3794,(R (R Z7736 u30 30) u92 92),Z164⟩,⟨Z1028,Z4957,Z1028,Z1028⟩,⟨Z1850,Z5830,Z1850,Z1850⟩,⟨(R Z2626 u123 123),(R Z7140 u30 30),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,⟨(R u23 Z1149 23),(R Z5120 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1989,(R (R (R Z6284 u16 16) u55 55) u80 80),Z1989,Z1989⟩,⟨(R u49 Z2902 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z478,Z4515,Z478,Z478⟩,⟨Z1339,(R Z5271 u106 106),Z1339,Z1339⟩,⟨Z2175,(R (R Z6732 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u63 (R (R Z3237 u47 47) u55 55) 63),(R (R Z7373 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u55 55) 63),(R u63 (R (R Z3237 u47 47) u55 55) 63)⟩⟩,⟨⟨(R Z773 u80 80),Z4779,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1563,(R Z5488 u106 106),Z1563,Z1563⟩,⟨(R u45 Z2334 45),(R (R Z6927 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3553,Z7574,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3587,(R (R Z7588 u30 30) u92 92),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4802,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1571 u78 78),Z5598,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2339 45),Z6934,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z173,Z3817,(R Z7750 u92 92),Z173⟩,⟨Z1038,Z4964,Z1038,Z1038⟩,⟨Z1859,(R (R Z5966 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u124 Z2662 124),(R (R Z7175 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4130 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1156 23),(R Z5139 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1994,Z6304,Z1994,Z1994⟩,⟨Z2946,(R (R Z7300 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4529 u106 106),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1350,Z5280,Z1350,Z1350⟩,⟨(R u43 Z2212 43),Z6759,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R (R Z7380 u16 16) u55 55) u80 80),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7633 u92 92),(R u65 Z34 65)⟩,⟨Z923,Z4860,Z923,Z923⟩,⟨(R (R Z1622 u87 87) u127 127),Z5709,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2505 49),Z6971,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3868,(R (R Z7788 u30 30) u55 55),Z189⟩,⟨(R Z1090 u87 87),Z5016,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1884,Z6042,Z1884,Z1884⟩,⟨(R u113 Z2720 113),Z7200,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,(R Z4170 u78 78),Z353,Z353⟩,⟨(R u56 Z1214 56),(R Z5163 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2043,(R Z6458 u30 30),Z2043,Z2043⟩,⟨(R Z2997 u106 106),(R (R Z7320 u16 16) u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z565,Z4590,Z565,Z565⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z5347,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u107 Z2237 107),Z6779,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3373,(R Z7413 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R (R Z7657 u30 30) u55 55),(R u65 Z66 65)⟩,⟨Z990,(R Z4906 u78 78),Z990,Z990⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5745,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7002 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3980 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1119 u30 30),(R Z5066 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1939,(R Z6198 u30 30),Z1939,Z1939⟩,⟨Z2770,Z7236,Z2770,Z2770⟩⟩,⟨⟨Z389,(R Z4232 u106 106),Z389,Z389⟩,⟨(R Z1253 u120 120),(R Z5202 u106 106),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u56 Z2061 56),(R Z6552 u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u109 Z3141 109),(R (R Z7337 u16 16) u80 80),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z618,Z4734,Z618,Z618⟩,⟨Z1494,(R Z5406 u106 106),Z1494,Z1494⟩,⟨(R u45 Z2299 45),(R Z6843 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,(R Z7448 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R (R Z7702 u30 30) u55 55),(R u65 Z128 65)⟩,⟨Z1006,Z4930,Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z5789,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z4072,Z283,Z283⟩,⟨Z1136,(R Z5092 u78 78),Z1136,Z1136⟩,⟨Z1976,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1976,Z1976⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7262 u30 30) u55 55),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,Z5245,Z1309,Z1309⟩,⟨Z2088,(R Z6620 u55 55),Z2088,Z2088⟩,⟨(R u128 Z3197 128),(R (R (R Z7358 u16 16) u80 80) u92 92),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4761 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1517,Z5466,Z1517,Z1517⟩,⟨(R u109 Z2323 109),Z6915,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3500,Z7507,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7595 u92 92),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4806,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1576 63),Z5606,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6938,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z177,Z3828,(R Z7759 u92 92),Z177⟩,⟨Z1042,Z4983,Z1042,Z1042⟩,⟨Z1866,Z5984,Z1866,Z1866⟩,⟨(R u124 Z2669 124),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z330,(R Z4145 u78 78),Z330,Z330⟩,⟨(R (R u23 Z1171 23) u55 55),(R Z5143 u78 78),(R (R u23 Z1171 23) u55 55),(R (R u23 Z1171 23) u55 55)⟩,⟨(R Z2018 u47 47),(R Z6316 u30 30),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2965,(R (R (R Z7304 u16 16) u55 55) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4536,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R Z1354 u92 92),Z5290,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2217 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3324,(R (R (R Z7385 u16 16) u55 55) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,Z7641,(R u1 Z38 1)⟩,⟨Z931,Z4866,Z931,Z931⟩,⟨(R (R Z1647 u30 30) u64 64),Z5715,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z6976,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z193,Z3876,(R Z7834 u55 55),Z193⟩,⟨Z1095,(R Z5030 u106 106),Z1095,Z1095⟩,⟨Z1888,(R Z6068 u30 30),Z1888,Z1888⟩,⟨Z2734,Z7215,Z2734,Z2734⟩⟩,⟨⟨Z360,Z4194,Z360,Z360⟩,⟨(R u56 Z1219 56),(R Z5170 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2048,Z6470,Z2048,Z2048⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7324 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4628 u106 106),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,Z5368,Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z6788,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3392,Z7423,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R Z7679 u55 55),(R u65 Z70 65)⟩,⟨Z994,(R Z4912 u78 78),Z994,Z994⟩,⟨Z1731,Z5756,Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R (R Z7006 u30 30) u55 55),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z249,Z4009,Z249,Z249⟩,⟨Z1124,(R Z5073 u78 78),Z1124,Z1124⟩,⟨Z1955,(R Z6222 u55 55),Z1955,Z1955⟩,⟨Z2780,Z7244,Z2780,Z2780⟩⟩,⟨⟨Z398,Z4254,Z398,Z398⟩,⟨(R Z1278 u27 27),Z5211,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2065 56),(R Z6570 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3158,(R (R Z7341 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z628 45),Z4743,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1499,Z5435,Z1499,Z1499⟩,⟨(R u45 Z2310 45),(R Z6850 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3462,(R Z7453 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z149,Z3763,(R Z7724 u55 55),Z149⟩,⟨Z1016,Z4937,Z1016,Z1016⟩,⟨(R u107 Z1827 107),Z5797,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,(R Z7086 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z292,Z4082,Z292,Z292⟩,⟨Z1140,(R (R Z5096 u78 78) u106 106),Z1140,Z1140⟩,⟨Z1982,(R (R Z6266 u16 16) u80 80),Z1982,Z1982⟩,⟨(R u56 Z2859 56),(R Z7280 u55 55),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z460,Z4440,Z460,Z460⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨(R Z2099 u120 120),(R Z6678 u55 55),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3202,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4768,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1549,Z5473,Z1549,Z1549⟩,⟨(R u109 Z2327 109),(R (R Z6920 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3524,(R Z7526 u92 92),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7601 u30 30),(R u65 Z25 65)⟩,⟨Z894,Z4833,Z894,Z894⟩,⟨(R u23 Z1586 23),(R Z5611 u106 106),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6950 u30 30),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z181,Z3842,(R Z7774 u30 30),Z181⟩,⟨(R u23 Z1056 23),Z5002,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1874,(R Z5996 u30 30),Z1874,Z1874⟩,⟨(R u49 Z2688 49),(R (R Z7183 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,(R Z4150 u78 78),Z341,Z341⟩,⟨(R u23 Z1203 23),(R Z5150 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2025,(R Z6338 u55 55),Z2025,Z2025⟩,⟨(R Z2972 u60 60),(R (R Z7309 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),Z4560,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1359 u92 92),(R Z5301 u106 106),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (R Z6770 u16 16) u30 30) u80 80),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3328,(R (R Z7390 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R Z7648 u92 92),(R u1 Z42 1)⟩,⟨Z936,Z4876,Z936,Z936⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5726 u106 106),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z6982 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1101,Z5049,Z1101,Z1101⟩,⟨(R u45 Z1904 45),Z6094,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2746 56),Z7222,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4209,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1239,(R (R Z5178 u78 78) u106 106),Z1239,Z1239⟩,⟨Z2053,Z6486,Z2053,Z2053⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7328 u16 16) u80 80),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4668,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1438 u27 27) u60 60),Z5375,(R (R Z1438 u27 27) u60 60),(R (R Z1438 u27 27) u60 60)⟩,⟨(R u43 Z2249 43),Z6801,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3417,Z7429,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,(R (R Z7688 u30 30) u92 92),(R u1 Z91 1)⟩,⟨Z998,(R Z4916 u78 78),Z998,Z998⟩,⟨Z1756,Z5763,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z7032,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,(R Z4028 u106 106),Z262,Z262⟩,⟨Z1128,(R Z5079 u78 78),Z1128,Z1128⟩,⟨Z1964,(R (R Z6242 u16 16) u80 80),Z1964,Z1964⟩,⟨(R Z2784 u120 120),(R Z7251 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),Z4320,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1286,Z5215,Z1286,Z1286⟩,⟨(R u56 Z2069 56),(R Z6580 u30 30),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7347 u16 16) u80 80),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4751 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1504,Z5454,Z1504,Z1504⟩,⟨(R u109 Z2315 109),(R Z6892 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3467,(R (R Z7458 u30 30) u55 55),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z161,Z3771,(R (R Z7733 u30 30) u92 92),Z161⟩,⟨Z1022,(R Z4946 u106 106),Z1022,Z1022⟩,⟨Z1837,Z5818,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R (R Z7128 u30 30) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4096,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1145,(R Z5117 u78 78),Z1145,Z1145⟩,⟨Z1986,(R (R Z6274 u16 16) u80 80),Z1986,Z1986⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),Z7288,(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨Z472,Z4464,Z472,Z472⟩,⟨Z1323,Z5268,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6721 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R (R (R Z7367 u16 16) u30 30) u55 55) u80 80),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z761,Z4774,Z761,Z761⟩,⟨Z1556,(R Z5482 u106 106),Z1556,Z1556⟩,⟨(R u45 Z2331 45),(R (R Z6924 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3536,(R Z7568 u92 92),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,Z7613,(R u65 Z29 65)⟩,⟨Z908,(R Z4853 u106 106),Z908,Z908⟩,⟨(R u91 Z1599 91),(R Z5638 u106 106),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6962 u30 30),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z185,Z3849,(R Z7782 u30 30),Z185⟩,⟨Z1077,Z5012,Z1077,Z1077⟩,⟨Z1879,Z6022,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z7190,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4160 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5157 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z2032,(R Z6368 u30 30),Z2032,Z2032⟩,⟨(R u124 Z2983 124),(R (R Z7315 u16 16) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4568 u106 106),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1403 91),(R Z5321 u106 106),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2230 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3353,(R Z7401 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z7653 u30 30),(R u65 Z62 65)⟩,⟨Z972,(R Z4892 u106 106),Z972,Z972⟩,⟨(R u128 Z1666 128),Z5733,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u113 Z2518 113),(R Z6994 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R Z5062 u78 78),Z1108,Z1108⟩,⟨(R u109 Z1925 109),(R (R Z6172 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2754,(R Z7228 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z382,Z4216,Z382,Z382⟩,⟨(R (R Z1249 u87 87) u120 120),Z5195,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2057 56),(R (R Z6536 u30 30) u92 92),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R (R Z7333 u16 16) u80 80) u92 92),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4688 u106 106),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1490 u30 30),Z5382,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2275 107),(R Z6820 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3434,(R Z7435 u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7697 u30 30),(R u65 Z118 65)⟩,⟨Z1002,Z4926,Z1002,Z1002⟩,⟨Z1780,Z5772,Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,(R Z4050 u78 78),Z270,Z270⟩,⟨Z1132,(R Z5083 u78 78),Z1132,Z1132⟩,⟨Z1969,(R (R Z6250 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z7257 u30 30),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4332,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1293 91),Z5236,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2080,(R Z6586 u30 30),Z2080,Z2080⟩,⟨(R u128 Z3188 128),(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4757 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1513,Z5459,Z1513,Z1513⟩,⟨(R u109 Z2319 109),Z6906,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3493,Z7484,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,Z3799,(R (R Z7737 u30 30) u92 92),Z165⟩,⟨Z1031,Z4958,Z1031,Z1031⟩,⟨Z1851,(R Z5838 u106 106),Z1851,Z1851⟩,⟨Z2628,(R (R Z7142 u30 30) u55 55),Z2628,Z2628⟩⟩,⟨⟨(R u23 Z303 23),(R Z4122 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1150 23),(R (R Z5121 u78 78) u106 106),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1990,(R (R Z6286 u16 16) u80 80),Z1990,Z1990⟩,⟨(R u113 Z2924 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z483,Z4516,Z483,Z483⟩,⟨Z1340,Z5272,Z1340,Z1340⟩,⟨Z2176,(R (R Z6748 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R (R Z7374 u16 16) u55 55) u80 80),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4782,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1566 u78 78),Z5492,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u45 Z2335 45),(R (R Z6928 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3560,Z7576,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7590 u92 92),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4803,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,Z5599,Z1572,Z1572⟩,⟨(R u109 Z2357 109),Z6935,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3823,(R Z7752 u92 92),Z174⟩,⟨(R Z1039 u92 92),Z4980,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1862,Z5970,Z1862,Z1862⟩,⟨(R u124 Z2663 124),(R (R Z7176 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z318,(R Z4132 u78 78),Z318,Z318⟩,⟨(R u23 Z1159 23),(R Z5140 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1995,Z6306,Z1995,Z1995⟩,⟨Z2952,(R (R Z7301 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4530 u106 106),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1351,Z5283,Z1351,Z1351⟩,⟨(R u43 Z2213 43),Z6762,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3317,(R (R Z7381 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3635,(R Z7634 u30 30),Z35⟩,⟨Z924,Z4861,Z924,Z924⟩,⟨Z1625,Z5710,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R Z6972 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3873,(R (R Z7791 u30 30) u55 55),Z190⟩,⟨(R Z1091 u87 87),Z5019,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1885,Z6058,Z1885,Z1885⟩,⟨(R u113 Z2725 113),Z7204,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z354,(R Z4172 u78 78),Z354,Z354⟩,⟨Z1215,(R Z5165 u78 78),Z1215,Z1215⟩,⟨Z2044,(R Z6460 u30 30),Z2044,Z2044⟩,⟨(R u63 (R u43 Z3011 43) 63),(R (R Z7321 u16 16) u80 80),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨Z573,Z4604,Z573,Z573⟩,⟨Z1424,Z5350,Z1424,Z1424⟩,⟨(R u107 Z2239 107),Z6781,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3375,(R Z7414 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R Z7658 u30 30),(R u65 Z67 65)⟩,⟨Z991,(R Z4908 u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5753,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7003 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1121 u30 30),(R (R Z5067 u78 78) u106 106),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1943,Z6206,Z1943,Z1943⟩,⟨Z2777,(R Z7238 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z391,Z4236,Z391,Z391⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨Z2062,(R Z6554 u92 92),Z2062,Z2062⟩,⟨(R u109 Z3150 109),(R (R Z7338 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4736,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1496,Z5410,Z1496,Z1496⟩,⟨(R u45 Z2300 45),(R Z6844 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3456,(R Z7449 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7703 u30 30),(R u65 Z130 65)⟩,⟨Z1007,(R Z4931 u106 106),Z1007,Z1007⟩,⟨(R u107 Z1815 107),(R Z5790 u106 106),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R (R Z7065 u16 16) u55 55) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z4077,Z285,Z285⟩,⟨Z1137,(R Z5093 u78 78),Z1137,Z1137⟩,⟨Z1979,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1979,Z1979⟩,⟨(R u56 Z2852 56),(R Z7263 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4364,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1310,Z5258,Z1310,Z1310⟩,⟨Z2090,Z6630,Z2090,Z2090⟩,⟨(R u128 Z3198 128),(R (R (R (R Z7359 u16 16) u55 55) u80 80) u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4762 u78 78) u106 106),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1518,(R Z5467 u106 106),Z1518,Z1518⟩,⟨(R u109 Z2324 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,(R Z7512 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7598 u30 30),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4811,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1580 23),Z5608,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6942,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z178,Z3829,(R (R Z7760 u55 55) u92 92),Z178⟩,⟨(R u23 Z1044 23),(R Z4985 u106 106),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1867,(R Z5990 u92 92),Z1867,Z1867⟩,⟨Z2670,(R (R Z7180 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z331,(R Z4146 u78 78),Z331,Z331⟩,⟨(R (R u23 Z1172 23) u55 55),(R Z5146 u78 78),(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨(R (R Z2020 u47 47) u55 55),Z6326,(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R Z2968 u60 60),(R (R Z7305 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z512,Z4554,Z512,Z512⟩,⟨(R Z1355 u92 92),(R Z5292 u106 106),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2222 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3325,(R (R Z7386 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,(R (R Z7643 u30 30) u92 92),(R u1 Z39 1)⟩,⟨Z932,Z4868,Z932,Z932⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5719 u106 106),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),Z6978,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R Z7837 u55 55),(R u1 Z195 1)⟩,⟨Z1096,(R Z5036 u106 106),Z1096,Z1096⟩,⟨Z1889,Z6074,Z1889,Z1889⟩,⟨(R u56 Z2736 56),Z7216,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z365,Z4196,Z365,Z365⟩,⟨(R u56 Z1220 56),(R (R Z5172 u78 78) u106 106),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2049,Z6474,Z2049,Z2049⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7325 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4644,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1434 u27 27),Z5371,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2244 43),Z6794,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3394,(R Z7424 u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7680,(R u65 Z71 65)⟩,⟨Z995,(R Z4913 u78 78),Z995,Z995⟩,⟨Z1742,Z5759,Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z7007 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z251,Z4010,Z251,Z251⟩,⟨Z1125,(R Z5075 u78 78),Z1125,Z1125⟩,⟨Z1956,(R (R Z6234 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z7246,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z400 u80 80),Z4256,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u91 Z1281 91),Z5212,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u56 Z2066 56),(R Z6574 u30 30),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z3179 u64 64),(R (R (R Z7343 u16 16) u80 80) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4745 u106 106),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1500,(R Z5437 u106 106),Z1500,Z1500⟩,⟨(R u45 Z2311 45),(R Z6851 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3463,(R Z7455 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z158,Z3764,(R Z7727 u55 55),Z158⟩,⟨Z1018,Z4939,Z1018,Z1018⟩,⟨(R u107 Z1828 107),(R Z5802 u106 106),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R Z7097 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4083,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1142,(R Z5097 u78 78),Z1142,Z1142⟩,⟨Z1983,(R (R Z6268 u16 16) u80 80),Z1983,Z1983⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z7281,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z466,Z4444,Z466,Z466⟩,⟨Z1317,(R Z5262 u106 106),Z1317,Z1317⟩,⟨(R Z2100 u120 120),(R Z6690 u55 55),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3203,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3203,Z3203⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4769,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1550,Z5474,Z1550,Z1550⟩,⟨(R u109 Z2328 109),(R (R Z6921 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3525,(R Z7527 u92 92),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R (R Z7602 u30 30) u55 55),(R u65 Z26 65)⟩,⟨Z904,Z4836,Z904,Z904⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5612,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6959,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z182,Z3845,(R Z7776 u30 30),Z182⟩,⟨(R u23 Z1057 23),(R Z5006 u106 106),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1875,Z6006,Z1875,Z1875⟩,⟨(R u49 Z2700 49),(R (R Z7184 u16 16) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z344,(R Z4152 u78 78),Z344,Z344⟩,⟨(R u23 Z1204 23),(R (R Z5151 u78 78) u106 106),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2026,Z6342,Z2026,Z2026⟩,⟨(R u124 Z2973 124),(R (R (R Z7310 u16 16) u80 80) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4562,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1397 91),Z5305,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2226 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3337,(R (R (R Z7392 u16 16) u55 55) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R (R Z7649 u55 55) u92 92),(R u1 Z43 1)⟩,⟨(R Z960 u27 27),Z4878,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1653,Z5727,Z1653,Z1653⟩,⟨(R u113 Z2515 113),Z6988,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,(R Z5057 u78 78),Z1102,Z1102⟩,⟨Z1913,(R (R Z6106 u16 16) u80 80),Z1913,Z1913⟩,⟨(R u56 Z2748 56),Z7223,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4210,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1241,(R (R Z5181 u78 78) u106 106),Z1241,Z1241⟩,⟨Z2054,Z6518,Z2054,Z2054⟩,⟨(R u45 Z3115 45),(R (R (R Z7329 u16 16) u55 55) u80 80),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z593,(R Z4674 u106 106),Z593,Z593⟩,⟨Z1466,(R Z5376 u106 106),Z1466,Z1466⟩,⟨(R u43 Z2251 43),(R Z6808 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3418,Z7430,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7690 u92 92),(R u1 Z100 1)⟩,⟨Z999,(R Z4919 u78 78),Z999,Z999⟩,⟨Z1770,Z5766,Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R (R Z7037 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z4030,Z263,Z263⟩,⟨Z1129,(R Z5080 u78 78),Z1129,Z1129⟩,⟨Z1965,(R (R Z6244 u16 16) u80 80),Z1965,Z1965⟩,⟨Z2785,(R Z7253 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R Z404 u80 80),Z4326,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1287,(R Z5216 u106 106),Z1287,Z1287⟩,⟨Z2076,(R Z6582 u30 30),Z2076,Z2076⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7348 u16 16) u80 80),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4752 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1505,Z5455,Z1505,Z1505⟩,⟨(R u109 Z2316 109),(R (R Z6901 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3488,(R Z7459 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z162,Z3773,(R (R Z7734 u30 30) u92 92),Z162⟩,⟨Z1025,Z4955,Z1025,Z1025⟩,⟨Z1841,(R Z5823 u106 106),Z1841,Z1841⟩,⟨(R u113 Z2614 113),(R Z7133 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4100 u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1146,(R Z5118 u78 78),Z1146,Z1146⟩,⟨Z1987,(R (R Z6278 u16 16) u80 80),Z1987,Z1987⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z475,Z4513,Z475,Z475⟩,⟨Z1327,Z5269,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6722 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R (R Z7368 u16 16) u30 30) u80 80),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨Z764,Z4775,Z764,Z764⟩,⟨Z1558,Z5483,Z1558,Z1558⟩,⟨(R u45 Z2332 45),(R (R Z6925 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3540,(R Z7569 u30 30),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,Z7623,(R u65 Z30 65)⟩,⟨Z920,Z4854,Z920,Z920⟩,⟨Z1601,(R Z5641 u106 106),Z1601,Z1601⟩,⟨(R u128 Z2475 128),Z6963,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z186,Z3854,(R Z7783 u30 30),Z186⟩,⟨Z1078,Z5013,Z1078,Z1078⟩,⟨Z1880,Z6030,Z1880,Z1880⟩,⟨(R u113 Z2714 113),Z7191,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4164 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1209 23),(R Z5158 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2035,(R Z6416 u30 30),Z2035,Z2035⟩,⟨(R u124 Z2985 124),(R (R Z7316 u16 16) u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4570,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5322,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u107 Z2232 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3357,(R Z7402 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R Z7654 u30 30),(R u65 Z63 65)⟩,⟨(R u91 Z982 91),Z4896,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1672 u80 80) u92 92),Z5736,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u113 Z2519 113),(R Z6996 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3886,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1111,(R Z5063 u78 78),Z1111,Z1111⟩,⟨(R u109 Z1930 109),Z6174,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2759,(R Z7229 u30 30),Z2759,Z2759⟩⟩,⟨⟨Z383,Z4220,Z383,Z383⟩,⟨(R (R Z1250 u87 87) u120 120),Z5197,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2058,(R Z6542 u92 92),Z2058,Z2058⟩,⟨(R u45 Z3125 45),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z615 u92 92),Z4702,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1491 u30 30),(R Z5384 u106 106),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6824,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3451,Z7440,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R Z7699 u30 30),(R u65 Z125 65)⟩,⟨Z1003,Z4927,Z1003,Z1003⟩,⟨(R Z1781 u106 106),(R Z5774 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2552 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z272,(R Z4052 u78 78),Z272,Z272⟩,⟨Z1133,(R Z5086 u78 78),Z1133,Z1133⟩,⟨Z1970,(R (R Z6252 u16 16) u80 80),Z1970,Z1970⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7259 u30 30),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4334,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1296 91),Z5237,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2082,(R (R Z6590 u30 30) u55 55),Z2082,Z2082⟩,⟨Z3191,(R (R (R Z7355 u16 16) u80 80) u92 92),Z3191,Z3191⟩⟩,⟨⟨(R Z693 u16 16),(R Z4758 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1514,Z5462,Z1514,Z1514⟩,⟨(R u109 Z2320 109),(R Z6907 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3495,(R Z7491 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z166,Z3810,(R (R (R Z7738 u30 30) u55 55) u92 92),Z166⟩,⟨Z1034,Z4959,Z1034,Z1034⟩,⟨Z1853,Z5845,Z1853,Z1853⟩,⟨(R u56 Z2635 56),(R Z7160 u55 55),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z307,(R Z4124 u78 78),Z307,Z307⟩,⟨(R u23 Z1151 23),(R Z5122 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1991,(R (R Z6288 u16 16) u80 80),Z1991,Z1991⟩,⟨(R u113 Z2928 113),(R (R (R Z7297 u16 16) u80 80) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z488,Z4520,Z488,Z488⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨Z2177,(R Z6754 u92 92),Z2177,Z2177⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7377 u16 16) u80 80),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R Z775 u80 80),Z4786,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1568 u78 78),(R Z5494 u106 106),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u45 Z2336 45),(R (R (R Z6929 u16 16) u55 55) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3581,(R Z7578 u92 92),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7592 u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4804,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1574 23),(R Z5602 u106 106),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2358 109),(R Z6936 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z175,Z3826,(R (R Z7756 u55 55) u92 92),Z175⟩,⟨(R Z1040 u92 92),Z4981,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1863,Z5972,Z1863,Z1863⟩,⟨Z2664,(R (R Z7177 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u23 Z320 23),(R Z4138 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1160 23),(R Z5141 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1996,(R Z6312 u92 92),Z1996,Z1996⟩,⟨Z2956,(R (R Z7302 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨(R Z509 u106 106),(R Z4531 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1352,(R Z5286 u106 106),Z1352,Z1352⟩,⟨(R u43 Z2214 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3319,(R (R Z7383 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,Z7639,(R u1 Z36 1)⟩,⟨Z926,(R Z4862 u106 106),Z926,Z926⟩,⟨Z1630,(R Z5711 u106 106),Z1630,Z1630⟩,⟨(R u113 Z2507 113),(R Z6973 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z3874,(R Z7805 u55 55),Z191⟩,⟨Z1093,(R Z5023 u106 106),Z1093,Z1093⟩,⟨Z1886,(R Z6062 u92 92),Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z7205 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z356,(R Z4184 u78 78),Z356,Z356⟩,⟨(R u56 Z1216 56),(R (R Z5166 u78 78) u106 106),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2046,Z6466,Z2046,Z2046⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R (R Z7322 u16 16) u80 80) u92 92),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z579,Z4616,Z579,Z579⟩,⟨Z1425,Z5363,Z1425,Z1425⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6783 u92 92),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3378,Z7415,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R Z7664 u55 55),(R u65 Z68 65)⟩,⟨Z992,(R Z4910 u78 78),Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5754,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7004 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z4000,Z244,Z244⟩,⟨Z1122,(R Z5068 u78 78),Z1122,Z1122⟩,⟨Z1947,Z6210,Z1947,Z1947⟩,⟨Z2778,(R Z7239 u30 30),Z2778,Z2778⟩⟩,⟨⟨Z392,Z4246,Z392,Z392⟩,⟨(R Z1275 u27 27),Z5206,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u56 Z2063 56),(R (R Z6558 u55 55) u92 92),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u109 Z3151 109),(R (R Z7339 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4740,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1497,Z5432,Z1497,Z1497⟩,⟨(R u45 Z2301 45),(R Z6846 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3458,(R (R Z7450 u55 55) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z7716,Z139⟩,⟨Z1008,Z4932,Z1008,Z1008⟩,⟨(R u107 Z1818 107),Z5791,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z4080,Z286,Z286⟩,⟨Z1138,(R Z5094 u78 78),Z1138,Z1138⟩,⟨Z1980,(R (R Z6262 u16 16) u80 80),Z1980,Z1980⟩,⟨(R u56 Z2853 56),(R Z7269 u55 55),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z455,Z4430,Z455,Z455⟩,⟨Z1311,Z5259,Z1311,Z1311⟩,⟨Z2093,Z6638,Z2093,Z2093⟩,⟨(R u128 Z3199 128),(R (R (R Z7360 u16 16) u80 80) u92 92),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z724,(R Z4763 u78 78),Z724,Z724⟩,⟨Z1546,Z5468,Z1546,Z1546⟩,⟨(R u109 Z2325 109),(R (R Z6918 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3517,Z7520,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7599 u30 30),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4827,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5609,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6944,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z179,Z3830,(R (R Z7763 u55 55) u92 92),Z179⟩,⟨(R u23 Z1045 23),Z4986,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1869,(R Z5992 u92 92),Z1869,Z1869⟩,⟨(R u124 Z2674 124),(R (R Z7181 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z333,(R Z4147 u78 78),Z333,Z333⟩,⟨(R (R u23 Z1173 23) u55 55),(R Z5148 u78 78),(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨(R (R Z2021 u47 47) u55 55),Z6332,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R Z2970 u60 60),(R (R Z7307 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u43 Z519 43),Z4556,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1356 u92 92),Z5296,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2223 43),(R (R Z6768 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3326,(R (R Z7388 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,(R Z7644 u92 92),(R u1 Z40 1)⟩,⟨Z933,Z4869,Z933,Z933⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5720,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6979 u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3878,(R Z7843 u55 55),(R u1 Z200 1)⟩,⟨Z1098,(R Z5042 u106 106),Z1098,Z1098⟩,⟨Z1890,Z6078,Z1890,Z1890⟩,⟨(R u56 Z2737 56),(R Z7217 u92 92),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z366,Z4201,Z366,Z366⟩,⟨(R u56 Z1221 56),(R Z5173 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2051,Z6476,Z2051,Z2051⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R Z7326 u16 16) u80 80),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4652 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1435 u27 27) u60 60),Z5373,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2246 43),(R Z6796 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3395,(R Z7425 u30 30),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7682 u55 55),Z88⟩,⟨Z996,(R Z4914 u78 78),Z996,Z996⟩,⟨Z1754,Z5761,Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z7012,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z258,Z4012,Z258,Z258⟩,⟨Z1126,(R Z5077 u78 78),Z1126,Z1126⟩,⟨Z1959,(R (R Z6236 u16 16) u80 80),Z1959,Z1959⟩,⟨(R Z2782 u120 120),(R (R Z7248 u30 30) u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4274,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u91 Z1283 91),Z5213,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2067,(R Z6576 u30 30),Z2067,Z2067⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7344 u16 16) u30 30) u80 80),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4746,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1501,Z5438,Z1501,Z1501⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6852 u30 30),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3464,(R Z7456 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z159,Z3765,Z7728,Z159⟩,⟨Z1019,Z4942,Z1019,Z1019⟩,⟨(R u107 Z1830 107),Z5809,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R Z7098 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4084,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1143,(R Z5100 u78 78),Z1143,Z1143⟩,⟨Z1984,(R (R Z6270 u16 16) u80 80),Z1984,Z1984⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),(R Z7284 u55 55),(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨Z469,(R Z4448 u106 106),Z469,Z469⟩,⟨Z1321,Z5263,Z1321,Z1321⟩,⟨(R Z2101 u120 120),Z6694,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3209,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4771,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1552,Z5479,Z1552,Z1552⟩,⟨Z2329,(R (R (R Z6922 u16 16) u80 80) u92 92),Z2329,Z2329⟩,⟨Z3528,(R Z7534 u30 30),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7603 u30 30),(R u65 Z27 65)⟩,⟨Z906,Z4849,Z906,Z906⟩,⟨(R u63 Z1588 63),Z5615,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6960,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z183,Z3847,(R Z7777 u30 30),Z183⟩,⟨Z1067,Z5007,Z1067,Z1067⟩,⟨Z1876,Z6010,Z1876,Z1876⟩,⟨(R u113 Z2708 113),(R (R (R Z7185 u16 16) u55 55) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4156 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5152 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z2028,Z6356,Z2028,Z2028⟩,⟨(R u124 Z2976 124),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4564,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1398 91),Z5316,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u107 Z2227 107),(R (R Z6772 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3351,(R (R Z7393 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7650 u92 92),(R u1 Z44 1)⟩,⟨(R u91 Z970 91),Z4884,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1655 128),Z5730,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2516 113),Z6990,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1105,(R Z5058 u78 78),Z1105,Z1105⟩,⟨(R u109 Z1918 109),(R Z6134 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2749 56),Z7225,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4212,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1244,(R Z5185 u78 78),Z1244,Z1244⟩,⟨(R u56 Z2055 56),Z6526,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7330 u16 16) u80 80),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4676 u106 106),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1477,Z5377,Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R Z6809 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3432,Z7432,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7693 u92 92),(R u65 Z115 65)⟩,⟨Z1000,Z4922,Z1000,Z1000⟩,⟨(R Z1778 u106 106),(R Z5768 u106 106),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2549 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z4032,Z267,Z267⟩,⟨Z1130,(R Z5081 u78 78),Z1130,Z1130⟩,⟨Z1966,(R (R Z6246 u16 16) u80 80),Z1966,Z1966⟩,⟨(R Z2786 u120 120),(R (R Z7254 u55 55) u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z405 u80 80),Z4328,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1290,Z5217,Z1290,Z1290⟩,⟨Z2077,(R Z6584 u30 30),Z2077,Z2077⟩,⟨(R u128 Z3185 128),(R (R Z7349 u16 16) u80 80),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4753 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1509,Z5456,Z1509,Z1509⟩,⟨(R u109 Z2317 109),Z6904,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3489,Z7468,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z163,Z3793,(R (R Z7735 u30 30) u92 92),Z163⟩,⟨Z1027,Z4956,Z1027,Z1027⟩,⟨Z1849,(R Z5826 u106 106),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z7138 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4104,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1147,(R Z5119 u78 78),Z1147,Z1147⟩,⟨Z1988,(R (R (R Z6282 u16 16) u55 55) u80 80),Z1988,Z1988⟩,⟨(R u49 Z2895 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z477,Z4514,Z477,Z477⟩,⟨Z1338,Z5270,Z1338,Z1338⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6727,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R Z7371 u16 16) u80 80),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4778 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1560,Z5486,Z1560,Z1560⟩,⟨(R u45 Z2333 45),(R (R Z6926 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3543,Z7570,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,Z7625,(R u65 Z31 65)⟩,⟨Z921,Z4857,Z921,Z921⟩,⟨(R u91 Z1604 91),Z5645,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R Z2483 u80 80),Z6967,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z187,Z3861,(R (R Z7784 u30 30) u55 55),Z187⟩,⟨Z1088,Z5014,Z1088,Z1088⟩,⟨Z1882,Z6034,Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R Z7192 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4166 u78 78) u106 106),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z5159 u78 78) u106 106),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z2038,(R Z6454 u92 92),Z2038,Z2038⟩,⟨(R u124 Z2987 124),(R (R (R Z7317 u16 16) u55 55) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4572,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5325,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u107 Z2234 107),(R (R (R Z6776 u16 16) u55 55) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3359,Z7406,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R Z7655 u30 30),(R u65 Z64 65)⟩,⟨(R Z985 u87 87),(R Z4904 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1678,(R Z5738 u106 106),Z1678,Z1678⟩,⟨(R u113 Z2521 113),(R Z6997 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3906,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R Z5064 u78 78),Z1114,Z1114⟩,⟨(R u109 Z1931 109),Z6178,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2768,Z7234,Z2768,Z2768⟩⟩,⟨⟨Z385,Z4224,Z385,Z385⟩,⟨(R (R Z1251 u87 87) u120 120),Z5198,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u56 Z2059 56),(R Z6546 u92 92),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u109 Z3137 109),(R (R Z7335 u16 16) u80 80),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4704,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1492,Z5385,Z1492,Z1492⟩,⟨(R u107 Z2277 107),Z6837,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3452,Z7442,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7700 u30 30),(R u65 Z126 65)⟩,⟨Z1004,Z4928,Z1004,Z1004⟩,⟨(R Z1782 u106 106),(R Z5777 u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2553 113),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z4056,Z276,Z276⟩,⟨Z1134,(R Z5089 u78 78),Z1134,Z1134⟩,⟨Z1973,(R (R (R Z6254 u16 16) u80 80) u92 92),Z1973,Z1973⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7260 u30 30),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4336,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,(R Z5241 u106 106),Z1305,Z1305⟩,⟨Z2084,(R (R Z6592 u30 30) u55 55),Z2084,Z2084⟩,⟨(R u128 Z3195 128),(R (R (R Z7356 u16 16) u80 80) u92 92),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4759 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1515,Z5464,Z1515,Z1515⟩,⟨(R u109 Z2321 109),(R Z6908 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3496,(R Z7492 u30 30),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z167,Z3813,(R (R Z7739 u30 30) u92 92),Z167⟩,⟨(R Z1036 u92 92),(R Z4960 u106 106),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1856,(R Z5855 u106 106),Z1856,Z1856⟩,⟨(R u56 Z2647 56),(R (R Z7173 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4126 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1153 23),(R Z5125 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1992,Z6296,Z1992,Z1992⟩,⟨(R u113 Z2937 113),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z499,Z4524,Z499,Z499⟩,⟨Z1342,Z5277,Z1342,Z1342⟩,⟨Z2178,Z6757,Z2178,Z2178⟩,⟨(R u128 Z3306 128),(R (R Z7378 u16 16) u80 80),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z776,Z4789,Z776,Z776⟩,⟨(R Z1569 u78 78),(R Z5497 u106 106),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u45 Z2337 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3582,Z7584,Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37012 ok37012)
