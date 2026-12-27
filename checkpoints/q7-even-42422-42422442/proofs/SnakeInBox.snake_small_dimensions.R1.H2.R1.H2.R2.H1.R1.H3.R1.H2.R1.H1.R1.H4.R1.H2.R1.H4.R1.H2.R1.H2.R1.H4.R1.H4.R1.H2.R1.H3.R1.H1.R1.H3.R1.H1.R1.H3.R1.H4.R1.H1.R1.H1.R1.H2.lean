import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s27370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 123156577386536) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 14161526846) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443613413) (lf 1098968476816900132) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869319544422404) (lf 13087522846) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919941079177) (lf 8265042170506912530496) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 104462731952136) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324303) (lf 12617859114) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87420906365063) (lf 774698304637599760) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 9395920908) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027399313) (lf 107761535320076) (lf 14027399313) (lf 14027399313)) (node (lf 139105067180221) (lf 1044942878306795588) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671546515) (lf 139648178307096) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 950363986120392742) (lf 4362543157) (lf 4362543157)) (node (lf 761933) (lf 90170691289124) (lf 761933) (lf 761933)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 9371864818334892130348) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 16376291444) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 936852087592583204) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 1008913530995081268) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736881380184383522) (lf 9371873840927309676616) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8707854109071898132676) (lf 765699906978791436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15973843176) (lf 855785088431358000) (lf 15973843176) (lf 15973843176))) (node (node (lf 44531361898505) (lf 105562780467216) (lf 44531361898505) (lf 44531361898505)) (node (lf 133052988022946) (lf 950360686377500692) (lf 133052988022946) (lf 133052988022946)) (node (lf 1777815) (lf 101164599672846) (lf 1777815) (lf 1777815)) (node (lf 1148555360443678942) (lf 114362363281476) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 119307817394325) (lf 8264952079822667284510) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362543129) (lf 14161510448) (lf 4362543129) (lf 4362543129)) (node (lf 12986944728738600517712) (lf 1044928582776586282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 109963242962996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 87970057420808) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 103365233475622) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 1008913531800387648) (lf 10403045515) (lf 10403045515)) (node (lf 59926403915789) (lf 116011228192830) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 91268860657676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566517) (lf 15570108464) (lf 8389566517) (lf 8389566517))) (node (node (lf 114908697043081) (lf 6641584554839210524696) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447603) (lf 116011631378500) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272265) (lf 8707601874500905631764) (lf 15101272265) (lf 15101272265)) (lf 3227913)) (node (node (lf 483355) (lf 112160789856286) (lf 483355) (lf 483355)) (node (lf 11585104749883086422042) (lf 14161428530) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 843843) (lf 129754989854828) (lf 843843) (lf 843843)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 1008911876090232890) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 8707628889501600137224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944845590572) (lf 1062942977795948586) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 112709673787525) (lf 16913031292) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819194023) (lf 1044951121154342920) (lf 12819194023) (lf 12819194023)) (node (lf 14027448525) (lf 1098955282677366796) (lf 14027448525) (lf 14027448525)) (node (lf 1693417238545760312) (lf 936852088934760504) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1677893637) (lf 98966247473176) (lf 1677893637) (lf 1677893637)) (node (lf 134702322458773) (lf 950367284521107492) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 9002812830075578630164) (lf 1810587) (lf 1810587)) (lf 3293461)) (node (node (lf 10551960982613777367054) (lf 8264952085320225423400) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 116011631607876) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 91270471270436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 7379508371979579588652) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624304824) (lf 14161576004) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 7010564478907416199204) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454791) (lf 13087604776) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 8265060184905422045248) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082829) (lf 129751499767816) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 107763548586026) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892722831) (lf 7084360451406527102992) (lf 13892722831) (lf 13892722831)) (node (lf 1369129474381414440) (lf 950350790370050062) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 679955) (lf 129751768203276) (lf 679955) (lf 679955)) (node (lf 139104127525053) (lf 1071971073140834384) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31337759285257) (lf 7379454321087469649950) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 1044957720237375526) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 1062939682751217700) (lf 16980353229) (lf 16980353229)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391493) (lf 9371954890327439704108) (lf 24741763391493) (lf 24741763391493)) (node (lf 8412634141899923931268) (lf 6272523563778688778248) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274569) (lf 12617809956) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454317793297612932) (lf 475171) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 113263388508236) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 10738565132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15839592656) (lf 107764756545584) (lf 15839592656) (lf 15839592656))) (node (node (lf 44533509398537) (lf 9371864802941729341456) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 1044951121959649300) (lf 1482805) (lf 1482805)) (node (lf 1827015) (lf 12617629710) (lf 1827015) (lf 1827015)) (node (lf 9408965512754617893054) (lf 134155988795496) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119309428072601) (lf 900806791725006878) (lf 119309428072601) (lf 119309428072601)) (node (lf 101716973658265) (lf 127558314950704) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709890896033) (lf 97867272699952) (lf 123709890896033) (lf 123709890896033)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 9371864822732938641460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 738665108900970504) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 101166210285606) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 13423370312) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059277) (lf 116009215262728) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523156041) (lf 7010528436916257636364) (lf 44535523156041) (lf 44535523156041)) (node (lf 138554908754148) (lf 16375513136) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 936828446616682632) (lf 92369177608216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702859460787) (lf 130856044986478) (lf 134702859460787) (lf 134702859460787)) (node (lf 1007709) (lf 6567806583544469602324) (lf 1007709) (lf 1007709)) (lf 3195149)) (node (node (lf 10671579275) (lf 123155906297886) (lf 10671579275) (lf 10671579275)) (node (lf 139100905971885) (lf 950367285863284792) (lf 139100905971885) (lf 139100905971885)) (node (lf 106994141370981130044981282) (lf 936853186835775550) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244351))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 13690830906) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 855758700152225800) (lf 5302231115) (lf 5302231115)) (node (lf 15906726093) (lf 7010564482205951082538) (lf 15906726093) (lf 15906726093))) (node (node (lf 918813498284261508) (lf 1144052856904466556) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583339) (lf 14161084424) (lf 16040583339) (lf 16040583339)) (node (lf 114912858284177) (lf 97865930522636) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523833403) (lf 7674701319752812838968) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516071190661) (lf 10201022488) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 1062965521542905892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 9002839851673342902292) (lf 1728715) (lf 1728715)) (lf 3424537)) (node (node (lf 105014166282383) (lf 1008898681950650408) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 129757338894444) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 846770199440212004) (lf 7047258181) (lf 7047258181)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079184) (lf 9371756731943835041836) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 565315) (lf 1071984268823871592) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 846777896021721124) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261111943) (lf 13087637548) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160329) (lf 8265069192104676802624) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 720657313635139596) (lf 130306155323589) (lf 130306155323589)) (node (lf 2089199) (lf 129753781469226) (lf 2089199) (lf 2089199))) (node (node (lf 13892706439) (lf 864770297587777552) (lf 13892706439) (lf 13892706439)) (node (lf 11215908654132547092496) (lf 950363984509779982) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 729111) (lf 10738581518) (lf 729111) (lf 729111)) (node (lf 1139548160517701820) (lf 15839232108) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10330573028832560988168) (lf 7527046288075924013086) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 466985) (lf 14161330214) (lf 466985) (lf 466985)) (node (lf 1040479) (lf 103365234393126) (lf 1040479) (lf 1040479)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 1135006070465839156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 8559919828922833928200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 127554355527716) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 900825489529700416) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 123159127523406) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556239) (lf 846766899294666764) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662515) (lf 130854501072944) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605734408) (lf 139647641436176) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 29140480991253) (lf 1098994317488193556) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 1062937482922655764) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3227907)) (node (node (lf 7969822190145161576596) (lf 1008893184392511518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716906541208) (lf 950360688390766642) (lf 101716906541208) (lf 101716906541208)) (node (lf 1013431976714764448) (lf 129753110380592) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227955))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 138550545711156) (lf 15503532199) (lf 15503532199)) (node (lf 114912455598217) (lf 90169080578056) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 127554489745446) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020038157) (lf 13691805772) (lf 3020038157) (lf 3020038157)) (node (lf 130304812884133) (lf 1004393985495842824) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523123217) (lf 9002776796880513089548) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783987) (lf 855787295239290930) (lf 17114783987) (lf 17114783987))) (node (node (lf 3422724115) (lf 7379472332187444281368) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 122606552743972) (lf 103916265447589) (lf 103916265447589)) (node (lf 679963) (lf 801722100888240148) (lf 679963) (lf 679963)) (lf 3293455)) (node (node (lf 1279072873453092876) (lf 9371954882630858309662) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 138551150149804) (lf 1071972722139840568) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876163) (lf 13959954512) (lf 1876163) (lf 1876163)) (lf 3440961))) (node (node (node (lf 40133852209159) (lf 1144021517400522768) (lf 40133852209159) (lf 40133852209159)) (node (lf 31338833158153) (lf 15033172026) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 8560117987306438590472) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 846777896424374314) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 6641539514444890226704) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040386703) (lf 950350790235832332) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556937) (lf 855787292689154060) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114816755) (lf 107764488110136) (lf 17114816755) (lf 17114816755))) (node (node (lf 98966046916740) (lf 105563317338136) (lf 98966046916740) (lf 98966046916740)) (node (lf 3825623063) (lf 1099000915631702052) (lf 3825623063) (lf 3825623063)) (node (lf 1663131) (lf 1098981673104474132) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 8191210140627843104910) (lf 9298023796645367906344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 1728700) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693605) (lf 93469494558756) (lf 7315693605) (lf 7315693605)) (lf 3440975)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 1144008871808286764) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1099008065611399276) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 9002839860469435924516) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 12080930868) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044936279962468488) (lf 9298167925027583557696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960629957) (lf 8707529812508821061644) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960209) (lf 1062947375842476080) (lf 16040960209) (lf 16040960209))) (node (node (lf 9346855575561) (lf 1134986279256539152) (lf 9346855575561) (lf 9346855575561)) (node (lf 7718002739) (lf 950349691261059092) (lf 7718002739) (lf 7718002739)) (node (lf 1777875) (lf 846770197963816974) (lf 1777875) (lf 1777875)) (node (lf 1720444884832075870) (lf 114361960628286) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 101715631349911) (lf 7084360459103108497438) (lf 101715631349911) (lf 101715631349911)) (node (lf 3825639465) (lf 116010422517808) (lf 3825639465) (lf 3825639465)) (node (lf 2089183) (lf 801734202898137130) (lf 2089183) (lf 2089183)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 105565196386356) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 846754804398145544) (lf 15503843527) (lf 15503843527)) (node (lf 128108474212521) (lf 765703199339659302) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9597722763) (lf 12886237248) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 139653010145376) (lf 59926403964941) (lf 59926403964941)) (node (lf 113813078204559) (lf 90169349013516) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 936856480001851440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417992841) (lf 7526983234382605828120) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864357) (lf 116009618112550) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288921) (lf 738671705970737172) (lf 6510288921) (lf 6510288921)) (lf 3293443)) (node (node (lf 1269787) (lf 105563719991326) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1044951123972915250) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 103366039699506) (lf 876645) (lf 876645)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 900825483422728250) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906121) (lf 91268592222216) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 103365501911082) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 15033720928) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674276) (lf 950360685572194312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395921) (lf 855760899175481356) (lf 53331750395921) (lf 53331750395921)) (node (lf 206715971502168) (lf 104465550524466) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 12013756563) (lf 810731499703140376) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 116011094540324) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 1098959680723877908) (lf 1827037) (lf 1827037)) (lf 3522833)) (node (node (lf 1302559) (lf 7379508369780556333096) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 104466221785150) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 747687701318516772) (lf 1892547) (lf 1892547)) (lf 3178821))) (node (node (node (lf 40134926016521) (lf 900827138461597726) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728186064937) (lf 1144037459110920250) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710733) (lf 1044938476770623496) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 882808892466692138) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593089371192508422) (lf 756683906128085008) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130853293572238) (lf 116011094343692) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085556881) (lf 1062952875548573708) (lf 123709085556881) (lf 123709085556881)) (node (lf 1711436586065756252) (lf 936853188714823742) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 253975) (lf 109961363914776) (lf 253975) (lf 253975)) (node (lf 1396149973103820822) (lf 122606686961702) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 6510321741) (lf 9003074038853966594068) (lf 6510321741) (lf 6510321741)) (lf 3359007)) (node (node (lf 106113677910169) (lf 109962437656616) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223028280) (lf 1062972120357503038) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906709733) (lf 855774093315014692) (lf 15906709733) (lf 15906709733)) (lf 3424599))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 90119) (lf 90119)) (node (lf 106113677861009) (lf 139649252048936) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389089) (lf 1044951125180874820) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676933) (lf 11006246948) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209030) (lf 1135014319085289502) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 9371846814931498893376) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 107761266884616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648386740300103782) (lf 8707718980185845383210) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9731956871) (lf 94567664025616) (lf 9731956871) (lf 9731956871)) (node (lf 35737416605713) (lf 9396019212) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 114358605185036) (lf 15101206673) (lf 15101206673)) (node (lf 139104664527069) (lf 13154877508) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671546503) (lf 9371954879332323426328) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 950367284655325222) (lf 3825639465) (lf 3825639465)) (node (lf 1024093) (lf 801730904363253796) (lf 1024093) (lf 1024093)) (lf 3522847))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 123156845821996) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 720652915320127496) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 1044938478649671716) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 1135014320561684532) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994736873683535806474) (lf 123158724870216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8117504253868195217548) (lf 87970325856268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723298000) (lf 1044936275599491120) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 44533509398543) (lf 8265006115321614434320) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089970077883973778) (lf 116011094409236) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728711) (lf 855787292823371790) (lf 1728711) (lf 1728711)) (node (lf 1148555360443547838) (lf 129755526299716) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101715094446217) (lf 9297969747952281223198) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 14966816816) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457348696) (lf 1062942981286101034) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326251))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 8265042163909842763828) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 855771899257929736) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 1044926379994775590) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 1144019869408149568) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 130856044576863) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125265038) (lf 765688905688498188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798452) (lf 1099008059235991600) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 114909770817677) (lf 756688304174596120) (lf 114909770817677) (lf 114909770817677)) (node (lf 101716973740197) (lf 114359947386960) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272217) (lf 9002749779680795328532) (lf 15101272217) (lf 15101272217)) (lf 3293449)) (node (node (lf 3959676955) (lf 9298077834343338311710) (lf 3959676955) (lf 3959676955)) (node (lf 106115557138605) (lf 14966734898) (lf 106115557138605) (lf 106115557138605)) (node (lf 942187) (lf 134153036365940) (lf 942187) (lf 942187)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 1135012667535654970) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 801715503818473480) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429720636300764741676) (lf 1098971775351783466) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552868493) (lf 17046683683) (lf 112711552868493) (lf 112711552868493)) (node (lf 11476983951) (lf 1062965519663857672) (lf 11476983951) (lf 11476983951)) (node (lf 114912858316945) (lf 9395634188) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056315) (lf 1062952878501363768) (lf 2056315) (lf 2056315))) (node (node (lf 3556974613) (lf 8264952076524132401176) (lf 3556974613) (lf 3556974613)) (node (lf 6936804533563976614036) (lf 950373881590972452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 97866467393556) (lf 1827019) (lf 1827019)) (lf 3326229)) (node (node (lf 86441664369572064459407374) (lf 9371756729744811786280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228341791) (lf 116012436914256) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 765702099828031524) (lf 1876069) (lf 1876069)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 864779649745617040) (lf 7527082324569524437036) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115624304800) (lf 13959323728) (lf 106115624304800) (lf 106115624304800)) (node (lf 15369543845) (lf 8707664933691781955620) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 1135014319756378152) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168319113) (lf 9298077853035035983936) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871749) (lf 130851011411976) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 114360618450986) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671480971) (lf 98965710602256) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227708629008) (lf 950357387439915022) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728707) (lf 134149814779916) (lf 1728707) (lf 1728707)) (node (lf 1139548161054703836) (lf 13960183888) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330428896601853558792) (lf 9371702681051725103134) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 1062965521677123622) (lf 4362543129) (lf 4362543129)) (node (lf 138553499295948) (lf 1098968479770247204) (lf 138553499295948) (lf 138553499295948)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 864790088797077556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026930679425286276) (lf 630578717843881992) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047028777) (lf 8707718976887310499876) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454317793767399558) (lf 1335354) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1053936882281627786) (lf 123158993305676) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8707854109071898083468) (lf 6272631652368769122316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679219) (lf 114361826410544) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244958226898321416) (lf 113259361976336) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 31339638579237) (lf 1062965520469164052) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023623) (lf 114358739402766) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 134156257230956) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007049) (lf 918821190502924318) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288604825) (lf 129756532932656) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622460577) (lf 101165807632432) (lf 123709622460577) (lf 123709622460577)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 113261777895476) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 846766899026231304) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 936852087726800934) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 1008916280780783688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884139) (lf 950349690455752712) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412365) (lf 7231889365801174908940) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554908754100) (lf 846777896961245234) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 936836693155233932) (lf 9371702677753190219800) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 99517816152213) (lf 1310803) (lf 99517816152213) (lf 99517816152213)) (node (lf 761883) (lf 8707628896098669903892) (lf 761883) (lf 761883)) (lf 3244301)) (node (node (lf 86871821664394) (lf 138549069316126) (lf 86871821664394) (lf 86871821664394)) (node (lf 105565801316524) (lf 1044951124375568440) (lf 105565801316524) (lf 105565801316524)) (node (lf 1892581) (lf 1044939577892864062) (lf 1892581) (lf 1892581)) (lf 3350935))) (node (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 1008918473160097850) (lf 31339370061861) (lf 31339370061861)) (node (lf 5167996939) (lf 882780298319101960) (lf 5167996939) (lf 5167996939)) (node (lf 15906726061) (lf 8707664936990316838954) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046280383705464964) (lf 6641512492847125954576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040419471) (lf 87970326142988) (lf 16040419471) (lf 16040419471)) (node (lf 15101206735) (lf 846777894411108364) (lf 15101206735) (lf 15101206735)) (node (lf 17114833147) (lf 8560145035292481929272) (lf 17114833147) (lf 17114833147))) (node (node (lf 810731505810817156) (lf 1008889885857628184) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 1062972118612672548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 101165002326036) (lf 2056403) (lf 2056403)) (lf 3490073)) (node (node (lf 87421577519247) (lf 1144006672785031208) (lf 87421577519247) (lf 87421577519247)) (node (lf 11732696719620923932702) (lf 130856045215854) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 7047258149) (lf 7010528450110397169700) (lf 7047258149) (lf 7047258149)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 1008911880453030032) (lf 918828887084318764) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1614019) (lf 1099005866588143720) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 7010591500505180471332) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 900827139937992756) (lf 84122371432581) (lf 84122371432581)) (node (lf 828755251310133384) (lf 123158187999296) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958095) (lf 134151828045866) (lf 1958095) (lf 1958095))) (node (node (lf 13892837519) (lf 918813493921529872) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 1071972719321268238) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 738668407435853838) (lf 680007) (lf 680007)) (node (lf 9335178535360133824700) (lf 15973449838) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10330573028832560971784) (lf 94568603549726) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 466969) (lf 1004403883382341674) (lf 466969) (lf 466969)) (node (lf 778271) (lf 855775199403425830) (lf 778271) (lf 778271)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 1144013269854797876) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 8707493781512778776584) (lf 13893181639) (lf 13893181639)) (node (lf 128108608430249) (lf 9003074047650059616292) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5033271307) (lf 918839888039215168) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 138552290541646) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465414) (lf 7010501415318493364236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846348531) (lf 1540144) (lf 16846348531) (lf 16846348531))) (node (node (lf 79724190736521) (lf 6346391613663047041048) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412517) (lf 1098959680724262932) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 1098966279941685268) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 7969822186296669536392) (lf 1134993975837933598) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532782744) (lf 116011094655026) (lf 105565532782744) (lf 105565532782744)) (node (lf 1013431976714698912) (lf 134151156957232) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277107))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 139650057355316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 747672308155727880) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 129753513033766) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167521805) (lf 1144026468625399884) (lf 5167521805) (lf 5167521805)) (node (lf 130303739076749) (lf 116007603929096) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412305) (lf 93467883945996) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114783975) (lf 1098981675117740082) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 7527046284777389129752) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 950357388916310052) (lf 103916265447573) (lf 103916265447573)) (node (lf 614427) (lf 103364025516052) (lf 614427) (lf 614427)) (lf 3375377)) (node (node (lf 156136825372692) (lf 94569274638376) (lf 156136825372692) (lf 156136825372692)) (node (lf 1135012671898681516) (lf 1098994319904112696) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876131) (lf 15570567272) (lf 1876131) (lf 1876131)) (lf 3506497))) (node (node (node (lf 40134925950983) (lf 10939990040) (lf 40134925950983) (lf 40134925950983)) (node (lf 57728185999397) (lf 16912449594) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 101164197019656) (lf 13893197963) (lf 13893197963)) (node (lf 15906676909) (lf 8707691958588081111082) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 711647909854298128) (lf 1171471) (lf 1171471)) (node (lf 16040583311) (lf 950357387305697292) (lf 16040583311) (lf 16040583311)) (node (lf 14027432137) (lf 882808890453426188) (lf 14027432137) (lf 14027432137)) (node (lf 17114816747) (lf 127555697705016) (lf 17114816747) (lf 17114816747))) (node (node (lf 98966248267908) (lf 8265006119719660945432) (lf 98966248267908) (lf 98966248267908)) (node (lf 4228325415) (lf 14161313828) (lf 4228325415) (lf 4228325415)) (node (lf 2056347) (lf 12617678868) (lf 2056347) (lf 2056347)) (lf 3473693)) (node (node (lf 8191210140627843072142) (lf 9371810772940340330536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 1540191) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 801730896981262372) (lf 7852564549) (lf 7852564549)) (lf 3457359)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 105564659515436) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 15839420524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 101166076067876) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962452104) (lf 9371954901322555981888) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 121509793800333) (lf 9002677717688710758412) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927441) (lf 1098976173398310960) (lf 16040927441) (lf 16040927441))) (node (node (lf 26939175854093) (lf 1143993478645497872) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319405306755432466) (lf 1004392886789505044) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827033) (lf 93468018163726) (lf 1827033) (lf 1827033)) (node (lf 1720444884831944766) (lf 127556100358206) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 101715094462601) (lf 7527082316872943042590) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 122607492284464) (lf 3825639449) (lf 3825639449)) (node (lf 1826975) (lf 828755800662409258) (lf 1826975) (lf 1826975)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 8265006135112823734324) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 78074452492296) (lf 13893165191) (lf 13893165191)) (node (lf 15638012073) (lf 846770199574429734) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403029131) (lf 12885450816) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 139654889193596) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717199) (lf 6272640659568023879692) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 1062957271447273520) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 86871619387416) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 10738098224) (lf 64325255864341) (lf 64325255864341)) (node (lf 729161) (lf 6567779561946705330196) (lf 729161) (lf 729161)) (lf 3318163)) (node (node (lf 253979) (lf 9298023791147809767454) (lf 253979) (lf 253979)) (node (lf 67623924949035) (lf 1062965522482430002) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 855781796473192498) (lf 942181) (lf 942181)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 918839882200645690) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 765686706665242632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478797) (lf 855777391849898026) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112709673787531) (lf 15033172035) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 116011094310920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 882782497342357516) (lf 53331750363153) (lf 53331750363153)) (node (lf 206715971371064) (lf 129754318340146) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 7748434236364146507923) (lf 7084360455804573614104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 122608164306980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 9932505108) (lf 1810643) (lf 1810643)) (lf 3178773)) (node (node (lf 10551960965571011592206) (lf 7527082322370501181480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956091) (lf 116011228954686) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990891) (lf 6789149506826970382372) (lf 1990891) (lf 1990891)) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 918841536971112478) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 7527172407557188288576) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 1062952875280138248) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 936852087995236394) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593097067841052682) (lf 7084306408210998558736) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130854635782286) (lf 122608164110348) (lf 130854635782286) (lf 130854635782286)) (node (lf 14027432081) (lf 12617613324) (lf 14027432081) (lf 14027432081)) (node (lf 1711436586065690716) (lf 1098982775300456510) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10268893331) (lf 112160387203096) (lf 10268893331) (lf 10268893331)) (node (lf 1396146674166186006) (lf 950357389050527782) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 8389402717) (lf 129752305074196) (lf 8389402717) (lf 8389402717)) (lf 3408159)) (node (node (lf 123705863954585) (lf 8265042157312772997160) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926223028272) (lf 1071972722542493758) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 882795691481890852) (lf 16443580645) (lf 16443580645)) (lf 3359067))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 9371954888128416448552) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115557171361) (lf 1098994320709419076) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676901) (lf 6789203550022498926628) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209028) (lf 1144021518340046878) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 7600977398250670227520) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344237589254090412032012) (lf 114358336749576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718443) (lf 104465013653546) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671497359) (lf 9371720687753653223440) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 950340894765252622) (lf 35737416572945) (lf 35737416572945)) (node (lf 8265082710607389065360) (lf 127552744914956) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104664527037) (lf 1044949475376562256) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 711652314142883974) (lf 6641584558137745408030) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825639449) (lf 950373881725190182) (lf 3825639449) (lf 3825639449)) (node (lf 15101305037) (lf 103365100175396) (lf 15101305037) (lf 15101305037)) (lf 3178789))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 1026932878649893058) (lf 6051162634893771505672) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266164902) (lf 1062952877159186468) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379382255801213173892) (lf 1144013272338382900) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532266470469812234) (lf 138551887888456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707800064226900869260) (lf 103364831576076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15973843152) (lf 1062950674377408560) (lf 15973843152) (lf 15973843152))) (node (node (lf 26939175837705) (lf 109960827043856) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 950363984912433172) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023635) (lf 936852086116188174) (lf 2023635) (lf 2023635)) (node (lf 1148555359906676926) (lf 129756331606096) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 119307280490633) (lf 9371756724247253647390) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703145) (lf 116011227922480) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348688) (lf 1098971778305130538) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 9371846808334429126708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 10738532360) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 11140464678) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 1144021520621748288) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 950337595827666952) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 6789167508031340363788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 15838576688) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114909770817673) (lf 7084306412609045069848) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702591025331) (lf 127557510103144) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564270233) (lf 90169885884436) (lf 14564270233) (lf 14564270233)) (lf 3326217)) (node (node (lf 3959644171) (lf 113260301500446) (lf 3959644171) (lf 3959644171)) (node (lf 139101174472885) (lf 116011094704184) (lf 139101174472885) (lf 139101174472885)) (node (lf 876611) (lf 1540256) (lf 876611) (lf 876611)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 918841536031588368) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 1144019866924613690) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 828737101985349640) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 110016824868412175078228012) (lf 11408900138) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552835717) (lf 17046683715) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040419495) (lf 1071972718918615048) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573321) (lf 7010564465713276665868) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523849851) (lf 1098981675520393272) (lf 8523849851) (lf 8523849851))) (node (node (lf 10182836929063844724740) (lf 9371756720948718764056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 1044951123033391140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 846777894947979284) (lf 2056415) (lf 2056415)) (lf 3375385)) (node (node (lf 88521357615247) (lf 864783491727310888) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341883) (lf 127557510332520) (lf 8523341883) (lf 8523341883)) (node (lf 7315726437) (lf 6567806592340562624548) (lf 7315726437) (lf 7315726437)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 98967589650476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115624272032) (lf 14161674320) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 9002812838871671652388) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325703) (lf 918841537910636588) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 9371864829330008408128) (lf 128105521160357) (lf 128105521160357)) (node (lf 112713566560397) (lf 720654015100207116) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958119) (lf 8707908131370195288106) (lf 1958119) (lf 1958119))) (node (node (lf 13892706443) (lf 8264952072126085890064) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381414416) (lf 950360685974847502) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1990867) (lf 765699907113009166) (lf 1990867) (lf 1990867)) (node (lf 1139548161054703804) (lf 1062977068025610344) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10330573011789929414664) (lf 6641602572536254922782) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 532537) (lf 1071972720931880998) (lf 532537) (lf 532537)) (node (lf 794719) (lf 11007164452) (lf 794719) (lf 794719)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 12080070708) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026932878448541828) (lf 6789032397843495747592) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282128667113555558440) (lf 104464611000356) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793767399556) (lf 548922) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 138552156323916) (lf 1417261) (lf 1417261)) (node (lf 44535523139599) (lf 738667307924226060) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577896691) (lf 127555966140464) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389073414974177288) (lf 123154966773776) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638579221) (lf 1071972719723921428) (lf 31339638579221) (lf 31339638579221)) (node (lf 1630359) (lf 765699907515662356) (lf 1630359) (lf 1630359)) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 927828389891883038) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105565532881064) (lf 1728560) (lf 105565532881064) (lf 105565532881064)) (node (lf 1013431976714764496) (lf 12617777200) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162419))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144904496058220550) (lf 9371873829932193398836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 8560027915313891016712) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 12617826342) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 1144024269602144328) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1004392885984198664) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 8560054939110678544396) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706416615604) (lf 9002839868166017318962) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 936836693155233928) (lf 6641602569237720039448) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702322573477) (lf 950350791846445092) (lf 134702322573477) (lf 134702322573477)) (node (lf 680011) (lf 9002776801278559600660) (lf 680011) (lf 680011)) (lf 3293453)) (node (node (lf 6241296397) (lf 139648580960286) (lf 6241296397) (lf 6241296397)) (node (lf 138551351550132) (lf 1062965522885083192) (lf 138551351550132) (lf 138551351550132)) (node (lf 1925349) (lf 12751994942) (lf 1925349) (lf 1925349)) (lf 3375425))) (node (node (node (lf 13745036271623) (lf 13087408144) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786647049) (lf 13825065018) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 1044909887320358920) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 9002812842170206535722) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828891648401546) (lf 684626312090026000) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819161231) (lf 116009215295500) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573265) (lf 7010591487311040937996) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980599027) (lf 8707718987882426777656) (lf 16980599027) (lf 16980599027))) (node (node (lf 83572884127876) (lf 1143997876692008984) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228325427) (lf 1071972720797663268) (lf 4228325427) (lf 4228325427)) (node (lf 1728667) (lf 936852086518841364) (lf 1728667) (lf 1728667)) (lf 3375389)) (node (node (lf 8191075032088930599054) (lf 7527136365566029725736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 134154580099188) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 8707628904894762926116) (lf 7852630117) (lf 7852630117)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 11543199788) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 15570985064) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 8560118002699601379364) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 918841538447507508) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468516) (lf 138551351017536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121510062301325) (lf 666609713886167052) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718415) (lf 103366038798384) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600770206283894702214) (lf 9664151568) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3959857203) (lf 1098994317085540366) (lf 3959857203) (lf 3959857203)) (node (lf 581655) (lf 846766899428884494) (lf 581655) (lf 581655)) (node (lf 1139544861982818492) (lf 16376103028) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88520954929301) (lf 9371720695450234617886) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362543157) (lf 122608164356138) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 11141382182) (lf 1843423) (lf 1843423)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 95119098552453) (lf 7527136372163099492404) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 76974940848136) (lf 15503794375) (lf 15503794375)) (node (lf 15638241481) (lf 129753378816036) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 927847087293972544) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 139651802185806) (lf 24741897609229) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 8707601870102859120652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 1062953972912341040) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417992845) (lf 6641539518842936737816) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412501) (lf 14161182740) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 10738630676) (lf 6510288969) (lf 6510288969)) (lf 3260675)) (node (node (lf 7969822190145161576584) (lf 1144001175226892318) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 864792845361676440) (lf 950363986925699122) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1013431976446263456) (lf 1310768) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3309875))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 9298167918430513791028) (lf 1384489) (lf 1384489)) (node (lf 128107668971721) (lf 6789149491433807593480) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 801734195516145706) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167751181) (lf 13826023502) (lf 5167751181) (lf 5167751181)) (node (lf 130304812884109) (lf 122604673695752) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395977) (lf 828739301008605196) (lf 53331750395977) (lf 53331750395977)) (node (lf 139654554599654) (lf 12617924658) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 1004400584444756004) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007643) (lf 855765297221992468) (lf 1007643) (lf 1007643)) (lf 3440913)) (node (node (lf 156136825372684) (lf 810740295796162600) (lf 156136825372684) (lf 156136825372684)) (node (lf 1564735) (lf 14161477688) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 15839002732) (lf 1925351) (lf 1925351)) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 13087473688) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 17046683706) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 882808890184990728) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484301) (lf 101166478721066) (lf 16980484301) (lf 16980484301))) (node (node (lf 43432789811215) (lf 86871082516496) (lf 43432789811215) (lf 43432789811215)) (node (lf 104465014505614) (lf 950360685840629772) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912724066449) (lf 936852085981970444) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144052860663513322) (lf 129754720993336) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 2080579607) (lf 9298023787849274884120) (lf 2080579607) (lf 2080579607)) (node (lf 4228276263) (lf 14966620196) (lf 4228276263) (lf 4228276263)) (node (lf 9224371956932425629850) (lf 8707718968091217477652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490077)) (node (node (lf 8191210140077751713934) (lf 7527172394363048755240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139650863194270) (lf 1044951124778221630) (lf 139650863194270) (lf 139650863194270)) (node (lf 7852564517) (lf 828752495148138532) (lf 7852564517) (lf 7852564517)) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 109962706092076) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 1099009165123027054) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 855787294299766820) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 9372081002112122585152) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 81373255860236) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709713) (lf 11945787440) (lf 15906709713) (lf 15906709713))) (node (node (lf 44531361898509) (lf 7379562399781945344016) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602810945683) (lf 950350790772703252) (lf 133602810945683) (lf 133602810945683)) (node (lf 1777863) (lf 103363622862862) (lf 1777863) (lf 1777863)) (node (lf 140204578824383) (lf 129755123646526) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88520954912905) (lf 7600869293167915466782) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953443865) (lf 116010825220144) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 103365502828586) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 9298023803242437673012) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 666607514862911496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 8707628905994274553894) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 13087801408) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 116009483362340) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125297862) (lf 747674507178983436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566579) (lf 13153894448) (lf 8389566579) (lf 8389566579))) (node (node (lf 114909770817679) (lf 8264852997332330070040) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987297813) (lf 116010826072120) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973286937) (lf 6789140490831622602772) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 221203) (lf 9371810767442782191646) (lf 221203) (lf 221203)) (node (lf 11585104751532957909018) (lf 1062972119552196658) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 827459) (lf 11946688562) (lf 827459) (lf 827459)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 927847081589604410) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 6789167505832317108232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 882798990016774186) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 15033983072) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763674252) (lf 950363984107126792) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912858317001) (lf 1044912086343614476) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693417238545760312) (lf 134152364916786) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1220629) (lf 7527082313574408159256) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 950363985986175012) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810635) (lf 6789203541226405904404) (lf 1810635) (lf 1810635)) (lf 3227925)) (node (node (lf 10551960982613777399830) (lf 7600869298665473605672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 122608298721342) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 846768000416923684) (lf 1925315) (lf 1925315)) (lf 3227973))) (node (node (node (lf 79790579942186610048679940) (lf 10603487262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999369) (lf 7600959383852160712768) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 12617580552) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 1044938479052324906) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365067) (lf 92368640737296) (lf 87420906365067) (lf 87420906365067)) (node (lf 130854635749518) (lf 950363984375562252) (lf 130854635749518) (lf 130854635749518)) (node (lf 15101206729) (lf 8707718963693170966540) (lf 15101206729) (lf 15101206729)) (node (lf 139105067245805) (lf 12752224318) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (node (lf 1396149973103722518) (lf 950360687585460262) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 794717) (lf 134150351650836) (lf 794717) (lf 794717)) (lf 3440927)) (node (node (lf 106113677910161) (lf 9371846801737359360040) (lf 106113677910161) (lf 106113677910161)) (node (lf 175926222979120) (lf 1098994320306765886) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241477) (lf 1044925280483147812) (lf 15638241477) (lf 15638241477)) (lf 3391835))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 810742494819418156) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194305118368) (lf 13154017348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 846774597486788644) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 918841537642201128) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160359) (lf 112163071557696) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 127552476479496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958123) (lf 8707746001783609655338) (lf 1958123) (lf 1958123))) (node (node (lf 113810124972175) (lf 810727101656629264) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215908654132547092496) (lf 950349690858405902) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728595) (lf 9003074034455920082956) (lf 1728595) (lf 1728595)) (node (lf 139104664395965) (lf 1062963873886077008) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253401) (lf 756691602709479454) (lf 1253401) (lf 1253401)) (node (lf 466997) (lf 1044951123167608870) (lf 466997) (lf 466997)) (node (lf 16980386013) (lf 855774099891798052) (lf 16980386013) (lf 16980386013)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 139649520484396) (lf 29140078370853) (lf 29140078370853)) (node (lf 918844288368394372) (lf 6124949611188743929864) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 1098981674178215972) (lf 1908841) (lf 1908841))) (node (node (lf 7379454313395251101828) (lf 1144021519816441908) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 139651399532616) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 1062937482385784844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15973810384) (lf 12348489776) (lf 15973810384) (lf 15973810384))) (node (node (lf 44533509398541) (lf 112159850332176) (lf 44533509398541) (lf 44533509398541)) (node (lf 133052920774802) (lf 950367283447365652) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728663) (lf 1062952875682791438) (lf 1728663) (lf 1728663)) (node (lf 1148553160883421374) (lf 129757942218856) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715631349897) (lf 864777994169171998) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288703129) (lf 122608297689136) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457315920) (lf 11409817642) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 112162266251316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 8560118003799113007142) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 918844288233209928) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 950340894362599432) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 846770197829599244) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 15972810800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 720655664502898824) (lf 7379454317788934766616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103915996995749) (lf 129756533358700) (lf 103915996995749) (lf 103915996995749)) (node (lf 123159866572952) (lf 765693303735009300) (lf 123159866572952) (lf 123159866572952)) (lf 3178765)) (node (node (lf 10671579283) (lf 9298086841542593069086) (lf 10671579283) (lf 10671579283)) (node (lf 139101174472877) (lf 950363987328352312) (lf 139101174472877) (lf 139101174472877)) (node (lf 942147) (lf 882809991307231294) (lf 942147) (lf 942147)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 9663963152) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 13422362682) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 103363220209672) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 846774597889441834) (lf 16980484331) (lf 16980484331))) (node (node (lf 774698310208405636) (lf 17047249022) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819193999) (lf 1098994316682887176) (lf 12819193999) (lf 12819193999)) (node (lf 14027448521) (lf 8707664920497642422284) (lf 14027448521) (lf 14027448521)) (node (lf 8389615675) (lf 12617973816) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516071190675) (lf 864774695634288664) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 1044957720103157796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 8707691946493453205524) (lf 1826971) (lf 1826971)) (lf 3408153)) (node (node (lf 105014166282395) (lf 11274764328) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705567) (lf 129756533588076) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852597349) (lf 6789167521225479897124) (lf 7852597349) (lf 7852597349)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 8264952087519248678956) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115490054304) (lf 1062977069569114216) (lf 106115490054304) (lf 106115490054304)) (node (lf 7449944167) (lf 97867541135396) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370119) (lf 11544059948) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 113262583201856) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 78074720927756) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718415) (lf 9003074050948594499626) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671480967) (lf 9371756716550672252944) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381381648) (lf 116011094360078) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728659) (lf 87970460073998) (lf 1728659) (lf 1728659)) (node (lf 1139548161054572732) (lf 15570796648) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10330573028832560988180) (lf 774706001218994206) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825541145) (lf 1098994318696153126) (lf 3825541145) (lf 3825541145)) (node (lf 778319) (lf 765703206855852070) (lf 778319) (lf 778319)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1008905279020417076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 846753704886501384) (lf 5302198343) (lf 5302198343)) (node (lf 15638257865) (lf 107763145932836) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 1597498) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 139651667968076) (lf 26941055131685) (lf 26941055131685)) (node (lf 61028331806735) (lf 6789140486433576091660) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846332147) (lf 129754989428784) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389090457605750796) (lf 138548129792016) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864371) (lf 1098959680724164628) (lf 64325255864371) (lf 64325255864371)) (node (lf 2023575) (lf 87970862727188) (lf 2023575) (lf 2023575)) (lf 3195139)) (node (node (lf 7969714099905612644488) (lf 10603675678) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105565532881048) (lf 1826864) (lf 105565532881048) (lf 105565532881048)) (node (lf 8302034753247350751392) (lf 104464342564912) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195187))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 123157382692916) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035269) (lf 8707601867903835865096) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 104464745218086) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489035) (lf 13691543628) (lf 5167489035) (lf 5167489035)) (node (lf 103915460010125) (lf 950350789967396872) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 8707628891700623392780) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554908639412) (lf 101167015591986) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 936836693155217544) (lf 774702702684110872) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702322573461) (lf 1004393987374891044) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007699) (lf 93468420816916) (lf 1007699) (lf 1007699)) (lf 3162383)) (node (node (lf 156132396138508) (lf 9298167906335885885470) (lf 156132396138508) (lf 156132396138508)) (node (lf 138551351550124) (lf 1062972119954849848) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990885) (lf 13154648132) (lf 1990885) (lf 1990885)) (lf 3408193))) (node (node (node (lf 22541666164743) (lf 1135014318145765392) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727649128485) (lf 1135020364117164090) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772262603) (lf 9127198728) (lf 15772262603) (lf 15772262603)) (node (lf 16980484325) (lf 97867943788586) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 83572547584016) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583335) (lf 1004392886252634124) (lf 16040583335) (lf 16040583335)) (node (lf 14027448465) (lf 101164465455116) (lf 14027448465) (lf 14027448465)) (node (lf 16980599019) (lf 104465953177656) (lf 16980599019) (lf 16980599019))) (node (node (lf 98966248267922) (lf 7527136356769936703512) (lf 98966248267922) (lf 98966248267922)) (node (lf 3825623079) (lf 1098994318561935396) (lf 3825623079) (lf 3825623079)) (node (lf 2056395) (lf 1044938477575929876) (lf 2056395) (lf 2056395)) (lf 3391773)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 1540179) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 9002776810074652622884) (lf 7315693637) (lf 7315693637)) (lf 3359055)))) (node (node (node (node (lf 1204363) (lf 3228003) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 1008900880973905964) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1071986467847127148) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 8707691955289546227748) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001325701) (lf 12080021539) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 139650862661696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323533) (lf 6789068428839538032652) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960233) (lf 855781789896425520) (lf 16040960233) (lf 16040960233))) (node (node (lf 1187857) (lf 1008885487811117072) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 14161133582) (lf 3959840787) (lf 3959840787)) (node (lf 12617996333166321254422) (lf 90169483231246) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 2089087) (lf 107764890763326) (lf 2089087) (lf 2089087))) (node (node (lf 84122774184073) (lf 810734798238023710) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339638497305) (lf 14161362986) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827023) (lf 93469226172458) (lf 1827023) (lf 1827023)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 7600923348458071916596) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 720654014831771656) (lf 13490512007) (lf 13490512007)) (node (lf 15638241449) (lf 134151425392676) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033517067) (lf 12885426211) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 138553498501216) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717255) (lf 9002749775282748817420) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 12751192112) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 711652307900809240) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 116009483894820) (lf 31339638464533) (lf 31339638464533)) (node (lf 794713) (lf 6272631656766815633428) (lf 794713) (lf 794713)) (lf 3285391)) (node (node (lf 7969822190145161560200) (lf 7527136360068471586846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638576115755) (lf 950367285460631602) (lf 34638576115755) (lf 34638576115755)) (node (lf 843877) (lf 828760198708920370) (lf 843877) (lf 843877)) (lf 3424565))) (node (node (node (lf 1543626759) (lf 3359103) (lf 1543626759) (lf 1543626759)) (node (lf 26940786663461) (lf 9371954894725486215220) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 8560036922513145774088) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 828755793683021866) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 15033172003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 950357387037261832) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 103363488645132) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852597305) (lf 8707718984583891894322) (lf 7852597305) (lf 7852597305))) (node (node (lf 12013723795) (lf 9371720692151699734552) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 950360687451242532) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 1062930883168043028) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457297)) (node (node (lf 156136825323532) (lf 7084360464600666636328) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592315) (lf 14966784056) (lf 4362592315) (lf 4362592315)) (node (lf 1990887) (lf 16375873652) (lf 1990887) (lf 1990887)) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 878300893987373086) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061833) (lf 1135030259721961530) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 936852085713534984) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 855787294702420010) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961376916589078724614) (lf 6641584550441164013584) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130854635782310) (lf 1004403881369075724) (lf 130854635782310) (lf 130854635782310)) (node (lf 15101206733) (lf 1044938477039058956) (lf 15101206733) (lf 15101206733)) (node (lf 2072701) (lf 134152767569976) (lf 2072701) (lf 2072701))) (node (node (lf 204823) (lf 9371810764144247308312) (lf 204823) (lf 204823)) (node (lf 3422871575) (lf 116009617195046) (lf 3422871575) (lf 3422871575)) (node (lf 1810525) (lf 104463537258516) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 88521357598865) (lf 7600959370658021179432) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581121) (lf 1062965523287736382) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 103365099257892) (lf 6778560549) (lf 6778560549)) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 112161729380396) (lf 1368227) (lf 1368227)) (node (lf 11953940561512599404548) (lf 15973638254) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 882808892064038948) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261177481) (lf 1008905283517022260) (lf 110512261177481) (lf 110512261177481)) (node (lf 10994520700901422022666) (lf 112163608428616) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306960629901) (lf 738678309214519308) (lf 130306960629901) (lf 130306960629901)) (node (lf 130857723298000) (lf 103366441500720) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 26939175854089) (lf 7527136352371890192400) (lf 26939175854089) (lf 26939175854089)) (node (lf 98968060313746) (lf 116008409235476) (lf 98968060313746) (lf 98968060313746)) (node (lf 2023641) (lf 9529851918) (lf 2023641) (lf 2023641)) (node (lf 140204310388927) (lf 134153170223166) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715631349909) (lf 98966650126366) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543145) (lf 122607894986800) (lf 4362543145) (lf 4362543145)) (node (lf 12986944728738600517712) (lf 882798996190953514) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 9371810779537410097204) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 765699906710355976) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 828753594659766310) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 1008911880586788928) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416781) (lf 116009617580070) (lf 59926672416781) (lf 59926672416781)) (node (lf 8191291231262545068174) (lf 8560036924712169029644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566565) (lf 13959299120) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520417976457) (lf 9371657641756916432920) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716797751741530132) (lf 14161510560) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729113) (lf 846766899831537684) (lf 729113) (lf 729113)) (lf 3178761)) (node (node (lf 221195) (lf 109961766567966) (lf 221195) (lf 221195)) (node (lf 11585104751532957843482) (lf 1098994319501459506) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876647) (lf 12349341752) (lf 876647) (lf 876647)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061863) (lf 12885426234) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560226109437932765320) (lf 846770197561163784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845590604) (lf 1044928579018031146) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 95117487743109) (lf 16912769148) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 950367282642059272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085573325) (lf 1062926485121531916) (lf 123709085573325) (lf 123709085573325)) (node (lf 206715166064696) (lf 855787295641944120) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 1677893651) (lf 7600869289869380583448) (lf 1677893651) (lf 1677893651)) (node (lf 134702859460757) (lf 1004407181514620964) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056413) (lf 846774596413046804) (lf 2056413) (lf 2056413)) (lf 3277077)) (node (node (lf 10551960982613777399822) (lf 98967321215016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 107764756668484) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 8560036937906308562980) (lf 1990851) (lf 1990851)) (lf 3260741))) (node (node (node (lf 79791760605864921497911300) (lf 10603749406) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 109964048269376) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162573) (lf 8707718961494147710984) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1062952877561839658) (lf 1957999) (lf 1957999))) (node (node (lf 9731956875) (lf 9371702673355143708688) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605737) (lf 1004407179904008204) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 104463000387596) (lf 123709085524113) (lf 123709085524113)) (node (lf 139105067245757) (lf 936856487249707076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268893319) (lf 138548666662936) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 116011094556710) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 765702107344224292) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 123705863954577) (lf 112161460944936) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421881) (lf 12751364158) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241445) (lf 1062939679261065252) (lf 15638241445) (lf 15638241445)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p27370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20fa840c775101e215283fc6e720fb1b0437c4f519ea20772834c59920d13f467e883faa0f7034c0ea5079813a3db283bc59520a941d6049808700413f762c685370af63f72839c379077a1eee3dd87c590a21f123dcc8590f7141c67fc883c8feb21643fa8516a0df1b4436985e09fe715547f9506d8b2a13f42a085ac8fab1f5c3ea47f3906a1fca835c67509f6129a834c6eb0e45419e03b8190a0c7163483150658d221c92831d05b101a203c3e9838d07f13d3e2c983e91e9d3d0e1c38f42a0c30f1482fc3a7081d41761c68fd4a0b714dc2be85a2a0b3165428185b4a08f164482350578b1a1ba41f29006a0ab140c2d9505387ae0fe2811c38d07be164429b857d204541462c385b0a09f13bc261504d8dca3fca825c58509ee16b2824c16303a5411e1f2871aa00b17fc1214fc79f8e4012822cfc710ad3d3e3728f4f1e6d410e29a84db0b413fc62be8ff0a0830414109503f9fe205d440881dd0f071f5c3c1503d8b0a13e42d747bd90861ef281dc57d0a723fc40c7903990161da64218768a06f21648024f4f9e9e3fca81ac6e91fdd3fd63e687d310b2203c3bc880d03ba152c2d14fef87be3fbc7fa4fd19fa2215a819c68f097940c62cc83f103de15cc3915009a0121de2817c6f30de21782816c04102d6005c07746b98a1a1bc435c502b90b21de47a25029820e12fa813c0cd03a94096407880ca0473ffc2d1502182ee063a80fc1c103a540760e9901b9fb61d9a7e5c1bb02ea3f2c0ee50199ea6063a056c59907e61a4439340ab8156001c05650178b0e1c3a80ac77910b21f341fd5013862a3b52808c6910e41403e37386f89da30c54768500d8d0a1a242f0500b8b22401a804c859100d40162c89004a00f168c4038859200b215c38d5003839203f40f65001862a06da3e0c7d70f813ffe1fc8ffd901a203c3e94ffb900e3fe642c88569fef162433a87109feb16441ef871a9fe716441f4871a9fe314e42d14fef90ae21643e683f89fdb070c3738feb8b2605e418a83e3077a1f14428877b03b93fa621984629fcf21444274fe58b260f640e181dc9fc7034c03b8c229fc3213c428885a9fbf16443728fcf109e214442d871a9fbb1be42d18f679ece213a3c0c80f0f013f6e428876e9fb31b6c7ebc80d101e21127eac3dd1e8a0fe47e9c7791fa321643e64fcf8dca1be27e6c1bb1e8a3f2e0e98fc98ef23f1e42c876c845f00dc1174791874214fc0c8462380fe1e44424873e8c43188c310853080cf087c31180668f3708843cd4fc5808203ba7e1c845101e1daa7e0c0bd01cd3efe3d687849f7b1e1c42587a706153ede11080bd05920aaa3cdc64b017a0b3415540f18e0a180433e40ed81da0024078434f84460d3a2dbc059042a1e6c12685b70b7e08b47db8fba8f3708543c887931092212c3c2879b045a16e47dd45ab8a3a147c2d5434f82aa0d3c1924fbb816a0a8a7dcc4110902107a7dbcf910f090d16111834506491f8640287e09f6b3e843c24fb3891e127c2ba4fb1886e008220ec4110839209e3c3882706113ebe0aa831e9e63088c7984fad8cd61782033c06704a520863d4883b10413eae1fa87170d051cae39580049f53046c183472f8e5e00127d3c83b10553e96384870101753e8e7cd830e885b104c24e842c907310442f9841e89330874023835b0491122e24c848b0ae91eb642487ac8e7715bc25347158e7620e2386c70d0abe1c5241bc41308591f7e208841f0d861f7c418c831106d1d7e3308309104e20a239bc1510fbe1cdc3af839302c93dfe10e8043059e0902396c64304321cb2417c30d0e931d24413c84b0f4d1cb605884810e591e6610e8f7e8e5b198c413872d0f320a8a39ec73d105d3e8642487909f3f0874025860b048d3e763cc872d0f4a0e04184481b8b921cf440d4f9b8f2221243d24f998f4a0c2a7c2c21d1f093e5e3c98f9590961e6a3d9c7370f651d1e7c887469f27104c025860b08511d86209804b0c1610aa39dc73b0ec13e4642487988f5f1e4c42587ae8957013c12944a589561574252474d900a1d327c7c83b0fb90c9635883249f1b0874025860b04893e2e415878990761e227c4c5f1006608c27c3c65501920aaa7c2c6090d620c9400582489f070bac351481785d61a9a399c733102e17227c0c7991092209a7bfc31f0642002c2e782489efb086402c824c9ef721643bc4d6f9c460cf46b74f7980a6184c1264f77819215d27bac6b10bf61b222d5c5950b561c842b784bc989b098c12b8c4c9ee7165c7ae4f718d6a0c9e11183268d6714c42ba86b30bc21bcc36a4f499e9207d4232c1c90041117e232851d08bd193e327864d0ae93dbe2a281b29edb15140da4f6b8392032a7b4c76f1ecf21444044f6588d212127b1c3f313d53d861f98a749ebf165c219846d09ba12fa7aec43309853d6e2ca84f10b0a16b27acc46d09413d5e6298c6504ce31b27aac1911ea71de442c87649ea31c6c7a7c781101e21820dbc1c1077906b60db852103593d3606382aa9e97190c3304f498302071c0fa4f47872a0fe27a2c59303763cf27a1c31506f13d06295851f0142118219fc315067d3cfe29f83930db53cf61ee8f369e77026c1d64f39875206ca79bc17903b93cd62bc84d909093cce2bc858d09b2167e29c859e817702ec05f85749e6305541914f2f842a08ba796c04101d1) (q (ReplayFast.packedGroup 6 0x109a88bc109098144560ba91138376076a888c6930981443e3808574a21b15f42d181bb100e3dec0ed510b90121682884c393031d44160c08020a2031b9438d46cf8ae213120c6c06b03191b2e36785cf0d9543fe2a984b4a1fb06040ad50ef87aa07d2841c7390ffd416e2fe8428a0af160c807504f817a03ba824c6510555410e32c90fea077012c3058248a0671bac39044b388d212ca7fec57d22093fd602484288e971d2c06b4fcb8bfa10927ddc23b047220da3a5c7310e953ee61c790fc9f13163c8804f798b1a40ea7b8c58d1fe93d262c98fca8fbf17cc3ef4737865e1cda255c21f095531362cd8f4890b3151487748518386420a425c38d1ff9212629b90569087160c824472d85721cb2420c0171ee120ee2739032906b165c82748338b1a410a117c5f7045d20a62c6905a904b085c7dd48198bde3ee240ac2611899204e1348f78901f08547c441df8b26077a2d3c58d0b4d0c6e10d831a849b085c12642a384320a8a14fc219053d0a9610c82a485430864150441b8822106a20fc411083d08b610a822c8463085411844b58b1e12d22d2c58d0b491c6e2c8871a83c7164c0f141db8b26076a0f0c59303c11c662c887188967163c259422b842a08aa3fcc80f0ff11dd640787748e6320ec398475d90761d723a0c83b0e811ff642587fc8e5f212c39747db90961f6a3c3c84b0f0d201642588288fd720d43f54757906a1d5a28bc8430a2d200e42188408f6f210c3db47e590a21f923f4c8510fd11fde42c87f68f8721643e147cb8f9620ca400c7cb10491f8e3e587e28ea320143a84743900a1d0a2e4c8490b9110c642484308e572124395474f90921d3a2e4c8130b911ffe40c85c88ffb20542e445579006155a3fdc7ff0aad1fe640085568fef1fec2ab47e58ffa155a28bc7f90a2d1cd63fb851688631f9421840058e6a0012398c7310009423637481c32119441e0bc81dd8b260772882c5390b4316342d04f3d8b263cf281ec5952079438e2a290e29ebb139c7ae51038dd641927d7c20920ed088e1118faea0a316648284839806a20e2192c22306493e161a68f84849308741244247843a091a212c413084910ae209842a9e9b08847a6415b8a1e056a121c21d0485091610e8244848308741204253843e094a2d9c5950b6516c62ca85b08b5f16542d745ad8b2a16b223ac41708e9109e20984268853104c21444bf8b2e12fa2dac5950b6910f620a843c8557088415544c18b2e130225ec5970979130e2cb84c2898b165c26247298b321ca2390c5990e411c962cc87248647088c191431f84460c7a190c223064107ce2cd81f283db166c0f641ef8b3607ba0f8c59b03e11c8e2cc87228e4f166439346b98da21ae27c3c2211f0d3d6e2a08f5a83eb166c0fa510183b6154c25a50ff88d2120a87ec1770b3f14e42c681912072167a87dc46d094d43e683886da907f15ec372883ea1ef199c83750f58c3218f2842c33b067a3842801c7c50ef53e9e2cd90028ef31de442c90848fbb3e9c3ee501f8b06407a879c1bb1e9d1fb640787eca097165482550f18376074a7f8c58d1fe103f607e81010041168e2c685a29fb316347ec85a2a1df140404e81af0a5a118a41fc537107d43b63738fdca03b40740c5508382ea420a3b5c53f074601ec315876b032143ae236858509be1282427c6e50b061b0441fc6db107e214442786f8a1d3164c0ba81dc901b203440787d3073e0ff2802c21d2009439637786ed0bc11f5e33790e48eef1f5c3bb50e78b0e4152872c6670bc1438e0be81f7013a06ba870c1bb1e6d3d763498f5ca1bf161c83650a98dd642a286ec6eb2021436e37590cca1b31b7c81b883ca1af165482850cd8b321a4486650118b3240423d8c83b0f61434e2c690d31fe1435633a870ca1a7201c42bc85910ae411e3749046a1a315f480550018dd20f9480050cf83ee05f42cd8105029a07b40438093038e119282ac59503fe4152855c6eb2155402e29b86e907ce402a814c59b086613a4814469f89e61a7a866c3f30e49432e2cd856107e607ba7aec59b1eb943260708020a18f14dc2be90569ebb044c7ae50c58b36161c2a181fb0b6143060be81f72181430e0698469090d43062cd83d5020a07ca85fc5950b6216b4281820aa127210c42086de8ed7424c3b550bd843a0d92852c365214a0d9a39cc005100a1ce285dc57d037640fe2c9903ea17317e42f050b782ea063a85ac09d216714040a6502b8b26416c8158806a16301d40c850af920a034c5104f378b260fa479b50ab8b2642aa856c8090edf21443b781d4a1573cdc854c3d520c9429e31590a2a14b011c12250a387221b7a850c3ad0359427e0ae80cd03a140ce2199032a13b151404e814f029a02e40778045008211743f7c52d035d1d663eb87588eab1da43aa451190b21fba0c9c0bb0072039a0c5c1930a22062a832c59920c9426e2aa854903a542663b487d09ffb0f7c1fc4f478b1a416c7fe8f46a12f162433a870aa12b16243855093901e211436f4f5782ba06e40e9427d9c8609f47ab4f7389ce3dca841c6e721193f9636d9083109d3f4e1ec817507f23f4c7f250918b06058c824908fa036063a846c3e71ea316447a850878736058c360853f210d422e3608fdca113070482450078b1a15ec3729006a10f063c7e186daa10b1db40ea508390a2) (ReplayFast.packedGroup 6 0x447c4bf90d70a3e14cc87c91a71301447e0e086e71fd624ec88f885b245a411c4c052358a7625e28a1c6eb228548ce3608d70a4630fb4917c10503e548b691585b10a3e1484818522b8ac2157c1f8913724530fc4391522780b64884912c1631a6947ce1f681f2a1271a4435047818b0a47ca27fc54109fe16d202dc3a5145a0e941d5896100b6424c3b88780a12714fc1bf9092a2871c3c1ff90688f030e941d589610efa21743c085770b0247cc52347818382450c2af8585148e41ec48585030b6a147c2908781208e294a8a1cfaf23e6242c83d8a4690a713e42d947818e4640c41ea90e9133d016e1d2805b0ee2214c0e087810a0613dc48590c3948e1fb6069858103a91e0631385b30d5215dc2c3865914a202de37386fa80b70e941d58961244209543b492250b0e294402d86e714a60e941d589610c4e48942c28a470b0e294405b85770df621543f68781148215042da84c709ca13fc52590c312151e061d283ab12c248942c28a470abe189c18b890b0a0616d4353851f0d1e1c8c52583ff09923c2a18bc53f228502de29f86590d52140c27e80b680b729443de880302ee14fc1bf85910dd20f941bc837d06320c5c30986db208e179c42d88610f02016a912c53f1f5e47bc05bc90b2286290202dcfe70f8a070444d88970b060efc37d86430ffa1ffc3c98f7d03c6267c1f68bff1aee145c3f2816100b602dc39c4f4382f23d0a911c7810f7d48861d583a502dd487e36090ec9e870f8c7a14fe58af63f9290ec31514e1486e32e86faa43318ec280845e9fcb1b047f252178af6212290ac6c1149d484e33b82dea4230f8c4d2520ba416484c9088e58a4270abc15d8cc6a4230ad466b520b9bee482c6f4520f855e0af473f520d856e3aba905c2b1196148262eb86cca40f011c902c609049136ee1f18dba88ab14dc22a52038cee0b6280cc175203243a2024c049106d115629f897c889711542258530a403186c30c8530a3ff12fc17984bca39717ec8e551fd9e2a3b541998e28a06f40dc2d051fb8c0a0b4c12451f99fae16828fbc0f5186d47d627585b290c7152c2a48f508f831f0443151f389ee16ca8f8c3e51e8547be2a085b0a3db1b044bf51e79e7e41c683890469fcb3f9483f47bb82ee0c541f290010f760de27cacf950f4d43e687c90469a1f033c39c4c8d8382160c0ea4c37991a30dc0928d0ea3b714dc8be50f18afa43c27b8c3dd02f23dc41fc4f539436223e4aa888f23b6082448190df143a01dc29e8f52a3b728944aa853f23b546de8db845aa3b708044c98209120628542c181bb228e1dec3be8fdb0ed2075488d80d323b5421e3bc90e0911f255451191e7132607f484381770726223c50691eb82c63de2447c57d111e22448f58a27109228528f5c3c50dd60fc439187250da243dc806919b8d8e1c328c7c73d0cc53e067c082a2a10f28944818a230afa463c4aa81770726168c8438809101628347ed87692336446c7538125142a47a60e081d4a3cf288c4aa90bb07c628528dec16323793d6633a8f589fc31b941f390571fc21c6a8f2c67f0d41478e0ba908ca06f40dc40341738b1219d4250416f82e6002c0b751e180d60a6a8efc1771ef1477627d8148a3b701dc8ecca1f1eb628727a9c2011326285488d8f53228d475e7f3877aa3ab3d4c87051d182c647428e9d1ad0ed947461c28f78a39f010c07351cd818600828e5c5f90e19472608984c4a38f407c8e2cf691fe1470e27586930d4d47062ae85aca37f138435251bd870a063a858c3a32161466e1bf83a5233606428ddcf37100d46e627084c0a36f00fc41b51b5882e15d28d9c6910e4d46c68d485a2a35f1a3c25e51ad9ef6451a8d5c6170bf617828d4c3e30386201c7bd9106a34f0fbc83451a5808609228d1c6010d994686300919f8c9217828cecfd71e7d466e03a89d2a33303d4096519781ea076a8c9c80b0ed2201c3dc8177031e06440ae806b232546567c7841aa3270d9c14c831304960dea8c8c26d1d4d463e4aa853914453ee603a8fb8a31b1f8c3c7518b8c0610a28c4c1bb03b9461e21e8530a30b1b2c78a518382f24232085c1c9021607b28c0c76d1ef614448a5d14b03b5211e3c18846a2ff43c48becf690b4545ee81285a2a2f317f414d51778172039a370c3870dc145d621984bca2e70e1c36d50f78cde43da8b8c4690fed45be28f852f035d45b633a84fb0d5145ae2b884a6896710bc259516981360a6a8b3c42b0c06129a8b2c1f522c7042c0878020a2c303cc8afc4e108da44427acc4e11eb11b6631586d8a2bb0dfc36d48358d2620d28adc24f00d1456680485a0a2af026c0d651558b3614ac291872903ce15d28a9c63b0a02117c14d804922a3182c41b514f86c63dd41b5514d82fa06d28a5c5150969452611c8020a28f0f8c0e19106a28b150427e85b4a28701dc88d51418a56131289fc045085144f6236913b8d2612f289cc0b901d544de29781eea26b13f410951338cb21a82898c0f303e944be24387eb0ee544b602e80a4a2571fcc3bf5129a1ca15d2893c49701d544961cd86daa2471284022842aa24301040734ff388de178279bcf7b1ff23fcc79b511f9fce415a427c53f0736213a7e1d11b1f8644727c4c03b01491fc63be87f11f11193e374871a8977193c25d8474a23b0e4c36f511b82ee0e4c0c85119807e))) (q (q (ReplayFast.packedGroup 6 0x382e162804301dd314e02d8408988f314c137826304f6311a629ce0b04ea0974629527da4fa3aca705ce0b189149f671482bb19f549ee30483590d9949e600580e8a4ef39f471182af1d5949d634785050d5149ce1b58155064d49c60fa820ca4df09741318df6a4db006c00780ee920324040698a12a4d706740515269807a499e3028244a4cb0e9420452638eb22042930c1f903dd47e68fc86dc8263034c098525f840e435a92ec6090485244e06a80d11225496e02d83b0a4b302f482452578ca23eda92ad15903b5494e776806d19d93a7675b836d1d3949461c98958a49f02ec890524d9d3a3a9c197832d06563b246ad92071c05442e7ed910a9c6737bc71982b31c01492e1998d7ca493380c65c82bf1c69491e1db8da6a48b36fc921c32b1b194906777832b1c5948fe73a832b1be13c767c386511d9b3d342ba4e859d0a33fe75b82af05660ac47168f1d00da33fa735d1f90dbd382e1348dd89c0b0f8c76c47b78a721eda6f9ce051be63a641578e0a9be70acc15b8df29c1b005c0b84e059cd6395415e8de49ac315f40b1901c8ff714dc3fd4d3b9c0a3584706833b1a75358619c83371ac138167668d5d067a381291ec6050485075e0208170839f073c2a581d68c33186436a523b8af648ce29b85a2a3f7147c05651f18e4a1c9c369902ea22715e42d0507b87e203f2826c045207302e40744f658a72136c03b85a72072446a7aec21f043a0a5a431c1790a6e0fa44318d0fa376168a525c3ff2205226e318868d0d4d22662bd85a08a9b1dfc3f9877d0b2603d421785170a9a12d20c7c53f031d225e19086b70d6a1c8a340c5010c76118a324c2510c49167e52b9183145d142600380e888e711cc01040fd9fb203f4232cfd903e607c40c18464890b41bc393448381fe040c010433f812a0224010406d808647ea02dc33f00b60e9452792330a72120c40588031e7e01b488e4483867e0e948f88a510af648cc218c5390b4501b631383a5067e47c4528857b246605dc44c889d0a720dfc12a86bd0d7e120c520806d148e13cc2d184311016294c3b481910d521a9c03586490ce21a2422f906f205e12743918403090901b619f83a5148247c4528857b246605dc29c837f0b46201c4058f7b0ed20644035806d090a1014284890b01a633ea284c50103fa05244cf80f3222512160358db519520494699890a886315ec2d188071ff2290444d8897209a1b9438c899f0c1e18b47ae881d14961a042e4406da4660e9419f817706fe14e48f88a510af6168c4058769031e064401388090fd23f6c313815f00da03342d188090fd2201c23b8a410c4e226c2c68255169612143fa890b0c22015426c862d103a207c21887db083a3d92036c33f074a03340358477148247c4528857b1136225c9198405090a242c26c806d0a12117c2738a4b1eca10743ec907b037e1caa284c0ed008a20dc07486030c1602f416c4485a20e140402288370c061aa2241c33f074a47c452886bf0d7a15ec91981771136225c29c837f0c5248ec52384d50b42201c404880b0fd21da426a857b0a7216342cf818f004e110403884470fea153428484850906196c68787fea47714e42c6837f0b46201c4058769032201dc220844912161fd427d8c0aa473027c0a652378c5a20043c75233874a0cfc1d58960a46307f491851f1874a0eac19f91f112c148ae3749036a3e3016c19f83a523e2293a910c56f09414876250856f212d47c68f892198d763f5e79f8fd71fe147c61d2833f243215f48f88a53109228b28f8c899113a1bac91490f723e148661d2833f133e0e9419f90bb07c628b28f8c6eb0e1a1c2c202922aa3db266c265899ca3d7176c3665107813e486287ec4031b89423e0bc87c1a08e1f048f85069880a3b5280cd04713993f660e3818103dd34ce280814e9667071c87e433f80b60cfc599922314e12cce6998b33067e15f41d5805b08aa06ec2d188071ef6438488390a9130134ce599857d0756016c22a837f23da3f62599c33f06fe05d48f54b2f8b1219ec38847fb82ee1eda19fd01906fe0e941d5922100b6101419f44678c5a01fc3a18822867f0cfc91284668f6f058c2be908e88cf260488f8968867f0cfc91290db12750cfe365859908aa41a40b18d3313922adc538921d24561b042c181c1067e1b9c6b08b33165e2cc43db87fb06420c7c23386b72187071c2ba4d3382c615f469986c114e605dc847d08f211141a622a897d12fe3f944b4501980b648841d5837f203241a422a897d127615f42d1880b1006436c8f686daa0330eac02d9221203241a60b18d72a03325f44c0857d109225a202dd22107560e941bf805b080a100c10090c3203248cc834893b0a7e05dc8de87650f7227348f889aea4671b2c49d81632466272a80cc1bb203241a43658179244648dc29f909114e548de8f68f14a44f19dc3885019a032488c4b44cf181a633c280cd223037614fc0b1901907d229d2911cf432446451a861c3a50756430c4b051a78ade1c92861c3a500b608044cf82091216469c3bd8fdb03761df43b4831714823d6c86150698b0e41a28d3d147145941a683486eb0da2468e38791a30e2144160c19104a28704140f848538b0a214a87cc1bb2031016e02d83ab244e25a487c86bb23da161c86b851f2286260488fd0010f8a216c82350f986fe) (ReplayFast.packedGroup 6 0x1da43de911d1e7e063c3c8837906fa1aac0a887ae8c47204c02986228f5f0c6c3d78812a1ef1bac87b90dca7031ce43ca537f8dd6489a9bec09f08c54dee0219344a6f30e847e953779c223b2c1988d64a6eb187c14c531f8bb2177c36a931ea6e70b8414a4d33813a34ca03cc94900f223ba9b8c05b081d45460259150a2f3109c2128f93007e45e29b7c07718894db60558c44a6533dec7fc9328a4e7011c9a44365a4e60d929b5cf870ae94da632582aaa6cf087411082d6a6cb0f8c1f48a78a6c709442f053619e7e211e4239146a6bb0e4c9ae505b889e416a9afc605048d4d761c889488deb1abc37a535b849e0a5a9acc05d0145181e3038045106d4d5e0ba91968a37146c2ba535586260d8a9a9c53b15454d4621b8462a69f1b04892534d80d605329a5c4cb2225454e04f9152a693181412440eb817a03aa9a3c65905b94d163048246a6870e4c40187bd1e7e0de49a0c6bb06260d9a99fc3ef1df94cf63758710a22f13bc3499116a677030c17e51338222008279ac627226512ee25d91b28aa7154c79a53398f860efa99bc6e7243549d693a86a0a66b0fbc8d9464f87ce193a87bd0f70e214c4e2739312a6670fbc20451258a6e168c405880322494cc61c990b6a3d717348f5532f8a7e064436f806b0c4e0a62218c57908614cb63048712936b0f7c1eb89b49fd315042728fe8a25711a407a81db225612d2995cf7b1ff20f84994c71b0aaa43a2993c53f07421b7a992c6310c6e40ba991ca950d8228e2990c2ab0b9a092298fc4150a1614c206cc0d901be00827ddcfbb05354c567788ef5090233ba75dc691262a4372719ce331d0f3a1c15e82af1d1d3a1e76182b71cc5397672e82bf05623a1a72ecebb0572397298ec5cd0baa18f298dc5190a4e06c28adc43722b54c666408f1b04ea38b297ecf8705f61a4c34384748fdf14743f752f5813a4bf497a531788c611742fe8836a62b1a9c35285f921e9021642d87c50779020e041800101094c4e34991749fbf1b047ef53118752455a987c36b06c61ac4193530d83e607c429085610b5d48e62809238a61716447fc87f50a9e1c6a94ac4ed0b5e147429084bf0ae207b2116c26f04593e6e16092949a1f098c7cd49138afa343a480c91312013fae0e18feaa37b05dc8de53098a7e42c27e1c53f1f8503162ae80c4a60314fc98052df874a4b7a946c2b1251949ae01d926aa60f0f0c932529986764a62906c2af2419447629f911ca23714fc88d526182fa4982705c0bd1c1548d629f92349077166441d422f842a08ba40cc0311031497e2a1925ea45b0804916520786c2481a982c6e907b61c6a981c31307820a7416e834705b54bce1de87c510b64bca239c4c3098210ec23944bb8da61b44817900d0e49031606284baa6030e4c36e52ff87de440a97ec5d90ba2311c31e52fb89f6128a97cc3c3081d4bde1f7840c9a8734ec6b4832b1a854ba6079806b028d4b8e2b98710988f14049744815988e4b8c40a8ddf04da315a97ac413082a151423052f387ce1c6a978c3c7081d4bbe007801b01ce03bc976c4fb02e539ce7528e73057a395a752c2af056e3a92975c4e102e7104c20b8172a5d3104c20a809d0a8a1172942c54525094b9e20b8415235d4b9633b83c90e194b8e6238c6d1bfa096c72152e19ffa3da484452df84660a6a0c7c3a1031d4b7606880d31321193630b864d0bc146ee8dd85a4a07f15242aa903ea0e314fc838911ca5b710ac25052d986d618041b186b10d912d6e5d18b5b172910b6022860308594b5e34686870bc12e262cc859b07ea2e2296ac2ef05314b4e32b85e09027085c4094fbf9f7e0c6a968c0610145177611082ab0bba00825adc2af16b52fa65f48ba3057a2d6a933c04324cd4b3e2ff92cd80860912965cb9f057e2f3a964c7ad06354b1e355831aa58b2d9c4e992c395f64b0c5ad4bdd84de0aec4e94b8997122f72961c2bb17454b060e190e8a57f17fc1478b4f807a0912144c289169d4af604d820ea51f0ac494752b5854e0082959c61f04a54ac634b82f6975318741294b898b32166c95a8b79a5664ac44de472d8bde1cb25a7c61d15ab01841294ad18c860a8a566cacd16f22b5412d8b50959b2b4412b826115992b46568826d169d2d9e5d48b67169e09bc5c44b6784c6095c5b34ba996a22ea412e8b78a577051435352b98232014403e52b78a6a29fa95ac3df0b32166c1eb83dd13694ace1f483e5134d4a9e02992a6a5630f8c53252af816a0a8a91bc645054508b62f5860f246e08b2956c60f0c594aae08b80e8a553016412652a78c2a0932952c0590c2609320e8c1bb0afa0742951d0ad0b494a862ca859b04214a7e3168f9590021e5a183cf95060d4a76017822aa537150c2d85299866e389a94bc0291e5d4a562f892931f16198a947c0b1251d4a4e0178f2e88533e4c214803f05354a462288f92a51f19141858f959f2a0a8a7cdc0591f351d26185874901ad3e6e309830b1f360932946c0b105451eee1c287baa2870fb48a1503d8a86081481e528b91a2233c010514383fa450a81cc039026640e2944cd351b1a0cdc6df52878d1610e425e51298b1244a2229c4530bfa00fc2155199899a4662942c09d10b206bc31a852d106e1172941c4cf0b4103060a980c10041226629a8898a50315f47ff85a2a4ff335c6fb82c11d5d)) (q (ReplayFast.packedGroup 6 0x4e7a7aec57b20fd3d0e31785e092e711c4065477f8a1646d2347c68f0efd244e48a80f514d9231628686cc89c7042427188c388da1302460c6e70af64ed47b386fa917f143c286832690b302847b7483b80d606ca3e0c63b08b51dfe23691b8821b043489946818c4e464a26ec46d09ba45d2270c46901ea452a21bc46d09c246ba218c46d10750d7e0a186a882e710cc41a40ffa0ba040c3bf80ff207a2a4a07fc0ff0f82040c21b835f0d02024c07f843f08621dfc27d86750d8e05cc252857108e210ac2e785d320ea05ec190815a8d031a0407f47c182ba14ec46146c78b1241aa21bd05d02061dfc81e8a9301fe14ec3bf810309f61b1c21b93da8d8f1dfc27d835f01fe040c1d681ad02ba053c29d80cd03a10d7e081877f207a4174549810306be10c43bf80ff20ba024c21f84fb0cea1a04252842b0d8e42048b746818a7610de06681bb0afa42b42d1435fa0ba040c3bf903d1526417421881030efe0d7c8b741d18afa45f40e840ff8efe040c21884fb02e625cc04e854501fe1f0488392390c761a049ed8f5d0846108424688590a4614a421a8437018244a23e0c545013a0eb485090790a5a05ec22e842302e103fe08189730a8a0274218877f09f605cc81e905d21760d7c46288bf01fd0d7e375908112de4ba41af81ac8eff10c483b877f20ba2a4a3bfd05d150e1f042ce877f20ba13542bc85370b42201c3dc8f4314bd1f062ce88c120ba28e23bfd05d12261dfc54d88c1147605e43e08a6092271dfc462d05d22dd230e2be917e8eff2304081905d08621dfc53f48c1a0ba2a4c46188c10a764f9a461d05d1526230429d8431037615f42d188071ef642aa460c10320ba4374461809d0a8a22fc46090bb01fd230e82e8103204e437404e8545217614dc48988c3118a03fa8b7c53727c94376813905d1502218c5415027a04e25ca85dc17b02ce06ba813c103013a10c428090dd0a8a14ac8b78169262d25ce82e8a7e92df1bac7fb4103a0ba25c4081896f09f614fc0dd905d15263fc41c9880710163dec3b4902692df10c483b905d217625cc4b785370b02168c4038f7b228e259a9f3d05d27cb244c54b53e38a3e437285dd05d152642ec9f0c3e314bd4f1e3018836a74f4e9c4a2839912b54e9e1cd83a313ad4e966c682571b294cae0aa9285808e05c28bdc2ed028d43a61608db094f30a64149863704911e46305842a8a9f29e49118a56888345ec3e943e1874205d429d859326560f847a8883d0eca43a42a786df0f2211043be50b3872a0e7c1d08940820741dc21840ff813a14048599285029e03fc08190c921394a1604e90b3020614040a7934d274e037c0b392848eff140486e852f0efe4e9283bc58720ed4eee13092a6a69b13d49dd52e9a12e0d547fb50818dd6425a813c175278d10c682e8431152920d608488349677057480f4431967610c45a1c54320b12cee82e8a9320ba2a2e29b93b5100e3dec8a38a5e886310c482e897080c7018c12947678d8245ca218c43120ba2a52218c7670f021d9c27d81bb086214fc0ba905d07262a2c8a38a609517160c3bd877d1fb61da48138b4303211d9e82e87670a06420482c85b30a3e157c8084767886241743b38a888f07160c545477f8a56147c31d937c8ecf0e4c2c181bb0a7e045c2c98a610dce1d9c8a383e30a0213bc3bd877d0efe1e0c5408a911fb61f1440187f327a611a42598c8d077e155c9478b3aa103297c4288a96968701ac0a74a8b8cba4f2c84086fa8ecf1b9c0dd81750b262d0c3bd8767278d10c682e92e908622a2c0dd81751fe2201c7bd81db01e6202c3b484fb269a446a218d2e920ba10c453153df855a0f3a218d1a908614f761c98dbea5d30e4c29b93b510123f6c0dd880b0ed2201c7bd857b204e06ec0ba819125d2076a422d3d910894f6e04d814ea7b3409491d4f5582ea3d540ed4fbb813e18ec7dd9106a007400c1df53d780ba00829eac50108b94f4e29d90a683c7070c0bc8f7b0f721f0c0f1837d077e03cc125829d05f14f4627d814ea79f0ea41c68dbe9fa33f4498253cd84de1b7a8b3d16709454f2e2c080d503a94bce0e192f2a79313ec25246298c52420a9e3c1db032203cc9a64b438b063f6c7f381d50df611e423f8b430fc94f163fc87c6a7871f5442553c1863616ec11843fb86060fea9dfc0d103a94ef60c7877ca02b40540ee45ab8b561a3c275855d0abe12f4295872089671324259454b900e152c7a853bb81c6053a9dcc28b1efd152e2a585a2a76f1b8c7ee53b58af6168a9d9c3f7079a37129d8c38d07f94ebe84081d4a75b140435453ab9b6a31141368d8ca30303d4234918103a94ea63608dc2a74f027406c814ea74b0eb483c53a385c60b6a25ac46909694e866718c6f0232347a9cfc2c501d54e76301842489d310cc2749316a43715fc90d539b9db235dc1988e2ca733485455b53978d8e1b142f05395872a40d29c9c81513a54e462a084e50b59195632a8474a71f0a741df51d7a3ae451a25ac4cd09693ec620a8fb08883110428b538d8d82294a8dbc6bb26c13fa627284330a8246dc7f4538b8cb6420a9c4c4eb0d261a8a0c6c15d031916ae34784eb23ea16ac2d6512b8b2611a407a84cd2256076c28993878fca1dea9c2c63b0d454e0e1578e28a66f28ac8468a3e8db70e3436d47af8afe4cda0c7c3a11006) (ReplayFast.packedGroup 6 0x17408985330a8a24ac81b84cf1249242e29a84d50f5e3d9c88947b782c6471a042c90b122a219c49087b7278623d40e08fe5125a497c916892f12621b9c0424fe5870e219c4908fe5125e404c49893fd8dd202161f28084a7872454911890a8f6f242c48a87b7244623d23dbc915121623bc0bb838510ce24843db87bb125a48b44984085862a02148234f3f8afa46c20dbc6e7036d3ade75b83ff1d4d219e433892d10523cfc49893c310213cfe79f93fd10ce24b429b85a3100e3dec7a290db11e94ff6433857d1259401e29b9006a6ff1f1442d871aa69b1b948fdc38d1fdd3cfe433892f27fa2452433c38d10ce3f5447a486790ce24bc79f934ca1970f249bf4f3f871a40d448a486790ce500448a486790ce23bc435c1fb02fa432c94d48678b060e34433886b0a7e05dc8fd8927280e1f343e787d10f723f6c7f388030ed23cfc993902122361afc35e816102be24541eb86e7191a0df437d80cf00a6184c9c55407871a414c48a51fba80a24c48fd904aa80b1b949d6540385ba0d6c16d5401871a40d449853ff8faa4fe29fec92d27ab4f549fcc38d20a54f66119829d05b54f569ec87d2a7830bcc353510982ee44229d6c38b1fdd4e1e1d09034a6db1ce43d0534da1b624c297ac53923793ce629385191e714b4e33885e0a14303740728020a083132c8899171100d3efe0f7904103e916e62dc85c31f7e08c24bcc50b0a1a15a42b592d280f301e4850807b00ea249203cc07912f14abe2fe842aa48f190c957441b88f6111420d4425889e10928f6c5430b69362e19883351b153b4e3ce87890f624f02033c67909490196033825300ca14c2713c33d101d36466c28dad04ae36426afcd5f1a7e389c19a8e069abf3b4c6af83331ae13b4e19e83311da546d66da8d11023632a28d9c1c702b505960a88164a2a70024153824480071e5c3d1824d00060a8a826d04d20721172810c38b204101261018049213942d62fe863ca11f081494d50678a7a419a83dc11700ee4db2809c3f122053db609d8acd838e07b24e1c207253513862888f7b03761382276c4ed236920fe6e692471b791f7e16792ce8e2b054435581650e2a1b0a35cc6ab0fbd19ae335833706623b3a335cd6b0656358a12dc25b04da3912294cd35066236f221acc7d088e3c0a0abc435074e0124101815709fe293a0abc20327f210d41d393d507564bd404e80490a8a055c27f80df0a5219ac07e83ff0d7114a627f80df20f61ae41e385288d73404c53845298a522722335c9c914e2423c55c4529956e3fb45384157863e088c0ab81ae89d3054c0e54435a7aa080c04e8f6d02f605fc27492f5086913a6101809d035a4d348a94049840602749a6804900b6454c0d6404984064f5497a804902fe05ec21ac0d91a65074623493868093080c02480df1a6501260248673275a18d4024c20320f20e9c1bf809d0a8a06bc9a68049048e074421a846108ba189c30e84c727e248045668e6b0af227fa0e8c20320f20e9c04e934d0a8a06bc02484e902ba0dfc0b88529078e0ffc7ec85011a664c5c22f80cd0a56189c8d981d08a53080c83c83a7048e20fc16c8677040641e41d38247107e0b6497a93d5013a15140d7817102a605549a68049002e143c274837f0b3a162c365840b07aa1404335931708be11d42f085290c4e15d435c86e30d9614dc8fe90d914a520fe10193f9059a14049fe90b483a315f429b81d11cd647b44e186c1107e27329fec6a505e6102a9eac203013a4d342a285d3001a007441b93fd074e4f540b881aea7ab02742a293d4a7fb02742a28f6d27ab14b49ea53fb8c4e39ae29b8e6a9387271c26589c2a7f3080c69952639f3e091c2ff8460a4ab06ec29b857d24a93c6e931812e818307e40be83f103de15cc832405d836a06c402e803b0181393e75b8e4f04c6098412b8f1b190238b49fbc03d27eb17fc12353f3a2ae026c24c8292a7e3143c0b853ef87da1032887c709221d47ce0be81f923e51ac63588320a7db05f4918510b8afe034c8858c8ca4ff17a4409841b0fb61e4a658d27f19614cee99d82aaa7d707fc8a246538ca60aaa9f4ced31c4e0cac7725321868e0b0c94a8323002e4c829f3c35926894f961379292a76b02bc06b539f80c20a040544e159bea38541318ddaa6a734f419a8e18a4ff4d4c93f82bb19f14d4e16082bd19ad32c67128cb124fd405e37590169e93058c7a453298af213642d251718b1e15e48b852e99afa3bdc19b8e36a36b041c8da81ff0aba158425f852d03d9138e34984e2831f201c7fc9305101605dc1ef818ea52b002c00482c30556176c191525b888e106a926c2c7269140561ee81790376405291cc7d520a53f9629b8fe4a013451c804923aa373496c1d7515b8122456a4dac3dd136946d60ff9294818b15c4062506587de41928d7c53726a51b6629d86d8a3270ca4926454d89a215328bfc3ef20ca1a448d986f30d4a19c48375141a2821c9a8bec6a709221a828b7cff90c9d3d460bc8f50a29719e425451338cf244a627984a6a1ff19c435450dd8dca0e047f74cb1857e32c2855d0090b49428647e807713f141ae20b8413095140fe37286fa8a2b143c286832283c3120c0a441df8a223dec07a81e103be145487f503d87260e1c4ad454ba07e05d429b93290a9521661d488589e8718d47a150278086)))) (q (q (ReplayFast.packedGroup 6 0x81482c44e1899a13821e7c3cf194948a60be91fb820a07b28bac6e923f544de8a28a1c8a9b148491845178a9a145c2a891969f9316144e141dd837643c47e481dca187143c8614f699ed21fb27cad0e11f2a1dea7acc5891eb143fe1ae925c8ff70e143fd50b18406103a342c6850cad18d631a90fea123391c1378e3e9f2b3f6c3f64f7d9ea64512768c5391b4b05dc8584da186b20ec2024c5010091367e1f89065015a15cc89b4d9b89de44426ccc1f303e214bc2b992288eff006c00f81cb0efd139e27391749b1f17ec3648d7f8bae18f2696d23d24ba1c3261fc1631419209610291ec904716047f247dd87ae3b423edc1bb02ea4242040c5811e91009e0c4802701011e46309862d1f2a3df238ac2690cb9020e04182b31b69197630984470bde4a7c40940839b3a1e446cd865d1b3e17bc3ee8d7f0cb20ab41a8940d10460a2c1468c3f25263684041925b0fb61c52411cda506a2090412180070016011c01e85cb0b9e17fc6968c3f1b42208c4ef826904a6363a3efc18912811e463c88d9c8fb7207c69680430fb51e463ee8d7f0cba367c2f78791087e1f7c32c82ad2526496c02192a31b4a46942ff934e883b00d420e47df8fbe0d6c01a8d2c8cbb20946cd87dd1afe012c156865d1b4a4a8c6ce48258fba35fc02582ad0c1609241a88d9c8cbb1f746bf82ad1f1a19743ee8d7f00960ab4305824906de36641a38d9c8fb71f6c41247df86b634b43ef841c90470cd41918d988fbf0d746d2834706a2366439b8d9a8f234b1c61f87dd1afe196415692931b2e496c0218d9d0f221f7c7c682411b42367c1ad8351088e09ec6968d9b035a06244a34791855a1f746bf86592526496c0218d9d254636942f692c7187e1e4424c835b0bfe182c6d08d9f104a1f844118715280d2096015882508ee05c400b8fc48f231f746bf86592526496c02192c7187e34b404187911b3d19766c78283269d020e0138255055a1f746bf86592526496c0218d9d254636942f6865d0fc21f8c41187450e2a366c0c487370106366422383471b4217fc8d2471584aa09fc1468d8f1b42184c223862c8cbb009c15687dd1afe1964949925b008636749518da50bda107441c84470cba36842ff828d0492366c194834703121c546cc52c78fba35fc156803d257e36846ce92a31b4a4b1c1459406a58f0ab401e92a31b4a4afc6d0824106a2501a3eec2bd056e365a32fc7dd0cbd34360a892c6810702040418051022e45dc686540d855a18248d2940ba526496a8c5c03f23155026240897aa80f1b5c6cd54019bae374c36b8dbe9943500465082af193d500615d82b11afd4f0e99f9355995236d41588da6a69f1b5c6d0533f855a03b2998c3470d6e0c8a951c35d24094a4e94982bf0572365a949cda3056236c292dcca3194e0acc650521b840a03fa810c7d10ed24082907d163189948362be81c101a24a8a272c54109ca47048ba518da31a08ba8e2c3c7244d469e03b84d102592dde5ce8b9906de2dda8ced19d24653c6e2be80d106063c6a081c20f020546669e58555243518a62c1934e80e301c43145141a38a43c23a9d1a72281138606984e10ea646628e3c3c3080d46de0dd87eca33700e4052801101d1461e1f681eea303080486b5085812e06ca406c80d10513db60be81f71f4e3db483a4fff864e0da278dcf1b0b493f960dd80d3099a46027b3c28305f13d562b8856109ea108c07084a2904b17a492d45bf9f423e447be85bf10493cd60dd80f51ea93b963158e6a898b0fcc08987290ade15cc262852d03e93b367c3864b1d9938967ff8ff09c2314e47f8880b0ed246f2703c99f18831b044e54119994604646204de99bd236026fbc2b91bc537a66cb82b5194524c6498920f241a3962498cdf71c4a0acc6f44779a1c203443bc492f839207b2496cf150dae3c3a48ac9151ac9249677283351ac92486490832f0672381a490ce1106663b2a48ad0851dc923f6337919a91eb0e047ea48ef810e02740cd918690d307ec8f64867850e2ea20ccc1a9033214c2430c5f105824a4a042c861122a2174401892f11fa428c47a88671242021443483c30a7e417c477486191ea24bc47e8861125a18ac8a28924922b24ac4989047122923d6495893110c224b448a88671242080410388f523c623ba497c08510d2219c49083c326e224ac498891507ca0214434823310ce248402d83c310c224b4100820711ea23bc87081790efa1da43de853f07264cc41bc815d26a924ae4338921010a21a41e18861125a245491688f507c6219c99f8920924f0fb42054869920621844968085122a219c49088690402081c47a88ef02ea42344988927125e0f148db9016924f24541f185830dce0704960877b1fb61f147f38c8d077e0ae437d486990d224bc4338921010a0f146e248699206245437381c110d21e0c493486990c21e04496486190c224c448a886911de14e4495892f0af61b9c436c6911fe220244058fe710061bec79a911c90d321844988867124202144368869074e01747b388f480bb0fc40fc817d24c207cc818851f00b93d9e29b892b125e402448a492b90c224c448a88671242404c79f88f490c324548238861204a0214433892112560e9c7f888ee925724548238861204a0f943748867124221b443490d10afa3fc447a88ef07da07e40be926103e6) (q (ReplayFast.packedGroup 6 0x21d42be8537218e234c265934b25c2201c4538f7b078a451c44281fd124d02de43a8ff1101215f405b81df11a102de7ed81c10826075406693c90cb23f9c05b88e083bf15f44048fdb0382075440381c103be45c437190652041077e2be88091fb64224209853703be228c06a8a2510cb0f0c5f741df9fce3f6c2be81c10dce323482086fb0902301a00fc085001e0e7c46a90c710ea15f429b84d30b4220247ed88071ef6104c20b8deb25c2350c0ef8865003e442c646889111a203348a5486591ce1f06809888083bf157c83288e6803f23a444188a3144a0fc49838fb91115003e05181df073e235400f800f0afa14dc62387c1110a23348a384cf22b11f062be85370dd2434443c84cf283e40da2ecc6e91ff9007e0608203188e177c00f83270bb21f0443b8315070e487c6dc8db71496220a3e0c57d0a6e451c9118f7b1126201c94145d984060b561d392f68147028c46e41df8146237446a8085001e077c1f1888083bf134c29b857d0b42201c0ef8880802b0e9c8e3400f873e07e46cf817d0b36003c2ec85d1002a50741d583a7048e4c7c1298545035618f440a8888814b0fc493040a3873e2354007801b0146081c92f91ed0f02140c468808511c207043738aea81470e7c16a80a30412140c2da852124622202051c8750146003c00a80a51bf2006c07482d5073e1f044328201110121960078015014a02147f188c88f8321ec463886504024dba16ac39f11aa0b5410480a31bf221d44688085119201dc27042d585aa003c8a281d911aa006c00a87c1022a02948fb80848f830b541cf9145001e007c0b685df0ba2005428190770296053c36480a900b610349e08327051e0da43e042d5801e007c1cf816d228a1e042ef801b0bb2174493680e90a0641dc364888d05aa0b3c1e186a9064618f402d8d3b113922361cf800f0bb2174400a9371081618f405486a705e60532443d20b272521a628f93348f8322747f688e0873f0e7c45e90ad110e237443a84fd10d21f02443c18711ba028c9f587c1a0ba2202051c413001e105400a85410f8213f40514871860a20322ccc1f702fa1662437c1f702fa41e2412c7cf27f116661f9922e8a6b07dc917439f917a235429a88c9073e140c412859910ea23442c283a120aa3f4c440485383fe214a2ccc825099221d49bc8dd103fe22021cfc39f001e006c6fc80e910de16642c084690382163c49580d30fda1db446588e090df37e4007801f00360054945439f801e006c6fc80e9038221bc438886511a61ba41ed9305272a40d47e8885b112a0e7c18187c5110e22349ec83be90e344bc8ba8870a25f07043f6876d1ff24c14473486f9bf2459c2348659001e006c6fc80e90382163c897886f0dee19dc3b5486f8b020704810886f10e223a406987ed11961db2437c58103824c1442d8fdb1fce1fb437d886ea2cf45d4469512f88d213242c093cb01aa44ba465c6e716021fda29ac8bd0a6a42b4465453591aa22f429a88dc8b4f3a0475982b31e2114d6267853527fe169a856d3ff1051019e27d80e300cd028e051845c9ffb0f9481b47c1882610542a084fd0f8137e6209800f082e006c2c28f5b09ee459c250867901cd16662cc86eb0b0e436c3bf4deb838215f47fe80d12159350e0e193569a77350c69d832f06664d4a664ccc91bf237ac1588cb2924324849f4541f87c60f94442541d83f24fbaa0dd159231150661f69260a25705d4895541781ae1d1c5684aeb822e163c23b84690b021fb406980e90eda2bac3fb50218dd21b9c4744e198a7e40849fc4d439a76350c19683311c314fde14793f690af215c3b651b79fb646daa0ac56b0aca14c2a09c5590ab64802971cdb504c636527c5c6410be219847c592969993332415d82b51cb5332666c82af199144c62b092e2825b075409681b922611f6e29f839b0fb550462c285aca81f050c076492981aa03444944fad8ce63eb29f1c5870b594c2e023835b04814b1e2f3844708394766321928ca303046c694513788d21fdc86cc76d0fd93cb61ab8f2d05ad308e08d8c22998b335465782af198942f61ae93449ff71ba438d8ffb246542967ed8c8ca0a342f48525049842e185440d40658b3604148a19231209215b40e485210a5e01942ea861f05560bea824c10522860bd417e81c9209140a6110821f020a0fb417a500184d63912481c1ed0ae240a23b5ca2520a2439c8288a2523b21dac4818951871a286a481c37f24be0e1c1c989508ed7476489b8903245a497c8c08533200205dc3b55001929e255c1f286e9208e436442d862b0f8a274c800805b12a325341e2840e9207240c50a8a1b0382414c3e78fdb0fda43144a851d9840207ec50d838d120628540e090530f9e3f6c3f68951a0a61f347fc90470fa2200c8ec895712a63d6c4a8853b0db61aec84051d9a0a61f443b4831723b142fe1ef817720ce4c2c3b2454d8a9a4602828ca2520a242fc9638992a17f497c44750af8b0e4f8c85f5051944a41dc51290510f0203b4654940f25fe42baa07c0ed1952264c8c18900a0a3286c82883f5136a3732828d3e320a1457e089915ea81b096475150458fda411498254078ae21282878c16321e11dae1c9876b13a6016c6df405d874e01729ffd3ff10214d3e7b49328a58f417450d529f8b0a150c27b85aca4b70e3436f50598a86) (ReplayFast.packedGroup 6 0x146456481b3173a2eac6559408959336e40378ac9019a500a564c5ff0a4e1464122804703660c1c58f8747819a156c20c85690952255450f818909022f32183c0cd0ab610642b484a9159101be6dc8419019a2e5c2b4855b056201bc25483070e8e2b8c2408a1f15c612040668031172e02c416e9403068e2b1c6db8ad68e8f03345cb82b10a4e1464092874705ba500c1a381b315d609dc6ed8b2b031225226edc2b1006202c4240941695d700c40588bcd16422ec42408db68e8f03342ad84190ad212a44e982771a7e2f32183c06f172e0ac46dc8031016208cc5758125060e2f34240835ba3b21d1c06b4307972e36e4037823315d60ac42938519060e05740c481b312a90c1e5cb85ff050608cc57582550be600c4208821d0a1a142c1ad86170bc218fc1838b1d09322dfa183c125056202c4029928d060e1e743a0838b00f92bae066855b083215a425482b1159334fc571406f972e0ac46dc85f3082202c410e85270a3234bc0378255050608cc6ed835b02ba06cc4aa818915920e2c7a9435b850609545cb82b1016237a41ad8b2d158e2bac58e4de9850609545cb82b101622fac32292370f4637a45638acf069641243558ad69bd30ac40588aeb16fd376e56c8bd115d62df2037c21d1a5e2e5c1588db900de0e745e28db9043a34bc5cb806f05620e746ed8de913a5376e13b8ada873b0d6c1688b21158e09dc4e9406f856200c420880b10a4e14640ae81b31bb60d1c168895513a601bc13b839d1ea62b22037c21915b22ec45e8806f02a24db491b4ddb82ba146429381b3178a2b6c65a8277129136e65cb821d257e0ab46dc8ddb1a5e37b46fe80b110721f647c8923717d537f623e869d17c537e617680ca9bdb376c95f8db9172e37a6058821d1a5e0ab42f98411043214342858b2317d60d2c3228bb305461aac3ce87330c1a3eb26edcdb9257e0ab46ed8b969bbf0dbc5bf4ddb97ce02c440c87d91f222b426dcc28f257e106406685690ab60d6c1a382d109520a246dc8bb117762dec5cc848104be27fa6dcd2bf055a00c45cb80b11b7236dc3968b2a9b7312045e68db91bb30dbc5c54db98bfe0874286850b0c3a178434389789b6f20e43ec87371f222b445e64db3a2a244a43b04dab88ee45426d4c28d27e9366628792849b1717ac12e86130c59311e1aa8c469a5f185c6974d3f8902287a474c44711d1311e2868c469a6304941854d2f8a1a142c2fc919e80ff014408f807e99af143c01d8cd69a1b00e4285850f01724f5a66bc19d02d93316592818915b932d6591818915b532ae58f818915a5146e28c851a994307dc0a54c9f9d5e335c15c8e589923324415d82bf056237b2648cc91196a0abc6674c9185660af46554c7185760afc5b44c6d8df615fc5554c578aba12f262acc551a023c8423f8f228973165c29184b90ae9315662a8f2508fa342262ac47b0902340a48ac915253234fc19c8d70988f17ec3664aeb8c8a4a9c7cb82a2949733145258df50562379a525c2bb056a395a495cca11bd1225644a917e91d300ac93f46b9866a1ae2473c4d92215235601292b891a714fc88446858de61a12466c3f11b31106e2f7841a91970aec9f2441f8bee107a464c2b3248d231e19a8d0c883b17cc20e48a3807a4e7a44ec347252903162b480c48cab0b4c93340c98192195244ad2e7001d224e975800e83c70f8c0f1489182ee4d0a446d0b3274d222e2c39226883f00dc20f48899e8613cc35184a108424b5a345c295034e0a5a211c4dd0d1611b47af85890cea3d642538423084245dc87291c4910b15f4a0d488383764efa440ca1101a2243c06680d5149219d43638f87252521ee14693e690f300bc23f811d01ad21de1a481590649218615e82bf193d09f674b8e0905763392133c331066a38da132c26504ce09f413c827718ad099e1328c551c7e09ec723426584ca099c130826318e1099e1328c6504d23a8a132c25f04ce0994636427384e6218470a825f04ce37f2139c877212209ac1398e4290ef376c6ec82791bbd218612b825d2819209e2c483d08cbf192c07845dd9b16162e9258d448487090c12085cd03d70024155403387da07ac019444b8be24a5a0f8c5ef0cbe107a0f5c05b081900ce01981f101860aac32582eb03d6451498e86a0868b134c90641eb806607c406182ab0c96176c2ea85cd07da3f6408785dd0ca60bac7c39065081a1a9435083450b36112c29381eb0aea18f41d884f3078a162a225c59b03de15b431e86d508950d160be863d0a8a02640d741f187da00cc2cd81f10ac215b42b98f1d05f900ce1e182cb05860b241568d9507da3f64019834510ee0fdc12b882706620fb47ec831f1b790d166978d8106620cf419b8da91b660d146d540339b6a0fdc43b82570066209e6488d31104e218243bcd8706ea0c7c6c1403384ae00cc413822a8d9f0fcc34a81130ea5131634a817d07e6044c26281f50a561b3a43ac0e30cf213ec03386a308a6052227cc1ff09f24c3241dc31507c6070c0bc83851e921524839480d84660ea414942ff85fe20323e0c5870b664f8c29ac5430415104e0fd929a873f05dc3fa41df82fa14d2007c00f115d02de34c8d0302363afa051c15d1075007e29b8f3e801f028c007839f11aa14dc00f80b725da21d40ef910307aa1f049608f7b100e4d2c46841dfa5da))) (q (q (ReplayFast.packedGroup 6 0x16f42fa8739009e0a7c0e88b7d17522f2a0e8c35503a10a7e5bf8ba917c907466098867171d0736039815100ae00bc03783b7056202c410c832903a207345e88beb17f62e341ff8257253a16dc3c28b131f224a342e28b490e5607a40298ae5034e04e410541cd876e073460082f3162d073601782b1065207341378257170e2df45bf8c47171e17d411887851f22232434b8b8a839b0ee41dd82b101620ca4283929d0b6e1e143c38abf1f221e9c1518fa90c8e073414f41d180e6015c017806f076e0ee41dd82b101620ca4283821f05a22f1c5fd8ac117b60d545fe85f504621e143c38f910f4e074446482a317ee073469782a517e90b46039805700de0bbc0a8802f07720eec15880b104320ca42838ac317a22fac1aa8c1d0bea08c43c287871f221e9c1768b13039a0a8c2e2872b009e219c60882a584de0ac43238fa9053f48e42ab407380ae089403783b706260ac405883290a1a0dfc135873706c60da43c287871f221e9c91b807315a20a7c1778c170c021c14364429f843e2fec5fb861f01f7143428591a080e702c4158923706de2e345c0807302360bcc584407385620c2a02bc05700e603ec1b78b4c81f701cc58c802d00ae01bc1db8b5d056202c419482ef16da48dc3ce875d01f62b2c0c4816481f700b415880b1246e1e843a68b37043e0edc5ae829d019a15b42b4850b0a1e018417680cb160e008408d803f01ae2d8423e8b63028a0212039c05700e603ec03783b7054a307c15880b1053a0864066839d009e01841778b2515ba3314016815104ee235439f8f91053e1caa152c07301f601bc1db82a505e20bb45fd42a5876e2c4c1778b1083a32c441788bfa81f7015c1b78b9080e7015c03783b7056202c432292370f461cf4039836f15a62dfc5c08b39080203ec5c585ed0e5a198c6d58b8281f70b444a8407381620ac491b87a10cfe01bc1db8073047e08f407d861d17e20b448f240fb843a02c414e8219019a15b42b4850d0a16143c2f089790cda0b449e38b2317b62f84016815108221ce40278df9004101ce07d80b1056248dc3d0879d0c8a0dfc14e89d31f1a09e413b81d1257e2b6c56f835d00e62b9a0e8c0b104322ca45f28c03005a05441ae8377182503ee141823305023ce415880b1246e3e443d2838d1ea62b245a2405780de0edc1dd82b1016208640e88057054a191491b879d0f421e8c39e84b116422f145e3802d02a20d7459e8bd3080216ec14182331796286c7f780fa8b770ddc5e491511f1a11dc1688bcd0bda198a258c74d056202c414e8219019a0d441ac827f16462fb4016815106ee2f848a88f8d08ee0b7406b8491024e2f8a1bbc6ab082217cc39c87330c1a12aa152c06f076e0a941a88bdb05de2faa152c06f076e2f1c1778bd0853f1714151405783a201bc1db83b90776015c58c40fb8c8a48dc30787a30f961a0a02bcb5716b22d741ff8abd04960ac4058850705de0bb45b68b07246e046c3d08751039a0a7c1fa81d901ee03ec02b84b10ff21efc1be429f81620ac45b692371f221e943d187cb0f421d4408d86450e2e4a3c186868304aa3f5430684ab01ed074603783b7056202c41528b4d16ae2d6458c8b5d07fe07445b68645246e18543d087a30ea21f2c59b829f1f5507460a8802d076e2d7455e83b907760ac405885070b761e843a6875106ee0bcc583811b00b203e406b80f7039a07448c4429f83b207a414f8b068b770ac40588ad1251a2da42e2872f0f2616ec34b8b648b77098c95285ba8e5f00b405882190e5e01642ddc2f3160d16e61318b64854b2f541a88bf0853f046c02c80f680df0ac4058806f054a0a7c2dc8b21178a0d742dd8bd28b730d441ac8b230b762fb214fcb5716b22c641aa829f16de1e743d888c6854b01bc15880b10652089401782a502a21cc459042a58b723b4c1524731856202c41948b2316320d540178b310bea08c43ad87848b8f2b641a88ada873b087c2b685690a16143c30f82f104a6032c8a4406f856202c414e8219019a0ca42b685690a16143c037875b0f0a1cdc3cf802d02a20e74463831b0b8e170c1b7836d054a1e74398804f15a6087c30f82f104a6032c177802104722d723cfc06f06de0db458e82ef16491d6e7c8829e80df01bc15880b106522cb45f581510eb62db439b87851f221eb415285c306351d6e15880b106ba30742ddc8c7073b1ecc3cf829e80df0dfc15880b1053a033419485690ab648dc3ce8f910f121e941c6875b0b762c8c39b8b1906ba2cc4037836f164e2c748a8876108a6113c141839d094d1cde017826b045516ee3d88789056202c410c8329005a0544463831b06de0db42dd85c704621cc4027873704aa2ea4569cb7f171e0d745a647379f521cdc5838b4d05da2d723adc2b1016248dc7c887a5071a2b243ce87b10f120ca43ad8b2917ca304c016815106ba0c6c5b285bb04d63cba564c27906111d6e46386d716511cde39b8283046608e45bf92a3171d1cde4e98ba9047a2dfc85e8b8e80e701bc039828317420d1c5bb407380de36e45cb80b10bfe086456482ad048a011c28c8527036600c4208832915a62e745d08b1f03120d1c4a48b9902a21cdc0b2841d0eb601cc3954ac980de36e42ff8ac915ae091402385190a4e06cc5ce8cab12a92b5e1688ba0959336e403780cd0ab610642b484a90a4e) (ReplayFast.packedGroup 6 0x85c161932106a24afc10d82bf13a60a0c69f8bb717920dbc5c1421b8a32149c0d98b2b15c62eec5e6818912920a0c6ec4217819a0744152803f17ce2fac5f082bf0bde01cc4158f8f103107462ff804f172e0a8c163863101f30914004936880af013c5cb825500ae097c13081d1042e0b1c07c421780ae095c5b941d18436015c130825704be00fc10b8b1903a22d5c5b68acb16d2114c5b085ef090201cc4158f8f10722dbc1aa8b58842f015c131826104be085c01f804f172e03342e38225178a2f9c5f58be506860d643208615054a2ecc5f68be10d5617b420887ff0fc22062112c2c306a24afc5e5421b80ae097c15f821b18e22f9c1a88bcc84370c04156805704c2095c12f8255009e2e5c07c802f163207445ab8acb044a0d041aa8b5316de114c2fc864b019a15a42ad8b61068e1ae437b808525f619f207cd2690b8d015e02b8b9080e71904240866280af095401f804f172e08c410d829f060e0b8c30e80fb18e2015c135826d05120ca45628ae3015e046c40787850f0e1d3c3d384ab01ee3f5418640578c3a03ec63882e3005a2db4583811b01f220b43c687ab0f6a2da4320830d06922d842298acb04ee2d5c039835500ae2dbc46383d705c20b421a4c3470bde198a07dc2210a1a142c07d40f9823602bc01682210a1a142c3a687e101f22d841a3883901ae2dbc63886010c9617821a3c47d09022d8c34e8b6881f31d443a6811b015e0884286850b08a617f456585e100a2192c07c8c71095e035c5b1847708490c1e10d8307053e09541a4826b04de2f2c1a38b4486930c1c12a8b65166e09e45ab8347880a069c1d9429f84360a7c30e8b5904de2f92183c30704de09b45704307959609ec5b2429f843609541298061053e2d62168cb5d04da2b7214fc26d15b5086e12a829f15aa013c5cb829f0546095410d8adb15c60b0c15f8f8d060e2b7a10dc04f172e0a7c151823104aa149c28c827704f6086c16183511f1a06cc5e68bc9057e1d1a10dc02d019a2f9c5e28be506860b8c1528bb3161e2f8410d8151015e0144208872b0fb22062152c5690ab645443b0844f094d0a8e110850d0a16192c30285e0853f187414f827704f62f2c1a88be4853f187414f8ae104f2171a14fc5cb04aa013c5cb82210a16143c01e8061256a0912118c329009e2e5c118803f04aa0a7c563827716420d44591429f844203342b6856b0ad2142c28785250a4e156c01e806100420b8c17082a722a61ca40fa8b251f1a181459582a309520afc509899107ce2882118c2210a1a142c0178b19057609bc1368b29158e0b8c30e8453160a2c9c057811b0bee08c43c6874d01ae0a8c07dc64b217100fe0278b9705a200fc58c80fb04ae0a9207dc2d1005e00fc58c82bb053e2c1419480fb04550a961728b1c853f013c1758b96807f013c5cb82eb007d074612b85b880df098c952403f85a200bc0e8804f172e0ca403782ad007e085c14f82a5160e2d640398b53015e046c02c82cb02a22da41a3826104c62b2c5b2845316c21044240874a868f046c0578f9900b2085c7d0872b0b824aa2152c2ad0652095c11587870f4e0a94587834116160dd41a442a582360c2a14fc2ad16ae2c3412b80af0236016411587850f0e1d3c3d380f71faa3ea201fc06f055a0b4401781d1009e2e5c15282cb068e0d041aa82e5169a2e3c5bd8b09171602bc08d8e270f0a1e343c3874f0f5a1d343a187a7118e035c43c847709022e145c1829f007e2b3c174826d00a23ea45c083d901ed0a7e82d8427170e10fc228826f00fe2b3a037c04f172e01bc14f434785ca2df2037c2d1005e07440278b9717aa088406685690ab601bc12b826104c62d945658d2f08a631c41b68b6880df1944110806f019a0ca42b4850d0a16156c58b834716ca185c69785e118e22da42fe836d895234fc5b0434780b2046c05782bb0456274c3c2805b0e9e286c7ea80f680df0ca4309834706820d540378b0716162c5415d822b17ba1e1402d87ad1436231c1eb834985d22c42037c06f0c264aa43c9878711962d4c1ba82e916b90d1e5ac8b0f057608ac7da92a885a3013c5cb82e905a20d441a1804f172e0b945d98bdb06ea2dfa168c04f172e074428682d1178e2f1499082e517620dd45be42d1809e0ba45cb41d1809e2e5c174804f172e074414f850d06de0dcc5ed932117690a961728b7e853f0b945c841d186fe143c987837f0a1a143c7ff804f172e0a7c17582ad06fe1944110832906920744152827305a22c1c5a68b650236343a168cb97044219440e882eb0e6e1e147d082d1068e2dec9528bb8868f0dbc1b682e917010b46585836f16110a9602782e5172d0a8e5958481164d0a7e1bf804f172e194411088bf06d20b940e8837f039a31c4286850b0c024b5a112c2bb16b10746286850b2355073614a827313a503ee08d8fbc80e70d1c1a08b56805f00bc0168b18809f22fc027406f8bd6179c5b7404f809e2f0202bc32906a20d545a98bbf0bea08c2027c2b101620ca403783b700ae00bc0278b23164a01cc1aa8b310bea08c43c28f91246e2cb41778b1d04ae16dc1798b0480e7013c02b822506260ac4058832916420da439b87851f2248dc596836f163a087c30f80fb15a22caa027c057005e0ac405882190652054403981cd246e1e743d08789045608c412a826f04ae)) (q (ReplayFast.packedGroup 6 0x158420944ab8406024c0d640059fae0e4c88e815f2236014400287390f661e54463881306f5121627d889488fb184c841445187864cca227c6630e7a1d8a213c20301364fcc14985ff053110962be93bf07f63c6c0dc80f321dd06ce0d981ad02fa08421eccc911bfe398415a8cde87771da4448815d11a50ee66748e0f056a39ba1cfc9e7215a28021cec32b065e38da1cac40122050e267a6936a870318e47a0437781763f121bac3a921090dce1c9838d12890d76134835c86db1624253435d804a188a1aac083194e368c15a8d8886930e1c9bb434782c635f217bc6f10de64034242421f876e48fa0edceb71c5a0cac76c413d8382160c9d79056816702ac03c8c7c809b02cc09e922d07e2078c37886eb0ae61a440569143064214bc0b791b902b610241e8804d0317087c11082f6809b1bcc34885730d9e003c0c580ad0da614bc378848522ca3eb40ed86a51e864c942fe850501560394026418b843a076c2ff8484827b078c059818b027a05bc2af8347133e25848049147149e1df47d7906d0ed2021418b8a40868f1bac7f686cb2372310449d8163073635a21a0d21f12f9076e0ed848483c704f40c580b30ae602940f186eb2012381c87641e38abe02cc4e18341114215cc05289a1113e04f40c586f10de61bac37183ef0d2212141f186cb242a3bec1e886730d423d0c9928a4313c20e4436c81e310790d0605983410abe270c2b980a513910d0609e8fed03150b2e70d832d1c1d08561f18dcc81671bac09e818b01661b8c10a9323059643b451d42cba1162a4a10ac6eb027a062c0598215147225c40b78163059508562d585830abe150c209908f2096085451a8a3712123f944cc42158abe104c7f689b8831704f42c180b30dc6157c10a8a2b211629842d58a5d0316150c209908f2096269c4888fe514b5062e10a80b30dc628ac09e908b14c216ac52e858f0abe41b452c842f0a76160c4b381630fb60e6c4d39055122201dc0c54215842a04f451683410b06058c1cd87db14e214fc2af922d1f5e41b42d588f3135226b403b858f085e062e80e818b0aa20e7c3b2434192d2157c4e18a70842b085451643078a6e1b04422917285a30f348c24057870a015a118ceef080a3bf210ac13d0d824eda09ec573027a085405280b30dd62a5210bc3871d9d085637589cb042e08c20edc6730d4104f60ed813d068208c41c286eb0afa058c7f88f79101205d47ed90891365076e09e823106821bac1a381db05a229da0edc3490d2204f411883410412058c37586e30a7e0e6c1f78215037605d485b87651ef6076c0798753060e465c41d891886931a4409e834104621bac2af85b102de1b2c8dc851f0a661c9c1ea838502c643e46208d68868f04f4118834101661bac531883b137504f61a0823101661bac1a383cd0dd6298c3788321070a04f21a3c341245a08c470886eb156d0d06375897e861b41a4767430794de3fac4e342cb8d960b2a168c83b139d0b2e1e693231ae10a7e8dc840c84631bac528422b8afa20ca07cc53907160f5c94040b38dd603e4059822b07e641744d1422b8dd603e40598a3107ee0f3411540b38dd60fdc1e680f901660fcc77e83d7145908ae1eb8efc816703e4116823104561bac1fb83cd0de20c8476a8bf317de1b8c05981bb0b063f5480a8f4506de1dec7268fdb05da46040ea422b8dd60fdc1e680f917e62fbc11586e30abe265c2c181c1053e150c84788f10b56412c4ce913713350a7e07c822d20c62682059c1bb0b063f5480a8f451f9a0e243bd8fdb1fce1f940ea86fb016611e401682bf0e9108c637583f7079a3bf2115c6eb07ee0f341c6822a845b0f5c1ee899684370cb46b940f9843603e4371839507f21f3c7f3858320f908ae1d78ee6844b41d40d7421b87aa1bac1fb83cd0de20c843ee821a83df05f40fd81ee84370f744d783810de20c841ea86eb07ee0f342b9821b03de05f40b783af0d962494765421b81f20894371821a844b0e0437583f7079a07ec0b7896902c60ebc6b2421ba11629c207cc0f9042a085e37586e31fd629ca10ac6eb139504f61d7805681f30fcc37883210dd60fdc1e687dd0dd629ca039c4df08da448c87d4057862a3b2a027c6e703824f141df403f83d204f4108402f97e20ca402b80f9005e085c10d822b0f0e1e9c01f804f172e08c403983090596307c59a856b0a4a1c84194822b0f1a1f843c588310f0a03ec45f8c150d4e2f04116860f087e17ac112865f042a30841b485c30752255451394050d85089628684770ce2124433a86c9181220e461042158596085432f8c210bea1aac2e4939d0822302207dc63101f501ce01f832900ae03e40178217043608ac3c387a70f1e1cf460d82250be20ca460a8c1f045a1904039843f1f36302423b91191a622ba2118c32900ae03e40178217043608ac3c7873d007e013c5cb89d305961a84112cc1f183617c432080730cc6302423b847f0bfa1094606421b81f22dca10bc0f905762dca02cc0592701074615f8be681f32fc40e8803f009e2e5c291852506ba0d4410b821b0546192407c421b8436303a07cc2c30c0a03e210dcc190dae2f3210bc0cd0ad2156c32c8db3057e19640e8835d06a2013c5cb82c3019a15a42ad84a9143e12046018c050dae2f220e8c057009e2e5c06685690a1a156c0e882a50952) (ReplayFast.packedGroup 6 0x29c44d78131010901061ca83c7078a010403a89d313aa27ac0738943025f0e1431c40e7a4be07e410189e9130e04c447c407580820f1c1e2807501ce281c097925f03f2080c5178997120e04c62be81bb0ef104be02080e7078a25641e38a07071e18e2073c405078e039c098812e81cf0e641e38401008201d4115820903fa039c1cb8639076d0e5e135826d044e253c50b898f03763582115c0e7008210141e3822b04d6095c1368227129e058c7248c731ad60184935422b880a0f1c115866d129d08ae18088ed072e18e2073c075008210041e3925f03f2080c11580e708460edc18088f3122e06ec2be90868847089c50a40e78456080c0fc8075008210041e380e7057609ac4c783e90461039e20083c701ce0ede4c783e91c59039e1e38901019a19d4285407580820e541e383c51466286403a820312360c041154075878a0e540208a33078e28640b783b680830e541e2804114a601d40208395080a0f1c07384230b6e252c0b184e1041207f45029141131513864a5816313a613841c28d3d192e0af407686751acd16de0e0925f03f2080c502898b09c215f48e981d4884701d421182030b6e0c0404245b7884607e40738041072a10041e3899507c61b5a211c0e700820e5420283c70dee0edc3b58a2912ae19c42be9124876f0e5420282271302058c32240e780ea01041ca8405078e0f141db85bb073205bc101819d01ce108c2db8905044e0afc49486751c2d16ee020839514050ede1db82030b730f140b743b7878a00ec03a8041072a10141e383b7019a13842db89051252089c15f86750b7209dc70b45b7824a31441358c7289c323fc06889d2876f0f1401d807500820e5420283b71406108e2118caf04da30b2211c26b04ee30921dbc3c503ad0e0e310920104e501d6020839500ea08ac50140e7802e002c073422b880a0f1c09784050263089c1c18df4825f274c70191931d4e16ec1a786d880eb01040e08395080a0f1c1e28a1113c60e8c4d2807524be080c52b890f0afa03440ea87731fb61d5c404822b148a04bc0768a49195a335426c8271026104be1db812f09a6171452643b781e603d47af8a4c80eb01041e28395078e28441d189a513c610144b283b70b0e0824487807508463d6c055838f18c9108e4b289e3121e01d450880d101da292461584e101564e4452643b7878a01041ca83c714220e8c4d28a5723523fc44b243a3914a229c0fc81fd040225944878a571bd6131c26984d909b6293452484231489064e2008b5f16ba0f1c6598cc902d6198a020c40100820f947164041a23e10141e383c50dee01043b589d3141e43444c681f9129a14e47f8880b0746200c9e68ea68083447c02083c513bd010602083b70f361c043848405078e16dc13582af04da2e4c5cb819318b916de02083b70c7209c45d787010e1210041e383e5174a064c63443b780821c043848405078e0edc2db8a4b04d6180673282b519c516de2db85c1975a2ebc76645b784d60aec57b8af51d990ede88f86e908020f141db898507ce332414e865e876f07e40fe8201128223dc4f08deb09b219d44ed4041a23e10141e383c50e6216dc1f386cf00820edc4c281f903fa08044a088f713c237ac26384d909a6276c4ee882721f50ede13582299d8a0b046714041880a447c39885b70d9e0f9c1e383c50b8218041388229008204fc63740418b6e0f1c1e286f701da11dc84a86ed0dde3edc743804101ce005c1918df3076e3992020c00b008200e4022832318c630f435c8c6a8c0326140fc81fd0402250407688f713c237ac84a84d309b615bc4ee931313b11706135898503f207f4100894101da23dc4f08deb0b82134c4ee45b7880a10041e383c50c0216dc84a86230e7203b4101813f205a1ccc15e826b18fe1f7c6ba473398d2355413887de8c47198c1608eb48b6f10041e386ef0e660aec31185b7017a194a399ceb505820adc39c8fb71cb51cc688f8401078e0f1438386ff0e620f9439989df04d609c45d28eb518d20b0439c8193827e064a39cc5b719b11cde8ed81d48c470af4311473397f20af45d3427d84fa3a5a398c4050d9d1cbe0048e0c8e5702f47e246479972380c1588df086ef1c041e38fa506ee191c7d94639880a0f1c5ea8e1b1d4e2f5c15786391cea05ae38487011d9900ee0ce803b02d51b6619c826b1d911b5e1188d77066e38b22f6c29d055e17b2367c6391d4d1b0e19c833b1a722c6c6498ecd056234da355c3371ab20aec15e82af193635e43cd8d4c8d074ba4338c67106720cec6a246719ad60cf470d466d872e386a331c2bb057e38aa32fc1c32006451a13ece0904fa0af41578ed70f3639a224cc5ff093119262008f1f04620cbc76c4647a49e07f42744645872e34f231ccef5057a386a311c2af1d05185630491a48c033a8477682bd1c2517e614190048bef00f412045f586420c7c2ed8017055517ce2ac85650e1517b62e483371a8e0adc6ab45c99d4a395a2e3cd4b1a8e0af469b45c58cea17022e1c045255d170634991be8b7b1ba41f38d7725e60cb411845bb9ab6464c19b833b1c063e1476445b98b720af415f8c248b73313c15d8c328b6f33f415e8cb28a17492415e82bb1a11141e0ba8539110914160ae934087770eec42e44df802e49e20edceb71c5a076c19c83371e3e0d3c6bb44b1a4c2))))) (q (q (q (ReplayFast.packedGroup 6 0xf547ed9103081643c41bb474d8e1a085c2a588fd0d8a1ce435286a1098e140428383d50812102c3a586d70e8d1d2e1fb8409081649ec3a4ccb11ea5085e90c870d078a05bc019899f0ff626ba019c0410a9600cc170821727dd1d1e02d863c8e7f0ba420446dd817a0aaa36cc617272e46e22a5c3c70cee44c48a186d9078e4bfc2a583d5081646e41e386770e1a23f436283592426050c39c86a48a971b641bf83c70cee1c3435d805b076223f436287390d4a1a8426385030c4e115439f854b1392211c36e473f8afa47e2399c57d0b42202c40188071ef61cca39cc2210d551cde39b896a8db30f1c207820903fa1b6239bd22312791b661e386770e1a102417486a5098e4bfc1ea86bb053a1b62399d14726023fec49f46d98a96115436c8ab913921cc6374865e8db315f42d088071ef6451c8ce893a8a9729c42a589688c2f1a9430b86a88daf050c1af86170d491b3e71d82af1c811b0e20a821f001d0a7e14f8a2c8d571a4c00792d68a9729d42a589ae8ce319c41318261186119c6613827b197d19b66158cbd04d23372331c6631d3d19ae0a293f70d51198e6a9832d1d2919260a482eb0d4919161588cfa8c732e8c5ca82b115f517b664f85ed0c720ac467c46399cfe17b615f82b3198d0c5603683152691171e00b800b01dd039e2e385ed01ce34e2311c705058105ae0ee8a4b055a34ec31185150d8605aa311c3390d5517269d589d28b8b0ccc19a8d448b77274c6da8d95097e098c8028dd2897f4e946da4395941e284450390d113190e167bf8241062b00f40a342b781860bac9b48315055501860a581470a0202a4008806105561a1c17e421f89de12fa10bc05b00c9070e97f840d27de0f540e189b112d6058c1c2853f21f1070e88f89831076274200ec00d003a05c20c9c501213905ae10f8e00825f085c1ca4075808205ac83b807503820adc09783c7078a070c49a89a10afa476c83b89a10afa4f2c0ea899b019a064a0e1c04102d641dc1e28a4f00ea43440e1419389f645b433a93db200a08c20b5c075056e070c0978041078a16ec0b588f121a224320b5c1c101a205ac0c989a082d703440e086e907ce05ac52745bb8b0e497c8fa8781126a23ac4af882312b9070e97f812f00ea01041e383c5134a070c15b896524be295c2be91470ef622043b744aba2c611921cac5c91be90dc6120930b09550c367d092a68583020c18682c11b610ade0c383c523720ada18ac6a50d42140498e430d8106368a160c2af1b110ade02093dc853f267c529900b149d08c611888611b120aec65342319b0243a4651412f87da04bc1e28041053d08ae020892a83bb324415b412f87da497c1e28a4f02fa01040f9901300ea0f1486392310226243c1a28a4c80eb0f145164041878a010451683c5061a07e4020899f03820f141e38395061a07e402080750406497c8a3877b1fb6460c52b812f121d01d65088a0723062632020c5bb061a07e492f83c7078a01043cc8395080201d411582311db2447c1b8832d142e07744c74075861a080c0fc925f072a0b0403a8a74858316ec1e383c500821e6420083151d2e192430a82c1057e33922ddc30d03f20e542dd8a7507c627322ddc30d03f20f941f489ae876f08ac1f283e9131d08ae1158a1886ef0edc1bb8a10876f0f941f48996861b0f142dd85c5076e17142dd83c5078e0fdc7a98041080a1004311830d145a1ba40e0865f077e267c3e381fd04021dd4042812f149d188e1c985c5078a2582300c1c10cbe0efc49a87c703fa1dd49df88ea8b8b16ec88f83c5080a05bc4b485c1870a058c6b545bb872a29d41ca83c5078e294c2dd816f00821e6420283151aba0e6c4c045bb82c626022dbce6319a20afc74744e1867633ba1d1c3a305620ae46ab43a3992a0acc64c430d9d420acc15892528583010420083c70e0a08c49038d75065a3b5a0c9c57d0e6d05ae2be8fc703a901061ca83c7078a1bdc020816b140e1dac5088a0f21a226340fc90d3129905ae16084e102d60334020839508020f141868a33074607044d291470ef63f6c0ea854919fe197a0b5c193057605aa186c30d0382138420083c50dd23a1414e937f077d05ae2708401078e332457e873915fe05aa186c30d00820f141c9895924be07e45178863132d13861e2839500820ddc18683e507d2265c0fc925088470abc15d8cd287b3180470142c1858201041ca8401078a3a141bb83b787ca28b2160c3b70e021c241e385c0856f0f6415b82c11bed0ade65682b719850ede1db8e031cca0adc76243b7878e0c341e285f508023a7210bce73042d0dde51983a324210c36020839508020f1c1e286390462281c1f28a10808301041e28223078a010420286b10d05087e65b82b11bdd085e6f382b31c2d039e2e382b31a810106020821701ce101420082cb043e37cc5e08bc307721c241bb4041842e039c0208255080a10041e383f70dee464c10f8e0f061a39bc19c8edd0e0a108c32185f10ebd087e10f8e2d043e0cac118439987320edc57742cb8cd60b2c6a244239dea0cac76d43b7876e0af45de832b179d0ede5cf832b17350e66965839916d60afc5a8439986560b045de439782de34ea115c995062a381210bc0e7080a0f1c1e285f502630c5410b412f8afa4efa073c3c7142a0e540978a7512d2497c0fc820300eb) (q (ReplayFast.packedGroup 6 0xddc95840bf897e015c0c28397043a472c00d851b259e010c09a92ef0c620a0c8728ff701de02fc2a3870d0d2e0be22a3c21d21ca4e5c36286670d56195a28dc44d0036141e22c8eb286ef0a0c1bb44bf830a11348e5801b0bf2469475986450f3239c471d836f1ccd11663228e80889b015c0c2888f072f4afc2078061029d0dde30e8062862b39d47538d211c920c442df87a484cb0c54132828904b23a9c12b8e4884b3096480043159c36380c13b825f18a20a1e1448de0830b006c1fb8185081e070c7a9427184ca386c701827718a109961328c7304d631ba132c271232107ae73d82af1d55061600d81c30309078630e828900c605320e1ce8127063aca0c2c3f700b6274c7a984bf05124eaa07dc415082e12f4007405780361a7402b81430282103c03080fb1262172207dc0570286103c09b869b00360a1c17c4061851a4b3a02bc69d0e1a140400d85ed00ae103c030828d1b41018620791cb00b61d1c4e9861d097d015e34e801b0bda223a00dc0610082015c2a583f71ea6006c1af86a10c3232c200dc01b00ae01842a586c7281e4964352401b80c201048e5854b07ee3d4c02b870d041203ec00d8cb1257e1924280873f03d617543a38185072625f20c2ce9f19d60afc771406180ae152c0308185078a23f41d2870d0d8a0adc39c86a50d4214041bb4185a372018683b854b0036103c1e2806080670f1401940578036152c3638667030a015c83b850705560f140788009249a17d41cb803280af06142a5866725fe19bc07d801b0d8e0884020820903fa10241ea879b0556002400b816d05d20b8402b930f048a020434e828f03c106168dc83a5078a1e6c2a5850707ee3d4c33793690012113207dc415082e003c277913a815302f43cd86530e21020635381450531015e14e85f50152015c4b58a6b010226c202bc0570e6d02a64d08a570e6228ba030c1c3006701d4507401b8066006c1e2854b0bea010407d86c702de01840c2840d05ce02a418a8e0b0d424fdc0a340a9878a0e5c03a80a8830b006c1e291b88067152c00d8041006601861748061081900ce00d8705078a1a842fd920900361c1435085fb0c4e006c02087050db2140426386bb078a03ec0b78747006610341ea92ff0309006e2a583f700361c3413284590a02146c35091cb24121d1c2078f53028632c439f86cc8a37099432844598a960fdc35282eb24b205240a5866b0e9109962ce801b08aa1c3436288fd01f6152c36387390d421a94263850104ca102c20782e700b60dde98e82ab0dba0044004874c84cb15f41fb81fd1ea6168440388091ef63f6c4b481c12796451c49c41858b3a11542be85a1100e3dec3ab8733126d006e00d855d0ab615642be80fb0b3a152c363866f0a0e1c0c97f81fd26d200440048017018606140b6826508b2091402d8fbb06ce151c19388410a62175c6cd843c84cb0fdc7a9829d0bea09246af896506ee2564374860080370994388879b003502a6165894c80370994388850703fa152c337870f04420fdc7c393690022002400b801b018e061428d80a90a0213bc34e81450c421acc122927d1ea51ace128829705320d649a440a98a963e1c3889369018e146c28381fd0022005c0c280c300360024387822107ee078488880a9013e226c310c6670cde1f5c9cb843d0a1a09243a786b281531c443378245015218843eb850d0e9e15d2310c68d0c5e1a9a132c54b04421bb437786530022002400b801b017a1d2c3eb82650d3a3d0c31880a903c109963a585070a96088432986ed0cde1ce400d87d70dfa15cc8a18011002e061419380bd00121bbc37585650ad603ec35384c7028a188420182e105320994828824312422502310c57d2676094431082450a6616844038f7b0ea61d5e8a390e112d91d4e93e89328e97152c32980bd003615cc8a186ef0dda1bac07d870d0ea61a84174874a8ea707ac658895710c624ca3a6c40b081e052c0a382e90a0202a414886a08d8f13ec33a8f870d4a496436341eb8e1a182411085e10c6207ac122473f8bb61b140f592048c331c3430c86c50ca346e439f46198e1a182439c45078816103c2a586670f360aac061814b0a02016c3a64217846216ea030c05b0ca20bac92b82ab0012018207dc54b042e199c07d83c500823edc9b480110012030c9a481470296140434e80a900b64dcc20640fb8a96085c33783f70f364da400480c301f6141c0a58f5300b61132283c0fb0a96085c9b4800900221404283805b0151141e10b869901f6152c9b480c300121e6c333866f028e100c99d845904fe091222cc3f71ea61e6c93e40fb842e152c9b480090f3619bc204840f05c203ec34e814504ca0a644e9844d848a49f207dc2170a961024174840f26d2005c00880c722860614061801b00121e6c7c3866725fe16741fb814922221a9c95f80fb0c321ab40b6836b0a0d03ee95f86670442113405480fb0c6210f47a98547258614c2226d2bf1e861164226850d0a621d3e9618f528e9b0aac3cd84030022002406180a9028d141e1fb91b9081e0aac3cd8f5300124d2493e4217842e06ec2be85390a96141c1e280410db2131c2d088091fb6074c8788075187d1b6635282eb24ae052a283c54b1f0e085c110870d0e9a141c26386a50ca20bac36182e90db21022283c1d90afa14e42d085071012) (ReplayFast.packedGroup 6 0x1c34304813506ee43948e2857701be0d7c43d81fd04120ab41fb811704aa08cc14186b102de0c5402b92ff053d015e10d8ed4806700a41e3801b240619dc38682dd01be4bc402d93e68053006c01483c5008241dc02b8065006608ac6c68dbd0d62088c13acdd7067a34d2019c3c50066253450390d325fe2842115c041248a0c4c020837f07fe3634198883f142e477c4a7416b873a386c1998ef6825f04bc0b582b50c8d05ae3238333055e3382097c6470666334415d83331cc501960148057003608ac032802900ea015c1e2816b001604bc33a902d00b634ea097c029078a05ac005806500ea015c00d8e331be60cbc02d812e82d700a402b80410036188a032c02900ea015c1e2801b02d61c143588df300ca0ec4073c12f065a039a0b5c029078a05bc014807500ae0f1400d816b00160ec469d42519c6617146f9400b80160c820b5c1dd0e121c041d8816a83d7003c1bb8597020e1dfa077cde51cda0cf46a4400b863e1bb400b800b212e03ba032c5b90051015e0148041078a006c1fb811720761e6402b806521fe4014120923d070a4c2c01e86a105e216ec03a8189010216dc0e580951caa0cd46a341cb8ce2330a0c4c3a30312072c1598c2b197a336c66e866d0cb9072e683833519cd062615882b91d320cd4761406580b60192040c0811cba00c404a8e611cbe316c71c85ef088e09d204ac2bf1d1a38f41288c608103333c6668c2919761974665406580520f1481d80570082006c2068065007a011c0a793d1028e020434e82ed0531020602081cb1a6a37546548c451b7e373c240818912a5019601483c52076441c02b80410036045c12493490bfe1a843548065114604ec0208081039602546e941cb8082502a04acd111a1e3652040c0411b6901960a382f114f1015e01483c50082010c7bf91a500da17fc35086a90282016c20682ef14f100a602b80810052010c04a88fd048a0e942078143027e019204ad349240a1c32032c6a90d4e01b41d292d524c900a6014806500ae020404a916d03d60c7435381cb06ba205218ec1431b0107ae00d802900ca378c02b8081012a0c3c498866f0cb249dc066916d039631240f584c70a0614042778143026e44fc207840b1a2637ec1bf83d50bd2111c3c8844c83d7019401480570102025418781cb1892006c498866f24ee45b418e842d08be27e20e5c13f1b01019600d805722da020404a830f24ee24c4337802903d60fdc08b81cb189609ec1288ddd00ca050c6c240658d4e0bbc216910300ca387422f839684a309ec7d18812839749dc1fb8117027e0504099840b0d4e34541778ddd24de072a0f5c43f227e387c22184471c42050462540298036015c0408095061e24c4337927722da07ac1578029087e44fc73c8443088e39ec0a08c5e8053015c0408095061e07ac157801b24ee24c412885010d4e00a436782ef081604fc216845e805309bc2f581171b1620747d092a51a3204cc62f802904e9094602b801b01020254187927703d609bc15785eb126219bc8b68117227e39e401b82510d4e116436782751b16317c40e81331f424a9468c445985de440c0328e77072f27f41f4898884a3050c6ce41eb80ae006c0408095061e49dc2f589310cde1964066916d022e09440f58c6700520e5c26385030a0213bc0a1913f081e102c1bf83d51d52111c13a844d93f627dc4a389f508d215e40bb84870fce1ee41be43978036015c0408095061e07ac633802924ee09442f589310cde45b408b86a7063a09d4367835d8c3e094c191c007002203ba18ec43f0892111c89f8eb884eb014c309846683d7006c93b8251126219bc8b6813f028204cc20586a705de1b3c6cb85eb1a3a07ac3c8843f088644fc754425184ba09d412886ce861f274c187831d1d82097413a8e4504a30944637431d84de09b412b8c8704a23942187ce311c0609ec1318c511bc2094609f814108160bbc35341cb9f464a9204ac05700b60252062c5c70645025620780c50811020600d80812416015c04a40c5852a0a6c17792ba812b0fdc7a9840f00b6274c6c68dd304de36d2040c01b07ee03142f68f5300ae031404a86a10c120204124803d081606161798146818b06149b8805722da025430480810492002401e8667018a1c0c37e800b003607f40e58250818b158c23a84ef0d4e03140a442518c120fdc7a986cd0a1a18e42ba4081812a18240c2821d00ae006c1fb83a524ca1b142078f530bda199c12886ab010109461879362812b1c3404a927306ae103c00d83f70a0e3d4a04ac18500b6102404a830f00360fdc2078f53041207f4386866f043a4bfc12882ed049e43943eb870f0aee0d7418e879908b2198c14f431d843a08e41b3831d00410c3e20a8417001e13bc8ff4095881e1c340c2821d00ae0a640408139012a4d241b3830f06ef105c361430f881e04e4386866f00360c3c19f835d0e1e1bb4193435d8aba1584065430f863a1aaa0c2cd2d11fa091401e80071f1a015c00d83f7022e0614129860d06ba3acc1bb82b11cfa317c1878e7886ef30bc6798cf7061f111c2f4827b0c5a2084187435d87ee3d4c8bd840a830b015c69688fd048a00f47c683f7030a274c7a992e31ba5061600d811708b2338c7548c671c823ab405fc44706b9015e00d8057030a4afc1cb844d017e018420181490bda))) (q (q (ReplayFast.packedGroup 6 0x504ca0a91a28023015c33b801b001642c41d5820320c248f4008806300ea342c7648e3717ba3ca203ac00b00ae19dc03a801b21620eac101906124be00a41bf802313a601f4040ca0f1416282426a85791dc901f600d820320c200a400590b10756015c33b923d002201d44e991fd044635bc3158a1c80eb018c02b86770036002c85883ab0406418491e927c80c7015c33b801b001642c41d5820320c248f43cd807c8023015c00d820320c219bc90480110036080c8308029001642c402b86770cde0eac91e92ff0d321a4c04d83ab0406102c9e082e9029605341878087033606ac5ad843d118a14c2008c0570dfa1c0c33b801b001642c41d5820320c248f4333866f00461a9c277800f00c608843cd82ab0192178400880c70a1a094c962857480c71a9c00d800b2162015c33b83ab0406418491e807500c6094c043814700fb070c187407585f204dc09d888680af006c00590b10406102c38680570d521a842778075010215642ad809501be01f40c240df8e3e026e35686d4812b002c386801b0406418485891eb0816015c35083ab26f6025418782e92405025615686dd1261020600d820320c2002c20590b100ae1aa427780750d421c341d58711267a15ac2b286ed0daa0bcc03e814726f6015c350801b0406002c20586a909de1c448588075267a0bcc2b585650dda1b5403e814705d20eac4989203061d01f60d588ee80eb1a34350405780161c3400d90b10756080c01490612396482431e40238036002c85883ab005213ec8b686750c2e015a005c0290036002c27d916d0cea185c01186750756015a011c3c7001645b433a801b040613ec30b86a50052103404080568017002c1e380290036080c83086f7004601d404a807d05821cac11840958036080c03a840d0046002c1e3906109320dc4350808185de109a03ec203081a061c1fb81170102095404d8427053618dc7fa80951c5e38d47018c510bde0c4401587a90f4e1d04402807d1e9601446f882e71a2d025604a83110f521e241178c8308963c8a04acec518de17c42258f8b0f1e3b1c39e82e51e963992040c203081a0f544e982710126021c0cb81a527e2020404a8eb7175e09641c18252812b0204138826b04ae09bc72482891de502061388e1b1c0609e412f82871c6101d600583c70036080c830925f07fe0eac0d191032616088c03a89d327da0e541db8c8103b609b471640758036080c00583c707564c2c0d1802300ea3f1405e82c080eb051c15b81dc8047002c1e3801b0406418433380f124e61cbc1558fc50446008c03a812f0771008e00d820300160f1c830872f1f8a008c0d1814f0d3a088c1ff9103075649cc04a89d326324fb41db40238cce0f1c078801b04064184005927300460254032c223006705ac7678e0f06723b72011c01b0406418400583c724e6199c39782ab1f8a24aa005c0230cea199c1e380f1003601941019061247a02047db800b01be02540198d3a81bf0f1c032820320c248f403a85dd00ca48f410180ef01be0abc6a8833d1d35037e91e8d828103008c3338675078e03c400d80650406418491e808100ea037c69d83ff2206039c032820327da177413e89e707ca36ec4c540e7878e006c032820320c2008c91e808100ea199c33a80f101be089c09a80e716322d4c19a8b6e826b2d5458d833516e1039e04083c7003601941019061004648f433387010e120e2449540df8102008c1e3801b00ca080c830923d0bea24aa040c0230e121c041e3801b00ca080c830923d0cce19d4078802913a6037c04a868301020ffc28a83210d6a0c7c2eb8013002e05ec0ac8253102a2d9c0d5853111de443c25c92fc812b0f1c506408180360f1c01180650406418491e82cb00670ffc88193ed0269008e00d8065078e080c83080e70d42008c92b824305ca085a011c0e70d4200cc27d801b00ca0f1c1019061035a0ffc011813706464acc17a40238036080c83083c70066039c35081ad07fe440c277806524be0fdc08b86f7039a051c178819300ea077481d925d04821e6401181890102072c2db80951cba39547308d4709021ae20c9c9d31c9e20543cc8192839b066c04981ab027609040f981dd072a04d428a83210d621ad42eb85f311dd06b6032820306e210340d682ef028207740e640e78036080c83083c700ca4014019869b0052037c03a821b01ce08ac1288d3b07fe4c7415b933b0512051a128c22b01be01d41019061078e019480286ff0e0e17ec128931b07324c741c4425187fe4c7431e861d267508ae032931d1f6d039e00d820320c20f1c03290050052037c10d807500661a6c0ee8df3026e039c1ff82fa843717d4358800b03b9037e1019061078e0194802925f01be0ffc88193ed072a04d419081e18b9e35fa09ac3b7273500ce00d8065078e00a4101906124be1aa430b86d9200a18f42e785fb026a0ffc88181e1064200cc4e98e4f03274fb41db8394826b41841e3900501be0c8403a80e71be5037e13289d280cb080c1d5915680af162431e90b50bf64872014c01b040634cc01480e320c2140431a91a50d8e19d48b6863b03c20b042dd403384a201d2014c01b0406055c0c9401b80520f1c00d9203043a19dc16e80df0e1a00cc0a186d7026a1a941bb8057268a1a1c9cb405780520f1c00d9203043a19dc16e80330dae) (ReplayFast.packedGroup 6 0x31440668c8b190632246468641006e07c2117c3ef0d221c9c2958437001e1b4c83286f110e622540d284c72126189c992935d1cd5086e0e093be81df167422a800500ae07042be81ab04363fc4117880910163f6c3b481cb0052021411890d31da2280c9df80ef0786289a118cff110161da402d90d3140605dc984402989f6138c007902903fa03f40828028845f0fb40e5422b90922602113c6e90dce2aea111c57d236224ea10dd0c71301085e14e819083e70c4c35d8b3b06cd076e2c483c70cf64cf20e6d0ad12e106ae0d58a530ff626020e5c57d0b46201c7bd8ff9228e40620d5d0d3025f447c4b0409787861022002c00500ae22bc455857d039629d429b812f14be20a41c688071012202c4088f7b1fb6200c3ea87591e8a1b7c4d7862702fa06b47b090db010a29cc0d58425060e28541fe8a2d0cf20c144f3823307520a5414d824f00d6025c0968c4d019a4e8a097c1cb14ea41941f7857324c226bc0bc88ab112a04bc26392548397218c4d781832046297a0d6c4fb219d060e2be81f907da4fb4a0c80850ac206e42b9923310123f6c0c18a73060e4efc51680151429060e8e281828357136c2698a67086229b20d2c66925a5066e18193b0832f273480389ca832743744e541919fb63f9c0ea86fb019a4d1a0c6c9cb060e267a0c4c4f3270906168b08ab483074efc50a415989e618d2073c5c114a103261cd8d6a815f01046b940058b3a015c06480e712d214e40028a7314be15ec0bb8ff107165014404880b10223f547128a751fb63f9c3b487d5135e0f540c883fd00d602bc7df81b903aa0334092808501e304148ee40af8d2222bc455852f0306060439480af0abe1b8c2b786f30de2021437d90670cb2222453340af820a477403dc0db219100164b4832907ee29cc0bb8ff1100e202c3dc88030ed200144d783ed00f6279c02d80af1fae0e4c46986bd265e057c12581591ddd02be7f8880b0ed200144d7807b13ce3fc44038ff90dca1c6402d83ed10161da440188af1156447488d80f10c4e01ac042829b03fa041411c846480f70fb40bb88af115614e41c78ed10322021403d81fd228604145338f5508c900167f8880b0ed2200c4048fdb100e1ee40bb857b115a22a429c81bb221a234c0b08005015e0752097c0f31156225434784fb122503be7f8880b100614e409740e781ce03ba0b5d2f5145905661bd83eb06361ec43e440f19fe2202c3b48ed125ea05dc40188070f723f5c1c9911d11a63d9435e86bf265e183c316815f04962074964837a81df03244b0830712fd032602b80ef12d2297c06480f114e903261c583df0a720fe406493ac81e3486484040ef80ae03bc0788968825f3f5c1c9911d0d761a02078c3c51fae1aec86a40ef92d2039e7088a2c81bf46f44cf405d94e625a43148a2c80af017455780571556431c53440c98a92110202eca6901922ab402b8aab00ba40244e040c980ba270482e92ff150d017602e80c9150d01765349013155a1b9c02b8aab0af60174436897a80bb29a48098aad00ae2aac90f8a4711a2233c02e40c980ae037c555405781de270402b808503fe415428185610b6a14848fd405781de27040738aad00ae08040fd8a8712f6501455780f1153e0fcc06440f181de270402b81fb12f6039c5568201150e5014557906d0abe4332064c5ab155210bc29e858f14d24fe41eb81770f9a2ffc3fa4057a28a2a7c08b80c912f641ec03b8255188a466c88c8ca91b9e034402b8d8d007a44b48da40c981de2704209856103de03c454380c907e62aba064c0e7019103c60779419138103be0738aad20ba2a1c077897b040e4a6c0dd855f20ca03c2077c12f13fe417454380ef010a082427f8a9f00f618ac7e1412fa0ba2a1c02d905d150e03bc042820927b903c67a78aae81df03bc55480e7155a16ac557885114d103be82e8a8702ea061c0738aad01ea03bc54f84fd20da15dc0dd91150ef61df47ed87691086220c5238f7d078614fc98489ff00b618ec11986a925be063496c40ef81ea05d42c9853d09a210bc28b87f081cf03c44e080ef12f6039c0978aae826b475488d412f82ea423453440f181de25ec0738aaf0a7e03c487390df010a2a7c03b812f150e3f0c85f8627085e470c554412f840204bc52383c5124d04be0778a6912f6039c3dd8aae81e303bc1c9897a81cf039c4bd80efa18a497c4e0905d150d039e073922d138229a49b092230d76291c1e2901681cf2a1c82e90db1381037e8568a6881934d3455640c59fa64ef2040d1f50b0a2abc55d80950102289a04ac1c10dce1e0a040c585155e2aec0408094813747b42818085104650644e6409583821b9c2c1900f109a21548eb8775139a1fb4100808509da2ad42c7846916961fda040d38d078637142ae81c10dce160c10482010b5202144e68f0b2256135c55a9313154d01f62648ab480eb1fe442a907e80c7150c0fd817d035d015e8c6841e8053053401c814a80470ddc19f814c8023171c0eb400b80fa006c101800b00ae004434e8063029e1e6c85883ab005219bc31e867720c248f4011837f24be070c4e9807523fa020203ec01b0406015c008869d00c6053c00590b1075600a4337863d0bae19dc0119061018901d6337920880c7004400d800b21620eac01480570cde18f430d85d721ea080c830819b0356)) (q (ReplayFast.packedGroup 6 0x15c2c0897d25fe2ae482391e710b61aec7ed92e50436288a014c0290dee1154003805700aa01744738085012a0d044b040958dce07042c680570afe1edc7f888091fb63f9c64686fb08fe120423c87e517de302c5a58c070a020514202917922a209c44ef40558b1a001c02b857f012a15442aa81c1037a06fc45488ad12d23fc40bb83931fae201c404880b1ef21fd435f86bd1fce200c3b48161223a446c37d861100aa4e2a04ac09512d23fc4404880b1fb6200c3b493cb223a446c50a862700d60f0c96f89e704f63aca04ac8e7012a021411181fd016625541e1892681671ebc4268ff9208e367c4c040958dce16342bf83f71fe21e0c40388091fb63f9c64686fb08f21fdc5f78b4b07863d4a014ca71038225f437b8455000e015c05989c900520e4c04a8a2307863b9c02d8a01124e07f404287ed20363692014c02912f902ce37381c100ae1f6c8d68783149e1db44268a23191a31b41e180cd0902196416f91511e05025e1f68408806f2a9c8798aa4800f00dc7e48007006e16144b484f70f023ebca0882011eb6021429989af14ce01dc1c981351e6a29d42d58a6c80831f6c5164037800e11dc0028a70805305bc52786cb27320d1a003c0291f9200a43c08029040208240428185209614747ad84f70b0a0fdc01b80071ea619e4059846d230626fc4e284d11e15001e15680d102b233ec8bb80b9000e44f408a4037830a00a410480850402025c02080e701a20854646897f139605d401b42158eda3fe48b79018830b00a41048085012e13dca088f5b0a3a2a9c0c28f0b09a244f455a4185812e26040148201139a05d410480850082039c01b80d1191a1db47bd8d43030a4452064c367213e0b72014c477000a025c55c80290192065c10a93ef1391085623b8005012e07ce8c18ab8819307e40644197874e447c52740c9a3062722014c02908ee001404b81f3157100a60648477000a025c55c8029010a076c1e181971445076e129897c832f460c0cb89c8805311dc00280971572460c01489c8832f4fbc6da805b06022802014c3ed0051032623b8005012e2ae4064804107862adc5118583230627240fe808510ae086a04bc09710d2412a0accf0b1a52048c75940b38d5212842e184a6812f11dc002809725fe02cc0ac905f032d05660598477000a4bfc04b8231144605640cbc6cb27323c520acc3a703b502ce23b800525fe025c059815914460f0c0cb4159855a0b541e840b383f201044e48ab70462288c1e18fed149d025e04b8dc508ee001404b825113920fc40fe88dd11b212ec62981590165025e23b8005012e0852129c16f244a293a10ac3ef042a367c4e4409788ee00140208401080a2adc2c180c9012e094c51140c992fa05bc0648a4e84a711dc00288dd11b212ec0ac8251139207f4042821b0ee21da44be83171545094623b800511b20764242820c81cf0fdc02084011ea6101410083c302de053c07389810b7a2582073c25101cd053e0a7899e84a321443ed8a528193058c20280c8846307e410189c9010a460c8a380d115721dec7ed8c8d25fe2ada0f9c23107ca0fb477e41db83f227248c183e32446451c55c8a4f0ef6076c7ed87c51fce2adc0db81f320ad08f68c1893a8473460c80c83e5077508c64be91e31391053e49d89cd109e272a052d371016500de8468aba800b00140528239006e015c0a790ad143622f445c8250829f00148568057000a00dc12980a5047219e4156823102fa061c0e0857d117222f454a86e7243e28e441490ed100e202435d86bf0f863f6c7f3901f03aa1bec0ae802d019a053c042816507aa457c3488a8f2606134c12c836906ce08f416182fb2366458a12cc37f075239ac4f786270c561a8c2798a7e82cb0efc1de8643089e05920a7c67909f6019c0fb90e3029d094e00280a5215a15f44248a96846342b444988b90462286c128c1ad22be02141a28a8e846315f429b884910522a5c40590810462200c35d91731471090e54b911f147108e600280a5034b42b400f89b8829f053c0d24231879225ba0c6c9b9244628e20c5d0d1152d053e0a7814b08a63e0a0abc3e507ae2a5a055cabb21a2272a052c057000a00dc055815702fa07e41f880a5119a40c47ec85730da20c9c39282eb107d055e2be8157010a08c497f818d07de1a44228818b112a131c2d2920d100e46b44c9418d803e0632118c3a7032f0134832415784064bdc00584fb0406016c1d3804d1b8a0ffc1e8872302ae19e403386d3216a1aa2055c005006e065c04290c703e215f4414880710121f0c7ed821b144e08c41138abb1fba4e341d380aa846307e4117c3c7124d07c6863801f1399065e0058005006e4fb40cb89cd20122aea0cbd0d107ca065a0d2c76105b5062611381c10afa434455d83e3228e3fac32f877b14a60a747ed821b144e0f0c0c840f1a1a603e454b4037834a00dc00280571fe2202c3b488091fce3f6c4038f7b038215f486980f9228e2a5c4dc869121b62a5488d81d50dce1bec03580cd0cb203c40428ed11eca27bc0c48a7e834b00dc0e6800481570f0c05540efa28e272a055cfe71fb61b9c80f86f90a0a070410b83c0806f15f4002805701de1a4483283ef0e4e157c2b786f10a561b4c21b800f045e3fc44048fdb0316225417b81a509f613cc84985fd264a17fc25480790156) (ReplayFast.packedGroup 6 0x154414880b0ed2001c07892f5031e29d202ac07912f900a600d800712e22a4c0788a5e8037001c00d90db00aa1154038838b02ee02040028829215a3f5c8e88f79100e2024405881100ba29cc35e815f0f723f6c3f4805b10061da43ea8a15264e446c1fe862700d600a41cf8233052e092c1bd831b0f6a1eb43f087a5258e0c2c3f680d30aa5020646b88db14e2012455b407182ee001c45b88bb15262a5452f8393000a15f47eb88e70dce48ec7bc86bd0d7e0214404880b02c2057c0828fdb1fce200c3b48c8d0df6447488d80cd019e196c03581490a0201c453f401b8036001c02a807d010101564be81cd12d1006e02a8085000e25c454989b9000a006c799405580aa001c10780ff127602064e480f9135d01f60dd838b02ee23d479e83dd018901e65389387157101560038103137101260bb858307420704373905307ae386483987cd0f9e1f440b0815f06321ee43e18fdb1fce200c3b4837d077e323482b86fb223a446c02980b10d7e190c23e40419faa50144e6402984f6428a00dd1b7101100560bf81b4800f001c00d801500aa060c5384007803600a40058085002a001c02b80d303f232a407683c71b8900a6014801b002a0304003805700824fb4042404181a64ca48638809214a2aea014c00700ae006c2c080150382030411381f927da47cc0899419010a03cc2b0929b156e2ae4558859107ca11a4880885b10be1f943f985130969005600380570b02006c00a925f0016021401489af14e2136497f8a7524be46ec53840298036005492f800b010a04d400380570b0200a44e484d91ed21692014c01b002a497c0058085000e015c2c0802903e6434426c804080534bfc00ac1350036001c02b8015135e0124538820723da140c275808514da034c07a8ca900523442024ca7300923d3c53a4049800e015c03c8158802b04d400d807d002a081c8f6850309d6460c0038057010a034c37487170b22160400d89c508d2406488f885b133e1f941d392f901da2c0200ac07d0e2e001c02b8049002a02140698c8d0eda3f6c8b788092652272200ac07d0e2e012409a8014809302ac55b40158036080c374800700ae160404090d1009226fc8d7890b09aa22644c9903710120f547f380151eba267a040c6e90b0227240cb83e70c9e3f8442d86bb27323f6c3e28fe7036e0efc3d786fb06260a7451186590786032203ec01b000e015c03e8543040e16c48f6855f0ac213ac832809b156901f603e8085010227340c48ab8810304d400d800700ae0204003805701a64ca440388091ef63f6c64680ee8103034c55b86e70f0604f45119399074e114203ec01b04062d0c03c81f1157101e600d820320ca4bdc1d381e280ab0fb42584041a156010201bcce3191e048c68140298172142408a401b806e006c0148587040247bc00380570a9a02140698ca901da466c1e38c4526e201e200dc029006e001c02b813500aa25a44d790df0036299c04284d700ee025c069808114d9015603e8054812f208c042407d800e015c00d808501a600a486f807d014a26fc04b89c4810313ac04040a580fa006c042800700ae034c01490df25fe02948b790d8814b021402b8ab5154e025e27584d700ee0206681919b190901f600d8085000e015c01490df10464bfc00d8085137e406442e8769062d015697f823d130100de0148007006e08048a2805512fe2a94040807c80ab00dc02a8029040245140038081012e25a403e8a66812f00a41009145000e015c04b812f016625541e180a4812f0704372800700ae01f43c18dc5109e28741e18a408103080482a85030ac216d4290918680ab00a401b8201228a48b400380570b02260453a8aa703821b9c0408ab50b1e11a421784c900aa01f602b808501a601dc654919b188901561009145245a2a9c29e850318161f940bb8734806f00dc49d897f12d204d400380571fda25841f186e70b021e0c8a3865f12aa01543bd4041a28e273201bc135000e015c01480370e2e025c02086e50f0601f41f280af01ce08e42018efc815f05ac6e6407d9e9e26ba01bc00700ae00a401b8085015e001c02b8037010a034c014807d0b5629d44e691d3191901f60038057006e0214069813501be01f46e2814f19520f0c07640df935e208c536407d81a616041fb86e7191a1e0c3b687710eee3d4c7bd87690a7e01f42c784692256155c43280de80fb451c4e240378052001c02b8faf0412140c27f855f0b6a374428f818514ea273401b808100f90616391816b9b8a0ffc9ee414fa3724f7209ac1bb038226ba057cabb139616ac4118ab280831c5c0a788510081025e53991e31395016e7f38fdb233101561e182168053015404b89691fe2202c3b4816b012e01544b4802914e6001c02b857907263f5c35d801b25ca021448080ed09b23ee4677805b13cd025e02a8029012e04d40574159a69e021209ad2ff035502be4bf87fb14a1025e003805700aa15e40148455026a072c0ac83c50036021426c920d265208ac057880b25ca200c35d915d012d05664bf90d3157504d6003805700aa00a409a83c50036404c1068dc4826b238446f897f1fe2201c404880b1ef63f6c40180ef012a44741f88a250c4e12ec3399092815f434c513409583824f2a02ac02912fa29c455b805502de293c0ed8163015d015600d8085000e)))) (q (q (q (ReplayFast.packedGroup 6 0x55a067c13d019e03e637b876b025a497c86280f8825b03cc1e3812d04023712051ca29142e070405141599342274488f89b082af00b451d8a9b223e298209ec0070279053e0168a63223e28f209ec02d26460b4207cc02d01f1033e0678982825b24fc49a911f126d03e64d389bd223e2662079c02d12ce256c88f8976816700b454b40ab8b063f7a016c02d0093061c00d402d815642b4016812d015620a440887d5071a42a41fc402d815620a44038f7b005a03e47a28049015600b4079898e8093006c09e80ab0a6e20a44058803009202cc1d4823322d2189c92d413d815620a44038f7b1e8a012409680ab1052202c40188090fd215f4016801b130e0bfc4c7853727a6428c4d486270d2205cc0af8501013a117c4d689ab0d4610642659042809302ac85680ab1052201c7bd8f45005a01241fb82110166006c479813d279e261a09ec871015504b61c6802d015620a440887d5136a0fe2079c82910123f9c7ed9199000902ce0558829100e3dec7a2802d015620a440887d5071a0fe44da822d215202ac01690ad060e26ca055d05d00922724016c02d204600b4024838d206a29c2051ca0f27fa285a016c01b005a02ac05180b3105220443ea819a814720a44048fdb05fe15f405180f3025a053c0fb80c51eae4c42096c8ff03be42b47b140f3829e04f48608f46814720a440887590faa20247ed857d02fa109418193bf07f6134c26d83fd03720f541bf81f501e6044c0518545154102ae00d8157015602ce2cc8084815700b40ab90db071a0c0c068804907fa1f3c0ac8fdb191a2ada016c01b005a02ac86d80ab0166166404284c507e620a440588030a6e0e3436f8627215a20443ac88091fb621c42be817d14da285400289e709a6034c11983a923c204b2059c8291016200c29b90ad145a1d9c53940aba15a29d2016c1570036166404290db016602ac3e687cf0f863f6c7f3802d02b1057e33c869e805b0ca40248ab707ae07043f6802c8157012451180ab01674fe40ac40ab87e6436c026872307ee0f3402486d1064202cc1fb83cd0f9e160c0ac86e7015505660248a7082af012455c40a381a2028c0e7414fa15a246a09ed0ad146504d6119868a805b07042c186e70059045627d86750d4500b680f8c8d20ae1bec01686bf02c901f627b87c080b7208c02b4049a0ba006c2a1804900b6412c82c8085135e04d4822805680b7055c02d40498092016c83b820500350126042807d00b61bdc2c3813d009243142a1904b133e432c3b5830325ba03b4671407d8036016c86289cc80b7006c0a7905d00364a7c02b80d30b02006c03e805b135d01f608b854307ee05f40fd84131b8a32a49d9807d0ac20b240f690390172018c08a914c827b23d409e4157a18a006a02ac055082501d63738074827b006c09e814fa0b2021209ec13d272a006c0a790c5135d053e09e801b272a0ca41fb86cb032607ec1e693a914e504f6097801b027a161c2a1832900ae160406990df218a4f8c4df89af139a131c275853b23d201344e2876d0ee21dcc234851110061fac24384b30cb219fc38586bb0d42189c370413d87ee0ca41e6805701a6053c4d78e07027a272a0a7c3290d9607ec6e186c110d62aea097d29f003503ee07d84728257433c056c415015900ae015841a823317ac465411586a63cb2081cc370232047c61140ff823630ea07ccf45136503de368901081eb0fcc25d40f1966605f40fb8fa7044902b62e885df015903be872888a81cf02149a7800481bf43cc52b4097812e29da067c96b223e258a062c1f724510306025845e816729dc3ee8a548147028c09540af801e120a056c6ab082e472400740ab87ae07043e2938f0321029625284a708423fca039c58500e5026e1098dc4812f447c52a40818ea203da03ec0ed079d01e60b4837480ef0a0c038c3f305f901ae24484950ae9017634a800f201901562b081ec808319ec84a4029882615840f7401b803601040148049800e0154857805d20ba21f443f89cb009226ba02ac5ab07e64334056855f0ae6147c297906d20aa07d4825808501e6015c2c080d300aa016c4b4405580b629b402a8a6680b747a47ed88248083016c014804100bb417449d404180b6010402e802900b601f44e6405d8052006c86f9387135e04d41f08a66808300a402d83a1008201f44e5405b8052016c4c0917512d1016e014801b00b6439c04290df00ba29d455383a1062e4264829405d8052006c02d90e7010a437c91a938714ce01dc1d090bf1f8610bc31391c314d9016e014805b13024d344bf405b80b6238c4728a7500922aea02dd387280a29ca014c00712e2006c014805b072605dc0038a9714be411c0ab91e70dd241c442d885d0ed21ef41bc837d0632017486f90e714fe0c5c042405d8c263f9c3e285e7000e297c0e088bb116e2a542c186fb077e190c40d87971026446a02dc007152e25c44dc91e314bd00a62d58a8f00520fcc86680ad0abe15cc28f852f20da415482581f514fe021402b80f301a6015618b8755234d00a61c9817714be1a4445d88b713724f848a39361031a1df435d88030ed21ef488e911b06fa0de431385e704d2204c035824b0c260c644f78793052e1ff435386a105320d44119823b0c7e13dc80b867c803700a400d8055105220443ea805b1096260202dc0290036) (ReplayFast.packedGroup 6 0xb451d421f800e00b445e421b8bda0b740f1421787ea06f46d74215859a413a057c0af028d07ae2948d8c83c7001c0168a1a83bf00b454441c781b611c41b6412b85723992083ccb11f8224c2057c109015d03fe00e8a5681fb4e8407f811f024a323a046c09126a1005604680148193160c06440e7803a01f204bc0fd01ce096c04b40fd81ce314412b8c5881cf31bc12d8e0281670afc755401d803a02b6003802d14bd0076073801b015a1404871801d003602b4437837f02fa07dc10a809d21c615142808fa7000e15f401690bb02d202cc98b8fb10ba622d4459883709964fec22f40ad803616640568007005a090a056c007005a22e400d8599015a14dc00d817d03ee3e9c003857d005a03142b085710ae6071c0f59075020e05a407e83d5222e077c0f1922b152d041e00d8007018a15c4016853703ee15f42ce87ef020e04ac0a79113100e3fe48238a96825729ec5428a8d099e1762083c107043d007600e812a815b02b400d4215820e240a106d2431b790826016800712e1081e4968ee681931b9c38d885b1fb61f147f380c8800309740004203812a0d92100c38d2079062609b818883f3179495641b9800e06e20b0c28102c107be024888a83ab02541b341d3812a0daa0e7c09506c506de04a83ca835b02541e641a5812a3dfa0cdc0951711029683580a481df0124077413d837e453a056c0ad0359003e089800f22c503263728095038206dc7e7903f077e0c4c35d8659053a032204ac095037e0f1409e4095805a06fc1e28a5f012a06fc1e281a4816711dc0024095837e02541e28a5e812b039c0df83c50336073c95b81f7038215f41e48a1b0b4620244058fdb100602540ea81d3019a057498880b314f6429c4f640b38b1219d427d93c901663e341aa419b837e0f1452f81bf078a0f2450d819b1fe220247ed81ee8337066c0df83c521b625da0cdc1bf078a434c0cd41ef812a00120cdc57d03363fea0f1c4c7099e22d409541df83be0f544588a59150604ac37481ee837f01240fc81bf000e078a0dfc02d03f206fc10080071539080601681f9000e15f44248a6283f307e4003813d809204f20bbc67901c613ec0bb41f9840206fc0fc8a7484034d340fc800714bd07e69ea8007037e485c54b41f38a1608a492441db87b2108c323419b87b6066a0ddd04710b63f6c3e28fe70376076c81f41f1805a29820f7c4c7206d076e15c8c8c839f438c1a9886e837f001c02481db039e06fc0f1c02d153106fe0ed81cf000e06fc815853703b6073c00381bf1e7e298a0edc02d000e076c0248a9283b7001c52f801b07e6077c073c1c101cd073e01680071372001c54580490397001c549418f800e4f7a041c0831ba9037e6778ea7057e3bd2024c007009216ac0e5801b20b2037c0c741cb8036072c0dc40df805a037a0e6cdcf090237520e5c86b0091037e06f808481ff03fc61a40498092416400d4049810a001c024418f825e015a024c02d00922a5a055c59d00f90126097801b005a012402b80d3015604bc02a81fb031e40e465440498b3a01220dfc02d137506f64da8b7883771ba41df40ab8156297a0dcc02d137106d6016891c835706ec4d3419b87ca259a0cbcfd90955064e0828146831f07ec0c7419187220dca0c7c54300c60d4c8a6416b82d6063a0a7c14f09aa132c53e41638d2a003c1108162831f3c1463b84471dfd06060c08acc831b088417391f083130b4c05c912682b305645d0414f950213245484121829e048463341879a4e0acc68c4185817a0b148e7412182423aaa0c1c02d13dd05fe2b0940682f3157c39d41778ac245aa0baccb5178905ae0b58f01089231d20b5c443088a31e2035c06b01d104860908d1c82cb44140fa416385d212ea0a7c14f18ee048c61c4161807a4b4202ac1fb00a905660178af882af0af4786414f8252047c69240f381e649f2096c643231e000a07cc1a7042503ce3cd81c2800317ac3098d8b103a207c7d08787049a000479740ed8c2618b4400800281ab10d4787405582fa0152059cf870942129c022842b0b9a3eda055c02d230626e2051cdad194a0aec6c2407d800e033c03e81870092058c0b78d728093001c024409784c23782024c0a3009101f60038157000e025c02480ab01aa01f42c3802d0166423c4b840b3855a03b405940df90462a3a059c0b3079633ea03ec1d901aa00b403e905912e1035606a921b055a0f4c06f80ed016633ea06fd29f01ab00b4096895a81570124079854301aa02ac86b40b3805a02ca06ac2ad005a0f4c99186cb0156370a059c0d101aa247a055c02d03f626e2051c2ad0795025e00380b28093001c0248097014605d4016933702c6053a051c097009200b451f883b14c9025e07c80a302b203e402480ab26ca025c1e381608157167c04b83c7070e3b9a04bd3650a9e037c055809682c343f477e40df81be29520a7c1bb029e3cdc3b6909a82b303e409ec02d152503e602480f9000e04f20a7c3e91ea104f6016813d02f24cda09ec0f30a86435c0798543027a053c102802d223e24420a7c1bb005a412c88f8f9514b504f60168a3f2446299207cc049000e03e40168a3d21e628fa07cc13d01f2053a09ec02d153a3fb4532412d805a25d407cc3e90155033e0168a388093012409e80f9019e04b40ac81f9045e028a096c13d01f2)) (q (ReplayFast.packedGroup 6 0xaec15a879b019213940f090f50c7a363c21c9287040615742b483b3033247d2064c0070b5606f42758049023203240f38815034e36420f3c02d13da33c447d40c9800e09cc76f838d13e227cc06489e48233001c1d9827306e6384c6768eeb1d423ba408c81271f7902ae2d580aa8393030c34984eb0d4a0bf416141bb8986130428e91c081bf037c0c7c387003d037e0c78095060a0bc401e82ef01be09fc14681c91d8a079c04a830505e200f4177818f01be09fc14681c905da3b040dd8ebc83cf025418282f1007a0bbc0c780df04fe0a3463781c9839208f464441c9812a0bb40e48d09024a394c79380bf1e45072615f8d051a020afc0e3c715198106ee38a8e44834b334c1598d08832732a46ea82bf1b69037e04a830501be063e382818e82ff0a2c1834177803a248a0a5c0490295004684a801082cb08346df414b833a084a08ac3ad075e068c14b405780ae021426c84cd156103fe165801e81b701c400f4005800e00b40028a92811302548dc407b812a0eb203bc19f028d019e1178e0f00ce3b72038c2751b19019e19e8d628027004c0828ca080bf001c11d81ac804702541d7401f803e012404a80070445007e003805f012a008c00f8a2a80bf007402f402387ee06b41c683f7012a0124033807101fe40d4011407187ee0254011806703b214dc04a93f90fa21f4c40190250db6168c35d857921020932033c38d0a6e3dc402fc007012a00b44cc405d84ae1c8a011c02d1455004e0fb82690325002e27d810500160aec03c81490026002c15d807900ce3e7c04a821b054e041427d800b00f20bec15d8095043601dc0bb821d05d20592009c28f0d51002e08284fb002619d4005814927920cb4168400b8026087427d8675020a01dc027800b0c16008c37682590c621aac08a40238026002c27d8675020a01dc027848d043a071c13385890646456c3b0400b89f6004c33a810500ee013c10e81c704ce008c09f858900161284114846f00ba06dc389405d843a0c141ac826b0c620c9c08a404f8b120b4412281a504524cb2009c10509f6087400981fd0302052c0a6805f0045004e429802d003a2a6402e8693003a00b427d810527be004c2c18071053a0ba427c8a9b14c22a441f285911a463be45ec84ad009d01c62c184fb043a0074016810500ee004c0388853153629840e0807b02ca0f540dd407b843a13ec082807700e2099c01185610ae215cc0f3832300f60bd2011c4fb020a01dc10e802303da0b44194817e80f7093c1688329094101c606d81c912e5017e02f807a80bb13ec0828077043a01c401181fd00b9008e27d814b01b6008a02ec4fb020a01dc02e807080ef010c01e814880bb007401684fb020a004c02e847101b63dac0a4814b053a0b6414081ff0d462a6c54c8a610cb219a4372858303821bec16e884d07aa4ce2038c329048a17fc351405d803a00b427d821d020a063c461802303fe2a446948f0b095e3c4a011c1810045004e27d810500e2004c34886a300ee0b5a009c0e101b6041427d821d0b36181424f8329091e0224344805d04de094c28683230aea004c0f3802281130874194826709f60cc4044825d0d4d022608284fb043a0c8c009808900d24554011433189f60a0c3534071820a13ec0a4803d05b21a4403886a305020ca2196c09f0ec10ca6302824505750c9e31893748647166c861821d004201ec02584a2863b0d5c1a18b32863733a464e83351a150c660a592bd02910ab615686dc820f0ab408341e3a266078a13ec27d03c50c5e40681e2862b0ab489c40c98192078a0bbc17703c50c4e1568b4e86230ab4966430f855a448209ac13503c5057e0af81e281df03bc0f140418082078a185cb2f03c50c1e15685f680230ab40084061855a0182054c2ad01510c16156861486070ab48e742ff855a3b3217ec2ad26d10bee43a81e284db09b40f142f7855a4c2a179c2ad2009019e03381e285e30ab495142ef855a43fa176c2ad20750b7e156865285bb0ab499d41ef83de078a16dc2ad269103ae15680ea81b303640f142d9855a4afa16bc2ad259d0b56156919285a70ab48bb42d1855a3e32167c2ad1f0d0b3616981e2846b08d40f14249855a0922164c2cf03c50b1616281e2858f0b240f140e581ca078a161c2c703c50b0616181e285530aa40f142a7854e078a06ec0dd03c508ce11981e2848b0ab41224241855a090215dc67903c50aae15682aa85730b7c0f142b785b6078a11bc23703c50ad633981e2847f08fc0f1429f85ae078a0dbc2ad036d038e33d81e280f3038c0f1401582fa0ea403c81b1002a059c007829b925e0082143cf071c420af4755421f9b82361415e8dac821b087c08640f1843e03c213ec21f2141065e10f8196831b087c0c64165843e059207ac21f01e903be10f80ee84f7087c907407b843e01ea137c21f097509b610f8fac84d7087c9cb4269843e3db2133c21f2209099610f90f684bb087c99240d9843e036212dc21f0c99096610f90e484af087c8374253843e40ba128c21f0bc1008610f8020849b00744cd41579c46055c756424b805a26da121cbd716ea0cac5e1423d986a0afc637423b8cee078a11cc02d0463001c45c422f84ce162a116c221043a4d9c90581e284570b6449881e28453157c9104227843e08848e642259d4e39d41598ef48447) (ReplayFast.packedGroup 6 0x3b6c1978ef502fe09fc64480bf1ca5031e00f8047018d032e00f809504820bdc063c89d063503060b18720814b031c7bb40918d06007a046c21d044208aa045c03d018101fe08680fa80df0d240e780ce809f094c34282570e41012e021804e807f3b6c19a8d7a806b3aa46338ead11d23902017c02f22a200d404a82ed059215a42ad81e2806b00bc305850d006a00fc037804b0d9101be03f802e809700bc8a8856b061500fe01a808b005e454410e85690a1e148c28c80cb08c6044401f800701c60db413e808d011e06445e2403f8a461464231808b005e012c8a8860b043a143428785250ab60b4401f8091050202840378227030a029412886252822085c1014111806a00bc305850d0d91032e01a811106c200bc8a8849301950446017860b1189022e286927a806b00bc01a8111051a0b44025860b1b520d5c04580cb085a087428686ab045d04460178035000e4544291851902220bb416883a9051600fc2318b3f09e2084a088c02f0c16454410e850d0d56057a045c2c505860a9203fc63b05a101be5cb813d085a082a01ac8bf006900fe291851909ea4df201acbc5006a001c5f68bb3065e033c119806e806b00bc0259151043a143c28c82d1006a04f403f8bc517662be424980bd004202341418dde806b00bc17681d505a2012c8a8850f0a461464216849104162e5c151863308c602840b6402f807e02545d0803f012a00bc1ab8bc5006a09e413b825f17ca2dfc1448ada806b00fc01a82330103001c0c1406f871a0e444f74035806a00bc01f809500de07b403f8af880df149428c803f005e0d5c037852308b6118404a803504162e5c1a58281041a01fc0b082a280ff07445d0406f805e011c2ff863b048900d60178047007e02540fe821d0a46146401a813d204e02f4045813702820444230805985060b5a01ac02f03fa148c28c803508c2116c66b8141204e4f0a01ac02f0c7607b2017c02f024600fa017c03f00fe0d641a68095087e08740178081172e0564686805900de115c5918be1161e2f9c5f180350bde232423d91950f3901be02c821d1a1a04d45f28bc5161e2f9c13c88c91f221e94016830880b308746868219059a195416c828116462f845f28bb3161e2dfc01a841102a202d402c806e8103020401f41618d321892017c03f005e02060ba80ca805f00fc03f85190a461174230802f0c12025410e8af9010204f41888d2f03123d9a040c095005e2be4304821d059a08da028c8c9023e014404087a080ff01fc01f809517d901fe01f807f024702545d0407f807e02545f08159007e025421f8b23083a00d43ec87e31f221d1403f808b02862cfa045c21d0a1e148c28c845d08b60b64045407f807e025410e85230a32021403f845d17c634340918b0e80ff02140ba8043007e02540fe843f0a4e082409e83150602195434c8b0f00fe216417c816115b508265cb803f012a08742918519059a08fc5f388c9046e2c3c686846082eb07f4705408b811603620acc03f019702540ac403f82ea00f401f823d048100fe10e822302ea00f4291851927ee116c10482c104b2017c02480070ada15a42878527049a023c01080cb045200fc13d82108453012402f822884b315b42b4850f011604ec0658020849b001c1098228841305d401e820926be08f6050801a8413088c0ba803d043a143c10d8209011e0a9c0104209800e148c28c817527ee116c59f8145226905d60038d990a4e09347b7823d02ea0822126c5190a46118414683ac847b146429184610bfe117410e823d00be0b0411b423d8c760bca11bc69b045f18bc4bc422995da2d1c5a084810009088e00380430a46146411184610c76498a111c06d03fa10fc10e850d0a4614649fb8d0d08b605048138b97267e0b24111823705021b342b5855b0e262e84114802d264508a66028c190bde08a2111c5230a324fdc22d814103fa010c99f82c9204e2e5c10e8d0d087e091c2e58ba115aa0b2402182470bc6088c5874229962a088e5bf8be504c61e4210bc56d0a4e0ba49388406841b2bd4579836f15e1082e57c82b1174107f627981fc8407084c59f41fd8ad2148c2ad85190942128c22e845b05b20b3205fc125017d074e0e98915019d044629385230a1e0442034c51d0a4201a20f6c605008e09120f3c497267d033e00380ce83bb04140c04189808606220ccc1dd056d04b6159812c81db098c076411389d6044c0cc41c999620ae20dad20b053d066634981ba827b2e5c09acba105662f9a052c2210baa176c32580a48233086c181822a822301a40104107855a0b3c2e692da81df0ba435140c996b22f9c15e8ba0815716b429a85b2800313ac3498001037501ce63d8c67057a312a000c0010392042406182fd009232c4083933f008a43aa000c2a90392044c17181090d2613ac11080c90002046421c8631250e18942ae851f033216ba000c1130192072417182e70212044434982210b9e175c07780ab00e6001c2d581bd09d604d48f682171b92364c6c3813d036a4e2414b8fe91b96462c00084431b8d06d631d82911f96310c6e38129088a06d209ec293052a04f431d8f88826b001c1058317026a0ea40ce813c80e7173c15d84dd00e50666003868b0415046613682510c6e1a8a064c69309d61a9405580070392044c17182e702121a4c27585950476))) (q (q (ReplayFast.packedGroup 6 0x76409b805f0022000c032803100773bd46398e75020a3a9c69080b500a100c604a805f000e0ebc0628153006100ce003801f070e009400880951ad60ebc0fb8d348063019404a81d7008e05c2012c02d000e26e400f802d000e488c52f4011800e025401280490422039c0088003006203f40424031804a01241098211006206dc04a81e9112e00cc04a80250092084444b80fb003d00ce0f2817d0472067c03d815b046a003a012c007036e00446548031000631146da812500be375401280651b4e00cc23b848122a2373a019c0b106b500c60698011800601940038031002206dc0df805f0dee369c6228d8d2756375422585f10f1e1cf47a54031836e0b22008c0070092084411c8031007e00442fd80f4802304dc003804904220254008807b00060104019803104721ac4599935b04f90046020800700920044001803b036501060038049042200c4008801f033e0d3c07d403f800e012403b8210807704dc01980e501ba00c402f800725420044032801f012a14640d486cb059601e437f887700d500ce0038049042201dc09b805f0062025400886cb000e1bfc01984df064a007c165860723d60124108807b07e60124391805d070217ec93a403389be02540eb4031812a00c426f81d7003e019c01884df012a0c7a018c007035a04dc008801f012a01043768031033e3cc40194031803e025419080668023001c03280950092084c0088031059201b40414031803e02541d79288802302540b74003800e000c01880ed002200e4038801f012a05c40aa81648063004400f807101950046001807100ca0254164806d044a000c164809500da0c14060801f067600ec0188095000601b41648305000e01c400f8d5b00220b5201dc01f00060b2404a806d060a030419d832f000e35ec76d8011a7be055499880108063007c00182c9012a01b418280c106760cbc03282b31a9e04347374003800e01c40188065003e02545808b0319a633bc01d803d27ee338c01f8d0500be34240018cc105024d1468580bf111a067465440038bca190c13c86131f3a000c0968ad105421cf423581c50cc215fc03a403b806201c4677801f012a32e419b832b193a33a40aa803b1951035e09f8082818301947498f2b05663b22038c00700e2025479d80c100e204fc099811701ae019404a8da71b1a34446da83b5055e0a141488d951a1e374a038c0c101f201c406b80ff003e025435881ea80e3036c03880f9809203e2038c01f01fe030406b807081b7030406b80ff027e036a06bc09527710306018800701ae03040d38ca881a7019406940ff83460222076c13f0295035e032828b01a7076c07f403180ca0334069805f00620ada069c0cd006201940ed4031837e046c066803d007e017c04a81151f3e091c2f1803101ae3754321800701a602c437b8f810cc9035e0188115019a001c04a804901f204d407640d3805a0124069817704220732018c0cd012a4fdc01e803f00be04547cf86a9028a36d46e78117005a046c01e8095022a3e7c066803f00be00c406b848118aa05146ea40d7816220bc06b411b807a025408a8f9f019a00fc00393f700ca39940958e890062050c08d802d029e04ec68d882f2769053e032804902ee08446d3411b80ca025401e8115268a3a4c73280cd000e007c08b811b1b4e346c9ac814b034e353c19d80ec8287017c354412b80ca033401e803f00be3a4423b847f09023a2c9488e88807f025416d803e822b0334145818f01db019404a8ea71cea0ac402f82b71dea4fdc77980ed1f3e1cb477840ed9dea179432182550502392430980ed025a10fc23b8f93262902fe00f84e1193900fe032803f1d8a04ac6714065805a019400380be80ef025407340658d2202540df86eb026e1c8436883210e4a019416082c7000e08e400f8143075a045414882a905ce095c07e85fb010a01dc0334115812a06fc3758065026e001c0a183ad0e421b4419087250582007c17081150d1607aa0a1c1370582017c03c86a080cb04dc04a80650582001c00f83af02de0b2a032c1370582001c04a86b1075e019209bc007036d017604a8239009a017209ac02d070e0e444eb40eb892601140754131805a053a091c03f1d65024604881d280d70adc03586a882230a2c189410d86964caa06fc03d05b5011e0238198817f02540248a5f1526039c05f40c1812a0ed2052c2eb063101e6024801f000e033c032834f021a037c052819d00f209c40c140a5803e033c088806480f3007c06781bf00ca0d3c12186ff0e0e017c04a807900124fc40524079819e04340df84e90092007c0038065069e037c091819d04220a4c0d0819504861bfc38385fb00be025436691eb0a1a1ab42ba853100f20adc06082e1037a490476c407980f2050c23a84b70d49048e00f8111869e0592086c0cf00ca007c1a78049000e03ea07fc05f056d03ee00e813103e10196067801f012a0192071c1c10355037e1078164819f007c065c68301fe025435840c7808617fc12440a58176029415b40bf831626e201fc50b007e06946848cfb012a007c06f82ed1a16032c0638d010492173c2ff93211a0a33a41978cef02fe09fc0e38c34807f0afc1588f111d22007c06f8f2b017e011c44e803e817f0afc788809505da3c8c06f8f2b003e0ac474882490482173c2ff93211e4e) (ReplayFast.packedGroup 6 0x1a4001842d004e000c034806f02ae14040248074804f000c0348085004e048405c830300e9009e00181e700d1000e01d802700d2025401a80430006016405a802b02ad009e013806b00d2124c99f403b80d2025401a804300060164013806b010a02dc032849301d600ec08f80ca808702540358069030a04f201ac09500d6021403480a501ea031c17680b6800701a404a8043004e01ac99f8303030a0b4c24a80bb00ba01a40138493018a01ac042803b023e025423b8035018e018404d80e70bfe000c022813b04b60be2022c34b01e100d603480b7006900ae034802700d613cc99f402780d6021402e8069024202e4013830305a60464039804500ce04a408080fb00560b8c3ec8097061a039a013c05f087e01a40358085024202e402e80e5190a055418082b3061e033c07982eb01fa0b8c06e805327761e543cb87431002009c0fc80d900c201ea02fc06900d6021409080b902ae017c181815480bf01ac02f808500d2048405c8129060601ca02fc085024201a402f811a80d701b4034806b001603e4058804902ad031606982b301890126024910705ad01b627d806b80d202c4705803280d300440a5806901a201ac28080d502ae02c47c9806e80d7205c0a4406980da036c0ab80d10d3a0524171863b00d601a4130808081b701bc21f800b1f2601d2068c08501fe034406d40d589221a7406a40cb80ba01cc1599027018902de08b8049267e079c279805d02ae0af415980cb016d035627980d502ad02d606980b501d9032e06581850189032e0c280cb088e0432078c36f01e1040e173812c81ef051c0818084816f01cc0a9844701ed02d6223810080df049406a406383020a6a01bc6cb016900c601b8031023a049c68f4031816e34aa000c0010061011e03190bb02d20082018c06f008e00c2074c6a305d6050a003c0070261038e00380e28193001c12540bd800e077a055c00726450296003819a8123001c107407f800e2a3a03cc007152d01c60038a9480df470c02384eb025e1a4c000814300de3dcc219854102e64132037c0010d26087403782f905060562037c12f008e00040a1869309d60874021807f002e0424074404780f2470c023869709d613940ab812f273a03e2023d1c30d2e13ac2ae84bd0876161c03884e5037604e4023806f033a3e22037c28f052201bc048404789d6470c34b81bb025e40e403881390aba12f421d84e5014e00f4023406f85220a3c7ba806e81433c5c2228f1880f3001c27585ad0a3a044c41a80aa80e316d42d9851d18ad011e000812c805f01c40ab400b805e127400585730ace15b42b082ff029500be00884930d4a1a1c1568032801704d40058047000e0bb4017819b0915011e00580bd008d002e09a8075026a124406480bd025e01e400580a122fa0a3c0a5814901860b7a050c007014a052a03cc2ed026a180c24880c9017a04bc3b080a1075201e2050c63b043a1a9c09b814b05ca0a640508675025e19a437a80070426500209bc71d04dd04d605e8010819302f416880c90922007a064c0bd05a20324023c13703e6011c24540c985a202f403a8178817b032424e8033017a0b7a064c49d026a0324017c02f0ec104d624e848d093615d4003819b05da04d209dc6af0d6e0752024c04908be055a099c605048a002417e814a80e3374c6e884431b9d013e11d8691206604ec84980710da6157409982510552013a0adc0071371056698e81e10c3a17fc1284157805a001c53f41258d3a03e208dc0e501a6111408040ff80d6049406040f9823601b4222804080f3001c03c40b180ea025603580b101f1023604a80fe8007000c04640c98006032201ac0030069028e00180a2827b000c09e412180060482039c00300e5046600181188153000c05440d5800603520aac003050d054e001815682a3000c116414f8006081a0a5c0030a0d050e001821a8277000c132413780064b0a09ac00317d104ce00191ca825b000c0da412b800633da091c00319e5046e0018f02822b000c5ef410d800639e2080c0031d5103fe0018f0681fb000c78440fb80063ac207cc0031c5103de0018e1e81eb000c5d140f3800635b2078c0031d2903b60018eac81cf000c72040e580063aaa06ec0031c95036e0018c2e81b3000c77040d38006319a067c0031cf5032e0018e7c818b000c62f40c1800633ea05fc0031e1d02d60018f1481670afc02e40b1857a017204dc0031ce20acc74f4095800602cc67a406f800601ba044c0031d66460467d407b80063c1203cc003013501de0018b3e80eb000c07940718de203da036c00318f901ae0018eb280d3000c72640678006010c175822a80cb124c022831480bf0114169405d80063c42028c00324f90126001816a808f000c5f8404180063c2a01fc003038500ee00181871a3900ce00185a68063000c115402580061c32011c0031b89007e00181c88027000c10f40118246000e09b801f0022009400182390592004a001c137004a076402f80070022000c03280950112080401d401f803e05740198011004a04dc06982391666036401880070046093c03d4023803e05740198011004a04dc0698239166603640808031000e000c03480f1004500ce0088025012a00cc0ee831e806700440128031000e02540fb83ae8063007c0ae80ce803f007c1c38033004a)) (q (ReplayFast.packedGroup 5 0x2ac01b4001800604bc004800500060004016805b00fd001600281b88013000c0118043003500160018005005600140018025005a08c4013802f0026006a002c01b000604bc0fd8009000a150c00a817d02160154014810f05ce011c81c8011007a04b2004c019001a4aac0a8400582fa042c01d8005217606bc0b492ab001e03da002c17d021600ec004800b2556065c031802102060c7400b4003805a072c00e802d0a6e20a440388091fb6000c02280ad01c61b9c64688c10cb203342be858d000a11dc2408479003e1fdc8a88114800702b400e802d02b608c400190d100f1005e0b3817b0361004e00b801302fa009c0314011822e0042017c14d010900ae2818084804f0414042402583fe021200bc0870109004e04980848007000c0274011887e029a005c08f02ad002604c8156800f07bc001c003000e0024054803280130044001c003010a0024005864b0556030c044400b8296002633a933f0007015c004805900a2002c3028013002e000a009c157001618140a88009029602fc325862b0102000c0a280df0222226c135814e8017004c00f80250c12002c013850101d2022c0a4809f0489009e0098031003d002e009801f001600240ab8f9300be009c018802a804f110c024400b8026002c9e4401380b200260138083004e00240178e0b002500be0018027012a002407081410096027c0418007020d009e33a80090006050401c8215007e181432a809f05b200d4214802e801300240c94017813e0c4a004c0a3002e01dc0049354802f029406f80028013028c3028151000e0bfc17e86fd0012005c02980ae800f001c2c480b122a2010402b805d004e055c015844300bf048c0598100805703b4059812a804f0104058800700ae000c015858700ba064c09c8143098e158404f809d004e024407781f480bb001c2c480b1000600ac70580d680af02c4018c2d9000500ae0038589267e0042003c5890082161c2ae8007010a4cfc0158157010a131c01884e700ad00c60a582eb006100ae26d84d70179001e05887030b12454402085870aba017c030802b00ba055c302814b098e0524175818d000d00ae03081570b0e1624058805f0aba0104302814b22a2131c1898ebb0292001e88b810505ce001c01580c907d22aba030c5890162017c8a891070265017e05887030caa000c02ec2d90516053a02cc13f000501060208059019a004202cc041019a1c0c00180510c0a014e16c8111029d01062c480c1267e000c0a08040809302340a2806c808b00b40384043840a021201dc54502ad00d61458654805702846404007887e001a013c52d0a420b4416c845a8007) (ReplayFast.packedGroup 0 0x80030b3a00b403e804d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27370 : (runProg 6 (evenMask 217) (s27370,get4 s27370 0) p27370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h30 h42 h60 h64 h78 h87 h88 h91 h93 h106 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s27370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,(R (R Z5403 u42 42) u106 106),Z813,Z813⟩,⟨Z1654,(R (R Z6626 u64 64) u128 128),Z1654,Z1654⟩,⟨(R u113 Z2553 113),(R Z7432 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z165,(R (R Z4232 u42 42) u106 106),Z165,Z165⟩,⟨Z1018,Z5756,Z1018,Z1018⟩,⟨Z1962,(R (R Z6862 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2801,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z331,(R Z4802 u93 93),Z331,Z331⟩,⟨Z1213,(R (R Z6097 u64 64) u128 128),Z1213,Z1213⟩,⟨(R u120 Z2094 120),(R (R Z7021 u64 64) u128 128),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3193,(R Z7777 u30 30),Z3193,Z3193⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z5046 u42 42) u106 106),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1414 27),Z6370,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7295 u16 16) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5487,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,(R (R Z6710 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u113 Z2616 113),(R Z7455 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,Z4452,Z187,Z187⟩,⟨(R Z1064 u23 23),Z5801,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1990,(R Z6919 u16 16),Z1990,Z1990⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7644 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z360,(R (R Z4862 u42 42) u106 106),Z360,Z360⟩,⟨(R (R Z1302 u91 91) u93 93),Z6194,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u107 Z2230 107),(R (R Z7136 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3258 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z604,Z5242,Z604,Z604⟩,⟨(R u60 Z1432 60),(R (R Z6458 u30 30) u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2457 u16 16),(R Z7327 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z930,(R (R Z5619 u42 42) u106 106),Z930,Z930⟩,⟨Z1847,(R (R Z6767 u16 16) u88 88),Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R (R Z7503 u30 30) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4572,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1114,Z5923,Z1114,Z1114⟩,⟨Z2046,(R (R Z6958 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u60 Z2959 60),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z392,Z4939,Z392,Z392⟩,⟨Z1334,(R Z6266 u16 16),Z1334,Z1334⟩,⟨(R u107 Z2273 107),Z7198,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3353⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5286 u42 42) u106 106),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1491 u30 30),(R (R Z6530 u64 64) u128 128),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2497 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R Z5712 u93 93),Z995,Z995⟩,⟨Z1887,Z6814,Z1887,Z1887⟩,⟨(R Z2756 u56 56),(R Z7574 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z286,(R (R Z4688 u42 42) u106 106),Z286,Z286⟩,⟨(R u87 Z1185 87),Z6010,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u120 Z2078 120),(R Z6980 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7735 u30 30),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u14 Z470 14),(R (R Z4985 u42 42) u106 106),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1353,Z6322,Z1353,Z1353⟩,⟨(R u109 Z2317 109),Z7246,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3418⟩,⟨⟨(R Z749 u16 16),Z5347,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,(R Z6574 u30 30),Z1582,Z1582⟩,⟨(R u113 Z2521 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z823,Z5434,Z823,Z823⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z6650 u64 64) u128 128),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2557 113),Z7436,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z173,(R (R Z4292 u42 42) u106 106),Z173,Z173⟩,⟨Z1025,Z5763,Z1025,Z1025⟩,⟨Z1973,(R (R Z6880 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u120 Z2818 120),(R (R Z7617 u64 64) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4828,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1223 u23 23) u56 56),Z6114,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3204,(R Z7784 u30 30),Z3204,Z3204⟩⟩,⟨⟨Z579,Z5199,Z579,Z579⟩,⟨(R u27 Z1418 27),Z6384,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2363 109),(R Z7303 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z5502,Z895,Z895⟩,⟨Z1780,Z6718,Z1780,Z1780⟩,⟨(R u60 Z2636 60),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z191,(R (R (R Z4529 u42 42) u93 93) u106 106),Z191,Z191⟩,⟨(R u87 Z1072 87),(R (R Z5817 u42 42) u106 106),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1994,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1994,Z1994⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7653 u30 30) u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z372,Z4882,Z372,Z372⟩,⟨Z1307,Z6214,Z1307,Z1307⟩,⟨(R u107 Z2235 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3263,(R (R Z7848 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z610,(R Z5259 u93 93),Z610,Z610⟩,⟨Z1453,(R Z6476 u88 88),Z1453,Z1453⟩,⟨Z2476,(R (R Z7332 u16 16) u88 88),Z2476,Z2476⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,Z5631,Z934,Z934⟩,⟨Z1856,(R Z6781 u88 88),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4600 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5966 u16 16),Z1129,Z1129⟩,⟨Z2050,Z6963,Z2050,Z2050⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R (R Z7687 u64 64) u88 88) u128 128),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4946 u42 42) u106 106),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1340,(R Z6282 u16 16),Z1340,Z1340⟩,⟨(R u45 Z2300 45),Z7216,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3373⟩,⟨⟨(R u109 Z659 109),(R (R Z5298 u42 42) u106 106),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1563,Z6542,Z1563,Z1563⟩,⟨(R u49 Z2505 49),(R Z7371 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3609⟩⟩,⟨⟨⟨Z139,(R (R Z4026 u42 42) u106 106),Z139,Z139⟩,⟨Z999,(R (R (R Z5726 u42 42) u93 93) u106 106),Z999,Z999⟩,⟨(R u45 Z1892 45),(R Z6821 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2763 120),Z7580,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4732,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1189 87),(R (R Z6026 u64 64) u128 128),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2082,(R (R Z6991 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u45 Z3121 45),Z7742,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z499,(R (R (R Z5006 u42 42) u93 93) u106 106),Z499,Z499⟩,⟨Z1357,Z6334,Z1357,Z1357⟩,⟨(R u109 Z2322 109),Z7255,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩,⟨⟨Z758,(R Z5368 u93 93),Z758,Z758⟩,⟨(R u27 Z1591 27),(R Z6588 u30 30),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2525 49),(R Z7414 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z827 u78 78),Z5442,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6678,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2578 49),(R Z7444 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z177,(R (R Z4348 u42 42) u106 106),Z177,Z177⟩,⟨Z1035,Z5769,Z1035,Z1035⟩,⟨Z1981,(R Z6901 u16 16),Z1981,Z1981⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7629 u64 64) u128 128),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4849 u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1227 u56 56),Z6138,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2214 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3208 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z5214,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z6398 u64 64) u128 128),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7311 u16 16) u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z908,(R Z5606 u93 93),Z908,Z908⟩,⟨Z1807,Z6726,Z1807,Z1807⟩,⟨(R u120 Z2661 120),(R (R Z7482 u64 64) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4554,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R (R Z5838 u42 42) u106 106),Z1098,Z1098⟩,⟨Z2012,(R Z6937 u30 30),Z2012,Z2012⟩,⟨(R u113 Z2928 113),(R (R Z7657 u30 30) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4893 u42 42) u106 106),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1315,Z6226,Z1315,Z1315⟩,⟨(R u107 Z2241 107),(R Z7184 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3321⟩,⟨⟨Z614,(R Z5263 u93 93),Z614,Z614⟩,⟨(R (R Z1463 u91 91) u124 124),Z6494,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R Z2484 u128 128),(R (R Z7339 u16 16) u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z969 87),(R (R Z5641 u42 42) u106 106),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1876,(R (R Z6792 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u113 Z2720 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4628 u42 42) u106 106),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1139,Z5976,Z1139,Z1139⟩,⟨Z2056,Z6969,Z2056,Z2056⟩,⟨(R u107 Z3037 107),(R Z7697 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u1 Z414 1),Z4957,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,(R Z6304 u88 88),Z1344,Z1344⟩,⟨(R u45 Z2308 45),(R Z7227 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3388⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5306,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R Z1570 u78 78) u93 93),Z6558,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3616⟩⟩,⟨⟨⟨Z150,Z4048,Z150,Z150⟩,⟨Z1003,(R (R (R Z5738 u42 42) u93 93) u106 106),Z1003,Z1003⟩,⟨(R u109 Z1925 109),Z6843,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2772 120),(R Z7588 u30 30),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4771,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1193 87),Z6046,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2086,(R Z7001 u30 30),Z2086,Z2086⟩,⟨(R u109 Z3143 109),(R (R Z7753 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5015 u42 42) u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u27 Z1363 27),Z6344,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u109 Z2326 109),(R Z7263 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨Z774,Z5380,Z774,Z774⟩,⟨Z1608,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1608,Z1608⟩,⟨(R u49 Z2529 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5463 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z6694,Z1731,Z1731⟩,⟨(R u113 Z2603 113),Z7451,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,(R (R Z4446 u42 42) u106 106),Z182,Z182⟩,⟨(R Z1040 u88 88),Z5781,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1986,Z6913,Z1986,Z1986⟩,⟨(R u120 Z2869 120),(R Z7639 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z354,(R Z4857 u93 93),Z354,Z354⟩,⟨(R u27 Z1267 27),Z6174,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2226 107),(R Z7098 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7807 u64 64) u128 128),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z597,Z5237,Z597,Z597⟩,⟨(R u60 Z1428 60),(R Z6450 u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,(R (R Z5611 u42 42) u106 106),Z923,Z923⟩,⟨(R u107 Z1827 107),(R Z6739 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2670,(R Z7489 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4566 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,(R (R Z5856 u42 42) u106 106),Z1105,Z1105⟩,⟨Z2035,(R (R Z6945 u64 64) u128 128),Z2035,Z2035⟩,⟨Z2942,(R Z7667 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z384,Z4929,Z384,Z384⟩,⟨Z1322,(R Z6238 u16 16),Z1322,Z1322⟩,⟨(R u43 Z2249 43),(R Z7190 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3325⟩,⟨⟨Z618,(R (R Z5271 u42 42) u106 106),Z618,Z618⟩,⟨Z1483,Z6514,Z1483,Z1483⟩,⟨(R u49 Z2491 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,(R Z5708 u93 93),Z991,Z991⟩,⟨Z1883,(R (R Z6805 u64 64) u128 128),Z1883,Z1883⟩,⟨Z2734,(R (R Z7569 u30 30) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z276,(R (R Z4674 u42 42) u106 106),Z276,Z276⟩,⟨(R Z1143 u88 88),Z5990,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2064,(R Z6974 u88 88),Z2064,Z2064⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7711 u64 64) u128 128),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4980 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1348,(R Z6314 u30 30),Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R Z7236 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3399⟩,⟨⟨Z724,Z5343,Z724,Z724⟩,⟨Z1575,(R Z6569 u30 30),Z1575,Z1575⟩,⟨(R u113 Z2513 113),(R Z7399 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩⟩,⟨⟨⟨Z160,Z4220,Z160,Z160⟩,⟨Z1007,(R Z5746 u93 93),Z1007,Z1007⟩,⟨Z1953,(R Z6851 u30 30),Z1953,Z1953⟩,⟨(R u120 Z2776 120),(R Z7598 u30 30),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4788 u93 93),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z6066 u30 30),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2090,(R Z7005 u30 30),Z2090,Z2090⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7770 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5023 u42 42) u106 106),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z6356 u88 88),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 Z2331 45),Z7288,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩,⟨⟨Z809,(R (R Z5384 u42 42) u106 106),Z809,Z809⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6616,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7426 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z820,(R (R Z5407 u42 42) u106 106),Z820,Z820⟩,⟨Z1657,Z6634,Z1657,Z1657⟩,⟨(R u113 Z2554 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z166,Z4248,Z166,Z166⟩,⟨Z1019,Z5760,Z1019,Z1019⟩,⟨Z1964,(R (R Z6868 u64 64) u128 128),Z1964,Z1964⟩,⟨(R (R Z2809 u23 23) u56 56),Z7608,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4807 u42 42) u106 106),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1215,(R (R Z6099 u64 64) u128 128),Z1215,Z1215⟩,⟨(R u120 Z2095 120),(R (R Z7026 u64 64) u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3201,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u107 Z556 107),Z5050,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1415 27),Z6374,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7296 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3467⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5494 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,(R Z6715 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R Z7456 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,Z4464,Z188,Z188⟩,⟨(R Z1065 u23 23),(R (R Z5802 u42 42) u106 106),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1991,(R (R Z6920 u16 16) u88 88),Z1991,Z1991⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7647 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z363,Z4863,Z363,Z363⟩,⟨(R Z1304 u91 91),(R Z6198 u30 30),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2232 107),(R Z7137 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3260 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z605,Z5245,Z605,Z605⟩,⟨(R u60 Z1433 60),(R (R Z6460 u30 30) u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7328 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z931,Z5620,Z931,Z931⟩,⟨Z1849,(R Z6771 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2688 49),(R Z7507 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4586,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1126,Z5943,Z1126,Z1126⟩,⟨Z2047,(R Z6959 u88 88),Z2047,Z2047⟩,⟨(R Z2971 u42 42),(R Z7683 u88 88),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z394,(R Z4941 u93 93),Z394,Z394⟩,⟨Z1335,(R Z6269 u16 16),Z1335,Z1335⟩,⟨(R u107 Z2275 107),Z7200,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3357⟩,⟨⟨(R u45 Z634 45),Z5290,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1556,(R (R Z6532 u64 64) u128 128),Z1556,Z1556⟩,⟨(R u49 Z2499 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,(R Z5715 u93 93),Z996,Z996⟩,⟨Z1888,(R Z6818 u88 88),Z1888,Z1888⟩,⟨(R Z2757 u56 56),(R Z7576 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z289,(R (R Z4689 u42 42) u106 106),Z289,Z289⟩,⟨(R u87 Z1186 87),Z6014,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2079,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2079,Z2079⟩,⟨Z3105,(R Z7737 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u14 Z471 14),Z4986,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1354,Z6326,Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3420⟩,⟨⟨Z750,Z5351,Z750,Z750⟩,⟨(R u27 Z1584 27),(R Z6578 u30 30),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨Z2522,(R Z7411 u88 88),Z2522,Z2522⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z824 u78 78),Z5435,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z6669 u64 64) u128 128),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),Z7440,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,Z4308,Z174,Z174⟩,⟨Z1029,Z5766,Z1029,Z1029⟩,⟨Z1975,(R (R Z6882 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u120 Z2819 120),(R (R Z7622 u64 64) u128 128),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4832 u42 42) u106 106),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1224 u23 23) u56 56),Z6126,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7036 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3205 u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z5207,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1419 27),Z6386,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z7305 u16 16),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,(R Z5598 u93 93),Z904,Z904⟩,⟨(R Z1781 u106 106),(R Z6719 u88 88),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u60 Z2648 60),Z7464,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z192,(R (R (R Z4530 u42 42) u93 93) u106 106),Z192,Z192⟩,⟨(R Z1093 u93 93),(R (R Z5823 u42 42) u106 106),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1995,Z6933,Z1995,Z1995⟩,⟨(R u49 Z2902 49),(R (R Z7654 u30 30) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4883 u42 42) u106 106),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1309,Z6218,Z1309,Z1309⟩,⟨(R u107 Z2238 107),(R (R Z7162 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R (R Z7851 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z611,(R Z5260 u93 93),Z611,Z611⟩,⟨Z1456,(R Z6478 u88 88),Z1456,Z1456⟩,⟨Z2479,(R (R Z7333 u16 16) u88 88),Z2479,Z2479⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R (R Z5632 u42 42) u106 106),Z936,Z936⟩,⟨Z1869,(R Z6784 u30 30),Z1869,Z1869⟩,⟨(R u113 Z2714 113),(R Z7533 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z4604,Z244,Z244⟩,⟨Z1130,Z5970,Z1130,Z1130⟩,⟨Z2051,Z6964,Z2051,Z2051⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7688 u30 30),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z403 u88 88),Z4951,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1341,Z1341⟩,⟨(R u45 Z2301 45),Z7223,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3375⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5301 u42 42) u106 106),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1566 u78 78) u93 93),Z6550,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2506 113),(R Z7372 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z4027 u42 42) u106 106),Z141,Z141⟩,⟨Z1000,(R Z5727 u93 93),Z1000,Z1000⟩,⟨(R u45 Z1899 45),(R Z6822 u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2764 120),Z7584,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z296,Z4738,Z296,Z296⟩,⟨(R u87 Z1190 87),(R Z6037 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u120 Z2083 120),(R Z6992 u30 30),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u109 Z3134 109),Z7743,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z506 u78 78),(R Z5007 u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1359,Z6336,Z1359,Z1359⟩,⟨(R u109 Z2323 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3437⟩,⟨⟨Z761,(R Z5372 u93 93),Z761,Z761⟩,⟨(R Z1596 u23 23),(R Z6590 u30 30),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u49 Z2526 49),Z7415,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z829 u78 78),(R Z5456 u93 93),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6682,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),Z7445,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z178,Z4436,Z178,Z178⟩,⟨(R Z1036 u88 88),(R (R Z5774 u42 42) u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1982,Z6902,Z1982,Z1982⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z7632 u64 64) u128 128),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4851 u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1254,Z6158,Z1254,Z1254⟩,⟨(R u43 Z2216 43),(R Z7070 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3209,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5216 u42 42) u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 (R u27 Z1423 27) 60),Z6412,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7312 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,(R Z5607 u93 93),Z920,Z920⟩,⟨(R u107 Z1815 107),Z6727,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2664,Z7484,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z201 1),Z4558,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1099,(R (R Z5841 u42 42) u106 106),Z1099,Z1099⟩,⟨Z2017,Z6938,Z2017,Z2017⟩,⟨(R u113 Z2930 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z380,Z4922,Z380,Z380⟩,⟨Z1316,Z6227,Z1316,Z1316⟩,⟨Z2242,(R Z7186 u16 16),Z2242,Z2242⟩,Z3322⟩,⟨⟨Z615,(R Z5266 u93 93),Z615,Z615⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z6498 u30 30),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R Z2485 u128 128),(R (R Z7341 u16 16) u88 88),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z986 u91 91),(R (R Z5642 u42 42) u106 106),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1879,(R Z6794 u88 88),Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u14 Z262 14),Z4648,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1140,(R Z5982 u88 88),Z1140,Z1140⟩,⟨Z2058,(R (R Z6970 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u107 Z3042 107),(R Z7703 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4958,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1345,Z6306,Z1345,Z1345⟩,⟨(R u45 Z2310 45),(R (R Z7229 u30 30) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3392⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5321 u42 42) u106 106),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R Z1571 u78 78),Z6562,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2510 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩⟩,⟨⟨⟨Z151,(R (R Z4098 u42 42) u106 106),Z151,Z151⟩,⟨Z1004,(R (R (R Z5741 u42 42) u93 93) u106 106),Z1004,Z1004⟩,⟨(R u109 Z1931 109),(R (R Z6847 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2773 120),Z7593,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z300,(R Z4773 u93 93),Z300,Z300⟩,⟨(R u87 Z1194 87),Z6058,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u120 Z2087 120),(R Z7002 u30 30),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u109 Z3145 109),(R (R Z7762 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z5016,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u27 Z1365 27),(R (R Z6346 u64 64) u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2327 109),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3455⟩,⟨⟨Z775,Z5381,Z775,Z775⟩,⟨(R u87 Z1618 87),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2530 49),(R Z7423 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5467 u42 42) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,(R (R Z6698 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z184,(R (R Z4447 u42 42) u106 106),Z184,Z184⟩,⟨(R Z1041 u88 88),Z5782,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1987,Z6915,Z1987,Z1987⟩,⟨(R u120 Z2872 120),(R Z7641 u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z356,(R Z4858 u93 93),Z356,Z356⟩,⟨Z1279,Z6176,Z1279,Z1279⟩,⟨(R u107 Z2227 107),(R (R Z7106 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z7811 u64 64) u128 128),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z599,Z5239,Z599,Z599⟩,⟨(R u60 Z1429 60),(R Z6452 u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7322 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z5612,Z924,Z924⟩,⟨(R u107 Z1828 107),(R (R Z6747 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2673 120),(R Z7492 u30 30),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4567 u42 42) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,(R (R Z5862 u42 42) u106 106),Z1107,Z1107⟩,⟨Z2038,Z6946,Z2038,Z2038⟩,⟨Z2946,(R Z7669 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z386,(R (R Z4931 u42 42) u106 106),Z386,Z386⟩,⟨Z1323,(R (R Z6245 u16 16) u88 88),Z1323,Z1323⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7191,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3326⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5275,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1484,Z6518,Z1484,Z1484⟩,⟨(R u49 Z2492 49),(R Z7345 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,(R Z5709 u93 93),Z992,Z992⟩,⟨Z1884,(R Z6806 u88 88),Z1884,Z1884⟩,⟨Z2742,(R Z7570 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z277,(R (R Z4675 u42 42) u106 106),Z277,Z277⟩,⟨(R Z1144 u88 88),(R Z5994 u30 30),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2067,(R Z6975 u88 88),Z2067,Z2067⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7729 u64 64) u128 128),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨Z455,Z4981,Z455,Z455⟩,⟨Z1350,(R Z6316 u30 30),Z1350,Z1350⟩,⟨(R u109 Z2314 109),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3412⟩,⟨⟨(R Z746 u16 16),Z5344,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1576,(R Z6570 u30 30),Z1576,Z1576⟩,⟨(R u113 Z2515 113),Z7401,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩⟩,⟨⟨⟨Z161,Z4224,Z161,Z161⟩,⟨Z1008,Z5753,Z1008,Z1008⟩,⟨Z1955,(R Z6852 u30 30),Z1955,Z1955⟩,⟨Z2780,(R Z7599 u30 30),Z2780,Z2780⟩⟩,⟨⟨(R Z324 u23 23),Z4789,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z6068 u30 30),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2091 120),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7774 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z5030 u42 42) u106 106),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u27 Z1384 27) u59 59),Z6358,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u45 Z2332 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3462⟩,⟨⟨Z810,Z5385,Z810,Z810⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6618,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7427 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z821,Z5411,Z821,Z821⟩,⟨Z1663,Z6646,Z1663,Z1663⟩,⟨(R u113 Z2555 113),Z7434,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z167,Z4252,Z167,Z167⟩,⟨Z1023,Z5761,Z1023,Z1023⟩,⟨Z1965,(R (R Z6873 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u120 Z2815 120),(R (R Z7611 u64 64) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u87 Z334 87),Z4812,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,Z6102,Z1218,Z1218⟩,⟨Z2097,(R (R Z7030 u64 64) u128 128),Z2097,Z2097⟩,⟨Z3202,(R Z7782 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R Z559 u91 91),Z5195,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1416 27),Z6378,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2357 109),(R (R Z7298 u16 16) u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z883,(R (R Z5497 u42 42) u106 106),Z883,Z883⟩,⟨(R Z1778 u106 106),Z6716,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2626,(R Z7457 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z189,Z4466,Z189,Z189⟩,⟨Z1067,(R (R Z5805 u42 42) u106 106),Z1067,Z1067⟩,⟨Z1992,(R (R Z6923 u16 16) u30 30),Z1992,Z1992⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7648 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z365,(R (R Z4870 u42 42) u106 106),Z365,Z365⟩,⟨(R Z1305 u93 93),Z6202,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2233 107),(R Z7139 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3261 u128 128),(R (R Z7839 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z606,Z5246,Z606,Z606⟩,⟨Z1450,(R Z6462 u88 88),Z1450,Z1450⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7330 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z932,Z5624,Z932,Z932⟩,⟨Z1850,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1850,Z1850⟩,⟨(R u49 Z2694 49),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4588,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1127,Z5958,Z1127,Z1127⟩,⟨Z2048,Z6961,Z2048,Z2048⟩,⟨Z2979,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z397,Z4942,Z397,Z397⟩,⟨Z1337,(R Z6274 u16 16),Z1337,Z1337⟩,⟨(R u107 Z2277 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3359⟩,⟨⟨(R u45 Z638 45),(R (R Z5292 u42 42) u106 106),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1558,(R Z6534 u30 30),Z1558,Z1558⟩,⟨(R u49 Z2500 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4020,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,(R Z5716 u93 93),Z997,Z997⟩,⟨Z1889,(R Z6819 u88 88),Z1889,Z1889⟩,⟨Z2759,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z292,(R (R Z4691 u42 42) u106 106),Z292,Z292⟩,⟨(R u87 Z1187 87),Z6018,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2080,Z6984,Z2080,Z2080⟩,⟨(R u45 Z3108 45),(R Z7739 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z483 u42 42),Z4990,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1355,Z6330,Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R Z7248 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3432⟩,⟨⟨Z752,(R Z5363 u93 93),Z752,Z752⟩,⟨(R u27 Z1585 27),(R Z6582 u30 30),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u49 Z2523 49),Z7412,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z825 u78 78),(R (R Z5437 u42 42) u106 106),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z6670 u64 64) u128 128),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨Z2575,Z7442,Z2575,Z2575⟩⟩,⟨⟨Z175,Z4340,Z175,Z175⟩,⟨Z1030,Z5767,Z1030,Z1030⟩,⟨Z1976,(R Z6885 u16 16),Z1976,Z1976⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7623,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u87 Z342 87),Z4833,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1225 u23 23) u56 56),Z6130,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7055 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3206 u128 128),(R Z7787 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z5209,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z6390,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z905,(R (R (R Z5602 u42 42) u93 93) u106 106),Z905,Z905⟩,⟨(R Z1782 u106 106),Z6721,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R Z2651 u56 56),(R (R Z7467 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z193,(R (R (R Z4531 u42 42) u93 93) u106 106),Z193,Z193⟩,⟨Z1095,(R (R Z5826 u42 42) u106 106),Z1095,Z1095⟩,⟨Z2000,(R Z6934 u88 88),Z2000,Z2000⟩,⟨(R u113 Z2921 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4889 u42 42) u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1310,Z6222,Z1310,Z1310⟩,⟨(R u107 Z2239 107),(R Z7175 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3318⟩,⟨⟨Z612,(R Z5261 u93 93),Z612,Z612⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z6490 u64 64) u88 88) u128 128),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R Z2482 u128 128),(R (R (R Z7334 u16 16) u30 30) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3553⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,⟨(R Z959 u23 23),Z5637,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1873,Z6788,Z1873,Z1873⟩,⟨(R u113 Z2718 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,Z4620,Z247,Z247⟩,⟨Z1131,Z5972,Z1131,Z1131⟩,⟨Z2053,Z6966,Z2053,Z2053⟩,⟨(R (R Z2996 u106 106) u124 124),Z7695,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z404 u88 88),Z4953,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1342,Z6294,Z1342,Z1342⟩,⟨(R u45 Z2306 45),Z7225,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3378⟩,⟨⟨(R u14 Z689 14),(R (R Z5302 u42 42) u106 106),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6554,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩⟩,⟨⟨⟨Z146,(R (R Z4028 u42 42) u106 106),Z146,Z146⟩,⟨Z1001,(R (R (R Z5732 u42 42) u93 93) u106 106),Z1001,Z1001⟩,⟨(R u109 Z1918 109),(R Z6824 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,Z7586,Z2770,Z2770⟩⟩,⟨⟨(R Z297 u78 78),(R Z4740 u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1191 87),(R Z6038 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2084,Z6993,Z2084,Z2084⟩,⟨(R u109 Z3137 109),Z7744,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z5011 u93 93),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u27 Z1361 27),Z6338,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2324 109),(R Z7259 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3451⟩,⟨⟨Z772,Z5374,Z772,Z772⟩,⟨(R u87 Z1606 87),(R Z6594 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2527 49),Z7419,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5458 u42 42) u93 93) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6686 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),Z7448,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z4440,Z179,Z179⟩,⟨(R Z1037 u88 88),(R (R Z5777 u42 42) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1984,(R Z6905 u88 88),Z1984,Z1984⟩,⟨(R u87 Z2833 87),(R (R Z7634 u30 30) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z348,(R (R (R Z4853 u42 42) u93 93) u106 106),Z348,Z348⟩,⟨(R u27 Z1255 27),Z6162,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u43 Z2223 43),(R Z7073 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3210 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z592,Z5221,Z592,Z592⟩,⟨(R u60 Z1426 60),(R Z6416 u30 30),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,Z5609,Z921,Z921⟩,⟨(R u107 Z1818 107),(R (R Z6730 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2666 120),(R (R Z7485 u64 64) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4562,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,(R (R Z5842 u42 42) u106 106),Z1101,Z1101⟩,⟨Z2018,Z6942,Z2018,Z2018⟩,⟨(R u113 Z2934 113),(R Z7663 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z381,Z4924,Z381,Z381⟩,⟨Z1317,(R (R Z6230 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u43 Z2247 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3323⟩,⟨⟨Z616,(R Z5267 u93 93),Z616,Z616⟩,⟨(R Z1465 u124 124),Z6502,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2486 u128 128),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,Z5645,Z989,Z989⟩,⟨Z1880,Z6796,Z1880,Z1880⟩,⟨(R u113 Z2726 113),(R Z7567 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4652 u42 42) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1141,(R Z5984 u88 88),Z1141,Z1141⟩,⟨Z2060,(R Z6972 u88 88),Z2060,Z2060⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4960 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1346,Z6308,Z1346,Z1346⟩,⟨(R u45 Z2311 45),(R Z7230 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3394⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z5341 u93 93),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1572,(R (R Z6566 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u113 Z2511 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩⟩,⟨⟨⟨Z158,(R (R Z4100 u42 42) u106 106),Z158,Z158⟩,⟨Z1005,(R (R (R Z5742 u42 42) u93 93) u106 106),Z1005,Z1005⟩,⟨Z1939,(R Z6849 u30 30),Z1939,Z1939⟩,⟨(R u120 Z2774 120),(R (R Z7596 u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z309,(R (R Z4778 u42 42) u106 106),Z309,Z309⟩,⟨(R (R u87 Z1195 87) u88 88),Z6062,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2088,(R Z7003 u30 30),Z2088,Z2088⟩,⟨(R Z3153 u93 93),(R (R Z7765 u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u43 Z519 43),Z5019,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1371 27),(R (R Z6348 u64 64) u128 128),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2328 109),Z7268,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3456⟩,⟨⟨Z776,Z5382,Z776,Z776⟩,⟨(R (R Z1621 u91 91) u93 93),Z6610,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2531 49),(R Z7424 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5475 u42 42) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1755 u42 42),Z6702,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2605 113),(R Z7453 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,(R (R Z4448 u42 42) u106 106),Z185,Z185⟩,⟨Z1042,Z5788,Z1042,Z1042⟩,⟨Z1988,(R (R Z6916 u64 64) u128 128),Z1988,Z1988⟩,⟨(R u120 Z2878 120),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z357,Z4859,Z357,Z357⟩,⟨Z1290,Z6178,Z1290,Z1290⟩,⟨(R u107 Z2228 107),(R (R Z7109 u30 30) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3252,(R (R Z7814 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z602,Z5240,Z602,Z602⟩,⟨Z1430,(R Z6454 u88 88),Z1430,Z1430⟩,⟨Z2435,(R (R Z7323 u16 16) u30 30),Z2435,Z2435⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5615,Z926,Z926⟩,⟨Z1833,(R Z6752 u88 88),Z1833,Z1833⟩,⟨(R Z2678 u124 124),Z7497,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4568 u42 42) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,Z5895,Z1108,Z1108⟩,⟨Z2043,(R Z6947 u88 88),Z2043,Z2043⟩,⟨(R u60 Z2947 60),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z388,Z4932,Z388,Z388⟩,⟨Z1327,(R Z6254 u16 16),Z1327,Z1327⟩,⟨(R u43 Z2251 43),Z7192,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3328⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5276,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1489 u30 30),Z6520,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2493 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,(R Z5710 u93 93),Z993,Z993⟩,⟨Z1885,Z6808,Z1885,Z1885⟩,⟨Z2754,(R Z7571 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z283,(R (R Z4676 u42 42) u106 106),Z283,Z283⟩,⟨(R Z1145 u88 88),Z5998,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2076,(R Z6977 u88 88),Z2076,Z2076⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z7732 u64 64) u128 128),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨Z459,Z4983,Z459,Z459⟩,⟨Z1351,Z6318,Z1351,Z1351⟩,⟨(R u109 Z2315 109),Z7238,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3415⟩,⟨⟨(R Z747 u16 16),Z5345,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1578 27),(R Z6572 u30 30),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2516 113),(R Z7402 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩⟩,⟨⟨⟨Z162,(R (R Z4229 u42 42) u106 106),Z162,Z162⟩,⟨Z1009,Z5754,Z1009,Z1009⟩,⟨Z1956,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1956,Z1956⟩,⟨Z2785,(R Z7600 u30 30),Z2785,Z2785⟩⟩,⟨⟨Z328,(R (R Z4793 u42 42) u106 106),Z328,Z328⟩,⟨(R (R u87 Z1199 87) u88 88),Z6070,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2092 120),Z7012,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3189,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z5042 u42 42) u106 106),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u27 Z1385 27) u59 59),Z6362,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7292 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3463⟩,⟨⟨Z811,Z5389,Z811,Z811⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6622,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7429 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z822,(R Z5432 u93 93),Z822,Z822⟩,⟨(R Z1672 u88 88),(R (R Z6649 u64 64) u128 128),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2556 113),(R Z7435 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z172,Z4284,Z172,Z172⟩,⟨Z1024,(R (R Z5762 u42 42) u106 106),Z1024,Z1024⟩,⟨Z1967,(R (R Z6877 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7614,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z335,(R Z4827 u93 93),Z335,Z335⟩,⟨(R Z1222 u23 23),Z6110,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2102,Z7032,Z2102,Z2102⟩,⟨Z3203,(R Z7783 u30 30),Z3203,Z3203⟩⟩,⟨⟨Z565,(R Z5197 u93 93),Z565,Z565⟩,⟨(R u60 (R u27 Z1417 27) 60),Z6382,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2358 109),(R Z7299 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,(R (R Z5498 u42 42) u106 106),Z894,Z894⟩,⟨(R Z1779 u106 106),Z6717,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2628,(R Z7459 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z190,Z4468,Z190,Z190⟩,⟨(R u87 Z1071 87),(R (R Z5806 u42 42) u106 106),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1993,(R Z6928 u16 16),Z1993,Z1993⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R (R Z7651 u64 64) u88 88) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z369,(R (R Z4877 u42 42) u106 106),Z369,Z369⟩,⟨(R (R Z1306 u91 91) u93 93),Z6206,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2234 107),(R Z7141 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3262 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z608,(R Z5258 u93 93),Z608,Z608⟩,⟨Z1451,(R Z6464 u88 88),Z1451,Z1451⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z933,(R (R Z5626 u42 42) u106 106),Z933,Z933⟩,⟨Z1853,Z6779,Z1853,Z1853⟩,⟨(R u49 Z2700 49),Z7526,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4592,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,Z5962,Z1128,Z1128⟩,⟨Z2049,(R Z6962 u30 30),Z2049,Z2049⟩,⟨Z2990,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z400 u88 88),Z4943,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1338,(R Z6278 u16 16),Z1338,Z1338⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7215 u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3372⟩,⟨⟨(R u109 Z657 109),Z5296,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1560,Z6538,Z1560,Z1560⟩,⟨(R u49 Z2502 49),(R Z7370 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4025 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,(R (R (R Z5719 u42 42) u93 93) u106 106),Z998,Z998⟩,⟨Z1890,(R (R Z6820 u30 30) u88 88),Z1890,Z1890⟩,⟨(R u120 Z2762 120),(R Z7579 u30 30),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4692 u42 42) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1188 87),Z6022,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u120 Z2081 120),Z6988,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u45 Z3115 45),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z488,(R Z5002 u93 93),Z488,Z488⟩,⟨Z1356,Z6332,Z1356,Z1356⟩,⟨(R u109 Z2321 109),Z7253,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3433⟩,⟨⟨Z753,(R (R (R Z5367 u42 42) u93 93) u106 106),Z753,Z753⟩,⟨Z1588,(R Z6586 u30 30),Z1588,Z1588⟩,⟨(R u49 Z2524 49),Z7413,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z826 u78 78),Z5438,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1677 u88 88) u128 128),Z6674,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u49 Z2576 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z176,(R (R Z4346 u42 42) u106 106),Z176,Z176⟩,⟨Z1031,(R (R Z5768 u42 42) u106 106),Z1031,Z1031⟩,⟨Z1979,(R (R Z6900 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u120 Z2821 120),Z7628,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4837,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z6134 u30 30),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7056 u16 16) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3207 u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z5211 u93 93),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1421 27),Z6394,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,(R Z5603 u93 93),Z906,Z906⟩,⟨(R u43 Z1789 43),(R Z6722 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2660 120),(R (R Z7473 u64 64) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4532 u42 42) u93 93) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z5827 u42 42) u106 106),Z1096,Z1096⟩,⟨Z2006,Z6936,Z2006,Z2006⟩,⟨(R u113 Z2924 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4892 u42 42) u106 106),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1311,Z6225,Z1311,Z1311⟩,⟨(R u107 Z2240 107),(R (R Z7176 u16 16) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3319⟩,⟨⟨Z613,(R (R (R Z5262 u42 42) u93 93) u106 106),Z613,Z613⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z6492 u64 64) u88 88) u128 128),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨Z2483,(R (R Z7335 u16 16) u88 88),Z2483,Z2483⟩,Z3555⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R u87 Z968 87),(R (R Z5638 u42 42) u106 106),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1875,Z6789,Z1875,Z1875⟩,⟨(R u113 Z2719 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4626 u42 42) u106 106),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1138,Z5974,Z1138,Z1138⟩,⟨Z2054,Z6967,Z2054,Z2054⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7696 u64 64) u128 128),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4955 u93 93),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1343,Z6296,Z1343,Z1343⟩,⟨(R u45 Z2307 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3382⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z5305,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R (R Z1569 u78 78) u93 93),Z6556,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩⟩,⟨⟨⟨Z149,Z4044,Z149,Z149⟩,⟨Z1002,(R Z5736 u93 93),Z1002,Z1002⟩,⟨(R u109 Z1924 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2771 120),(R (R Z7587 u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4745 u42 42) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1192 87),Z6044,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u120 Z2085 120),(R (R Z7000 u64 64) u128 128),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u109 Z3139 109),(R (R Z7747 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z5013,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u27 Z1362 27),Z6342,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2325 109),(R Z7260 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨Z773,(R (R Z5376 u42 42) u106 106),Z773,Z773⟩,⟨(R u87 Z1607 87),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2528 49),Z7421,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5459 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6690,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),Z7449,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z181,(R (R Z4445 u42 42) u106 106),Z181,Z181⟩,⟨(R Z1038 u88 88),(R (R Z5778 u42 42) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1985,Z6907,Z1985,Z1985⟩,⟨(R u120 Z2867 120),(R Z7635 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z353,(R Z4854 u93 93),Z353,Z353⟩,⟨(R u27 Z1266 27),(R (R Z6166 u64 64) u128 128),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z7081 u64 64) u128 128),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z3211,(R (R Z7802 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z593,(R Z5236 u93 93),Z593,Z593⟩,⟨Z1427,(R (R Z6446 u64 64) u128 128),Z1427,Z1427⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7320 u16 16) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,Z5610,Z922,Z922⟩,⟨(R u107 Z1819 107),(R Z6732 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u120 Z2667 120),(R (R Z7488 u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4565 u42 42) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1102,(R (R Z5855 u42 42) u106 106),Z1102,Z1102⟩,⟨Z2034,Z6944,Z2034,Z2034⟩,⟨(R u113 Z2937 113),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z383,(R Z4926 u93 93),Z383,Z383⟩,⟨Z1321,(R Z6234 u16 16),Z1321,Z1321⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7189,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3324⟩,⟨⟨Z617,Z5269,Z617,Z617⟩,⟨Z1477,Z6506,Z1477,Z1477⟩,⟨(R u49 Z2490 49),(R Z7343 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z990,Z5646,Z990,Z990⟩,⟨Z1882,Z6801,Z1882,Z1882⟩,⟨Z2731,(R Z7568 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z270,(R (R Z4673 u42 42) u106 106),Z270,Z270⟩,⟨(R Z1142 u88 88),Z5986,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2062,(R (R Z6973 u30 30) u88 88),Z2062,Z2062⟩,⟨(R u60 Z3067 60),Z7708,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4965,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z6310,Z1347,Z1347⟩,⟨(R u45 Z2312 45),(R Z7234 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3395⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z5342,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u27 Z1573 27),(R (R Z6568 u64 64) u128 128),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2512 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩⟩,⟨⟨⟨Z159,Z4204,Z159,Z159⟩,⟨Z1006,(R Z5745 u93 93),Z1006,Z1006⟩,⟨Z1943,(R Z6850 u30 30),Z1943,Z1943⟩,⟨(R u120 Z2775 120),(R Z7597 u30 30),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z321 u23 23),Z4786,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),Z6064,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u120 Z2089 120),(R Z7004 u30 30),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3158,(R (R Z7768 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5020,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1374 27),(R Z6354 u88 88),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2329,(R (R Z7271 u64 64) u128 128),Z2329,Z2329⟩,Z3458⟩,⟨⟨Z808,Z5383,Z808,Z808⟩,⟨Z1625,Z6614,Z1625,Z1625⟩,⟨(R u49 Z2532 49),(R (R Z7425 u30 30) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5482 u42 42) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1756 u42 42),(R (R Z6706 u64 64) u128 128),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2614 113),(R Z7454 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z186,Z4450,Z186,Z186⟩,⟨(R Z1063 u23 23),(R (R Z5790 u42 42) u106 106),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1989,(R Z6917 u16 16),Z1989,Z1989⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7643 u30 30) u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z359,Z4860,Z359,Z359⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z6186 u88 88),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2229 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3255,(R (R Z7817 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z603,(R (R Z5241 u42 42) u106 106),Z603,Z603⟩,⟨(R u60 Z1431 60),(R Z6456 u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2456 u64 64),(R Z7325 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5616,Z927,Z927⟩,⟨Z1837,(R Z6766 u16 16),Z1837,Z1837⟩,⟨Z2681,(R Z7502 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z4570,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1111,Z5899,Z1111,Z1111⟩,⟨Z2044,Z6954,Z2044,Z2044⟩,⟨(R u60 Z2957 60),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z390,Z4936,Z390,Z390⟩,⟨(R Z1330 u30 30),(R (R Z6258 u16 16) u30 30),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7193 u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3351⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5279 u42 42) u106 106),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1490 u30 30),Z6526,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2495 49),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z994,(R (R (R Z5711 u42 42) u93 93) u106 106),Z994,Z994⟩,⟨Z1886,(R Z6809 u30 30),Z1886,Z1886⟩,⟨(R Z2755 u56 56),(R Z7573 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z285,(R (R Z4686 u42 42) u106 106),Z285,Z285⟩,⟨(R Z1147 u88 88),Z6002,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2077,(R Z6978 u88 88),Z2077,Z2077⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z7733 u30 30),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u14 Z460 14),Z4984,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1352,Z6320,Z1352,Z1352⟩,⟨(R u109 Z2316 109),(R Z7239 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3417⟩,⟨⟨(R Z748 u16 16),(R (R Z5346 u42 42) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u27 Z1579 27),(R Z6573 u30 30),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2518 113),Z7406,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3637⟩⟩,⟨⟨⟨Z164,(R (R Z4231 u42 42) u106 106),Z164,Z164⟩,⟨Z1017,(R (R Z5755 u42 42) u106 106),Z1017,Z1017⟩,⟨Z1959,Z6859,Z1959,Z1959⟩,⟨Z2787,(R Z7601 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z329 87),Z4798,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1212,Z6072,Z1212,Z1212⟩,⟨Z2093,(R (R Z7015 u64 64) u128 128),Z2093,Z2093⟩,⟨Z3191,(R Z7776 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z5045 u42 42) u106 106),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1413,(R Z6366 u30 30),Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R Z7294 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨Z812,(R (R Z5391 u42 42) u106 106),Z812,Z812⟩,⟨Z1652,(R (R Z6625 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u113 Z2552 113),(R Z7430 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27370 ok27370)
