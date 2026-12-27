import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s36478 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 9002947954557074407474) (lf 57349)) (node (lf 105014166282391) (lf 9371810759746200797200) (lf 105014166282391) (lf 105014166282391)) (node (lf 8560262142083443769480) (lf 116009215295500) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9003074085041038983332) (lf 140749837549582) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79791760605869320014209028) (lf 3506553) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 9371900836136794882072) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388905489) (lf 116010422517808) (lf 44535388905489) (lf 44535388905489)) (node (lf 1648386740300103782) (lf 801730904363253796) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9731956875) (lf 138551552344092) (lf 9731956875) (lf 9731956875)) (node (lf 1369129474381414440) (lf 7527046288075924013086) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1630359) (lf 747672308155727880) (lf 1630359) (lf 1630359)) (node (lf 8523849851) (lf 828753601907441700) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237015) (lf 1135019269370642508) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 9298077842039919706156) (lf 106115691389089) (lf 106115691389089)) (node (lf 778319) (lf 6567779557548658819084) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 8560226090190170095654) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3408207) (lf 140751448506448) (lf 1335435)) (node (lf 123708011454609) (lf 864774695634042904) (lf 123708011454609) (lf 123708011454609)) (node (lf 59928820162573) (lf 116009483894820) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274569) (lf 828752501322055700) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736873683535806474) (lf 918826688060915740) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724066449) (lf 134154580066420) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248936169) (lf 801734202898137130) (lf 17248936169) (lf 17248936169))) (node (node (lf 44531361898509) (lf 1144001175226966046) (lf 44531361898509) (lf 44531361898509)) (node (lf 170428463464470) (lf 9298059819944828796958) (lf 170428463464470) (lf 170428463464470)) (node (lf 14564368537) (lf 7674647250169005228040) (lf 14564368537) (lf 14564368537)) (node (lf 1711436586065756268) (lf 855774093315014692) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10330573011789929414664) (lf 684626310076760080) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115943859833552900) (lf 9371846814931498893376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709622460577) (lf 7010528436916257636364) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490073) (lf 1098979475557613610) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9003074085033454960744) (lf 9463472261)) (node (lf 3020234789) (lf 7084306412609045069848) (lf 3020234789) (lf 3020234789)) (node (lf 130306960629957) (lf 17181597856) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 882786895388868628) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 954868679756480540) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 630578717843881992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 17181179952) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817679) (lf 927848737165393964) (lf 114909770817679) (lf 114909770817679)) (node (lf 2056371) (lf 7527046293573482151976) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 1153035862943596552) (lf 1810643) (lf 1810643)) (node (lf 1720444884832075870) (lf 1062950678135930916) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 119307817394313) (lf 927820693310242832) (lf 119307817394313) (lf 119307817394313)) (node (lf 6912860231) (lf 7822338331533634011208) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 7674647252368028483596) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 1062947375842476080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 1035920284480454790) (lf 9298023787849274884120) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929432590) (lf 140752454975524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788191944442740780) (lf 9002866873271107174420) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 95117487743109) (lf 1135014318682636312) (lf 95117487743109) (lf 95117487743109)) (node (lf 11476983951) (lf 1135020364117164060) (lf 11476983951) (lf 11476983951)) (node (lf 729159) (lf 765699906710355976) (lf 729159) (lf 729159)) (node (lf 139104664461525) (lf 1062957274937262148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7748434236364146507923) (lf 1008911876090232867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114341567) (lf 9372080988917983051816) (lf 17114341567) (lf 17114341567)) (node (lf 8389402717) (lf 1153002877862707212) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 1153055656032239652) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269907) (lf 7822176171160722800656) (lf 1269907) (lf 1269907)) (node (lf 57729796874309) (lf 9371900865823608832078) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 9003074034455920082956) (lf 7852630117) (lf 7852630117)) (node (lf 3309873) (lf 1062977062656868400) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3375433) (lf 9003074055346641010738) (lf 548875)) (node (lf 8191210140627843104910) (lf 8265060158517142978576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99740291179273090748661770) (lf 1004396184787566604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 765699907515662356) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 756691601501437980) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912858317001) (lf 17181597744) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718439) (lf 936838893184614436) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671497359) (lf 139651063988252) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1153012773199069192) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 1153012775078117412) (lf 8523833451) (lf 8523833451))) (node (node (lf 188423) (lf 1008919579315667022) (lf 188423) (lf 188423)) (node (lf 1153027620231119008) (lf 9371873825534146887724) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1827023) (lf 7674584201973245181964) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 101166478655530) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 1071986466035187820) (lf 7158066364012550996100)) (node (lf 1008911880453079184) (lf 954846689523630104) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 100344827939109294114947084) (lf 14966587440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 8707601874500905631764) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 107212047613968) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 1144006672784883740) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 17181696184) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 1044928582776586282) (lf 15906709713) (lf 15906709713))) (node (node (lf 26939175837705) (lf 864783498371137576) (lf 26939175837705) (lf 26939175837705)) (node (lf 105565532782744) (lf 9298077834343338311710) (lf 105565532782744) (lf 105565532782744)) (node (lf 778333) (lf 1044936277747367944) (lf 778333) (lf 778333)) (node (lf 17249050875) (lf 1062939679261065252) (lf 17249050875) (lf 17249050875))) (node (node (lf 84122774184073) (lf 7379382255796850196496) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377215173) (lf 9298077853035035983936) (lf 125908377215173) (lf 125908377215173)) (node (lf 8302034753247350751392) (lf 9002776796880513089548) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440925) (lf 7674728333653995716650) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 125905692598437) (lf 7379472332187444281368) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854109071898132676) (lf 1004396186398179364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 1098959680723877908) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 107212584484888) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532859376786243596) (lf 918844280247222300) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307415701) (lf 8707493781512778776584) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 1098976176351641650) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817673) (lf 1135001675037114412) (lf 114909770817673) (lf 114909770817673)) (node (lf 1581229) (lf 9297933724652820332584) (lf 1581229) (lf 1581229)) (node (lf 1827019) (lf 720654015100207116) (lf 1827019) (lf 1827019)) (node (lf 141304358953151) (lf 8707718976887310499876) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7969714099905612644488) (lf 1143993478645252112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13490512007) (lf 9371900862525073948744) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 936849886958714892) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 114361557975088) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 9298059816646293913624) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191291231262545068174) (lf 1044957720237375526) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639757) (lf 8560226080294565445652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918813498284261508) (lf 92369915805724) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040386703) (lf 1144030862041055260) (lf 16040386703) (lf 16040386703)) (node (lf 1777875) (lf 1044923083607834632) (lf 1777875) (lf 1777875)) (node (lf 134706416615636) (lf 1071971071261786192) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46731190542357) (lf 1135012670153392192) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564831) (lf 7822284272944942678060) (lf 1564831) (lf 1564831)) (node (lf 6241820701) (lf 87970325856268) (lf 6241820701) (lf 6241820701)) (node (lf 1157564759124213952) (lf 101166210220070) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1279072873654468628) (lf 7379472327789397770256) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527527676485877828) (lf 9371954912317672259668) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 87970460073998) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 140753326932016) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 936853188446388286) (lf 1204357)) (node (lf 106113677910169) (lf 9298113855443775946768) (lf 106113677910169) (lf 106113677910169)) (node (lf 15772278987) (lf 140752454778892) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 882793497827508244) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325701) (lf 3473789) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962468516) (lf 918821190502694940) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 123709085573321) (lf 1062965522482430002) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089199) (lf 1098968479770247204) (lf 2089199) (lf 2089199))) (node (node (lf 13892706443) (lf 918841536971112478) (lf 13892706443) (lf 13892706443)) (node (lf 3422855189) (lf 7600923336363444011038) (lf 3422855189) (lf 3422855189)) (node (lf 6510288969) (lf 801715503818473480) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 7010528450110397169700) (lf 2072827) (lf 2072827))) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 9298167914032467279916) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 1153011673955860492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 1062942977795948586) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 1153035866567475262) (lf 2483101701)) (node (lf 319523) (lf 6346391613663047041048) (lf 319523) (lf 319523)) (node (lf 114912724082829) (lf 14966784160) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638012073) (lf 8707610881700160389140) (lf 15638012073) (lf 15638012073))) (node (node (lf 10403029131) (lf 878296495001272336) (lf 10403029131) (lf 10403029131)) (node (lf 1925291) (lf 927836086473162780) (lf 1925291) (lf 1925291)) (node (lf 8265082710607389065360) (lf 140751447679056) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140753462198504) (lf 97867272699952) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10035389073414974177288) (lf 1144006675268616232) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105565532782744) (lf 8265096195010743402526) (lf 105565532782744) (lf 105565532782744)) (node (lf 680011) (lf 7674701293364533772296) (lf 680011) (lf 680011)) (node (lf 17249050869) (lf 7010564478907416199204) (lf 17249050869) (lf 17249050869))) (node (node (lf 101715094462601) (lf 9297843639466133225488) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377182341) (lf 9298086860234290741312) (lf 125908377182341) (lf 125908377182341)) (node (lf 843877) (lf 855760899175481356) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8707908131370195288106) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 8264916047727113371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854107422429315212) (lf 101166076289060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 7674647256766074994708) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 80999653353768227677749252) (lf 878307490654584856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 1144024264971190300) (lf 11611234445) (lf 11611234445)) (node (lf 134704470204565) (lf 7674485120582419595272) (lf 134704470204565) (lf 134704470204565)) (node (lf 958579) (lf 114361558630480) (lf 958579) (lf 958579))) (node (node (lf 936836693155233932) (lf 900825489529700416) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16913006764) (lf 8265006128515753967656) (lf 16913006764) (lf 16913006764)) (node (lf 1728667) (lf 720657313635139596) (lf 1728667) (lf 1728667)) (node (lf 9445881518900173848766) (lf 1153029267752779812) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7969822190145161560200) (lf 7379409277394614468624) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8486430125394151096454) (lf 9371873843126332932172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 1153025967607234572) (lf 1990819) (lf 1990819)) (node (lf 3195179) (lf 17181376560) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 9298077831044803428376) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 116010826154026) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 8707908119275567382548) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891648401540) (lf 109964249595932) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130853293572238) (lf 6346436652957855711262) (lf 130853293572238) (lf 130853293572238)) (node (lf 1777815) (lf 140748226887688) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 140753058922600) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235091) (lf 918844288233209928) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581121) (lf 7527172396562072010796) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 936836692819181580) (lf 15101305045) (lf 15101305045)) (node (lf 3252619) (lf 1098969576328527910) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 9297933711458680799248) (lf 1302559) (lf 1302559)) (node (lf 128106595147913) (lf 116009215262728) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 828752500919402510) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 936849889508851762) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1098986073566904388) (lf 1204359)) (node (lf 123708011454623) (lf 9372080975723843518480) (lf 123708011454623) (lf 123708011454623)) (node (lf 1679437) (lf 116008409235476) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 140748226986004) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 1134993975837704220) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 127555697705043) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718415) (lf 101166211137574) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 169332575715364) (lf 9371810767442782191646) (lf 169332575715364) (lf 169332575715364)) (node (lf 5973286937) (lf 1062924286098276360) (lf 5973286937) (lf 5973286937)) (node (lf 2056435) (lf 9002776810074652622884) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 1144037461594194016) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 7600959383852160712768) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 1153012773467504652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375385) (lf 7674647268860702900266) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 9003074065242245660740) (lf 4630618117)) (node (lf 1368227) (lf 8264852997332330070040) (lf 1368227) (lf 1368227)) (node (lf 114912724033677) (lf 129756533358700) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 8707628896098669903892) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 918841536031588368) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 1144008871808172060) (lf 59926672416811) (lf 59926672416811)) (node (lf 1990867) (lf 140753864745076) (lf 1990867) (lf 1990867)) (node (lf 140753327947984) (lf 127554087092272) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 88520417992845) (lf 878307491996762156) (lf 88520417992845) (lf 88520417992845)) (node (lf 1564827) (lf 9371954882630858309662) (lf 1564827) (lf 1564827)) (node (lf 614427) (lf 8560226073697495678984) (lf 614427) (lf 614427)) (node (lf 16980549853) (lf 855785095276511268) (lf 16980549853) (lf 16980549853))) (node (node (lf 101715094446217) (lf 774698303697944592) (lf 101715094446217) (lf 101715094446217)) (node (lf 8412670170696942895236) (lf 9371900858127027437632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 1062926485121531916) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 101167015542832) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 7527136356769936703512) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028331806735) (lf 1062965521542905892) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590572) (lf 936849887495585812) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 81000834017453136398098436) (lf 954870333587488792) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906218149) (lf 1135019264605519900) (lf 15906218149) (lf 15906218149)) (node (lf 9002984002601856041108) (lf 7674512142180183867400) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958565) (lf 134152767930484) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 927847087293972544) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956063) (lf 7822338313941447966760) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 828743704692031500) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002305) (lf 1153035864822644772) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1946378251) (lf 9297870661063897497616) (lf 1946378251) (lf 1946378251)) (node (lf 40136939708425) (lf 9298167931624653324364) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 8707800028486463782924) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 1098986069003108400) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926016521) (lf 3408249) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331913224) (lf 9298086838244058185752) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 53331750412361) (lf 1062965521945559082) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 1153055654958497812) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789811215) (lf 116561319460892) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941055115281) (lf 9297915704756752678942) (lf 26941055115281) (lf 26941055115281)) (node (lf 1827015) (lf 7231862342004387381256) (lf 1827015) (lf 1827015)) (node (lf 25233883224) (lf 140753864228980) (lf 25233883224) (lf 25233883224))) (node (node (lf 116558434312338) (lf 1144024269602144328) (lf 116558434312338) (lf 116558434312338)) (node (lf 21475369008) (lf 9371846803936382615596) (lf 21475369008) (lf 21475369008)) (node (lf 16980353237) (lf 140748226920460) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777367054) (lf 7600923328666862616592) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769540) (lf 122604673695752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 140747018207246) (lf 15906676901) (lf 15906676901)) (node (lf 3506497) (lf 9002866889763781591090) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 1153035865762168882) (lf 90117)) (node (lf 105014166282383) (lf 7822320286348798918672) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262142083443753096) (lf 950349690724188172) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 9002947934765865107470) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432583) (lf 3539321) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160359) (lf 9298167903037351002136) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750395921) (lf 14966784048) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 101166076919844) (lf 17114718443) (lf 17114718443))) (node (node (lf 87420906365063) (lf 139646432731164) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227708629008) (lf 7600833264370896437278) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 2023575) (lf 828753600028393480) (lf 2023575) (lf 2023575)) (node (lf 8389615731) (lf 7674593222366639472676) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080579607) (lf 1144026466477916236) (lf 2080579607) (lf 2080579607)) (node (lf 12953526433) (lf 9371864818334892130348) (lf 12953526433) (lf 12953526433)) (node (lf 1040479) (lf 828752500785184780) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 9003074048749571244070) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3440975) (lf 1062977067757174888) (lf 1597579)) (node (lf 864779649745617040) (lf 900803493189877784) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 59928551661581) (lf 122606553661476) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047258185) (lf 7010501419716539875348) (lf 7047258185) (lf 7047258185))) (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342130965958639626) (lf 954855485616750620) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15101206733) (lf 134155385372788) (lf 15101206733) (lf 15101206733)) (node (lf 16040927441) (lf 101166479573034) (lf 16040927441) (lf 16040927441))) (node (node (lf 26939175854089) (lf 1144021518340046878) (lf 26939175854089) (lf 26939175854089)) (node (lf 170427658059798) (lf 9371846796239801221150) (lf 170427658059798) (lf 170427658059798)) (node (lf 15101272265) (lf 8707664918298619166728) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756252) (lf 882795691481890852) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1261056275853262856) (lf 5829855753602429288464) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 117111747322053) (lf 7600977398250670227520) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441441) (lf 7231889365801174908940) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522841) (lf 140749837778986) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 1153051262549065832) (lf 10000343173)) (node (lf 3020201989) (lf 7822176175558769311768) (lf 3020201989) (lf 3020201989)) (node (lf 121509793800333) (lf 17181696160) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 936830091722620948) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 1144003925214478352) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 1008911876090232860) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762089264516544363790356) (lf 828739306377019400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 101167016443954) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 954870334929666092) (lf 88520417976457) (lf 88520417976457)) (node (lf 1400987) (lf 7600833269868454576168) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 9003074032256896827400) (lf 1810635) (lf 1810635)) (node (lf 1720444884831944766) (lf 1071957877390688292) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 119309428072601) (lf 954842291477118992) (lf 119309428072601) (lf 119309428072601)) (node (lf 5302181895) (lf 9298077857433082495048) (lf 5302181895) (lf 5302181895)) (node (lf 1925351) (lf 8707664920497642422284) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 1098976173398310960) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 9371810764144247308312) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 950352991003951142) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484331) (lf 1153025968144105492) (lf 16980484331) (lf 16980484331))) (node (node (lf 112709673787525) (lf 1144021517937393688) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419495) (lf 1144027563506122780) (lf 16040419495) (lf 16040419495)) (node (lf 729111) (lf 87970057420808) (lf 729111) (lf 729111)) (node (lf 1135041812513980628) (lf 1098986071956291652) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 1008911880586788928) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 7379562415175108132908) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 738678309214519308) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 765703199339659302) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269899) (lf 8264898028930557345808) (lf 1269899) (lf 1269899)) (node (lf 44535120437257) (lf 9371954909019137376334) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 1153051256375050252) (lf 7315693637) (lf 7315693637)) (node (lf 3391797) (lf 1099005860212703280) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 1153051258925187122) (lf 77978150488493595035746308)) (node (lf 8191210140627843072142) (lf 9298077826646756917264) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893214411) (lf 122604942131212) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 87970862727188) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 774706000279355420) (lf 128104447385737) (lf 128104447385737)) (node (lf 123709085573325) (lf 17181696048) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911055) (lf 1044925284241702948) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124972175) (lf 864780749256523806) (lf 113810124972175) (lf 113810124972175)) (node (lf 942131) (lf 9371720695450234617886) (lf 942131) (lf 942131)) (node (lf 5973385289) (lf 765686706665242632) (lf 5973385289) (lf 5973385289)) (node (lf 17114833147) (lf 765702099828031524) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893331) (lf 1135020368882270286) (lf 10268893331) (lf 10268893331)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 8707601870102859120652) (lf 2089183) (lf 2089183)) (node (lf 3326221) (lf 855777391849898026) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1099008063799459948) (lf 1089541)) (node (lf 8265006124671624741008) (lf 1008889885857382424) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 100344827939107644646129676) (lf 116010423418930) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 9002749779680795328532) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 878288798419763216) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 864785690750451740) (lf 11611234443) (lf 11611234443)) (node (lf 123709085524113) (lf 140752455188542) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248919761) (lf 1062942981286101034) (lf 17248919761) (lf 17248919761))) (node (node (lf 44531361882121) (lf 900827139132686376) (lf 44531361882121) (lf 44531361882121)) (node (lf 12886417576) (lf 9371864810638310735902) (lf 12886417576) (lf 12886417576)) (node (lf 761931) (lf 1062950676256882696) (lf 761931) (lf 761931)) (node (lf 16980599029) (lf 1098968476816900132) (lf 16980599029) (lf 16980599029))) (node (node (lf 101715094462613) (lf 7526956208386795044880) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111478853765) (lf 9371864829330008408128) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191840) (lf 1153014972490792972) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473693) (lf 8707746001783609655338) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 125905424130181) (lf 7527046284777389129752) (lf 125905424130181) (lf 125905424130181)) (node (lf 8117504253868195217548) (lf 116009482977316) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 140747420860436) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 878288798956634136) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234469) (lf 954873077803057180) (lf 11611234469) (lf 11611234469)) (node (lf 134704738771093) (lf 1152998479547695112) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 140749435043890) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 1135001672419401772) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2072769) (lf 9371720700947792756776) (lf 2072769) (lf 2072769)) (node (lf 1826971) (lf 639588116121894924) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 9002866882067200196644) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7969822190145161576596) (lf 6198817656675055681552) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15503843527) (lf 9371954905720602493000) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 1062950676525318156) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 127555697705008) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 9371846792941266337816) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297806) (lf 116009885630506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484325) (lf 8707800032884510294036) (lf 16980484325) (lf 16980484325))) (node (node (lf 7527046280383705464964) (lf 107213926793244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583311) (lf 1135030259721961500) (lf 16040583311) (lf 16040583311)) (node (lf 1827033) (lf 1062937482117349384) (lf 1827033) (lf 1827033)) (node (lf 1135041812513980628) (lf 1098992669026058320) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5704458261) (lf 1135014321366990912) (lf 5704458261) (lf 5704458261)) (node (lf 2089151) (lf 8265006130714777223212) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 801728703997820940) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 936839987327270950) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873654468620) (lf 7527046280379342618640) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135164195684672269221896) (lf 9372081013107238862932) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 936836692953399310) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 140753863868464) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1098982775032021054) (lf 1335429)) (node (lf 123705863954585) (lf 9371900831738748370960) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893197963) (lf 116009215361044) (lf 13893197963) (lf 13893197963)) (node (lf 16577847527) (lf 1062937482922655764) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044928033423917192) (lf 927828389891653660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448521) (lf 140751649783858) (lf 14027448521) (lf 14027448521)) (node (lf 1958095) (lf 140748495519780) (lf 1958095) (lf 1958095))) (node (node (lf 10671480967) (lf 927848736225869854) (lf 10671480967) (lf 10671480967)) (node (lf 7852154917) (lf 7822284265248361283614) (lf 7852154917) (lf 7852154917)) (node (lf 794713) (lf 101164196954120) (lf 794713) (lf 794713)) (node (lf 17114816755) (lf 7231889378995314442276) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546503) (lf 1144030866671910996) (lf 10671546503) (lf 10671546503)) (node (lf 1630403) (lf 9371954890327439704108) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 6272640659568023879692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408145) (lf 1098971775351783466) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 1153051259730493502) (lf 4630585349)) (node (lf 352291) (lf 7084261376612771282968) (lf 352291) (lf 352291)) (node (lf 130305886871749) (lf 116011631378500) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 765693303735009300) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 864780748316999696) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 954857684640038940) (lf 1417261) (lf 1417261)) (node (lf 696403) (lf 1099008065611399276) (lf 696403) (lf 696403)) (node (lf 130857723298000) (lf 12349341744) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10035389090457605750796) (lf 864785690750451747) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105565532782744) (lf 9298113863140357341214) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007699) (lf 1153025967338799112) (lf 1007699) (lf 1007699)) (node (lf 17249050861) (lf 7674647265562168016932) (lf 17249050861) (lf 17249050861))) (node (node (lf 88520954912905) (lf 9371630615761105649680) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670172896167502018) (lf 9371873836529263165504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876645) (lf 882782497342357516) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 9003074050948594499626) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 1026913085091496068) (lf 9297933715856727310360) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898083468) (lf 116010826104868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478765) (lf 8707664924895688933396) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81000834017446539126980612) (lf 900827138058944536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906218155) (lf 927853678659469340) (lf 15906218155) (lf 15906218155)) (node (lf 9003002018649834406084) (lf 1152999579059339272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566549) (lf 127555698163816) (lf 8389566549) (lf 8389566549))) (node (node (lf 936836693155233928) (lf 900827140743299136) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 6051198665889813790732) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 8560226089090658467876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 7526983229984559317008) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 8265096220299510841420) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 7674728317161321299980) (lf 1597603) (lf 1597603)) (node (lf 3244331) (lf 1062953972912341040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 9371864807339775852568) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523156041) (lf 950367284923760682) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484269) (lf 1153049057888632852) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 112163272884252) (lf 1171471) (lf 1171471)) (node (lf 130854635782286) (lf 7084306415907579953182) (lf 130854635782286) (lf 130854635782286)) (node (lf 1728711) (lf 6125057697579801018376) (lf 1728711) (lf 1728711)) (node (lf 139654554599654) (lf 1099008062188847212) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 117108257235077) (lf 927851487487967304) (lf 117108257235077) (lf 117108257235077)) (node (lf 21475369022) (lf 7822320301741961707564) (lf 21475369022) (lf 21475369022)) (node (lf 15101305037) (lf 1044923083876270092) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 140748628820006) (lf 3293443) (lf 3293443))) (node (node (lf 10551960965571011592206) (lf 9371720687753653223440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035269) (lf 1004392885984198664) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 1153011674090078222) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 1062950679075455026) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 140750643200068) (lf 1335431)) (node (lf 106113677861009) (lf 711652306021744664) (lf 106113677861009) (lf 106113677861009)) (node (lf 59928551710789) (lf 1062965520469164052) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 6125057704176870785044) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342096881098178570) (lf 1144001175226662940) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 14027448465) (lf 127558315606120) (lf 14027448465) (lf 14027448465)) (node (lf 16040960233) (lf 1062940782262845478) (lf 16040960233) (lf 16040960233))) (node (node (lf 1187857) (lf 1135014319085289502) (lf 1187857) (lf 1187857)) (node (lf 169332575715348) (lf 7600959365160463040542) (lf 169332575715348) (lf 169332575715348)) (node (lf 729113) (lf 1098953083654111240) (lf 729113) (lf 729113)) (node (lf 2056427) (lf 1153014974101405732) (lf 2056427) (lf 2056427))) (node (node (lf 1261021641035644936) (lf 1144037463741677664) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 42336097181701) (lf 7822320312737077985344) (lf 42336097181701) (lf 42336097181701)) (node (lf 141302345474257) (lf 765688905688498188) (lf 141302345474257) (lf 141302345474257)) (node (lf 3408153) (lf 8707664936990316838954) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 1153051260133146692) (lf 2483200005)) (node (lf 1400995) (lf 9297870665461944008728) (lf 1400995) (lf 1400995)) (node (lf 130306960662733) (lf 129757338665068) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960491) (lf 1153014973027663892) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 927848735286345744) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 900825483422728220) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 5239505895649074839560) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 129753110380592) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 918828887084204067) (lf 114908697059469) (lf 114908697059469)) (node (lf 2056383) (lf 9372080983420424912926) (lf 2056383) (lf 2056383)) (node (lf 1007643) (lf 8707800026287440527368) (lf 1007643) (lf 1007643)) (node (lf 16980484317) (lf 882806693040783396) (lf 16980484317) (lf 16980484317))) (node (node (lf 119307280490633) (lf 864770297587531792) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412670172895966150788) (lf 9298167925027583557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 1098955282677366796) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 882803388063301680) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 11342766215) (lf 7600923333064909127704) (lf 11342766215) (lf 11342766215)) (node (lf 100949364644900102929465414) (lf 1062972118612672548) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429720636300764741676) (lf 1062950677062189076) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743115) (lf 1008913529116033048) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 1144026463994478620) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 8707529810309797806088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958549) (lf 17181376672) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 927848738507571264) (lf 12013707411) (lf 12013707411)) (node (lf 8523341855) (lf 9371864816135868874792) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 7231790286609372577804) (lf 1810525) (lf 1810525)) (node (lf 17249067233) (lf 1153049058962374692) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671579283) (lf 9371657637358869921808) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874311) (lf 9371954907919625748556) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 1153035863212032012) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 140750642249776) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 9371873814539030609944) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523123217) (lf 1098994318964588586) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298226494919463764140) (lf 747687708834709540) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961376916589078724614) (lf 123156241842204) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416605713) (lf 9371702681051725103134) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023647) (lf 7674584199774221926408) (lf 2023647) (lf 2023647)) (node (lf 206715971502168) (lf 6272640672762163413028) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 954846693886673028) (lf 927853686511222860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953575609) (lf 7600977387255553949740) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 6125057699778824273932) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 1044936279760633894) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572064459407374) (lf 7822284257551779889168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7969930299079227113608) (lf 855758701561626632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 1153019370671587342) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 1153025970157371442) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 8707908135768241799218) (lf 90119)) (node (lf 8191075032088930599054) (lf 8265042144118633463824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 1004392886252634124) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1153055654555844622) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454791) (lf 3187075) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 9371954879332323426328) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750363153) (lf 127558314950704) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943823) (lf 855774099891798052) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 139648916504604) (lf 9731956871) (lf 9731956871)) (node (lf 1369129474381414416) (lf 7822194193255813709854) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 9076798002143725928598) (lf 7674593206973476683784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615723) (lf 8560036937906308562980) (lf 8389615723) (lf 8389615723))) (node (node (lf 204823) (lf 1144026468625399884) (lf 204823) (lf 204823)) (node (lf 17248559289) (lf 8265069181109560524844) (lf 17248559289) (lf 17248559289)) (node (lf 778271) (lf 7010501415318493364236) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 1153051258119880742) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3457359) (lf 1099005864776204392) (lf 1335443)) (node (lf 1008894837821472912) (lf 918817891967795224) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114947140) (lf 116009618112550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047028777) (lf 7231862348601457147924) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454317793767399558) (lf 139651063988259) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417387) (lf 1008898681950502940) (lf 1417387) (lf 1417387)) (node (lf 123709085556881) (lf 17181376595) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248936145) (lf 882798996190953514) (lf 17248936145) (lf 17248936145))) (node (node (lf 44531361898505) (lf 774711505823563816) (lf 44531361898505) (lf 44531361898505)) (node (lf 170428463366166) (lf 7822338308443889827870) (lf 170428463366166) (lf 170428463366166)) (node (lf 15101272217) (lf 1153019370268934152) (lf 15101272217) (lf 15101272217)) (node (lf 1711436586065690716) (lf 936838887815643172) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1261056275853246472) (lf 6346364587667236257808) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 125907840344261) (lf 7822338327135587500096) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345375905) (lf 8560054939110678544396) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375389) (lf 8707718980185845383210) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 1153055660864077932) (lf 11074084997)) (node (lf 6778363941) (lf 9297915701458217795608) (lf 6778363941) (lf 6778363941)) (node (lf 130305886822541) (lf 1004393987374891044) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 1044916484390125588) (lf 16846282987) (lf 16846282987))) (node (node (lf 15944059559947) (lf 1144021517400522768) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416781) (lf 1135012667535654940) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632852) (lf 7231754255613330292744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 936846589766008882) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697043081) (lf 1008913530458210348) (lf 114908697043081) (lf 114908697043081)) (node (lf 2056363) (lf 7822194198753371848744) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1153051256106614792) (lf 2056413) (lf 2056413)) (node (lf 1720444884026638398) (lf 1098979475154960420) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 119309428007049) (lf 1008885487810871312) (lf 119309428007049) (lf 119309428007049)) (node (lf 13893181639) (lf 9371864833728054919240) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 1153019370537369612) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 140749434142768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 7822320290746845429784) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532684431) (lf 122606686961702) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726093) (lf 8707745989688981749780) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 89620801110044) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419471) (lf 1008922871206674460) (lf 16040419471) (lf 16040419471)) (node (lf 581655) (lf 101165808287752) (lf 581655) (lf 581655)) (node (lf 138554908754148) (lf 140750643003460) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946329107) (lf 1008911876090257472) (lf 1946329107) (lf 1946329107)) (node (lf 17114341567) (lf 7527136367765052981292) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 747685508469276684) (lf 6241820749) (lf 6241820749)) (node (lf 141304224555201) (lf 8707628905994274553894) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1279038238836817932) (lf 9371702673355143708688) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259970569) (lf 9372081009808703979598) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1153055654421626892) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 140753058463792) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1153052358436831282) (lf 1106053)) (node (lf 8191210140077751713934) (lf 9371864802941729341456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15772262603) (lf 936825693877698572) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 801728704534691860) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 3416479) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160329) (lf 864777994168942620) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027448525) (lf 116010826219570) (lf 14027448525) (lf 14027448525)) (node (lf 1958119) (lf 1062939682751217700) (lf 1958119) (lf 1958119))) (node (node (lf 13892722831) (lf 878307491057238046) (lf 13892722831) (lf 13892722831)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 729173) (lf 7674611221371986198536) (lf 729173) (lf 729173)) (node (lf 16980599027) (lf 6567806592340562624548) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671562903) (lf 1144027568137027662) (lf 10671562903) (lf 10671562903)) (node (lf 565315) (lf 9298113870836938735660) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 8781388846397831544844) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 882798990016774186) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3375445) (lf 140753327554668) (lf 872488965)) (node (lf 1008911880453030032) (lf 1134990677302804504) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114912724082885) (lf 14161477792) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 1153011674492731412) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885804043) (lf 878294295977984016) (lf 2885804043) (lf 2885804043)) (node (lf 15772000427) (lf 900814488306286620) (lf 15772000427) (lf 15772000427)) (node (lf 14027399313) (lf 140751649931332) (lf 14027399313) (lf 14027399313)) (node (lf 17248886993) (lf 1098971778305130538) (lf 17248886993) (lf 17248886993))) (node (node (lf 44533509398541) (lf 1008898686447255592) (lf 44533509398541) (lf 44533509398541)) (node (lf 12886417560) (lf 8265069173412979130398) (lf 12886417560) (lf 12886417560)) (node (lf 1007709) (lf 1098979473275912200) (lf 1007709) (lf 1007709)) (node (lf 16980599021) (lf 140748494602276) (lf 16980599021) (lf 16980599021))) (node (node (lf 88520954929289) (lf 7822104113566684741648) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377247941) (lf 7822347334334842257472) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 801717702841729036) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490077) (lf 1153029268155433002) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 774711505958748292) (lf 7600833261072361553944) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707800064226900869260) (lf 122606552743972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 828760197903564820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 878294296514854936) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 1008916274136809500) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 720654014831771656) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566579) (lf 104465953980478) (lf 8389566579) (lf 8389566579))) (node (node (lf 7674566190327676371080) (lf 1135014320024813612) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2072749) (lf 7379562412976084877352) (lf 2072749) (lf 2072749)) (node (lf 1728715) (lf 7674485122781442850828) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 1153025969217847332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7969822186296669536392) (lf 6346391609265000529936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13893165191) (lf 7822347340931912024140) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 1098979473544347660) (lf 1925315) (lf 1925315)) (node (lf 3457321) (lf 129754720993328) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 7822338305145354944536) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125265038) (lf 122606955397162) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 9002947938064399990804) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401546) (lf 105564055535644) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 104465014505614) (lf 1144037459110920220) (lf 104465014505614) (lf 104465014505614)) (node (lf 1777863) (lf 1071944681372106760) (lf 1777863) (lf 1777863)) (node (lf 138554908639444) (lf 140751448309840) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1946329093) (lf 1144019869408149568) (lf 1946329093) (lf 1946329093)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 101165808320524) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1044926379994775590) (lf 3219847) (lf 3219847))) (node (node (lf 10478164980977407000588) (lf 7822194185559232315408) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527523827993837576) (lf 9372081019704308629600) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709733) (lf 1098966279539032078) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 855785096216035378) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 140750240546878) (lf 1597573)) (node (lf 106113677910161) (lf 9298167898639304491024) (lf 106113677910161) (lf 106113677910161)) (node (lf 15772246155) (lf 950349691261059092) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 1071944682177413140) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962468488) (lf 954849988058529820) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858284177) (lf 140752455090226) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718443) (lf 765703206855852070) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892706439) (lf 954870333990141982) (lf 13892706439) (lf 13892706439)) (node (lf 7852154901) (lf 8265006123018195828766) (lf 7852154901) (lf 7852154901)) (node (lf 6510288921) (lf 936823494652854280) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 7674611236765148987428) (lf 17114816747) (lf 17114816747))) (node (node (lf 711652314142883974) (lf 1135030262339436640) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1663171) (lf 9372080991117006307372) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 747674507178983436) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457297) (lf 140748897255466) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1153055657777070142) (lf 1409392645)) (node (lf 417827) (lf 7526983234382605828120) (lf 417827) (lf 417827)) (node (lf 112713566560397) (lf 122608701145156) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 828755799856988180) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 878307490117713936) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 1008900880973791260) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 140753327874156) (lf 1745107) (lf 1745107)) (node (lf 140753462198480) (lf 107762877497392) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10035389090457605734408) (lf 864785697394393132) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1564851) (lf 9371900839435329765406) (lf 1564851) (lf 1564851)) (node (lf 679963) (lf 7674728314962298044424) (lf 679963) (lf 679963)) (node (lf 17249050845) (lf 8707664933691781955620) (lf 17249050845) (lf 17249050845))) (node (node (lf 101715631349909) (lf 711647907975233552) (lf 101715631349909) (lf 101715631349909)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 936825693676109836) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 1153051258388316202) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 9371720692151699734552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 122607895871524) (lf 1695823) (lf 1695823)) (node (lf 68726792429645) (lf 1153019371074240532) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 81000834017453136398098442) (lf 918841536568459288) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125901) (lf 954875276826345500) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117540287063797563540) (lf 666607514862911496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1024117) (lf 129754721419372) (lf 1024117) (lf 1024117))) (node (node (lf 936836693155217544) (lf 918839888039215168) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362592287) (lf 7822320299542938452008) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 6272559594774731063308) (lf 1663131) (lf 1663131)) (node (lf 17249067261) (lf 8707800041680603316260) (lf 17249067261) (lf 17249067261))) (node (node (lf 2080612379) (lf 7822131135164449013776) (lf 2080612379) (lf 2080612379)) (node (lf 44535120453701) (lf 9298113888429124780108) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 8707745985290935238668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309867) (lf 140750239547440) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 7822347312344609701912) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412365) (lf 950373881993625642) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 9003074038853966594068) (lf 15906480301) (lf 15906480301))) (node (node (lf 43431850270731) (lf 113262784528412) (lf 43431850270731) (lf 43431850270731)) (node (lf 130854635749518) (lf 7527028273677414498334) (lf 130854635749518) (lf 130854635749518)) (node (lf 2023635) (lf 738665108900970504) (lf 2023635) (lf 2023635)) (node (lf 206715971502168) (lf 140753327358060) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 83572884127876) (lf 954873085252239432) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926223028272) (lf 8265042159511796252716) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980386013) (lf 1062937482385784844) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 828760199111524390) (lf 3318163) (lf 3318163))) (node (node (lf 10551960982613777399830) (lf 7379562399781945344016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912455598217) (lf 1004393985495842824) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 1153014972625010702) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 1098979476094484530) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 1044949475108126800) (lf 1597575)) (node (lf 123705863905425) (lf 756688302966538264) (lf 123705863905425) (lf 123705863905425)) (node (lf 59928820162629) (lf 140751649538068) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 6272631656766815633428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342130966025822242) (lf 774711497837576220) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 123709085556937) (lf 129756533555308) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248936173) (lf 140748629737510) (lf 17248936173) (lf 17248936173))) (node (node (lf 9346855575561) (lf 1144001175226703902) (lf 9346855575561) (lf 9346855575561)) (node (lf 169332575600660) (lf 7822320294045380313118) (lf 169332575600660) (lf 169332575600660)) (node (lf 15101272277) (lf 140746615554056) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 801730896981262372) (lf 2072701) (lf 2072701))) (node (node (lf 10330573011789929414664) (lf 1144052854756982908) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474209) (lf 6567806579146423091212) (lf 141302345474209) (lf 141302345474209)) (node (lf 3424537) (lf 1153019372550635562) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 1153051260938453072) (lf 4630683653)) (node (lf 1466531) (lf 9371657641756916432920) (lf 1466531) (lf 1466531)) (node (lf 121510062301325) (lf 134151156957267) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 801722100888240148) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 1008895936393117712) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 918839882200645660) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 720652915320127496) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 130852622024752) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417992841) (lf 918828887084392492) (lf 88520417992841) (lf 88520417992841)) (node (lf 1466539) (lf 7084324435803647606824) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 8781587002582412951560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131228) (lf 936849888569327652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007061) (lf 900799095143366672) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630279) (lf 9371954901322555981888) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 140746883989516) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 936846584397054000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (node (lf 15503532199) (lf 7822284261949826400280) (lf 15503532199) (lf 15503532199)) (node (lf 100948774286038799349235726) (lf 1098994318561935396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845393964) (lf 1098979474081218580) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 112709673787531) (lf 1134990677302861848) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218125) (lf 954876376337989660) (lf 15906218125) (lf 15906218125)) (node (lf 729171) (lf 1153002877594271752) (lf 729171) (lf 729171)) (node (lf 8389566549) (lf 140750240350270) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 954868685058244672) (lf 12013723795) (lf 12013723795)) (node (lf 1581247) (lf 9298167911833444024360) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 7674512144379207122956) (lf 6510321749) (lf 6510321749)) (node (lf 17249067201) (lf 9003074047650059616292) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671579275) (lf 6346436645261274316816) (lf 10671579275) (lf 10671579275)) (node (lf 44535120453641) (lf 9372081008709192351820) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 8707908114877520871436) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 1044949469739221040) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412305) (lf 140751649718314) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 765702107344224292) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 123158389325852) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 7084324430306089467934) (lf 35737416572945) (lf 35737416572945)) (node (lf 1826967) (lf 8560027915313891016712) (lf 1826967) (lf 1826967)) (node (lf 25233784920) (lf 747687701318516772) (lf 25233784920) (lf 25233784920))) (node (node (lf 116558232961156) (lf 954875284275494988) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575585) (lf 7822338316140471222316) (lf 12953575585) (lf 12953575585)) (node (lf 1135030266232471756) (lf 6272631652368769122316) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211529) (lf 1098979475289178150) (lf 3211529) (lf 3211529))) (node (node (lf 88521357615247) (lf 8265006115321614434320) (lf 88521357615247) (lf 88521357615247)) (node (lf 8560226109437932765320) (lf 950373879711924232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 936849887092932622) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 8707746006181656166450) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 1153049059901898802) (lf 548871)) (node (lf 8191210140627843104918) (lf 7822338300747308433424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302231115) (lf 950352989259120652) (lf 5302231115) (lf 5302231115)) (node (lf 7449927751) (lf 738678309751390228) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168319113) (lf 9372080980121890029592) (lf 101716168319113) (lf 101716168319113)) (node (lf 12396576851988690042896) (lf 134154579509296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958123) (lf 882795697656070180) (lf 1958123) (lf 1958123))) (node (node (lf 113809185431687) (lf 139646432993308) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369129474381381648) (lf 8264916051025648255006) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777753) (lf 8560036922513145774088) (lf 1777753) (lf 1777753)) (node (lf 8523833459) (lf 9002758795676143108132) (lf 8523833459) (lf 8523833459))) (node (node (lf 253975) (lf 954876383787122766) (lf 253975) (lf 253975)) (node (lf 17248559265) (lf 9298086849239174463532) (lf 17248559265) (lf 17248559265)) (node (lf 1843423) (lf 7231862344203410636812) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 801734195516145706) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3539279) (lf 140753059119208) (lf 1597587)) (node (lf 1008911880453079192) (lf 927825091356753944) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 100344237589254090412032012) (lf 14161281072) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 7674584206371291693076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793767399556) (lf 878285499884830736) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234443) (lf 1134999473395925020) (lf 11611234443) (lf 11611234443)) (node (lf 14027432081) (lf 17181597880) (lf 14027432081) (lf 14027432081)) (node (lf 17248919785) (lf 936842191719497770) (lf 17248919785) (lf 17248919785))) (node (node (lf 44533509398543) (lf 878296496611885096) (lf 44533509398543) (lf 44533509398543)) (node (lf 106115288604825) (lf 8265060166213724373022) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 936849886690279432) (lf 14564270233) (lf 14564270233)) (node (lf 1711436585663037532) (lf 1044925280483147812) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88520954929301) (lf 7084234350616960499728) (lf 88520954929301) (lf 88520954929301)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191888) (lf 8707628891700623392780) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391773) (lf 1153025969620500522) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1153055660998295662) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 7084324427007554584600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306960629901) (lf 950352990869733412) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 1062930883168043028) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957888523) (lf 89620398440472) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 1144019866924613660) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974708232082422267924) (lf 7674476113383164837896) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846315699) (lf 1062947379332612146) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817677) (lf 1135001672419213347) (lf 114909770817677) (lf 114909770817677)) (node (lf 1126004372394033306) (lf 8264916056523206393896) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1810587) (lf 1153055654153191432) (lf 1810587) (lf 1810587)) (node (lf 14093884496544365527102) (lf 140749837729828) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6789122479188201341064) (lf 1134986279256293392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15503794375) (lf 9298113886230101524552) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 855785093665898508) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 104465953177648) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 8265042148516679974936) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 122607895887910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726061) (lf 9002893894868871446548) (lf 15906726061) (lf 15906726061))) (node (node (lf 774698310208405636) (lf 107212987154460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583335) (lf 1135023662652096540) (lf 16040583335) (lf 16040583335)) (node (lf 12617996333166321254422) (lf 936836692550746120) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 138554908754132) (lf 1044949473497514064) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1946361877) (lf 1008913531800387648) (lf 1946361877) (lf 1946361877)) (node (lf 140200686117023) (lf 7600923344060025405484) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 765699906978791436) (lf 8389369941) (lf 8389369941)) (node (lf 17248821441) (lf 801731996492890150) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164980977407000588) (lf 7084324422609508073488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 9298167936022699835476) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1153002877996924942) (lf 7852564549) (lf 7852564549)) (node (lf 3522869) (lf 1099008059235991600) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1153055656971763762) (lf 1138821)) (node (lf 88521357598865) (lf 8265096187314162008080) (lf 88521357598865) (lf 88521357598865)) (node (lf 13758980235) (lf 140751649472524) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 101165808386068) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (node (lf 828755251310133384) (lf 900806791724777500) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858316945) (lf 122607895986226) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 1071946882005975076) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671480971) (lf 900827138461597726) (lf 10671480971) (lf 10671480971)) (node (lf 133052920774802) (lf 7527136360068471586846) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973385241) (lf 8707628889501600137224) (lf 5973385241) (lf 5973385241)) (node (lf 16980599019) (lf 828755800930730020) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 614467) (lf 9371900847131911159852) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 9002749775282748817420) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 1044928579018031146) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 140753864425588) (lf 1409359877)) (node (lf 303139) (lf 1143997876691763224) (lf 303139) (lf 303139)) (node (lf 130306155323595) (lf 12349341791) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241449) (lf 747678905225494548) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 774708755769425936) (lf 9597722763) (lf 9597722763)) (node (lf 1400971) (lf 918828887084204060) (lf 1400971) (lf 1400971)) (node (lf 15101206673) (lf 140752455237700) (lf 15101206673) (lf 15101206673)) (node (lf 1153052362330144976) (lf 140748898172970) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 44533509398537) (lf 1134999476013858856) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416516248) (lf 9371873817837565493278) (lf 12416516248) (lf 12416516248)) (node (lf 761883) (lf 140749837500424) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 828760198977306660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715631349911) (lf 8264825971336519286800) (lf 101715631349911) (lf 101715631349911)) (node (lf 117111747289221) (lf 8265069192104676802624) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397715736690848) (lf 101164465389580) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522845) (lf 1153035865225297962) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284316102818) (lf 7822194189957278826520) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8707854109071898132620) (lf 950357388916310052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 7010564470111323176980) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 864780748853870616) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 1135017065582231580) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206549) (lf 639585917098639368) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679253) (lf 107764488863812) (lf 7852679253) (lf 7852679253))) (node (node (lf 936828446616682632) (lf 1144008874291871788) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16980123821) (lf 7822284270745919422504) (lf 16980123821) (lf 16980123821)) (node (lf 2056403) (lf 1152999579327774732) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 8707745998485074772004) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7969822190145161576584) (lf 7084261372214724771856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15503777927) (lf 9298086866831360507980) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 140749837533196) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 134152767569968) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3244399) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 8265060162915189489688) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 950357389318963242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676909) (lf 1153035863748902932) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 107215269134364) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130854635782310) (lf 1144052852273938460) (lf 130854635782310) (lf 130854635782310)) (node (lf 2023641) (lf 1098966279136378888) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 1062977066146562152) (lf 17114783987) (lf 17114783987))) (node (node (lf 5704491029) (lf 1144021520621748288) (lf 5704491029) (lf 5704491029)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 882793497290637324) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 1062940778772693030) (lf 3227907) (lf 3227907))) (node (node (lf 1279072873654419468) (lf 8264916043329066860560) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527527676485877768) (lf 639585919447449608) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 140748226936846) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 882806693980307506) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1062957276547874884) (lf 1138823)) (node (lf 123705863954577) (lf 9371954874934276915216) (lf 123705863954577) (lf 123705863954577)) (node (lf 8634004080183119200394) (lf 950352989795991572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 1098966279941685268) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 3359103) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962452104) (lf 1008893184392282140) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15101206735) (lf 114361557999696) (lf 15101206735) (lf 15101206735)) (node (lf 17114718439) (lf 91270202916902) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892837519) (lf 1008895937332641822) (lf 13892837519) (lf 13892837519)) (node (lf 7852040213) (lf 9298023791147809767454) (lf 7852040213) (lf 7852040213)) (node (lf 729161) (lf 1044909887320358920) (lf 729161) (lf 729161)) (node (lf 2089211) (lf 8707628904894762926116) (lf 2089211) (lf 2089211))) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 8707610877302113878028) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522833) (lf 828760199379959850) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 1153035866970128452) (lf 2483134469)) (node (lf 1351843) (lf 7822131139562495524888) (lf 1351843) (lf 1351843)) (node (lf 130305886871693) (lf 127557510103144) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 7674611227969055965204) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 900827137522073616) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131661) (lf 1135001672419213340) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 140753864646772) (lf 1728707) (lf 1728707)) (node (lf 140753462165712) (lf 114359947362352) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 79724190736521) (lf 864785690951942188) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564843) (lf 9298167906335885885470) (lf 1564843) (lf 1564843)) (node (lf 1007691) (lf 1153029265873731592) (lf 1007691) (lf 1007691)) (node (lf 16980549869) (lf 1153019372147982372) (lf 16980549869) (lf 16980549869))) (node (node (lf 119307817394325) (lf 756683904920027152) (lf 119307817394325) (lf 119307817394325)) (node (lf 8412634141899923931268) (lf 9298113881832055013440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1044912086343614476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 1153055656434892842) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 7379562404179991855128) (lf 1368103) (lf 1368103)) (node (lf 61028331806795) (lf 1044957720103157796) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792233005) (lf 882806691967041556) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017453136196747268) (lf 927848735823216664) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 1008918473160097820) (lf 11611185293) (lf 11611185293)) (node (lf 9003002018649834406036) (lf 828743704423596040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852564565) (lf 130854233047150) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 918841539252813888) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 9298059825442386935848) (lf 8523358271) (lf 8523358271)) (node (lf 2056347) (lf 666609713886167052) (lf 2056347) (lf 2056347)) (node (lf 141304359002337) (lf 9002947946860493013028) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1946378259) (lf 8264852992934283558928) (lf 1946378259) (lf 1946378259)) (node (lf 57729259987013) (lf 9371900864724097204300) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1153029266142167052) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 1062957271447273520) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128457) (lf 8265069170114444247064) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523155985) (lf 1044951123436044330) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590605) (lf 1153051256911921172) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43431850270727) (lf 116559171977244) (lf 43431850270727) (lf 43431850270727)) (node (lf 35737416605737) (lf 8264898036627138740254) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728663) (lf 828752500516749320) (lf 1728663) (lf 1728663)) (node (lf 25233883240) (lf 140753461575790) (lf 25233883240) (lf 25233883240))) (node (node (lf 954846693886673028) (lf 1135017070347386952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 9298059827641410191404) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 1098966279404814348) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 8707664934791293583398) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 7527136352371890192400) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595131529) (lf 950352988990685192) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 936826793187737614) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 140749837844530) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1098992670636671056) (lf 1204363)) (node (lf 123708011454617) (lf 774702701744455704) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535388872717) (lf 140752454844436) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 738671705970737172) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736873683535806474) (lf 864783491727163420) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027432137) (lf 129757338861676) (lf 14027432137) (lf 14027432137)) (node (lf 16040960209) (lf 93469226172458) (lf 16040960209) (lf 16040960209))) (node (node (lf 26939175854093) (lf 1144003926154002462) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228276263) (lf 8265042151815214858270) (lf 4228276263) (lf 4228276263)) (node (lf 14564368585) (lf 828760197098258440) (lf 14564368585) (lf 14564368585)) (node (lf 14020088513050675347548) (lf 101166076002340) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1261056275853262868) (lf 1144052856904466556) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 97926681115941660810297348) (lf 9298059838636526469184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441489) (lf 828755799320117260) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473689) (lf 1062950678538584106) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 1153055658985029712) (lf 4630814725)) (node (lf 1351717) (lf 6346436649659320827928) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 134154579869812) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 101165002260500) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 1008913528579162128) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 927847081589604380) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 6272523563778688778248) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 134151156957232) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 918841537910636588) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466523) (lf 7379472340983537303592) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 9002947931467330224136) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 1044936279626416164) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349897) (lf 918813493921284112) (lf 101715631349897) (lf 101715631349897)) (node (lf 5302198343) (lf 9372081002112122585152) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 828760197366693900) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 1044932977064558640) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 15503515783) (lf 8265006119719660945432) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644900102929465358) (lf 140751649669156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824868412175078228012) (lf 140749837598740) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552835723) (lf 1134990677303123992) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 1008919572671741980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778329) (lf 738678308946083848) (lf 778329) (lf 778329)) (node (lf 139104664576213) (lf 936856485370658884) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 954870336271843392) (lf 12013756563) (lf 12013756563)) (node (lf 12953575583) (lf 9371954888128416448552) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 8707529812508821061644) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 1153051257985663012) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1302683) (lf 7084306408210998558736) (lf 1302683) (lf 1302683)) (node (lf 57729259986953) (lf 9298113889528636407886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 1153049057351761932) (lf 7047258149) (lf 7047258149)) (node (lf 3244337) (lf 140751447654448) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014209030) (lf 3473785) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 9298113859841822457880) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750395977) (lf 140752455024682) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438324303) (lf 90170691289124) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87420906365067) (lf 138549404860444) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 7379472335485979164702) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023623) (lf 1153011673687425032) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 6567788577942053109796) (lf 2056315) (lf 2056315))) (node (node (lf 116558434312324) (lf 1008918479804039244) (lf 116558434312324) (lf 116558434312324)) (node (lf 17248559295) (lf 8265060173910305767468) (lf 17248559295) (lf 17248559295)) (node (lf 794719) (lf 738667307924226060) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 140749837746214) (lf 3293449) (lf 3293449))) (node (node (lf 88521357582479) (lf 9298023783451228373008) (lf 88521357582479) (lf 88521357582479)) (node (lf 8560262138234951729288) (lf 1004417075240370184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 1062950676659535886) (lf 15369543845) (lf 15369543845)) (node (lf 3178821) (lf 8560226096787239862322) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184469e8d390bbe1f02877cbfd17fe003400c806f00da43cc36286c30a0a43bc69f47c1847a001c67d822f056a18ec14e87d310ea1f04123803b20963362879c23d00320c3a877c00719f60c5c66c81bd02e9002631d86030011419668a823d000e33ec1178bfd17fe43bc44287bd20ca34ec123802b007e00ec01b8d3519b2331c1c8815b02ea05f40de81ab099a43c42de86c70d8a02c4282802907920edc21a833f0ab143c611e904a9a77001c67d85e91a7e1b0c69d5065800e419467d4d3b800e33ec2eb85e51a761cdc37246378c6e1962877c7cf1a2a43bc0038cfb21e2419615a9064a1e3001c67d822f053a4192877c00719f61f3c3e28d051a2a08bc2da8259000a4194876c22f056a0a6a875c51f0a09438602884d102f9431e33385d4a18301bc130464780a2191a14fc2e919a1002614f80090b6d218643a88609a63078c0f0802893d7012c12ac23704a924ee39d872d016121b6872830687770e4422283ba90bb0e342f384bf0741216611b804f04a9110622084330ab11de63bc87a29007154c22747d18c6e180c32c85b710ce221442a478980d614123c2c39107751dde03785048eeb08dc02582d704991dc631c82330ee11af61828785046b221c3ee4007846a001a185c77710d9092e44287c4846b08d4690823320c9001e68a8237000e092c159824f049a17e40258d3b058a331a125c007046e092c2fc82d9049d092e003824b1a7e1af41658d0d061634ec2f0876d1a6a1dc416b8cc68ee302ac21190bf05411db611b80530bfe094a3b5c5e1071a00e421183a10dba197a35ecd3b1a2a08dc866824f049a34d42f9804b1a72331c226842313d624ec17486b2861734ec68a82370c6e18e469e8d0d059643341268d350096331c22682e5084627aa125cd3b046e17f412782530056012c029804f198e34d466c830b0c72092a185cd3b0bc6108c1c6865b10d221ac3b8877510061e241d0816f01ae02ac125c2cb1a19001e693824b0596092c86082891a7209ec68286050ed634841318d0d21c20c2c3e8876d0f8e096400386bd1a76176442e46bd85b2092e86082891a7209ec68286050ed6348468a86bd0056012c029824b009e331c69a8cd9071a177418a8d3f1a62343486e90c706161f4c20c84230ee234ec42c87370b6e18d433d46bda1820a2469c827b1a0a18143b58d21046e09542eb85f90bfe17f469d8d351a7e0e3435e885d1a6234323e4c7710f91217687486390fae16dc3bb885ca183345411b82b321d6430468650eb84f634143b58d211a630cdc18f8d30a1d318e414e476b8ed6336411b804f21d209542de904aa1d31dac66c8263046e0b2c6868d2704f60a246828d3921c2181482587d10fa61aec361876d0ee234fc3e388590bb6096400385b70c720b6469d50e799ce06d419650e18566438468a50e58f8a22143ed476b8ed6419619e8d0c8ed7345411b90650ed6430615b82b9198e34ec02585f904a91dae8328d27051234e41318d15046e43942de85f90bfe092c860830f1a7634d420c801f0c72108c14e8cc70f9e03ac3b5811b0fb60c0a872d0db1a7e176c11b8255002200ac0258053061e331c69a85cb071a431c20c84231a7619ec3998d40a0cb0acc1248d27051234e416c8d3b0c72176414e87cf0ed6219c832871d0daa34fc871c6c30dc9438686e829d198e18e416d8d3aa1bf1cc437250dd81560adc14d50db846e1b0c2fe825500220c3a86cc8870fa1435e1c880530bfe0eda86ac39100a617fc1dc4453910a1f3a226c4530a861132869c86b21a3211c3c450cf90ea200a866c23700a617fc12850cb90d2432643a87c0927b0b94359493b9a0a187c1368b41127624f4015804b00a6092c0278cc713d634d466c85dd218e343417286b30d6e190c399867aa18f02ac3c190c58ed61f3c14d47838f061ffc06b816f0741430e3b888590b6d43062eb85f91a7618e414e90bf8cb642f63e7888510cd27ae6638cd1029e047c4f550bb8ae214742d450b98466017412c50b791321ec285ac5fb076542ce2fb873ca163016c3028258a15f02fc2ac50ad86ee42ae43d887d0fe942a62c385a30b421d2c2a98466a14f21fc852c873101d428e2c38523095616a2850c01d001a17ec1dc509f8b0e12d428e850499fb09b41328cfca13b161c245840b08d1426e794841d1e49426638d87190ba9425e831820d0807077401443fd880613b41fe4647872213442fd83ba8c8b191c3228558a12b1afc3b186e4a127149c0e650918a4e073a847c84b211b2234417508b83ba0302844c1e7210f20c443e87a8a10b158c0f3859321071e9c840c88d109541fe2038426a0fb104c237507b843e2a3283cc589078a102c2448468a0ef0a941795075878a11b2839c7170e9d41c62c3849d0ae6169a837c40b089141b62c2851b030607e40d1906b8f6222643cc50698e86419e3dc8851114107463258558838f074427881c6a0cb18e432c50638322076c10650618cd219dc2ea505f8b0a075482b505d83be081a82dc4ff09de026c1ff50598a361be282bc35520a141560e481cb0a53025419544df8966137c29484c4a0a715fc284855d0b2941460c381f4a09f157c2418426a09b157c2bf84830b2314542c840b1816202d42ac504b82b60c3a67cc22f048d331667c80370062331267ccd87005a33e2824c04901d1) (ReplayFast.packedGroup 6 0x84c51f8331030a477c5a491e11a7221f43fa837306ae1d6c5a54d398a3621ec3ce86f9033e1b2c3698d39096a2d128f0cb3d0b1a0da480a835716961c5c8e551df8ec2477659e858d0e220da480a835723962d2a617ca9d0afe144c8e4884f10a2220437c8c2f0daa2d22617cb3d153a471c5a5870b0eaa2a7459e91c716961634617835323971a443a74c2f953a15fc8ac8b3c924b2a744928af1030e30bc8ed8b3d23ba2d1c292851d147e2d140b4856922361b4c8e551dda3b62cf428384ef09d607542c285630b2a212444c87b120a20d4c1ad8b4b0e2e1d743a651db8a0e061c2c2905f0f6222643cc884923922d1c292851d147e2d148ebc169033d30be54e81d522022cf48eb8b470b0e47045a4918b16961d7c2d58c2f0ae627745a091d981da032c6bc518b8b0a0d6c8c551d7953a440459e858506962d24289856323ab16548e9c84f10a222048e8c6d50df1472628985630b2930be2c384af0b5d249654e892509e2141c8e48b470a46149428e8b3f147e2d140c284b30ad205a40cf879b111a20bc26191a3147e06140cf87a110a222043cc889910720cc461784e707ae1bf28e4c4f123462cf48e391c8a39f12bc2d651cd82523b02492ca9d124a47265a58927a37e140c348916a924b16348e48925168e249c44c8897239a0d4c3b390f9065e0e22493c79910ee16348d1835f21f2060427b8a3f0a3641640cf86cb1a7124962c1858d124a249c28985630b2a2124427884d1132214443e889711021e748e6835303be468c87c8209030213dc0c98191147e0424087919320b2068c4ee802902c605a43658077168a2cfc1d584d8a39b160c3a1870123970d2c5a451c98b1a2cf41ab81df23920da410351c9831a0cc41b48ecca38f0d5c2c191598a26158c8ac51c5895e42ea8e1c58d03be0d7c0848208a3831d948dd51bf8b1a0db482e51bd8eae46ee2ba85aaa37312e42ac51b7816200a28dac49b08d946ce3809136a36315cc25185a69a73058c0b48d39168946be03b819ca35b07548d5c16703d146a6331870f0e79469e2f9824ea34716348d1518b8e02462c82851a589f6140c8d1c35f20b9468644c88972271467e2b19132a33b0424116519ba2022bc28ccc4b51a71465e899818310a607d43ddc7fd0f7546562b984a50b511fae43e87eaa327158c28a9133033e4646426918f90fa1e728c6c7f1228f22648a3518ba0ce44da8c4c88d11161c928c3c70122fd46162738799113220e28c1c7f10ff2226442887b1109e07d42978594a30343fc0fa517f86ae44c68989138a2fb16341b4905ca2f716348bcc36921f145de3478466a2eb162c1b382070aae1d328b9c7150e2617528b8c04902ea007c077516f89721c4c364516d91321ec482f516b8b161c5c1b68752a2d3042c2345167896a15dc26b5165896a135a8b1c3a309a5458606181eaa2bf03cc0f580c30295457625a84d2a2b721444275159a28a16528abc185033d45560f49153a20e1e6a87dc1d5030643ec0fa5151a0d6067a8a7c35306e91d462c5836f0d221d42053c3c90a090296052800d014d45363d888990fe20dd28a5c169222312cc88846898d061a242ea51478b06451a8a4c595109222648a3c8970e8507760ee80ff0409446e28784b3223545161b9884f10a21fe28a1c8492283226444b513f9132225c89b513d823a079a89dc7012273160c1ab8742a23f05bc88f51378b060d6c3a1513586b2445a899c5150b2944c644b8899225f1fc41b9512d86ae445a895c3c5080144a6446888aa24f223c41884c4a24b20d442888930e45448e065807719794486417880b911a202a418c87d1061447e2b4911d89661424262908f20a5446e262819f223320bc446879aa22f160c38090fd1116223444d8742a22b0dac3a651138f6222644248594a2231314418887d0f5207a2887c60b0e954436391859521034204445510b8a761c8a884c6cb0e451ee642887b8a20f22343d351058df2440e4278851110144061aa905f21ff0dcc3d888990fe143f63808722a1f707a43d888990f4943e60c6905ca177161c85d4247807e091a87bc5770746135287ac51b03451f1603e87c5110a1dea879c61b0c321412860c2390c364302877c44701dd43b602480ee85530aa42ea50e79102348642887a0801335040038cfb00123484693831119b20e1487350c5854a0d42854c50107f541962fd84d10dd9412e141832a92770b7449d423585fe08d43df40098012349a078c7370bea19ea076c0ed001e03c269fc6c50a0934f62fd86e49a7713b427790a89a7315c426b4d35871a108c1d0493b809203bc49d83509a2b1564058843501dd343611e86c3061d201642388049a0b03bc668c437088e15625ffc73706a12ff60da833290ab056c3e7c04902e91f0621a85588d770f24014429f871a12fc1cf40099a2a001c67d800904ca3414131823d04e634e4308826100da01bc00c8bfd17fe0c3c2de86c50a0a0cbc29386328013345411e800719f608bc832833d1a1a0ad487790f304c20a0c69d83411a721f042e786bb061a1b0c69f8cd10f7a22143e7885521da0024056829f1a7933460038cfb045e2ff45ff8247062e00ac01f803719b200a469a8cc7016213340be47c1800e33ec15a823d045e412c3e08cd91a7a00ec174824719a21ef405690c4a1e7001c67d85c50c2e)) (q (ReplayFast.packedGroup 6 0x2cf2929c09724a312b40a9524f8b0a47248b68848a49b030c0a7523986d6489a3cecbfd03e22dac3ce8227247208a291dcb6f20a316141ad9050a473144c2b18bfd03aa1614492923b0b2a212c427888d10a21e9c41788810dfa187c3128b63012e12b4293840109e61be4365923916d207a40b184d6a477144c2b185850af22da491d884b111a20bc91c5245a0ea2d9a3cecb6b248a1e7290ccb6501da032c2418d708f3b2ff449289e70a26158c2c28595109a21f43ce92412432291a925c84b249322343d381eaa48f0d4c913524596d6144c2b18bfd0b0a1654425884f109a2234428887d0f4e22043ce9241148e491404b852717fa075437e84ad0c3e100428091dd039149164928bfd16d6144c2b185850b2a213c428888116c6490e31286fca483060c909523f8656071a91ec0c303cd48e6259816f247148ee2898594a2ef0f148bb52358a4e025c0aa8153015e03bc0268049245f0fec8e5c50103912ff65fe876117fa472c57e85750b0e249491a923b0446273491785aca4772ff48e58575246a28c491d8924906b214441a523b8a3615d42c38a9d095e2bfc2d3807b0a3a2c14259856902d2066c3cd888d105e48e636d84c4a46f161c8e7523595fa161c49285250b56169c10e89cd245f0bf42388a9d092e128c57f8b03160201e41f780cb102204d43cbc7fd0f2d207e40f845ca45b226440f51cba45a1c448bc83692466085c3b091cb066224942ba8a9d014a48bc69751cb934a15d42c389250ec2472c54e89f3014a27a41ab807b1a6548ce2ba858720ba13c4918c7610b5548be03a80791491069602080e683370694271819aa45b2494915836922f2291c28d858702ce1bf444088510f42484c0d2818100ea417410b89e6a45715d4312922996c647de3b08a9ca2f3161c109917897fb47dc583892515fa15fc28991c9109e2134428887d0ff222043ce837905fa27348f986f90dfa2c14365862504ee09cc25a857915fe2ff428f84d71462058c0d24bfd896a148426984d7219a025c67b8bfd19bd489e2c591caa44b14ec29681e8a4470c540f45221a31e1fd290fc4b30a1a05bc36d85690989458e25a9162a41f032c23b8132a1ef12d487b43ef8c4a145c03c83bf08f60fba906c04d01cd47de8fb920f0b1a1c449068a510a36059c0c2819f0f3a21f43fa8369243e48761ab8372a41b0da42c68711239615fc8ac920d03020d5c52a8167232545662bf9158a41f0cac8fb858d0e222494907836921f2083c4f782fd243a487e8e58b92a43b0d5c7e3520f924a0da42c6857f0e22472442788510ff20de41b98357241e472e3aa91caa433158c2bf851323e616545b4884b109e12d42bc8521111a21443d388810dfa1be431286cb16c6134c26b83a302c62d9406581eea3ef2dac2bf83692432077c2c6818d21f2083410789e7022e043c0898b6708fa47da90dc57b0ce21cf28d4c5590e7a46a43388416a3ef15fc49a89390a2647cc2cc8b69109e12d42bc852110a2220437c86cb23ed48665238167030a464a90bc57b0e7948561d484d2a427059c0cf521190a2220437e520f8b1a0bf44f9820f22f148360ef919d8b1a41748ce820ca3af143c8eb520b85fa0de2904c11716cd46062c29180a40f43f48f4c6f9235747a444551538ade059c8d59153033d41a62c19068a40b059c36a91ef8a3647ba901c51b0ade12cc0b486d3098a480665286f8a3ff1c048fe51e1896605a48f051fd8daa2d1a8fdc0cb03cd47e62058558a3ef135c0b98171005147d636f85d4a3e7144c82991f18db644128a4c57f0ac21c048a451ef833e439c37c51ed8f4a07aa8f5c16f0ad21b6c88851e9911a21e28f3c7ad10a2224a8f2c6d50e4541a683481f4a3c712cc8f0c6d30989477e2b7851b0da6452a8a6d14d03e947760b181e8a3b7025c84851ad8b0e1d9c8e74ca5a11a21e25a5c08d010600a25a4c6db0df12d1e2bf85130ac244323f4c8990fd12d1634a8b409687450443b4839913220e42734b418dde1bc42ea4b3f8a7644da59ec52109ad2bc636586f8947f21f451f4a9d8b0e12a429185a6947f21342ca47fb8ffa1fea412c8731049277633884a7089d249654e8925167a2cfc57881d5030e2d044ee8ca5168e087c51f8b4b06962d0c5a4851d0ade2d148cdc1691a731b4c88d4b4b8ebe1d945a5918b16912d0e6528b470b0e061c0ea858506962d2469c918b10fa2d2c3da905103e60d4c07c8b430d3241ca652c18703aa161428985630b2a212444c87b120a207cc1a9835b01f22d2c5a1858b0d321d748394b41967e2bc42c2822104362d1c51f85130ac61654425888d0f4e46b259fc215043208444ee8b47147e15fc28985630b2a0614425884f109a464c446885110fa058c0b487a7102e22043ce8b450df2068c25a86cb00ee2cfc28f90f709b22d041cb80cb192f413c29c81ea985f01dc0d14b3d924a30bc64b89dd167a2d1c2d185230a4a2cfc0528a3f066201dc6974b3d953a2cf48ed8af10a0e15fc2c791c7239208b45a5884f0a42070c4288b4511021be43698b490eaa477264bc925185e2a7459e91db15e2141c277820f042e28fc1988b47030a15fc8e391c923262d2c424884f109a05a444c885110fa2d1441c88810f3a147c37e90f5167e0f7c1f384e7194a325c352916a985f2cf454e919b167a249454e8c2f168e) (q (ReplayFast.packedGroup 6 0x161c2d545a98b0e16a22d3c5870b4d136e25a84da89ab12d426a44d9896a136220bc395082d0ed61c883b4876f0e441db44698b1211a22d7c5870b5d0f461c983d088d7162423544678b12119a236c58908d911be2c4846e8ea7162c3a9474b8b161d2a3a7c58b0e9d001e0038cfa861f08f4187420b8b1a082a102c58d040941762c6905c840f163410342098b1a08223a6c58b0e99467e291919ea2df1bbc8b750718a4641c2831c58d20c54a960c581c8a547003c08c420d8b1a0832950c1f30a72117224ac3c5092a10022c8c1850a2a15fc0d191910b214a7e205844ea53b2d0c37c480f88e2127c249880f16c9485625a86e12429443e378910ea5371b8436f86888cc7198c5a052998c1a18ca94bc1dd15f94a560e581cf02e22d2a0eec58d03b94a4e039839707f548460c2911aa3db462c5b751b18c9e1132269c6dd09a51ec63d8889923d9467e2c38573093a16a2899c6dd2421449e0ea918aa22b224c40dc8511035134e259856f09a5443641a8892a143161c8d8480b877e41fc1f5880b102d330e0ea81e8909f1c042b78722905f15fc88644d38e4605bc89343ef8b161c5c88a43318f3a2db42b7892507de291c19884d316d2147428f8b6b16c615fc899884f10a2220485044d3a3c220bc446884b09a62d8c2918b6b112f15fc8cf44d38c4a4a4a198c89709a61d6c1f78a470f3a2db42b7818506622a742b8919b16d10cc61f78331112e134c3ad8925148e162c3ce8b6d16c601ec312929316d215c42d384af0946279c05280ed16ca032c66152938a361b4c8f09287994a1bea07fc0ff020600a2933d1bf15f9478628d856f23c1428628d924287df1e745b6856f124a0fbc28385250a4e2dac5b1862521690fbe3ce8b6d112e2494269875b07de15c45b486d30a1a15cc2c590a104262bf40ea92118ade495a850cb6516d224942d784af0952279c0768b6300f2032c1cc8cbd1aee35bc02390a1014147560c691be912f225c5b550b5a42216562bf8594912f1e7444b4a3f8afe44142ca489796da222e289856f103f15fc8ea480fa0fe2d9a3d0c4ad012e0724280840089a71e745b6892516de160c40f8a470a36480c5b484d30a3a147c5b58b6324ce467a269cb6f103e134c51f44d7a2aa066a269c79d16da291c492920316d215c425a851b0ade134c4f38075101e2d8c3d086f90d96135c8b1816316ca066c065879b0f4f22343d381ee8f4312d4380856f10f22204446885111161e840cd81632525203e25a851b0c4a490437e84e510fe22044398851101e1e841f6819b072e058c26a44d3924a1e745b6920316d242d42b884b50a361c042c1856f095e085c57e81d5030641a41a9924116c64a1c36584d309ae458c1d48163033e1e643d0889910a21ec444b888103e61d0437e80f30cfa187c17986b3056219ea943c7012507146c94352418a3601ec3129259034542d685a90bb095e128c25486ad13ce2d940768b63019618946b94a3f903e291c28d892516de1e745b687010b0615bc5b58769233e2124425884f113222344288897102e22043a086fd0cfa490240fcb6f0f3a2db42c1856f124a207c28385250a42149c5b58b6916c61b4c3128a3f0de9207e5b79283103e2daa949d10909ad4a462b9848b089149162aa864c903f1e745b685870e0215bc9458b690ae24a44271851716c612a492d85a913ce084c57e81d5248a22343d3888b2212207a922c5830f66226c0f9874101e603e433e9244a5231e749468b6ca51f161c10990f8a51b1c042b786d5250d0fbe2c385ab0b4e084c10e83ef15f94a2e380856f2513143436992878df221e4942c88d11161c8a85ac587127216ac2d785710ae612bc2548b6916ca03b44f38b630da60e640658dd7216a3792941cb6f0f3a47fc5b652818b0a060c0fa527f844e3b0293ec84f10a21fe41bc51a7846e469a93dc16322c91c3e387870d0ba9203643e880ca4ef46440cd48118cd649da3d1c7a307d61ff440847af8ffa1eba8fbc57523ed49e62ba91cea4ef198c2ea527583aa4142939c69320e949c62ba8a9ca4df04240a952478e16491a934c7550e1649a2936c70b06de489a918c5870aea48c28ddc587237549ae3b0925ca4d3162c88a52678c4a484290cd21913cd4996107818d0b1a04240a98205010602340ed8402a4c706342c68547021208128e7c587042e473a8b4c58d078a12548b45211a422213a930c58d0a8e0dbc10350758b1a41d292fc0e3005141d608b9074898712cc2614a3f947e21ea92ec58d0aea149410985aaa483187c31286b70d622d8c238849f0c9e12b42498b6513ce2d9c0658407085148ae2c385ab0b4e2ff625782228f3b2ff4880879ca29b16148a651fba20e1fca3cec79d17fa24948fd8a472456146c9209259a4221e82914d22d0f2147ee3ce857523f6145c91451fb924a1e7429285750b0e2ff48fd8b6f0eae46f42d3821d07df0fbc4f351fb924a2ff43ce81d524b1207e29284b509ae058c8b1925b16ca279c404c56d23f50fbe2388585153a125c25183ef16c62d9c5b2880901f20efc2038899103d0fbe54e849716c60fbc5b3525b843a428a92cd22b20a21ec444c88770df944462b49110a227158c0ea85852226415a92bc16f22211e765fe91010f391dce00588470ee548e63889238a32f16148cb52558306067a59ec4b50af2) (ReplayFast.packedGroup 6 0x187c32786b2a5db4bbc41651eda3c22aaa888c4130ae606642388331148e24d449c821715fa2aac0ea851b21f62db433887610d72169c317862b0a3a1c3c5b4873d02d21b2c88850fb833211c420981d5148e060c8f685a70a3a42265b491e12576188c4168073216e43ec0f946238ade05a484491e088270664238833116d6188c5b2847f08ea2d8c5b38099082645a60868152882706645b5862316ca11fc5b184710662026431883fd08ea2d9c11391690216104c0a7804d01dd188e5b5819908e2291c3118b6308f22d9c20592fb15564bc403992ed16da19c42bd844f026e4be2976c40b02ce4bb297fc0f302162bf497ec18303aa07ca978c5630a2a054c079810b15fa060c97852fb83322dac3118b6308f22d9c2058471044e042c97cc69308d5188e1988b6b033211c452380990c620ff41cb83a316d2157428a90531096423431184c2a5ef15743699053211f423c26052f58e5a1562979c56325e316540ea884925df42dc0f952ed8ac2145497680f302162bf40c181d5033a41ac0f952ed88d619f43478b6f0e02165442491410e814bae40c8832a5d3130c84692c79096164a0ccd2c703314b9e0c88028a5cb1c043a152e38aaa11ba970d2250e451bb641d83d9098512562fd83b6833312540cc90bb0dda4b7e2ba87610b594b7620584668ddb2da45b686d31dd61b9e37685bd0dcd4b6e28792d98da6159c957d2010989188e0b48aaa83332dac3118199148e4abc0cd462383321254198811b04c63b44673828d050e02647738e891d6e2d8c311803b046b08d467c52d7877e4ac6203845c833312545b5819925622bf40398a470a2a2aac9268849109a48b48c7819f02aa054c27280c301e6042c43d8b6725ab14e422e52b1948e14540c192b1033d06660398495033249bc57e4199892a291c0cc807316d62aac92681d5109242dc0a992d381e607ca968c5df19f14b3e2c9908f09894b360c88160a24344841f552cb8bbe432467c4495892a4b1e25792c8a29715b40b491d70732452a2c8c185258d135e3b985b6892b164455592cd092a4b2c10b8afd03aa291c2b4816909ad16465b58a471556158c2c892cd892a2aac964821715fa4474965cb690a3a1d84842511d948e060c039856902d2475c0ea911ca593291c0c28a4715562dac963d24d109a463c962c51b24254b0e2f883b6a583147c8b252bf830a475a95dc51b02d2478488cd11903394ae609e808f10f912565b68aab148e4ae45b492bb092a2aac5b6856f148e16445b552bd816603ba24acb6d1556291c95c8b69092a4aee2b882170a3a169c57e91ed83aa460e3ad91eca23b1e643cd90b7220e447224aca47030a0cc45558b6d0ade01cc52392b916d22dac926884d231e089c28d819f02c612545b191830186493442688431096441c424857f0ade146c37e83df107214d40f544959096205c424922d0a3e18c424a90f708020ff45b38b65077a0e5c203845d21f6109a95cc56f02d24784369908d2236212c0c1924d15fa085c5b552b78da64162954d2a903454ad602992b38bfe0952958ca47255f146c954d18f25514ab6385874ca55321342cc52a1a5361d2a94ac40708b5495e30f8296a49b158c95451c9a2ba46d602883b6a327095414b51838212053a8bbc399033a452e88c84c2a23b07cc0f390fb81e64932217c42f0ab10cc61988aaaa1df0f141fc47a782c61e9a874c3bd077e1d045b3867d08d94376021804709a901960328504a1631b2c84bc16309b142162b885a68f070e343c1507b8b024a8269ac521252933f62b49256913315fc8c9488d8afe460a443c58521f522162b4914a90fb163484b487b8afe42123d0c5270f4121d62ae911c8ee30afc3b84873892645da438c5892369091e2f5824690cb15fc8e446378bb218da42dc5e31a69215e16e90ee90a309ac67e484784de42c2119c23321b9211611990e88ffb084c83d41f78b0a07da2ccc57f0b3109661188258853708cc14d42a184660a8214ec23305390a8e11982a2873b0e341ce439f871a0e7a1d0c38d0741131e25984c688bb160422e44c589661312260c4b30981165e2bf85968e87160c3a141fb8b0a07ea0f9c58503e507e62c281f88e83160c3a047478b061d1a230c58108c1116e2c0845a88bf160422f47e78ffa1f9a409c85110251eb642887ac801721d4005483f910e20fa400c88710011efe44387be903321cc40c47d990e61f623cac8730f291f3643987cc907721f441d484390fa21ea3f2c87d0fc920f6446883c902f223440b47e3911a1f8a29ec8990a791fbe3f7887090831fbc43248078fde201a3c7c8470f1d1dfe423877e8813221420445b790b616da41fc8570b6d14f6421853c907b211429e44e7907e139a41dc83d09cd204e42084e68edf20ec273440990261022005c76f0015437e2f790dea557061c0fac58503e94aa628a85938afe164a953c6c302ba0c3a8b1c51f0aee458a93cc18d040d1d162c18744a0af161482b52158af24852887c58b221d46562c39194a4e71d8493c5227892649ca8e0c70b244d46b611091aca1f3163487c51bd8b1646f283ec5872381217601e885ca0e7162c8394cfb8b1241f2129c23704a50ece1c883b287730e441dc46c989721b220b0c4bb02c1093e11b824e84a308dc128424d846e0932130c23904c116b62c385ac8b57)))) (q (q (ReplayFast.packedGroup 6 0x4d3c0b991930a4215e48ae9215072e24e449a8aab0f3a2dac2b18b630a221654426880d036a06cc1d6825524ae4d4430f862b07d21c3c1df873d16ce1a8435692dca6a303d49939347269e05cc290857922ba0eb412a8aab036a06cc14b879ca4af2dac5b18511077a495c1f452158ce219ac1db519381ea4d3c0da81b3264e05cc9a38aab0f3a148490a863123254d3e5b58aab0ac64d1c07a93270af214848b286cb0a2628fa048cb63072e2aac3ce93270af22dac07a8073012a02444f383b7090a19c41f583bd077e2d9c246840b089e11a49a6c0af01cd4d2e34893498e2e1d4a9a3d34716d9207e2b0881ea68f2dac9a2c5610a26207a9a1c0f5198607bc57e80cb041e279a933caab0ac6330c9335341878a119a830d0610e1e1cf299fc089031e072299ec8430df14cee42592e1a20e44a497053398a6e10a2331c66b0cc54cde277850303914cd63389333894e1ae2998c04d07694cbe28181caa52b0efc94a52e98aba142423f839925d14cb6106932b821e044c01452f9891a102c97c5327a64e2daa96fc0f5031a10142aa92df08b941be246906ea50b1c04942532990861bd2993cb6920a6212c846921f15554c963498870a647096c038531f812a071a90ccaab223a4862964c5ff0f09446628181ce948f139422e480b872e0ffa3f0c20515f9066630f86f481eb291c0cc89e701ea2aac3f092c916da44642ba91f70ec22d8c2d585ad00ee147423884a3092e2da45b28b670ad2032c1cc880aa5931f845238aab01ea4b245b4851d0ae216ac3ad930d16dd4b265558a470332279c9648b63261301dc0c292baa5931f8455580f50a4612a42d7875b26122dba3f0c19913ce2dac3f08b692592121498f851f16c54c1e28f85790ce2127c87b83a3260d493603b9110a0f3032c98547e196d62aac07a819913ce1f849268471090a11f490c8b6316ce19c42bd90790816113c22480af074e039a926caab148e4934426918f257d1f865558a4702d22dac2b1851516da1f84926884b264342348f1531f8332279c1988471090a120c23e8b6316ca2d9c31883a321dd1abe94d86aea233146c5234937872e109a499c04d076d1f86238819913ce1214241847d16c62d945b383c508161e7e34984668ee7060c07c819d09cf463c83d439b8a06081a07bd119098903d60cc89e70662098c52389371266139c23880f716c601dc28c8aab045a128c24b8b6516ce032c2b6880b0736059c0cd879b0f3e441c3ca81e703ae03d209ac4e5034503de2738199095208b207ac131026a03dc07a83010ee61f8298ec8190f554c6e02f809ea633027c98bc01902e94c5638b874ca62720943db40a780ce029a97dc16b22353036387855889cf06644f38a4725f6139c8fb87610f4e2da49898b65155603b40b480cb18194c4e0cc92fb09ce15d43b087a716d2291c4f391f716c601dc3388aab0ad205a49875311808e0104226530f8a360614888911b0f361b2c846873d0986154c1cb8448a41b02bc906530b8ada441c40b81e70a72109a983c449089a103c982c04901cd43a620685d4a14b14dc3a05085816203aa828d0b722822cfe59f9050998f1b6c0b591ee981b2da45b2819913ce291c5b1807709020e646638d5d1ba6010c1da47a78a3a4212273c19915564bec5b68223214a2d94076930716de139c2b8930916d1139e5b692fb1556066411190a516ca03b49838b6f0e02279c0658a4709ce2d8c03b848126164c146068b690b46146c874927b21cd139e5b2930716de160c19885230c624c245b48a470a3606644f380cb0ade0614273807321ce4444365879b0f4e4592273c40107fa0ef41e2839716ce11dc606907f1032139a984d30b148d4c1e0cc89e70196161c523875b2612376c2a1848108ee2d8c4398b66a14b15cc5558a47260e4c245b7930b16d214745238b630332279c03b8701214a11ec5b3840b0a3644443cc91410e8219f408b846aa61b146c94650a5948e146c0cc89e716c601dc555930b16d2439c3808a470332279c03b851b0d9645741cb91110f321e7c8a090a50e820fac33e83bd077e4b745b3530b8e0215bc369912523c14c263ad92030b4e14745b45307948e15cc28d8a9d0eb64a345b752f18e0220ec409889d111e2204978530596ca2d8c2d38d410a3a2da41cc8413206d4c0e380874087af0f5c37a5301a26e2d0c82c476f896610041fe83bd072e1dbc84684c0a4b34964888520983be0832874c5830a3206140ce8799228220e41df920921d14bfe00f8174a0f71ed4411907aa1cf44448739058a5f70664116527b8d9649ea231c64508c6105a96fc0f306d2083294bc39925ed47b61748290a2ef103c2255111830a068a844c3bf08b920fe41f885e8827011c1da4199833211c4209908925be44445b28199066211c48448a47082642ec5b48b6d223a2d8c2398b671556478441690b725fe054c0a88073011e4aec077818103064a5a88ec0990c6205540a983fd009a43ee05780eea11344445b28413033211c4523821715fa2aac0c1856d211215d48fb876116c6169c28c851d16d205a488e9176a113104c10b8afd155607545238183033211c45b690fb0ae24222888c413033211c45238573222242ec8ca85ad16d2141c3b0875b16da2dbc2b386d323da1c04416908d1062450443c888f25e31d0437a871f0cfa) (ReplayFast.packedGroup 6 0x4e5e24b85aca72b14bc9c9c52d20d14e461c285aaa5b3143496c538f830a47ba9c6c4a30b594e2e36d86d514fd436686c87dca7131b4c28686f8a70b352466681291bd14a8e2b192498a2648f2661c563198522361aa8187111a0dca5c5c5610daa4a8c2ca4199812249240cc8b8b06964e129c3d18f22214e165c68a4f0a3608649c1cb05030607548a953818f6249d25c5ca4f17164df60c29372a577032c6e750bd8616196a69cd0bd0541066692480910ad24aec10c8d39146207540cc937d14a94dfe06583991bad4df693a930fa6ee1eca0fac67120dd06663b3821914621b6c28681870b0a12cc0fa87b30f6a4234421883b09820ef41cb930f1492148c254819907f14c3e1de83bf07322934525849722371a3c96e41f5830e07d41a9934e9a73024495d8219249234e48fb85750ece143c0b48219044215a488d906b139a2bfc0c2807722962c042518671261d446e8fb87670a1e05a410c856923c22c2c57f870b030a446c8a586cb24362c0269cc09126fa05a42b4906b1a714df63b381690ad24df469ccd3916114df60c181690ad2446c369935117294aee048834b257505fe2bd8671089105e60bf801102f10c6e26288370fce0c6a44cc18511314aee92492bb14a24dee829937990964dde846921ea5774aec9244d39830a34e29b2c56926ca414a9bac6d30e454bb6253814ea57706140b492db11322e4289ed18b171d03de0c181d50a1e05a42b480f7098a20b441b90b70f5e44f40f951e183aa05a42b49155257d41ae95f906b24e9188e0c181d50c46478495d811d25d94dce0b38898a6e3012c073536f817200a29b6c11708dd4dae38084d2a6cb212c8838cc2a49302449248219143e2acc1a59364a6d30efc5589367892e1a4c35b53658ece2adc3698a8b26a22ae49b1c70126014d86348874ea6bf150c2d3524981220d2c924535da0a221229adc48d08d54d661ca8558a6af1b4c5a353558da64c029a9c75d26a30d849a7c69120e54d1e2ae8592a6871a3c2335067a0ce1d12993c50304194bae3f687eb0f724b7e44e8b3ea56f414c951d10320b149265599249156d16de2db880507394a1e07c8130a4cf03e40f95249943e2ad4829884d10864ada91dc2711fa1486636a9058a3070614663509d900e1f0a5b2cfdb097e392a555d16522ba1cf40b983b78bee0eda4f3c1d503e90cc61e8850481eb128c85d409181220cc407a8525213a16bc2578091066203d429285ab0ae62d9455591d913cd42760488b6d8ec20d425b5c0f921112d9e2b2907f25d613025b1d28709812bf62b9887b894616a240ed28709890ed640988808663024407a821d0426279c57e8aab03aa0ed45b587a708e22db45b2856d01960cc45b1849710f62d9a198c09101ea08744f38aab16da2d94065856d076a2dac3d38471066215d41098afd03aa14942488b6701f2101c40e816303ce2dbe3d290b7245a291e52381f2903b15b426a8397084e20743d781ea96db0ed40488b6b09461e9a5b5c3310ec202425b4c0b101cd24e61e6811521390ed604883310aea03d4555821315fa08744f3852516d247dc3b08b632142169c5b280ed092e032c1cc8b671bae03e41da8d4f001a4a8a198c0f501222aac1098afd03aa2db48c18330926b22241a9914686630244198857101ea2aac5b6856f04262bf40ea821d13ce14943d390a1153a11c424b8b6516c62d9c065887b880e03e41df845d24922082407c5c50dc90cc61988b6c87670e646eb85fb07651f860c381f287d3032c6f2433181ea02445558b6904262bf40ea850d2265024607a93270a422dac49a893907d20d442bc83310a26203c5b18aab0ac64d3c0b1817102e62dbc90c81cf00e6025404489e7005212142ca88530f2e024491d887b0262074c0ea80f30fc148ee06180cb16ca19c483cc40f08a102465b58aab0ac603d499383510662144c1f4852116de48640e7809513ce1654426880d1096203c5b18485269e058c1cb907916ca0eb4048521996de2dac555856301ea0d4428983e9031a2bf40ea85951db621243aa90b724752dbe07a934f0356058c5b5851307d22aac2b185951092212c8a0910724ce2dbc9128cc30e862bf41a9905c901f2dac2898aab0ac61654426884315e22dac555856301ea4c9c1a883310a260fa440785951096058c2bc852122c645745b29219072e11c4256907913cd203e5b58aab0ac60cc407a8631264e0d44289857907d2148426a916521ee1e841cb86cb16ca48644f386f9019621e440b880ea4af330c91ed0830b29464e8ad8594a1d31b0437243e9a64e2dac07a893512724d1c2bc8aab0f3a4d3c0b981b3036a464c5b183e90dbe1b842688255247a121423f89e716ca19c4874523da69e2aac5b5856323262d8c28885951096441c0b1923d26862d9291ec0f5264e4d1c9a7817307d21b8412a84d10dbe2dac555856323262d8c2888595109248b40da81b30f3a15e425a8935127219c48378b67077e43a411492df0b1a114407392158e2202c2874c4a7052e112431590e887d32dac555856323262d8c28885951096441c07a9327269e05cc0b193470af214848ae921507d211c4242847908fe279c5b38b65041e102c57e844f03aa48f21f4c0f5264e14849a3857922ba2aac8c9934f036a06cc0b9879d07d20edc86b85f1052d0fa69a380f5264e)) (q (ReplayFast.packedGroup 6 0x4c12859c5790dc242cc8ae47e7a43e05bc41b87e706393c6678c8f5d05723caaa1bcd8f1eba0b147955435862639e2a19cf2d1b220b147af4fa79f4e3f5415a82b9056e3d3481982db1ba150c618f8f7ea85f09bc77e4f0d9e1a50bc7e082b51e6950be15c82bd1e3950b600f817c9e1b3e6c7c382c31e193fd6058866301cd39367fa8e4d062e3cbaa15d42b1b020ad46d6542b85760adc78e5429804a009c5a054279b3a3e1c1608f0ca84b17e41275423809205f2a10c013002a2d02a0fc56d019e07b20f7c5710a3a16aa0f2c1e50a5e07ba306c60d0de550762b0941b8a261652a0cc5790cd61b8439e541789de1d42a0ac55f0b25504e02680af01d1504627891a2992f212c40b91070ac6325aa07c515090a01dc2cc9191222120fe41f8626a81b08e411b8292a817013c26d5409809e014c26a53958b82004c2e881750dca45928e1c21523854e3e1d18380a6bb061c289835b272a4a6e9ae859488074a6c20186b4a4f7210c8c7927aa1ef147c8b190f70d96058c9c7540788a60a728afd15f03e550162b085928a631edc41287b50b0a03e41df883b0a621172a01c69920e5500628d819ea7ff14742b887670b5549ee28d905924f6067a9f9c51d0ae24fcc36190f127e94ff636193fb8bea1b929f8d15d27e245929c8c38327214fe60658d79069203b29fbc1df04494fd637285fb09a94fce8b2915d02b64fc60288174a0cf0d6c8339274a30b12b431884008c3b097430e4b438df22d0c3a0470f8e1e43a25fdc581030a146c1df8077249a2fec8c253ef88da11ac280855504194fb628f90f68c83190420b43db87b620e2331c049009a135207fd39901fd100e3858663254103fe07f820ba732082c104819308054fae080810500514fa6047808500510b6e02582da968b1d345a2874ea7cf4ad414953e58a2a16527efcfdf0252376a9f1c09902a54f8631388410f8545d610a9174a58f0e642ae907f102e4b1a9efc6310d6d4f760ef8208a7b713c428083fea7af12841fe53bf8892154c90d53b9a0b2440c44b4823879a041c234481f85863c420d0c82323e606821c0c099277106861a5832703424eb4411881f070128fe2b08a3e87030e04573539983b6064410352cd895a0552957c1db2599491e0c891a2a3071be48d5872690470e040d0832714560e040d0918315c90e06411832703424eb41c081d50696061c923816722a64e642b48be6a48f29f48998a82a34b0d848e04823a34a208c1c08563064e06849d681d50b2a212442590b7211a487c93a92ab248e2a028d2c8230ac60c9c0d093ad271628fa411c38107b3060c9b94381870a0c9c0d083d9234a0e0441151a5a75a0d7c51c8a370ac61b6c95743d9864e4efc0d0838327a60f625c5c77f10c50f665c583d9275a0d2c9eb4b8b97160f649368a3697174eb438b874d234a2cc451b8b8b16654f66203845ea7af29fc9468a8083430e0c0d053d58d9647ba957c16f255d47ae28691eaa06b0d6c81a52e783264b9a9e4c10904114f062b993c8903b05a4287839b83aa45420d0d3c103420c9c40e93d5146e468c278907d14fe0e141cd8a81251a4f149e853d58db64f042b4816f26a14f4e0b793cf8ad24e9e28693a6a6a31434957481da78206849df83270ece4f149e893cf26a220729e8c50d0a2e29929e7d3d1251a4f3a9e8c34b27154f3e1a586e714fe05bc70b481da78a16145408a6b030e12cc28686db0ad205bc90f881d105a20e41df83db14f64e5c24b85750dce39b29e0c1a1064e28a428686db0ece4f149c68a23144a15949e0517586c60424105439b873616ac27784f122e94d8e1da86fca423148c25584008737151c2a2836707360d9c3a641a183421d9c411d3bf07b3059c70c41a183420f642a185470aea1b9c57386d50ece4f14565938d15aa208c1de83bf15ba125c90889c3090240fa411c767278a2b2c9c68ad51046270c25785af09da484456e8473207d4846234846702161a3c54a936315d1208e3b393c515964e3456a848110462b7424b903e90472b2c03b8481080e4844411845d01e603e454a938786c60822908c51b270d0f663b393c515964e3456a851b0b5a16ac8d6939708e213c44e18add00ee0efc20383d908ba4e1c41143d981e603e454a8363041506863b3938d278a1b6c0b581a124222b220d0c16b0db61d9c28d93bf279e15d48d69397030a4f4403b81a10f3642341ec53d18a3627042c086faa79f1b9c70b53cd8da648029c6c57327194f2e29184ab0b5d2076286881ca79312942d653c7819615b40f553c58a4612a42d7524d8a3649329e1c11704114f061cc9201a402130296dc16b25b54efe19381788ee70efc3b95125a24a13129ded03f20060c4c7ac53bb8cae1c929dcc631095a0ff29dbc2b5058236a20cac15703294ed62e286e8a767013c9d8c5fd04a94eb628993ac8df712cc1ec882d106e423441c877910f206841ef86faa2a3060c8a8928089bf01443c243d98966137c26383d903421e643bc883911060f5a1ecc3d907ca20e443b86fa8ee701dc3b953af8a5a16529d6c50d0a3629f29d5c60f0c1a141216dc5f905b60952908c56524214ea62b293a78db64aba9d2c3990985443688690fca74746ac87e53a18e021b54980539f8daa4a76380929d0e854e7637c91030b254e6e28d8b8aa7332f9c54186db2421) (q (ReplayFast.packedGroup 6 0x54562758558aa2717d42fb84da810302048d9551180e6054aa87c475282946460c393e523225002a86c5f904a944fe1ad913ea3df061c8f7550b8eba0e22a84c5fd04a50206040889aaa0f126c23552df8f6a4b7aa82c3bf29d1540e15282ee99f740bc1c18ef888db33ec2368115822a00a2a80c5ff13d553fe23f8483135153f64449141236553ee9a98a80a9f3144c2af86db211d53de15a8e92a2e745cc98a54f586c24c52a79c657019a10a2a62c4932989106e2779314810344a4846856b0a1a1b4c260841b0101423e23f8399211e164aa78c5fd0dc953be8a092e48e3f195c390441b88361c7a9f2c55f27c953b686e81c8a9d70dcc8c087f30a7644a48f254e9880e03e40f9931308b9539e9568eb2a9cb0d6489794dfa16e4504a6f54e385f60de2a70c359230214ec898513f830a067c8a887990a7644fa99cc52d2671451e1ac8377229a1fc429d9146a9bf0d64a6ec7430a764a02956cfc90b4a3f423abc7572559536e36a86db176d53661c984b70a09535e2c584b50af21c2c05854d581b6038401452a58a4205c49524b638a1a2d8aa69d01b205a108c6e754d189de140c82a4f199e32534416182b51f6553467f382bd1f253e367c682c5056e3eaa7c6cfd7057e3e32a67c18b02c14cbe277932ea99b097c1305323820a0f2499154cb8d4e0b6c14b5169893645a28e5c4ed2395532620083fb0be21e12a63c05f008202829a5c36b26952d262868b4891ef12a42d440818966159441e407f91ee23e4014400180fe000404054c58d264d02a61c56b29831b5488b4cfb822233ea900c5170aca0e6436d9200a7bb0da49ee54bf8e9a2d1427790b2a97b1bbc18754bb8da6445a903c6d5240d52e62b58399279952de28d816b27514f8e25693e2a96b160c8a0883928bf14cc3a153a58aca4e922dac26d0b6951762b1929aa427061490950e78a36439a94bc511252d496628d925884bf08e412f54478086511a967c55d259d510e138945ca5ef142497b51118a361bf2204c51b22210e3e1c78408a88315cca2053d1831a510a030c06128bd34060598d0090e7146c9e842478b1621ca117c22f048d216e01c885aa95f0634a5754878a3a521aa1fc525287d466e2b7919aa9671434a56536582de4d92a58c21f03dd52be10891a2a2e71bc437791730d121d3a875c4b521d5116e23c83bf08b5118e2ac80bb08c552b6899853b09a552ae0ef858d0e2215ec2ac54a983be0812a53c76503dd529636d86d51321449636e9124a5230e441ca9290a94714742b8915ca943033c45c549189425242782c3910b9e16fc29086e522b9345e0d485049a0f03cc039814a99e712b4a48485199e6345c4288f0504e2341aa4fc0150046039c07784a702fd5276a4d8f9f05863e22a4dc2b5057a3f32a4cc50b19f9525e3888558a92b12340bf5493a92611d423f8972a92725ec23c897082ff0e441ca817ea9230e441c980970a4e0feaa47c49b1e4d3db66d78dcb0572367a793c39507264d0a68bccf31a2e3c9c1338f6ca68f15749259346a91b033c0f24e0d9c1a0c4c703548b92ae0e644af5489930a25e41cc8992a1df124c87754878ae21352442c0c901962c02393c50f11091c86390852d0e4d1f8607c87e0a32f14b429d9196a90b0ac432643bb809a17dc1dd548389022e72a40c68d0d0e1752a3fc96f12ce4d74486484797722ed49ae8b12846308c4423547d984630ec1618c28a7c30f4c9f04cf59916304415b8c7e988b145c67a4285850a3112a3dc095044d515e1aa8a8a990b0adca2b4c8388462dc230bc61704c131a60da822684bf171c12f802898cf1844130406380c6017c1784c659906319c1328c548ee3178c3b84c458c222fe6031826097eb18e41504bf397e631945fc826718992fce5fa826504d62fca5facbf504e2311262bcc8518ae31141398c6898af09b41328c56990b3134642826918c951e602c807c8e5f1cbc37154778a224a6a304c05b0c1151d605682a0a8e718ec15054718d520ffaa37c11b060551b63018626a8d718e4a03d4070f791826304825880bb01743028258a8d307542b181e6a8cf165c2cc852b09c211729a3c509268d51962c3858d0451439631388410f950bfe87282fe9937326c641827318a9518e29285aaa8c33d1481282731f9d517e0d48194a8bb0ad4a2dc03119f1432e865865aa7c3180c9f054578156515a9f0c5df27c2516601b8cf887eb0fd486b54578c760c0c872d0d9054116d602e86050606439412c45b18b6216d432d4781900e1e027f8c3631fe15156292821d23294f261df847908b93fc610a93c88d17396479e83111fe10f2e34583cb08cd514e2bb840b091a19b4606c3ad08910fde2bd8c0c808f0fdc2f8804707714a1e23b92869cd30acc7218e6905b20b747138d5d006e09cc96854518a2211e42c940b782b202dc01454058a225012a27c5110b311f462ec87d0a85f126c35952c78a4202340b981c89a030b3402580ee8eb31d64385936099eb11fc9634cf399ea09cc136827719e533d667a827504d2340267ad42f19e9513600880e8a897010c0515449804600540775447836602726adc03b007e00dc6ad52cf8a124b3aa22c79710a5510e1088206a883122c2d3543f843e41f2a1ec5fd049d1f9e36d87e6a877012c126432f83420cbaa10c63d0bf2508412a54398162) (ReplayFast.packedGroup 6 0xed643d81a308120ed4acd84af21762b1c380935515810ed60d18409095e0ed249bc6572b92479c39243b590f6068c20490bb157a146c0c185850ad62b0436994b9076a2aea204c87b1585068e43d81a3126e2ea4af381d50306225c42490b703e603cc426918f094e54442044937834621ecaf381d50306225c42490b703e603cc426918f1096205c2b19275257e4ee48c88409177e2edc365816300e64d2c0a5916902a613bc0618bb108e224dc26c41a3832e068aaf3c87b2bce2b12af4d5bd03e5579e0cb95e68347579c28995a91096441c0ea884d231e212485b85610345579e43d939b144157962568400abc7061c96984ad22c20532af0c6cb09b1068e8b081a2926f101c49b52d995824a5c55d4d0781e64b620d1c1d50306068c68381f2a5b31a4483b522f8a4e158428992d9279a56940b1839708e248baaeec4b30daa158428985852bb9577e04a8154abbb061c37c95a5279a21dc1ea8838a24b159c89255db8c9e3db415f82c51f1157661d7844aaaa3159caa855d7894257561d1844aa487145c92155d3894e05528fdc37523f607aa9d7d3af0e855746080814aab9f14ac0f5533188724cc2ae6c61f0ded572e25290baab9315b406781eaab8f129c2265571aae20dcaae2c1a301e65442ae1c3ad09b54a4e949884aab831fec90e55bf872e2d8aadec0f302a144d62b386d3226956c636986f8a363441c89481eb0e42030c8d855a1819207aa1dac523076920ce1cc88332529567e33180e880ab0eac86e866328120152ac6cd3b0d1e125c2a1854508ce13fc3a5529588e64a52ab9c407263a109a8f1c51306b2060ca6f9197109256c48344edd8ace478a43dd58d06e221ec3b4959f2b3a4d741ac8edd15d607541b9957322621fcc19a852d220e488c765559fab1a56748808aeeaaeb189437b53d78746025c9eb554b8ed254ca43dd54b0ae621ecacf554bab3a56f4ac6954b14162f74a728a712b422f54aba8b48ab431494aa590bb0ae211c447b8497178656845e7487b8a4a21eaaded58d238a56f4adf94552b8253945f58cfd15dd570653f8cfd145956feade91c52a962f545a48879211a487c56c55bda38a1b54ade84a528aa1b9c1b88ed906a20ccc33a80e502aa0a1cac855bdab1a4714aa5958715b652cc5eb55bb89e61562adcc6f723561c82adbc2870ee94e560129394ab6b0eb4a5155b38baa1994a42c40d29095636ac0959d2aba5632ad8c52f0b2956b637385530a8a43a41d695acab5f154c2a29163074643a4ad6c5f5089156ae29b852b23c956a62b08594ab4f1584ad2c5132739568e3fa88430ded567eace83712b3e568c373832d1db2553c9c555a3a33e42ec23884a50916553c4d88a692b4229e2acfd59d2a96567aad0c0f90a2e0d540c3853103f1567eaa78a70ab3b0d54a75559b8eb64e32accc2af068d53ae36a83730fea210cacb94eb0a5e4602acbc4e30df155c6ab891809a7b135469e9164ab2b479c0f55593895a1ae2abfcec119e209c474940a7a59a029ca6a554baa9655fa5b7c0f9080e2dbc0f5480b877a202aac8c2a505bd55feac0958d220255faac7d1fb06f155feabf85710a3a42ec1aa8187238a23dc24b89c7159e55a4570558da2022baaac5c50326955626257875b0b5d33f628686db19f945560c1816703aa15b48aa9400ab0f0d643809130aaff552cabf910115cd55fe36d957e99fb075467e55858656476a958c47525615606289888caad30efcab4483390665602ac1c3992b01451e1ac9146aabf101caaf557f86aa55faac0c50d0aca1302abfc50d0df255f6441957b8ff60dcaabcc3a920b555de0c795249bf336f468e811d1bf1451e8a384e3215955a607c84072ad142161599084aaeb210c96f554b86aa061caa5557386b253841b9957189c64cf27fdc56b2775398e7fd8e6306223d32ab7c6d50db62f9a99ed33d0fe955b63b0956b892e1e9aab4c1f92626557aab3c18729c142b685686f88c97192c20b556588ee41faab1d0990ab155861ac92e488574454215555f88ee1172aabd55708552dae240840716d555763ad934f86d64d3a8ccc51d23311aee1c986baa52744a439043df87be20ea1dac4b30a364a4c37c83bd0769556e03b90e6aab3058ca435533865a3b6a949c51b0df221e4440908d1a42130494981a288db146c1ac9532878b0f1423653978eb64c5269dc75b0d1e125c9cb8d3b0b4d126624c8822aaaf0e5c36594a2aaab0e5c21255538c621acaaa8c16b22491f16118805b0f8946262b5865706e646043f9853b2311553e1aa8183033e0dcaaa6c6e122c9552e2b594ea833f146c3f887f50fd2210c8c7832120b20c540cf554981321002419c8251065541e3479506aa8f1704aa2c5d10dc9550e33785fd05bd203e2dc880eaa8316fc2e786e4aa7f43cc13054d98b8e173c37994d8aa7b11bc35284688927124c08c52cd812e4b32521cc61183e0c4464a4079948601e44d652c980a64b22a9dc07719e154e60528cf0aa6f013c1295535a5d60d6c19055338df221dca6ed0b722825372a98c04f2a1954be275915caa5b435ca51552b8d7e1b942dc86f2aa531b1437955278a3a466424a9486aa4b0f2487555238ebe0d8420d85aaa5870fcc96155218bfe21628f1c50d23c5547e13d82eeaa3b17e4129551b8b76172c372551981f21172a8bc05f0139))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c75d47ed8af252d443b86fd0df2187c365915d22ca0d343f6832504ae548414947ed8fda1fac409889d28bd4ca6253840324354c9604088332b0248e4ab38aeca37b21dc8de8880892b135424a9164a5031a8417a5193a3261fe2887c04f049943d63aa870b221e18cc33585ef0e790f7e0c185170b0a537c1ac906910ee1e6494085330dfa43d41ef87b4a64748bc1b9532190660202987c0970c625034966c527012e4f8c9669185015e1aea0a6c0291a6202c42ac80bb029948de3aa9236a583025c2bc92a524a64b04014511b812e446a917c513245d4bde15282eca5b3061c1aa81f8a583535cae852538a4e05cc02a523786563b6a8eed1dd22c948be3f887f9237b45048ad93aea36314b48985161a47202023e0c579096a1c44398833f0f82457288dc18f2645341e3f991072449228625692690a064644ac2483d8ce2129c35a48338aea1d8491b47b983aa46023abd1bd09de1d5a3b7c6cb233110260b58ae8833b15e496040a78eaa1c2c90d408190f602040c380a7176e1434259819d14c210245dd8525095e56245df835b158a07543dc8b9f0ede2d4c04a815301e64c3c0fd47b990f602040ce8a6108122eec0538bb728aa2ea42b294db0f71102643d8081030e029c5db850d096616142ae8409173e536c1edc6f907aa56941ed88768edf061c2c2862526c60ef41df8bb10deb0434992440990f602040538bb7033a2984562818703aa414c42490b7106607ca053d1c510f602045dd819d14c22b142b185130b2a21344218849216e07544b4896b030e517495581f3177e0d4c079934b0d220bd492982f30a062e7c15792c7248634d45a9828104b64472040c409010220f4a2a80a70a1a1b4c259887b094e1bd4683876f1142296e43b86f89143061c2c29141107246cc1de83bf22362ef23b7c4a703aa1b4c2b38a5b20a51bd604084a7107a029c28686d30ace161404b8527030e1dbc30f86f5114221e40b193209a0f1024040883d28aa21ec96c4409810220f4a2a8409014e21ec68395dd15750f5628684b30dea2d8c43b88811072456c1ea85929a0f020441e9455081248bc053483d814e02040ce887b0b0a129c51081d51a0e15ccacd8a630e0220f444d91b2907b143436985670966441c846883d098210141cb91610895341e0ea84a70a1a1b4c2b38a5f2b52296e97b884b072e46c2053c87b0102029ca2a8a5b158207545da85610a2656a4425910722c221344218849216e129c99c8b9b030e490c0f98b4f01e602540a64a5b8102515443d8585094e341c52d856f25b2145c9a286d5251a061c37c8bbd10ee21e489487230a6620e41de83bf2237446c5d752d98ade07542538b9d030e144cad48849109642dc88381f322c256f252dc081094e341c2bb8f05096a515443d840911da144c2b08abb0daa1be4ad2887708f2450455f8a5b0b12102c34787170ab2541c96e81e303c201ac28092c70051341e9f6817322c64f5c68385ef2a89428e2c4840b28a60f2c84c85591047208c6984d078a4215dc25a93ed0746025cad7817107f613e435d80b1081e575a053c081033a21ec52e95cb10f6067451081d514be158404080a714ae145cad4884b220e458442490b7094e061caf440a7810215dc0ce887b27da428c0b18a5f1442144cad4884b220e330a040c19d10f6029c0408a590a4a56245d59127157922868e595bf07f51ee604b84ab0a1a12cc2928585030e4b623a5c10102a50206053874b0a4a341c43d84af2b121ee428688a12972020252dd1b3158d228628686d30a4a15ac04b88a10df24ddc43c48a18a1a1b4c2c28ac7030e46cc3b7889d0c3e4ca2040cabb1742075404047b995822ee40ea91b306b6061c44e88a110861ee40fd80f310662e6c9218b4f012a054a419c0f324a51d2e0538d07033a21ec52e86d310f6067451081d5095e0204531875b2b124f142d684ef14ae15143a5867d0d1e20cc52d40818b0a1c040404d07a38a029a1ebc87710f220e489485330e45029e053887b07ae2ed428686d3096610242b7819d14be16140c38d07095a025c29392d98ede187c37a8b6310ee0e5c41c83bd07f5341e5da850d174e52e45ce43d78a26029c43d858526aa341c55e8ba5030e12cc36992f72b52212442693391072210c1eb8b969a0f144c96c95a9267252b468353399096441c42490b703aa158404b95e29a0f144cad48849216e07545cd8d0726714b6656092d9245f1b4c04b922ea6ab144c053819d10f62884a568a5ca63b0bcc8afc06904c1447695280288bef17dc2fa915c876b058c66140a7876a15bc0ea84b5033a21ec9a28a5f12ce258c290818723161b545de858b263a0254952915f0df2145c5ce84ad27c644748c880a6a2bf075443b8879216e441c8af531d92c6259c1958ed906a2546c1b5934b0d220a942818b4105e6073c09b95429a0f11fc98e8187255602440f983531a0d46563b48eda8ddb517453143b5a68a10220d1c51323a1067643d83b503462eec9aa93c10eb60ed443d8bbf076a21ec0d18bbb26aa465428e8bb70966467c5cf851b0306161456281d50ad205a41ad94dd25021e6441687b50dda06729aac3b510f6068c5dd8ba9095e42eca5b8bb6a673462c5dc43b5876a454e0ea851b0306454a98ec0cf0cae24dcae4931d267124de2b78936a32313fc27786312a91) (ReplayFast.packedGroup 6 0x212485b922d03510e96a299562848f175484c91b88353101c0a6c0f9148d041e205848d2685029e20582468103051c35c404781020f3c0f3814d28aa15ec053810700e60254023896712c62d4431283a5078e06a40dc8ac307aa34d420783da878f51545a8862515860f1c1eacbb507931b6c90f8ca50ded0f1ea2a8b510c4a15ec290916709aa1b2c1cb83c9077e2ebc20583da874b0254a2a8b510c4a258c4b3807301ca03740a28137158602445a582410fce2ed4290817122ce13543658397086a0f241de83bf0749011e0f38107012a0fb41ee80a7010205341e784a70ce21134023876d069a02441e38625169e4dec54f43c78a2e0f541e38e8b058e3bba1f6c3dd03ce041c04a80a70a2e0f3c06183c7153e18941eac5851582157436d818707a90f760f38107012a029c28b8081029a15ec1e7832b07ba0fdc0d483ec87ef0f3c0f3814d010215ec0538517020e025419583dd0a4202340e5916709aa062ca848d0d0722129c1ed840b081e0fda1eec4f902c606a41ee44f9811a0254072824d026e051406e85210396459c26a8501031634341c8843508d20fde5a5895908f21a2a1f6c3d3094e19c41ed817f089a102c2078d35075a172449489590c66189423c901c87bb030c06e81fb11de23b469a43db8af627721e4c5170dee429c1f64107879e079c0a694550792029c28b8107176a1b6c37c81e7029a51541e78bb510f2423490f8ac2820f053425383cf03ce51541e4896312ce029c28b80810af6161429092a5030e0f6c0b983f72bbe4ca40a980dd177a00a41ad810707ba2eba1fbc3cf03ce0534a2a83c9014e145c1e980810af62d4419586250dfa4d8c64c88770a6643d48a0913717790f6e95284a7247e577c06e93388793029c28b814d03ce129c1e495df01860f1c1e480a70a2e0f3c2c2818707ee2b04259855d0db60f6a1fbc3cf029a079c25381530102061c47695df01c603740bf80a70a2e161429092a5265200a4563810706b62afc1eec3bf0fd90f260a684a7014e079c1e7832b038e058c0aa832b0a2e161406180e501c607ec9908a9f012209341208877030e33dc79e8c5107ba20e21e3c1d50ac6492c2ca43a588d22eba0fdc563247a51a2053c0a7029a079c04084a702fe07ec04b85270d5e0e049f18631230a577ca0683a7074a10d43d084f309f20f1c1e480b707ed1abe2938097065648fc8ed850103160fec1d3817c83f7079c0a69455079e02045ce851328aa2e7455d945d24722e82053c1e70a42053425380a7012e0e8c1fd8501271e5612053c081079e079c0a680a728aa2e745d08513246d029e253817f014e4ca49c78950814f029c253817f0ce214842bd832b03f6025c1d190a923b507ee3aa895121ea1aba0a6c3cf010221c40fd8081106621c40a683cf11422b0a26fc4f7031e46da0a6c871079e02040a681fb90662e9a0a6c871029a145c04083cf03ce14842bc8833158607540c384df177a0d6c0fd88770f4a1be4365916502c642d20fdc51703f5137e1e78871010220cc56181d512c6259c0a6851707a6079c29085790e16137c3aa8aab29a21b2c0b186f910f2441c85a414d810220cc0a650b5869a507c04844df8e1614842bc84de90e30f3c43892c110e2163c0a68513079e020423f855f29f2164c426884324725324a2e8ac090e3163c0a683d30a26079c1e78081216a255c4aa8abd0ac621c4a2e8baaa16b163c0a68513079e11fc2af8593109621348838843216a4a8404081e70a42144c578911aa543144c94d8ac6a16b02040f3858f029a144c2af847f0b2621343858579108614841e986f90d961d5455544df8eaa4a84555414d879e137c5d38ac3029a22865da850d02de4ea20a6c3cf09be079c5ce809712c6259c04084b50af24a9492987110a4e025c25692cd0656073c27e814c89bf2284a6e81e7216a137aa64cb491771137e04b84ad29920e049f186312bbe1e841dd84df0d6617fc1748292a993149c195923f039e1404a6494bf80a20fea987c6db10e942d628983cf216a52fa88dc579223542d60f380810af2494c04b92a5261e079c256855f012e149c289832b039e1404200861f2169537628983cf174248dea2e8abaa2370ed48b248a1879e446c5ce81e7114202020a6c18f0299446e04081e72236025491b511b83ce0f3c04094dd172e541c88d92c1a3e62e9288dc95512ae446c9605507879e079c289923f02c62af492bc56324ad53762af851303ce0f3c04088a112a625444388b9b275205bc55d48718eaa1c2c2bc852115561b2c20184712b4907ee85b9141296a07ec3a283bd077e03cc33e8871175d52fe5d5945d157944662779118a6c7061c28b83cf0b0a18949b183bf22d22eba990d243153d1bb6289945c83cf020441983cf03ce1bb4990545f82d213120f3d3210a36060c0f381d502ce49543cc879b216e441c25381f301e6054406181e4a7af1d5476d53af802600940ba41e7810220cc0f35161a4f64b7a0f3d321079e079c376ca5f0a26458437641e7a642146c0ea83cf01020f645d3856d02ce49543cd910703ce033c9bbc34d01214d5605880eea4d313bc934533f8e161d54a5f419d8d960672990c3cf22c22b1c990935d15854ca6385875526514ce6290933f09aa0ebc0144d07a262341c1b95325809e05f21e7d101264901c61e780709027)) (q (ReplayFast.packedGroup 6 0x30c0fd527da4fa2192884d1090b2d453e079811f229e08325b7c1d5019611dc5b7560382520de27e3c10927b93de679c8f7904ca3f1ab00c439282545362ee914ca41f101c907845c998b00cc66255ff8aee0e8c22455fd86de045c3a985530aae11bc280820ca977159ca5d50918136424293bd2770b2957ee44b884d2427463c90955f982c646629a8c23d04760d1a2b2c56526a157de36a86db166552a66b4811d19c501960c78064a70f4e1c73f4f0b857e3c2a9c3ce9f057635a28eac6db1385137e0c584de9427083c8ea4a118426579a4fdc28318cd06be0e181af0a0927b610c938693ab063410994a8938727b44fd89ad26a6284a4d6c9ed13f60d2c50889c30e021b54986856f0e4626b444494af228246cc4ea55f58daa40baaf8c7672789283e3b3938c9407280c507837b1fa1283e7ea8a03870a0dfc7e349ed93da270c50788651406284ca89d5c110a5280e501951313da283c2898595109242dc4e1905f24da2752a89c9ed141e158c4e14a078a264522501ca11138627b44458a0e93db27b44ea9101138527b6af88a112a2657c4508876124ba26b41b889ed140e4e3450187f5243927b64e195f114221d8492e837108320d344f680ed019e57ce1968dcea4c3084c0c6875b24c2518aaf8d1872aba284a231c4630ea557be0b395ed86ae341a993d3270ea5280e4218197045a1d8428d86f90e221b2c90d8a07069a280c4f6516dab9245b43d25513a4da284a501c9c3019e280c3d4918f2a26283c28a9212aa27065c0bc89c3019e0acc20c80ed02ce1d846b04a0382ce07924f0d15b10c916de33685d4871b437424a407b871a16da03cd51309b64594222851f126501d603c89e100f601d4501407980f229921dcc5f1077151d631c9474abd710741f1839cabd3114c42255e78a4a16ba22cc459090d578e27895d69d230c4418a8e90abbb19d422655d7a18209840368504aba3129c0a95483a90627f2ae5cb9d08f62ebaae1c1211ad156fe7608def023e35e212cc4bf1ec100163e587d704b2001415055bd84360d2491a55bb8be218caad7c4ab0a46169aa9cc21d28c530be28c8c2e8117149c35d802901160fea9e1c11b00ee54e23acc36327850d9e1b38758aa9312bcaa455a78d261ad20d4d22d216e07540d455738ada4664a518163072e55cc0f24103831e083c08182048943025c293857707464fb4250925307f605c435d80dd22ed561672f83111fed099e13382711ee5558e70c83111d9555562f786e4aa931d9c2d75545830e5112aa1c23704720c9c14755218ada15bc5ec54698ac651a4a8cd1071096165aa88c6d52b4d511628992f2a71f48a4884d44502651e06884919883974e3c74140018bba0f940008781073902de3b3946280bf073c0e5805f008602daa83c04529f317cc12954eda63e025442c828ea9bb12ec25a817ca9a30d8c1c452f58e764bd2622c0cd18895326290817329d945d60c69174a8331a4c17951f58af250648fa873c8f8f1774118839d10021f1aa63d21f02de20dc3d781e4a8b3118c99340558a3e0152a29c7af112a43f2a06d1db192546363808359231a0dd29fac5130b31117e916914108bd1dbe0b1876ea7c714842bb93f522cd4ea63af81ee9c4b0b2c1264d8784e65162054c0a901a5356e6ad8e251aa600f46c34e25806a00e471253a59e3e3cfc1368f009c43388418a8f44a71f3acc1398ed2a6c743cc198536186ba0cb20a6d22d216e0532914c55f0906165a907d229241d4d6e2bc870b0e794d660ac81748dd712d425c86eaa6870dc40235339821208340a790630326535222fd0a508bd4ca62f6863292531a4c49450698eba41a2990c5ef101e18ca989c011001a0c3c2e282608f07178c2118782a5e300b42ec8423229b0f941ce42cf859e5432285c355030e07548a644d38a16134a977c5630b294b562b08596a59b11f40fc884903ed0cbe197832ca36f0d948db5191895a4642960c50b27494a8609b94c68b07160c97851a9a15246a237dc5190df53fd625a8ff488071d542014aab8af22aaa3c1c0390f0514c623d8530a297143c8a5506986ca46dc34893150e2a1ad43368b408a5f1034326452b830e41a20fbc0f908fa4a842cc852f0a5613840fb93132a314aa6242944ea54311f42cb81f910914a6e35686a708994a1624f844ea4970dac9a4523fa50a212a91ec027002a05ea4f0c9e100ee2d5291bc5f310b147e69d895c304a937de38087249a9b35340948df6a3b712ec25c830ea37b0abc06051b98a5e4bba8dbc75d26c1465e28a818306b64a6c8cb852f20d107e691690b701f207e40fb84e525a9446e2c4840b091a56ec96e50f58c9e5552316c513237918a631686290ba942d607993c8a15312dc9ac43cb8d1e0f2a853c675089d42060d98294a03b27d464cc47d1731314678d8f5f057e36425a2c48508f227e2523c5bf0b9e1ba24eec56121f9254625c86e892530434247840b08d522860c1940090e3420439247eda6961da23d0c49f0d651abe31883f88797102c9ad43a5896a1624205848d07960e922e4c58923f114ce23e80f909f348b485b853b0a6e291a1d7c3af09a90fde20594c487db1624205848d079641bc3368665048d0f76242807725510f6e0b193d4822b10fc21b84668223044408a43d59002217a1e7c36b16890f1e23e855f0b26) (q (ReplayFast.packedGroup 6 0x32c0ea87b120ad1dde3bb93628e4f07543935633a1064f1ab18d2752b9e1eca0e8c1d1068d07d62bd81f49eeb3df478083131ee958be1ae8388ac5b1b0c878562b8a8a1932b14cd131a06099467b531980864c62b12c0af20914536019914c8d071a0c32656239ef609cc7b4550b8436542aae7d107278d05ee021817aab7b4f1454e857103310e962bb83a4aad312b4ade55018b8a18ca053c0a7170d2e2610e95e696df15b45b74b8393e62de45c19569171151e65298b092c2a2e325fec1ef17fa1e9a961c5170a61485625487a6a1cb05ac0b38ab29d3f125c5bd4e9586720cec6684d1588724b0a499c04d1a291e4e2f889328547012c9d890e4805f0a8c01782bf05723a7c15987931cfd110e02680ed06a2039c22192148f273ad4a808d68854700bc74f8e95054600bc15c8eb9005e0afc32787931acf0accb1142a3805e0afc15c8e9f05660a8c1f28d671cfe51e43ba824d008a32f2a3cc28719c5439607680e7087a007c0be90b982ea3a86290915c9d2b0ae473f4d67805e0ae475942a3805e0afc15c8e9f054639fc3ba8d6899c309bc4c142a3805e3a7c1518033057239fc67182871d650a8e01782b91d3e0a8c3028e94854700bc15c8e9f0546338474a42a384c6359c2f1802f21723a8442f886310021dfc1ce841904c600bc15c8e9f1cfe3a5c151827d023651e46714ea184c6178c3134e959cfe3a5c13d8eb29acf178c8724ce184c6260c01782bf05723a7c67182b31cfe35a46f480452b9d260e30283e50bc64394118402f9d4658a475285e31d3e39f432782b31ace3a84143828919c2260c754802f0f26589474a4ea19d5a09341278011009e16f47508e08ac4b217c704804b2c490a7e01e829eac533a7c73e92b380a60acc959562590025892750c315061e3a82b13c5772815589601983e5073e453425e841902fa007c876402f85663a7c73e864f13061e4c02593b11d5a1784017880510c63a5475156238be627aa74ac26304f60a2474a8ea92c431814b0fc3e50c4d00be01782b31d3e39f432789830f26012c9d88ead0bc20a7c1f28ea90be60952ae7c1372699563e1599105808a093274fc2c3057a3a7a5b4c72b0e722da26b3c2b30bfa27ac5e2c9830f2518d631a8ad48ef71dec125c24b046126ae4d580cd019e26824d5c9ab01922892505c423097e29b231ac0cd138518261598bc517ba0a8c3e485f90c6a216402980450c120adc7048ea519c204a46b38ead097e270ca05873b1d7a033c36a8a0a9d7b1b544e34d678bf25322304cbdd05461f245e285f905661824a648d768c132f7415187c90c6a011465e80531ade0acc5e285f910b2354425f8d67138604bc3044d678d9617e4008940b0a8a151c39d83510cf6172c6b3830f1ad5359e184835d068d1f263e48d67056a358a3e4c2c1056e39f231ac2b32a1a2f12304cd710d5635e2151cbdd178a0acc74f8d69057639fc88282a300a65432151c2b3057639fc2fc873b0cf6546c31e8ebd0c6a3afc75a82bb1cfe0acc2fc88591c1600d4055950d008a338c2f385f910b2382ca12826305461f4c3e490cf0c120a7c74b83e504fe3ae2882cd69057639fc2fc82b3220a532639b86e5258b172c33d5105856617e442c8e0b2a1a3afca0580531d6a12fc4e180c9019a2b525eec2b301d92f16159898301da1e4a4c1c983058a0afc74f49839d560adc75d47939ad235d415c8d668f231e8c56d414d81f2075406482fb02661e443c9814d220e573a3d1c7a32c41226610e80468f471e8c4c18a7302ce2b6a3d1c98314e61e8c5ed889915b5283628d91568f471e8c5ee8bc524e628325e2cbc51706260c5398adb17a3059c17d80c92b1e07925e2c7a3069a2f720cfc185033d260e56d8983141a2f145ed886510a61fec3d18bdd06f20bec1a68b829307083c5e28bdb10ca212c846818d0f462f744c2898322b2487c1a98bd701fe15e4a644bc58f4649ac5ee47a395b6587c539920317ae1e8cb118bda8f47587c539851b220a42ec23884af0952125c5068bc517a201dc1df92c50d9646643d194a2a58b587c8738a72a20b4b148828a72a58b15bc9628167220e44a491291e4a58b1e6c43c86d5220a565c9628a72ac47065cb11561f8daa587a882c6d52209588e56d937d14e5433686684d8ac3f587c882d105042658868808b2aa20b2f6c289910510c9587e38e887b22f62caab0ec7672961586e28b86f8a6bf061493d44918a4612449af9340ac3317ac1cf909da13a08baa05c0532815585e1168229031a4822b0ac3551039580e9738504aaaf02540a554f3880e53ca9ddc79702654a76369929ca14b15bc9dd445b909248b48a090a508b544562b180c905f64422261c1690985079e11381e688c746fc1b687170a06118c1044725a22a1c923d5c7ab0f5e206444a87250e4214dcaab545fab9214ec7fd540183be1562943c56928bd4886acb94009a43059c69081e50f52441c8c787f3033604bc1bc4d21825a04ac1bc92210335220643c88811106441c69087fb02ce0794b01819a8f47058c1cb87a28353032c0d48791250d584e0ea93c6ac23010404f960f802e03a2b06c21920f9582e23d90888f471e8c0cd55658ada032cab256098af215628f3d1e7109d581e0ef818d041e081ab02c18d06d24822a77c1d506b207aca7787a4ab2b565487e41fb82c6) (ReplayFast.packedGroup 6 0x66428e82210aea188c4d283dd234a27ca311d43f0aea08843b2862308e2061c49291f706e2066428e90a1092e20240ea8a4d149654145244925943e47dc24b84e7955a139c558480983aa061c0b3927b0f6a1ea4933880916f51ede44287a3014e249408d82230ec2149485080910a4a15d42d387b71d3e125c3d88ab08f6f14942ba85a723ee11c43db8aad16de2dc23dbc0f925b21eec45187b7104a11541aa818702360efc22e8537227248e45c149258f4622144928aff143e08744dc49258122065c05388850ec22ff449294e5157258545c749259292029a3f0c197065a1f82442c7a3014e24944f8912107a627342ba8a8b044614943b090a1160203b44428dcf036a35849008b052332549c36f906d00220c3c6c883111b8927c669d80a6924b029c3d1821d044224924a4c7610aea49a4915492594621d840c28bfd198e2c123d1c0a70f46149491847a38f46029a41fca1f249a26e23d1c34b0ec22ff41978eda89571d8485084ab0f45100620083fd074e1aea3f0d0e502f2397a3b9c167279d1dbe1b98d0722621fcc0b7853b220e293c9e3851d2142292a311c5ad0f4e560a0fdc761214107de28d92550ede1be2053c1fb014e07dc31140a78fc207dc58481fb14a606140538377008e4904492877303421d9c76d47738fc207dc58480a7008e07ec529851d0ae24ea43b947e183ee2c240fd8a53030a029c3f0822101222adca3c905f0a3a15c493d87b48fc307dc0fd8622814f07dc0fd80a68ee70f745ca41f786a207ec52981f7172206146638b8d091308649ff41f783f6294c0c281f687db0db40ef958b23390fa63ad958c83f707ec1f491f3172107ee1f48b9103f627c41f68b812452212c8838489278e2ada244c83f1612075455b43ed907e2c245c6877316ee2adc0ea83e91722158c9f6817102e6058c2bb83a303f627c44a6894907da165ca348849018642dc5b984890fc22e1a1f6c1fb13e20fa45c8894d129211c423e808b170e078c1f64b79ac6648a25b9d17701152c0e0659229210607923b9c1fb13e20fa45c892a90ee62c2441fd4af06a11dce55b83e9109242dc82f883f012107ee55b8b731612061c1f48b9116f22ddc288877301222c0c97792f3109a03cc4219243124a0c9c98f81fb2aad2de63b9809112922adc5bc8b8d094255a25bccb7316120fa49b28b9096e71dcc8ba80909607086c3b9809095ff440404843e987d20d424f4c525135b084c57e43e9843e252c4f88a0f0ece2e040f78b8d0dce2adc07686db07d1252e2929548907f2e449a9935d1729188e584883f1721029e0538b9514a62c2431191971721188e0538b9514a62c244a585ab8a3a15c41eec18322c1029e0538a531612060c1ee81f717210f7604889f103061d7c6638ab7171a059c3d386230b562dda053c9f114a62c241b880a707ba088c1bb43dd830655746178b9529be1e62053c091030627c428d8b9123c60f740538b9492972c24aae894b1729029e1aa80a692972e34529835b103a2ada41fca53030607da3b9c371107e2e4410e88990ee5251e292821d2b1123de0c6820f22f920fe41f820f2b022c2241fc371008e1dce7e38b088e87061c97583248c4711c40ea8519235e1dcc3cd8b87220e122c31144ab81da4aea0fbd373156d029e0c180a7216e279c55b40a793e22ddc42484ab17224f940fb80a7170112ae5bb819703e20ddc25585ab832e41f404844ab86e2088a1bbc5ab2be20dda0d4c47703510dde2d5837711ee12ac04891f710f512ae41f919f095603b429291f7095242ec2d485430a8e251c048894b243a1fcc88387f122824b943a18b810a764f1a4a5c9ad297627c24a3c353298a49e44e68b011606032c23b8d7091ef16ac1bb93c511ee1d6c8bd8b0a91ef024447b857510f523de29288f6907f45ec54544aba33e12ac91a4709831a081608482048b572ab41bb852515fa2dc42d58b790eb6562441f45ab8b5602441bb852524622ddc43d8aff15fa2dc4a61835321f116ae1bb85250ece579c25791de86ef0ddc2d5875b03de2dccacd8b71296e29222d5c37716f229242d584a3271a42ec3b08b7316ee480c55645ab86ee2dc42d58091155a1c244198761107f47644f44709a30e2dda36bc11727b9181e36a918286ef16ac0488377278a47dc254875b2176287c55b8ab90a362acc1ab929c86ef16ac8cf852301224f148fb84a90eb642ec2d4855b06ee294c52a8a4f0da644b21bbc377172a480c5c743778a36461c4a3894b171a05a41ab8185257e1e648c787790fd24504a5a87f511060c943a187450c0e0ddc888826d0e121b5c2b28b808daf1b5c367883e8b5716ac83ec3710ece56f2311c809170116ae5248aad0b5641f43b2851d16e605a40bc8e188b572ab42d589e916ee478457f81d50c462dcc9d4918b16f147862d5941123bf27a45568afd0ece47645b845ab8ece477c57f94110b56151c7f851df955a07548f085750ae22ddc8ef8b72a3c34784a918b78a3c32ab498691e116ee529c5b9512184320d2c58444c38ad2146489084c28a6314c441d853524cd560e1118371033146be28c91aea8f351e455b5363907220b4ac144e781f211ec1df818309ce30ba836d409276134ee8fb8afe8eaf15d469d8ab123ee2ab44dc8a1f00ee49b450f89b906e2088c545875701f20d4c83647b18ada)))) (q (q (ReplayFast.packedGroup 6 0x48b42c79239083215f445587171702163c20c857d0ab6144c2ca884d1086212c894910707221be4a2f86cb09b2058c5818f0507da284c458494d8b1e065c1f6491ba0b242c48ab48ab8e2e2e042bb836d03be13bc278851f22d6083433e80f31155245638b8b810ab6144c2ca884d231e4afc38b8b810ab6144c2ca884d108648e448a938912d5245638b8b810ab6144c2ca884d108648e448a95b111c1245638b8b812472156c2898595109a210c1b681df07360634509820d01e63c149c48911929a2304487c47d2229232e4ba88f1257e234a455c39b29264f6423083bf12e105fe465892302fe48e448d417f8736291c48c817f2a2211f423c88ab19e6243a465ca47123205fc465834b12361c045b4891117124d5c48a4b698736291c46589190696246c28991d32a1d232e48c890d0b230d5c991417f948e24641cd817f1236222c473417f92321644238847502fe24422c8c8cb123216444734a47a126246c3b085872126246c2ba8391002a12dc011801d218e291ca438d3b03de06d40d995391a5e22ac08c834d16d2380408e8dcea18f2ddc0e988e70722528c8f58914a1270e4400a80270e3a424ca438b0102e942a68f4884ea1272454473928b2aba248a847c573235a261a357c523072200541c9801d2be21abc25483fb0442087c04e508388ee11cc45b4b778b0e0e5425b8575292d1e660c285810966143c8eb8799228220e489d83bf16ee25da7fdc0972125244e2889295245a244a40cc81911223fea260d61727b90f061ab874480f70984177403d8a1211f42cb88530ff6212c894908d109248b426092cf0e461c8401e853b0a6e1c1438185e3268e453c9e4845d078201ea83ec2a506d61c5c2e780271d3d27b60ef89ec9e230d4c1b94f058e2e0db40ef85cf004e0a9474fc30f068d393682c88c89c4321249fa4e118da6263a0d4c8f9138625d403b81a89b6305a470842eb85d6054a6d7c9930da6267a6d0c6d312ed2dc61c880150726007429186af09522dc26cfc40712fd361699e83789a770e4400a802702ea521a663c18d29b130be7af8de305763ed25cac3910f4e40dc1cc88f8930f0e4400a83950046261a5c8c2b71af12e3625380e52bb92e262bb8f04970f0a1417a4b71813a0fea584c49f0cea57fa57fc52529b12ade10b84af24e642ec4b5920312bd29362578b88931b521c9d994a2930f15cc2518449130e112a4c5c3910f4e522c6e946af87220e4c29184a90d5d261e33a80e692f71424847495b91c201dc4bb494195fe39341898e2092272124a8748f5949a3c8478882b71b09235e13082ec914304a4642436386c64f423ddc957044222e21cdc39b12261eec46b88a1131a250438b8b810aea15c447a8b7113150e6e3dd88d70a362c244ad894111ea0d5455b839a914325043dd88d7130e1e644bd891311422adc47a497b92f6262c4a08b778aea26224c3c94112f6262c2ba8987122626263888b80930f42dc3dd88d71612256c0c1835913ce23d24bdcb09230e256a4b9c50f2aa125065bb89889177089c43d48a3894605fa3ddc941130e228c4c58b7713121eec10e88bb11ea14941c8801500461d848fb90a112e625ec074937e92832ddc4c488f5170e2634584895b171a244c1ac8391290e058c68348a396ee26243dd821d117623d45c68913170e2634584895b07220e542b7918d29de0bec065894112f6128c2b9867508911eee47a8b8d12262e1c4c68b7713121494584895b24ea1eec451913b2462262a5c6cb771312161c292818d29b22e1e5bb898924c22c244ad88f52202244a5bdc35722912dde47a8865109a210c2898b7723a2262a5bbcb0912b623d44328849216e1c445bd8b8116ed2e0e29084d4970316340ef90a896f723d4432884b211a15e490f898696ef417c4894b0996120d2c4c54b099612213442186d516ed2c2647a8b0910ca26225bbcb0913122dce28986f8961323d458488d7156e0e440c28b7327aa528a5b9cb0911ae2dc60c2919b130d2c2638e8b010b9e16fc37189870da652bc48981d50a4a0054013817d02de487c72e883727221ebc2b9897b283e0d244a04b018ae23c1257fce4d1cba0c447a2428b8516541a55bc39102c605a4a43898694a7441cb094a4d949a0b0415d8f8a949b36c415a8da094971b4c3934a499b06367c15e8dca93e715e48ae49f18ae6169a4e6c14701d9269633790c6929315d42d345db8bb60f9414f4925912e059c99d48af887203a2442c11f197920fe6d78d83056a367a3f0d15b25a91dbe8a1941a8ecb145c9464757814e188c93984aa8e9f085c7e344ab8c46029c3ab84ab06d248ca255c711107e1d8410c8091042615d42c384ab0eca12d428e90b30e9e29541ab876e8ecb12ac3b082190426293c19681790ec912ae3b082190fc20614388883f0ec2086404882130aea161c25a851d216649ec3fa832d0e9e4874255474f83be42a41b687510e9e4d443228b40907f1d8410c8091042615d42c388b1115e2694af789f30e16077c1b687510e9e13bc27a86f10dde19142ea90b30fc120261ab819f24391d5e0538761014e188c0f88757012244843dbd4112c191d5e3ab89b88f470d5c0c28c2f296a1e623abd25d143e146c0c291f70eae2ab455c8077107e0d5c92c8799296a187c9b4476582de397a311c0a70f4622143db943f06e2) (q (ReplayFast.packedGroup 6 0x23cc4788473040222a42578b94840311cc1df8b7703a6061ca74417f807a48e40bf935d0a26444c484417f933623f482f835921fd04ce9ae88e2807b00f4099820102fe0f6c47e88db089a263c0b48395096e52ac4bf851b22ae1e6c883834d291a25121edc03d0266080446d8185132e481447e425191c223044808991130225dc4ad8477077e0e64261420187b60e6c0bf813304a208042788523095e16bc3b388d1156e23ba291c39b02fe04cc12884f104020f6c57e8b7108b61d9c0f7832f29a1116e00a801d013e008c07488d112ae23bc45a912312a50f6e0bf81df16ee116c1cd813304a208040c083691f8e0f6a22dc17f04a2140c1b693968403140c0c081df16ee085c100852307b61c5c98a859d17010f6e1ed88e1230e238a1edc3910b26461c1ed845a8b27005400e88c1133e0d5c5b8809f17f625da291c21903be2ddc1c888d112d623bc8cd895f07b7521c1ed94a284a355740bf81df16ee04cc2c694d90a0e148c28e82510b26468c82e896b12be25bc1a9929c8b27085c10c88b511a225ac4af8953261223ba128c17f0b1a536428e852303be2ddc099839b04a2085c2d185a10b2623844c8899f0f3224022c9c13302fe077c5bb839b08b60da42e3859312ea23c490188d28b8f0d5c8184593a10611ec4c388b884a345f40bf413382fe16340c6825115fe05fc8bd803d04a2266c0bf94af12ce06341cd8395096e083c47e88bf0b26265ca55897f08ee032c1b4834d2412251407982fb02661e543fb921c8b2700f40bf94af12ce09448c3899a84a305fca57803d06da1c5c509928f170222fc4b388fd1e0a2514936899729c61fcc3fa91072252210ca2f938912fe15dc4c7403d82fe00f4a578251114a164c128c44d06be0d24128920909e21b3a128c44d0ede005400e88ab042a027c1af81df0b7e171c17082510706095414745c7872200542e780272a820c3c0ba83470a8a136a128c015003a027c2e385bf0c660944428892b119a503c45648cbaa8205d426d48aba34613c4455844d0d9d22ae1a585cf0b7e1b8c00a8027061e0cbc91e834904aa250244bc97d0da626023b7c8970ede22961a594a4912f164c3b7c44d0a3e1b3e1c88015004e05d4aa084d88b27164c95b93b911f1164e1ca84b70b2652ac47088c911b2144ca56459391922364289839b11aa4de4a87403d807a05fa1c5c4db02c6455a01ec58d115600f41c5896f0b262344226896b03be144c2c7839111de225c503884d06a6210c8c7919d09e2246a1c5c58f115600f40ef838b1212219442987fb0d9e0dcc1a9876f09e246723b7c90910ca238c426918f1086144c1c8891a871700f422688ab0b1a0e2c28f8cc70ede2124a0e886512011dbe8a0858d29b2060489d890126e62382367c58d0b250e2e01e88ab0b1a0e2c2c9c18d0a4253621c5c03d089a0e2c8c38976889b15e44c4438b873611e4a278849077e144c2c781df06d246740c08357296900f61c5803d17021bfc4c4917f12be4d5c4b5438b807a2e0437f89891156267c6d78b46807b156c45581df0b1e0e6c1c5857d083200f42268593230e24022c9d37b230e2642226c39b03be22ac2ad838b0b1e15f420c803d12be25ac1fcc70126ad0e2e1fc84f103be163c1cd8395096e52ac1c5895712be0da41a6919d11ee024429388b5188a254a1c5c395096e52ac1fc855b11560e6c1c5844d238e23ca226c39b08ea0e5425b94ab09e213bc0ef858f0b1a0e4c1ab836922fa46740d7820f0a4e12c4808438b872a12dca55871d0a260e2c4528993130a242420384752a1e2124425884d245a205c421918f0df24afc37e86cf11c6149ca448979084e109494a80cf0fa10fe645585130b1a0e6c1fc844d13262614a87884d231e2424a6c818d257e238a226c3f911560e6c2898015004e008c00e844d11e601fc8f8950e889b471c289858d12ae23bc4af950f109a463ca6c818d257e23421fcc55b1156077c1cd8395096e1064a5583f9007a164c4af896b089a254a2c9c5130b1a16048c38901132225dc43284b3077e212441c818129b11136a2886d3247d00f62e785bf0dc6163c3b4896f114a264c4cf8daf1212116c0c68ef9007a083c46243f9893e22ac2c68391002a0e4c00e83f907f61134a6c818d1f8e18c404e445b9326267c484920311c511361c9839107f60fe4226867d1156163c1b4845b02122e1a22dc3690b1a13040ff94d8889b173c2df8395096e52ac371858f11561da42ad8391002a0e4c00e845b0b26127c1fc83fb0c621a6c226876f013a45ec0df94a5205d1dbe0a18fc68b27173c2df86e30b1e1da48238daf0ede4c0c3a2835712d5116e2e785bf072a12dca5586e30b1e22ac3b4855b0736164c8238daf1162116ca2848b19b4225d22c9c395096e52ac2c788ab0ed2156c289839b0b020da42c988b106d2173c2a281df004e0b9474f45938b1e11c42538593109248b426080f308c2117c1df8978916348240c0818d0b2a2124426918f11960efc23c8cb1107122ae91c87171702156c2898595109a210c45591d1120122ae48a87171702156c289859510a61fec91c858f129a22c4455891112ae257c5c488d092233c141f68a131222538c4e18b89117124464a18b89127d22c691c836d03be0e6c4b588e1031a284c10680f31e0a2442455c7171702156c28985951092) (ReplayFast.packedGroup 6 0x17d437548d5866a2502469c527013644aa20fc41f1bae40dc210903a883f234c81e841f1bc5234e20e84231bb520ae1ef82288bc717bc37444598bc60f8c867882b08b120fe41f88d31e3e0adc78748d385820aec7c447c98f924e1a466c3e5073d231628195e2879f1c5c1e74897914e41a23e3c0330f8d000601980008e2b159c44b438b8ad60e2a341c7150d0500fe01f96189183086caab45e38bc657aa45fc2c11b0d157e2af897a8f3317ac3cc48bb857251d23dbc2190f6d22e60398cc48bcf04ecb00450f8a1e4a1a14fc5e7053d22b635f95549157158ca90487b8e3a21ea325c0bf0c95229e793803c914b523c01e48a3a52200f244ed4950079225e28693cc90731484555482d8aee47e240ec1872a691fde04c91848f77013c0ba4799807e0e823cac483271d1dbe065856b220e44a49e381e50a76058c3c046af83aa5682311c18d258e03fa2e3c041269916b614495088b4750f486645a18bca33e22cec2c3058a358a2c9c26b2c510e9e1d583a70af9160618883151ec10ebe2bb83ae8a672d947f542698a6609a4792826d1ea509a613482651fb914ce7c08f6b04e63c0a291c5231a063da413b8f7a8a47148c135826d1a51148e689826f1f9513e629184f92749148eb118f0089f309941348fca89870c7c79744798c8603c21edd4351c590f1ea7f89af0902299a1cdc5e528b50e2e23b94f284a336d46c482c31bb108061888ec282ff2c5c3698b12829b46fc281916a82671a640c6836f022e57f410684ff25c503de0be8029031e34d201ec03d029a05fc07b813310ca212485b820120be25aa100c17f111604ca0fbc2f724f904ce01e814d02fe03dc09981f7040225ac470851b03aa0e441aa961522a255644c84201807a05340bf80f7026607dc1c8820111a20944a4394a302c61b2c8f7425191a2292c4af4201807a44040bf41f783e222ec4b34133807a05fc07b81332202259a099c39b007a05340bf80f703e2173c01185bf003a2c043718899023244044b5895f116a1b4c07c8ded1c0a16947018477130e255a07bc03d02fe05341cd80f702664d4c0fb821b03aa0944289820128ba267a100c1d504360944aa088651096441c1c8937b23fa1c04912820113250946aa08581132e266c2b7870129661b544c790fd187a2e244448d9f0a7907de0a6954126a604cc07b817f007a07c41cd8023003a04641288997117e03e436a81f71c090946432884904a20e2c8ff88c08717075443288490a260f1c299937b23fa26045c4899084a3267c462853323f90806290909683ef1b54aa083871bd904ce01e814d02fe03dc0ea935302660f644cb918b133504ce09988da835338444cb41778ac6249207bc5cf029a16fc37286af0722528c01e817f03aa05341cd80150b9e009c07b821f02ee26448c589930e2e1d7c1b0952329ea151c452817d061e4cbc70b8ec9068e0c9c7128e9082ef05fc1cd803d029a1604259850d02ee0efc0c38839105a487a0bbc50d03aa44cc4bb40f78722528c00a802702ee06a446988b112ea05a407b8e17044222da0d4c391294606a40fb908f112d07de1b881f7211e00541c894a3004e05dc46a816901ee1eec70b41f78722528c847897c83530e44a51887308e607dc10088d9035208842578eea840311cc00a83912946009c0bb839916ce3b8c73380cb044205a445341f7883200540138177072207dc369839904a223841108db083ef11cc46c81a904421d9c2578eec82ff05341c88901040223f40bf86cb0da6528c47c417f82fe0f6c478814d03ee080447e88f3072200542e78027004616fc00e838b04421b94a518ee3073201fa1c5c17f03ee23cc1cd83db11e211cc1df803d029a080447e838b1192060c28d81f10b020054011801d023222a404f80f900ee41ec5f7883a87b705fc10086af11f90e2e4798901002a009c011801d16021b5403f818707161abc478438b8a1a12cc2c083bf26c508060bf814d03ee23cc1cd89010daa144ca87884b22521c7c1a488ea83ef053448081f711fa0804a0e884d231e2324289839107b61b2c36988f90aee0e2a1edc14d120207dc47e8201283a21344218e4c8403053448081f711fa15841cd8015004e008c00e8b8900fe1b4c100949111e211e4ad24201829a240400e8023004e005403f86d311fa00f41cd88a9283a03e423e884909f22d1a0fbd08f02ff23bc0bf814d007a240447e8201121255840fb889c840300f40a6817f11fa080447581f70f6a415c0e9907c83ef2404421918f271223e458081f7119108064808587072a12dc8c389090e2e061c1aa9189230223cc0e985730ab105fe01e958111dd05360bf814d007a0d2c4b3923926ba25ba0bfc14d0e3a00f40f8839b0aea1d8445191f7069a188ca4f817f235a12bc477895712a6033c239898a82ff00f40f8814d0736008c00e811902fe0d2c477417f869a527c0f8871d0c46228c3b084c302fe03e46a7417f869622d20a6c71d007a07c41cd837102fe1d845bb88a303a608041ed83df08e20d34311814d22da22e2261c0c929410f7e2ba85ad1292149411143db873600f40bf82010aea1d845bb81d323ee228c25795390f4e0f6c26183590b260f7c29188d48b2725d440e88d28a470e4423983df206e0e6446c44c38f2225e447189930306452a1edd55d02fd08063b091f71146))) (q (ReplayFast.packedGroup 6 0xaec7a04f919e0a508a7c5cfeb1ec209c46a34f898a4236ce25a866326a931766d98ff6989f0c5c7e14c15982a313c18a8c5c9f03360478e82c51e693dee30b82ec9edb16f4a804f6b84360c9c98f4f0b8af618ccadd85ef277d36de77c83171c3136ce7a38313205d3656a159426930733046ca8db31b6e3c2c4c14f699bc20c546e14f5f9dea35e475787711dc90176136805c90db003400b80ee80bb21b402e4f499e423d6c67f82771e5939ee1ca8e7a8f8b0f943e24f2f9e2e0bba794cf471e420a147e882651efd3c9e7a38f21a47634ba233c393072a119c01e479f87260e5401e849b0f3d380e0598e029e3f1ad430586b89cf70e4c73d803c9e2f1a4c01e94809e1733046ca826f1b6d3c1600f801101dd361e6c38e1e9e0712d4b044ee38eea0934022814a9d573e541618fb49d0b3c6c6cf8f2c90231cdc39688109cf7126c2344e67895a48d2682c16f243e421ca0f48118d922042622cd05188939360c5817c9a2f06eca6e8d169c6b0064006817c9c4b204c059859c9c3b3ee479782c31fe538460178ed484174cac1054c45988a3c7a702c04900962502658c5211bb5207e40f8cb0902700bc6b488131d75380e02080ee9ad300bc7554813856a3a322cec8130b3a3a341608d74902739fc4098d6896b323e45ac4ded82ce397a6edc579256a41b44f94dd98af2136a6d8c16f02ce2a026d7ce351f420c547cb4da99f2636a41628fb29aaf355c15b82bf1c8d355e6ab82b91abd2456a868911922a24426d0d06d22b933162b18cc49b3f0ad415c8f5e9b370ad41608daa99e733cc7964b5996b235fe6bf82c71e1535fe6bf82bd1b3532c66588f209a0b52746cf415f8022057c6824d9f9e1e0ae47a04d87987a0ae47144d7dab0a3d1a69dd0510f4934a69d586329a273c7c71f83111f71340e00f801101cd33ce7ca82bb1b7933367f48cc7858e36f2662d24903d532c67e982bd1f153296007942c990702cc8764c7d9b223cb415b8f1a98f706cc63cc04302e931de0a180e698eb0b147a04c73a05e397c18b8f4698e303b46e7481f903e3d2415a8fa4903f0ae440f4c6f8bfa27aa635cfd11f460ad415c82b71e8e40b416d8dce98c709fc8d34c47857a391a622d49b1f1130f671c8e33058638721dcc04d0771305e06494c6981b04bc0918d4c980f50cc16182c11bc51bc67f483871d751a5e34b86f124952fee88193f497ef1b2c90b47138e261afc3a94bef9a1a2e5600f944c970f086c04681c697033f2c1388f3e96ef15dc83c4b7184360254a76828f0be60a525b4c52d16852d9638b834696b323e47948f91057636e25aac5670e024a22263c6db169232942634b479cf63a1418f8e8095ff05640be4ab794920afc1638f0e955702c487644f589ea5162525cfcf1e3e0c4c7dc4a478af25532505d4af1299281e2b792e0901b528c8da91988a33421c96043eb870a0e0c76041358a3220348c7813507d5267e4cf8127025e33324cfcce3024a37a24c9ceb719ce04a46b8498f8bbe09d467c47c584de00b43e2498b805e35d475582bb1d1926262bb85c8930b17e416c88589303436418147258ac654640f244298a7214ec392842892ff4fc40bc497d8aa61514606497b87ca00fa4bcc51d27e125de11c823b05dd256e0069316928b05bc0b38a5c924b003c97f486ba9e254b242ec1a10711201e1c19014900b05ac56047ff82d61b6c72e47ef8bee1ac43c5c5f10bde4572397c3831fed028600880a08c2b084ca3145e38a3a34f22edc61507a116c62908d3c8a9b063410982068a830da499644f3897212d439744518c7651cc30187d70fde1a02125c7bd08a60a6a0bdc4b9096a17bc39886e2800324946238001097212ec1258c7b18e205ec60b831512b5092e25c84b50bfa1ba2000cc6b124a311c2a684b50a822fdc2d8819708a231dc1258277128a0b646038c79025200042798c728003108c0004451924a311c6388bf718d6153425a85410be6178c144897718f61dd48d3876d2a6e003460382d918e6114460b8c79084612fc5ac826b13f6318a2d8c925188e31c45fb8c6b0a9a12d42a085b10be6178c144897718f61dd48d3876d2a6e00ac60382b305b231cc2288c17025231e42118a0b10ba201c0b3878b01b116c64928c4717ee31ac63b8277128a301c12582b305b231e42ec85db18e60f949788423100a21ac43185b10c4d176e4928c470a9a12d42a084f3a5924a1486a424b98ee25144928c4717ee13cc27492b518e60ffc1f285db11b254c463d824b182d176e6398c0718d615342a08c7908a20b14641424b97ee24946238c71256a31cc1f28c6b04ee12d425f85db16aa1ffc13d824a928b31ac5fb8277124a311c638804b05ae25143ba892b04aa4ec495a827b182e175c63d8c7318c6176c30283d50c4d25de14494f892eb12d425d932492b70c3c6374945896a25120bdc4b5097606e40bd47c787ca1f1a49fc369068d178e25c84b50bc5092e1258c62924b12d4492893f18f5253638e8350924b0c4c492494587a60f941f38c73266231d24a1c059024601f249fc6e70e6231f2495c04929b9236639b88d8924b476c637491b89d2545222cc125083a116248ad5db1eda0adc7cf4911abb63f3247cc8f905820b1415b8f1691f3238c6c582b51b4d238e15c82c31af9238616082c518b1236e3c88baa91b3) (q (ReplayFast.packedGroup 6 0x252c052875fa6ba2b92052c75f13860fa403a8bc906c61d9caf895e7014a2b2a4a5c3e900ea087c4f08ae48ebf0fa403a841315ca2b9c5e483632ad22b2c23f9405109221348a08843248646cc5518ae9034241a2209c21b12950fa61a5841300ea52bc83d83e88b5f09dc37e441386962f241b183e903aa40d45e4836300ea0fa40ea94af2ad24d4c58e847f289e212442590b70826423c1a490828893294c4254413a4ea2faa1f4c34b00ea0fa410f87672bce12bc4e18bc927f20d8a1f4c44900e90d860c781ce80eb0d2c03a40a596d6125c56e407580ea104c3b38ae70dce1b5467d407588262f241b1876700ea02940ef835f04321edc4f682072be229fc07984f114ca16bc23884af092e270c53a84072112208440b83490716293a052c075146e2f241b1841300ea02940ea8ad514ea0fa45409631138502963b38221069612bc53f83610b5e2a04283928c80eb104c3b380a503be0d7c10c820709e216bc2578074814b1d7c5e3807597920d8c4e180cb06ba104c3b395f107120d240d080ed00ea02925e3c4130ece0e0c0bc8dec964b0034b07475f882655743b38bc906c615b4110834b095e16bc1a4850717ae2c940ea8183019e07ac3d287a9216e463cae292fc86c31d7c1b04b1d978e2c72592d3830ead0d861b0832f071102960528cbc95ab2dbc4e144138696104c5738a2927362b92209c34b08251e5606587948827104c56a8a7c8827104c9be8be688272f242be8b2508264df49868be8964b2f7c53f8b25146d2f7e9be8bdea11f44a4883945e85930be4164503596f2270a5e4d08f141e423c10f821909461d9c1a589f109de53d45eb908f0ece128c4f884ef29ea0d2c5e48ae715d20d7437386d520692f26847821f09461d9c4f884ef29ea0d2c5e490b114fd2f260bc832f1bd92f1e5e49127178d43362b786af0daa514a858d1271501423e20c81a315ca42c484750c7a9fa43f2858c34b089352bc59881d517ce52bc2248b30a11f10640d18ae514fa4d4c5f4834b261a2f9a5efcae5166207545f38449a6a6462c5f443b98d7211241dc844e97af2a5451b8b35261a2cca5d2c0c905f647ea3d1c1291d65068e3d181a3174a2b045eb89c32b022a540c6836903be083408b8add08fa4fd442987fb243a2ba491c8b7c97af23dcac08a94974b52bc54a89e1a6ba2e922dbc0dd081e078c08091bc83471e8c5eb908f0345165633285b683470d8c4f085950b1e1b9c83d81df22f623dc1b496171386043c08b803d03464d2c5ef83509417282c0534bdf8dde1c5c9a886910d2e0a9433a950316ca52148af94bd0baa0044124862f0c020b7c45786b28347158c5ef847d0b2e2134a89884303462faa4f0d0930b2b48e42ca8be111ee270c85889e10ff142c6a71921d14d92f868ac83571669165691c86710ac6163c5898bb922f623dc1b4834d0a26585c4e180910b2a03cc08b80c91092212c5d6922d220e11f422f91090cfa0be45a78bd521622e6a5efcbe1230e2f7a858d0890a72568284ec2bd1fd1425e8c38b32a11f2f5c927908f2472424e9a28bb6a11f4d745dc5083a27a029a5ebcbd70f4541e633e950288df11bc01e4bd797ae41e283dd345166541e61a59353268a2faa834c3612a152f5ea5786ed0a260d2c9468b3297ab127caa947e18fc2224a5e9c10925da2f3606e925e978311bc2809208974b4d4c5744b8f822e0bca592d12729f51e8e3d18b2516fb4d145734b25a6fa1e8c56ad34514fd29b61a68b8e8f470d2c3d18a6d1582153491c8ae88a9b0d5c28a83730a9a45fa536c34b26fa1e8e5148a5d238e48e45404615819207922a6c52d23250d8e56a8615174a15345eb836317a61e8c5ea9127164a52bc9be8a6c8f4718545e6454d8a9a2c948349353174918561b18bd316fa2b522a6cad506c615341b3857d08271d74209454d86c62f4c5be8ba486c70d8c3ad8363211e1e8c5ea918717ad13d68df85030ea1104e38b84f486c741ec59283631386081610b91cf095e151c2d784f104090d8e83d8b250f462f541b18219174a461caae8bd686c72b549e28bc102360d8c53693c300ee098c6789611082635e477280c90f323a4c022931b2b7d0d8e83d8b250c2a151c2a68363174a41e41b78bd6a0f31e8c83c4363a0f60d8c592507b8f462f548348ba520f629b410f876715aa518c0ea8545236e420a847c7671749420e8c58bd6a0f71e8c5ea915315a9124634984908a6314c483d47a38f462c948348bcd86962e923d1d08f14da420c5eb851b24e61d848fb89c3178201dc3db8ba524b21e8c30f83bf26ce2f32847d43f174a41a49358b24a10746945d2906924da2c9227ac1df0b1a0db43a884f520e52df62c78bd310ca214c3fd9083268a0de44e18bd505f60d345be508781360a5a841cad517a645648348b2506a60424b03920914da41fe0c09372a0fb0dc41f65079a30e2f52834d10115a9415e38e834d0ec21d5c07680c91ba1206640c838a9017557c405907ea08f1ddc87986f2a07b15c48d65037868a40c61a190118c9615627fbc17301ed3f762928213031a07227e9c5730b911e6684e8798928b163418791db0d8e5002291c4f90a460114a8e4805928a20145104fcb82a601040a8410b8216126c7e1c3690d264fba7d2ce3f1f9e0c547dc4f938e2224fa55bc51524ed292655b8f9f1492) (ReplayFast.packedGroup 6 0x15c428e858706e20cb437c8517093243bc20b82470bee17f44f0855709520ff22abc95b042e15c428e90dd013a31ec8f690628933461c53543af83be085c0cf85712aba0dc48cc85e30d961c6436183af06a62f821d7c3730ade0dc43f887f32282441c89492e50e46236c29d93c7129626ca0cfc371075e088c0cf83a31719067e1b885570a3a1b3c2b89395093255744238163033e455a423c3710aae0ebc11191990d9629a444187fb1e22211a1d7c3af27da058c8b181df0aae128caae837127e62f3c0cfc353033d0ebe0ef83710a3a1b3c2b893950932128caae8587096a4fcc80983ae979f1344ad6834706a20b44aee419f86e6341c0cf8a86875f4fcc2ab955d03be14742b893950d9e161ca439199075e4abc1d686cb101e546ca958bc325ce00a484f806b041a0d4cabe8a69a0b21be428b8a688aaf0dc428e86cf0ae24e5424c8bcf0746155c1118b8d971a0d422abc1df09460dc428e86cf0ae24e5424c8bcf22c656b49f9836917c112661d2855703be12641114bcfa7e60dc428e84a30ae24e54aae8587096a2f3c0ef915f20270da45f090130e3225e4ada8f170322411ca818350a2bf2f3c9f9851d094615c49ca86cf0b0e521c8cc83af255e0eb4407951b2b5a2f0c89e4bcfaaba0dc45e7915906a6455a8acc6d513cd455e9f984a30ae214749ca8587096a404c4bc95b503c2055c5f08719208e0d1479750138ae2147426895ad17c215549ac866308952f3e1b882232aba466436589e706a6211e25191992b5a4fcc4238be093cf0dcc3f887f30fea42dc8a08a0710864b94acb89e72025211e2b8855506a203944234bc383c6103c12347b18f62417c0c38bcf25862f0a669c11f19a50dbe348836f12ed1ee61ac8d0706e61ee40b187f509c646644218af0a29f44048c389da96432ca428b93ed1641452e88089d8a29344044e9514588ee557c0918008935326cc3b289a8931b4ad44c6514386de45ca89ed2e721590aaea5e82aa88c7077c231513b843a4712862c36b218a2d9289cc1170d26125c9f74fd39fa60f346984499894a15c425a840b1fa612640f08bcd2bb234c2899c76117f944ae3389123893e3c2e54095fe8e1b129c2508671266a1c3441e8f1f1e1618bc36f94808d0b1a141568410a0c3198ca0482de9503103c9f683a3093e05c4045497d83be1c5c1b69351089a4cfa452ca8129c51656348836b12ee1bbc34b88a50e2e15dc2538595290a1acc3c58b408a73101c29c470d8af2129c338921b12fa3c7c386906097cf16fc2e78be688df0e4c1ca846ea2431c4485641d1a13207442ea501382ce28f249cc9391a623f4a7f6d0131e720c4c7f6511b9d623afc1898e7ea22b193429785432392459253fc2a514fd14e623990888857195c0678937214a14e42155113a30e2c8a888c173075d0aae698802905562d92886ca0722171fcc1b951038d12492a87fd101166141fe83f9198a1cb032cab950d9a20e44a488593c6a15b077c1b490ac960748a45818b79192e212c0b1853b072e44a4af08722992f032c64b9228a1ab45bc34450b1a28a48a2856d3512659429e0b8817326550eae1d584d8a1070d343ce41d38a8e074c8ee507f82c657b283dc1410d651c2610787089cf705c4a67446988d200f25e9c577021216dc1b48e7b2412418c0c99057005243745e95057847208ec17643b988160ee2255c11b0eae0bec255504d8ae6211a81ad2630b5125ce38089729bdb45a40a98d41807a4faa638c35903aa1c042954bf78d26122a4e8c57b223514664e989d1019e14625f3cf17072a4db401e4bd7819e28221bac35723f62f5c1ba44d38e02134a28cc51903c92f868628346921f26cc53d890f14a92f7e21880ec839f063c04181ce8917122c96e44ab86ae12ac1ba8ba517af1fc429d91a097a318542554bc9822e58123c7d32b2c0903ee3c780fa978f08e411b828e898b44342624b7b947228f45bd8a3a963b077c1b4919c95ab18c4ac94aa38eb64282540d08f0fe529fe98e950294fb01dc23d8d40949f293c8b54a6586da41ca527c36d0a06482251bc36d03be0d1a21ec431087a1562198c01903160cc2344c699007a1a224f8d05f134527b625289f0913f1c74439c34d0ead211e25190a688931124aae8873108e227c8808a36913f27b4224876100ea05e41968dec90e7211c224889f23ee49cc43989c314ca2a041b4834d149e0bec388876106ae415c8568a758ce22fda532c8470892227c93989c30e3a0d345e884aa913f211c4f6889e94a719d435949ed908e252c4048bea93c31acc2d286b092970614902489f9502461c53f484780ea2974224955d108e1d3c4e1889f0ec247dc1a687111736024403b80c921ce1b2c90d832d18e1227e52e955d1772146c9468bb6908f01d45dc8a5d16260fa61f492de8893227c423894b10ca214c3fd8449243a2a02224c89f0892211c4a5807506d2077c83f919c929729f44048be8913f01d452e937d1769211e03a83ed089301d4224884722022f845984449889248e4880907b1661112644f89c300ea29745da8b1303461124826489f80ea089c9d68047146e57ec598482586da13023afc52d2b410fa628d9212814b07c4111887a80eb0fa403a80a5295e2a52052c3e9014a46945748075287e1d7a208c4110c9902961f48ae726a62ba48d9889f104a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6e17d850a833f1894ad183788127024c9ed400ba2020c6c0cf800b27a6270c2249455043a12bc41983630ada1464afb912d16651466292821d20690c6e2d385750e3a0c6c292819f001649ac3b086792a7225240b784a9069a128c28c87568b4f067c18d85a70636067c00586790ad2487c8f588310a76223c8f289d9128e2cea33cc9c3128e2cd22d3c525001606341099261251e0d4c2d3921f2af620da2d3c37113862fac82a86d502c6443218dc31b0e3a002c224921f106e1fec3f394c7069a1d5c16083788637002c224816f0db605e41b885a6833f0c6c33c871d069a067a33cc00b063619e49e990968cf3002c9e9917908910c6e18d867911061c7444294c7019221ca442c00b0ec2497491c8b349107220c2b4921f23d6531c418853b0196223c3c891e524c22ca2441c00b22f2557459a46798236002c1b88179089215a40b786db243e47ac41b88310a761ebc44791e517a20d342d3c6e7065a397218dc00b0ae60c6c9e98449094614942d481fb042657dc5998701109e222444788952282210c3fd87410dee538c33e861f14a62c1218dc00b063614942d38569243e47ac418853b111e47940fd8525135a2a8c59d45a78a4a2bf4551821316690c6e20c811b00160dc40bc84490a1a15a40b786db243e1f9c8f594c7063620dc41880370a76032418487af111e47945e885a70cf20cb411f8e5b0bca198443490c90b420bf468945a7847e05e4373832d1281002e00591f7110a220c00587110b4e1c7428e8571096a161c3b0913b2ada0d3441c87571bb63e2445280c9019e4522452c7111b221cdc6f182bd206236aa442c00b0a3a07ea441d1790b4d22061b990ab20b1169e1b8800b0a3a15c43b085a72ada48c489990a10e3a12d42c381df0e220d342ac832d139a1d5c6ed864b107d188e1078622908f0134457474386b61d0a3dcc6bb24c91ec638d94848f5716e49da479b822e3f0a391c7231afd116601984588e470b14471470582724d32367c5dd1199168e88785a289ef13dc46246bb87262f9a05bc21f016d1abe38b8a368c6f0b4464140318062263a2e3c1370b8d13ce2fa84f288f30b4c23c44df8bbe22fa268c075158112ae29091108933013468a44638ad61eaa227c477241d100e27e84de878b119c1e243af914e100a1d6c92b12750a8e16b82a282cb17d4a6440f582d64e9a02ac56f0d5d002e0b280f5001644ec02a914a8017059407a8055001607bc85d84af0eb627644d88499143103d68bc8055001642ec2b88587096a03d423184af1362202450c4165801607bc85d805502ca12bc3ad914e82cb45e402a800b01ea42ec25484af0b0e12d42b88463129626a2036d3852952048c442405580aa002c28e8afd03de42ec3ad8497095205943d88b3b00da2ca20b2c00b217607bc35586ad0d4a01548bc8371065a3b547698eb31dae0bec053863710ce114c42282a51d4501568c3805522f2002c43d81ef217614741b88afd0952125c352875b11b62c8c597876f114a0efc3f988211616557c1b982a501e60d4c1794055801621ec08d81ef0ae214741b88afd0eb6236c0658055129628f202ad3dd065a043cacf8d6c801705940058055042644ec1d687b913b10eb688081650016015410995ed22fe48740b1853b0fe61fd48cc910710861b2c9e38b210df105968c3800b80aa5574109800b22022cea062c6c30b61015e058959e8017015489d955d0426453c58083710016015c46d876f10f2208417e910115f61b548e886f709c2145c30f8b230952026c4699145165d015e109851d2222128c89d914f05f615bc25a9101123e2c2c33a8f0b2226145c8e8887710f248b4883912923ca56ac29d86ff03d624e4096811f21122cba005d55d00aa084c89d914f0ade2c042b8851d0b0e12d41b883790daa1fcc3fa91072252281c3b7884323ca1c840b1816502da1e4437b853b0dfe1c1432785d9290e46642d884a322220eb49f695a103d6196caa3880f2a3654ac36180c3018a21a449c83311786113c014855500ae2f841a994eb1242247400543a9a7da1e420cfc357236212aa0cad099290256ca02ac19f2aba01540ca83a92bde0eba24cc51b03aa11b41ac86cb2bf245421d7c3711676455446d43a9832a0154aae8a3b0f722a1a0cac055033e085c1d486cb032a0da489c907f2aba0dc450c88db17ca348487243a9aaba015410b81950a360ea437c95c111050ea650c888120b1065610b8055033e557453889b1150e01b61ab837322621fcc29d95ce80ab1b54aae83af00aa058c8ac835312b606549f9837104462ff42b8851d272a1b3c2c384b51296281c24c88790dee187c03694a312f20ea40f0835117c20a9438c9099010f43cc797406d8b4a14742c384b5101e1344a95838107fa575c09e92f706a101569f9955d075e0dc41118bfd0ae214749ca86cf0b0e46642f186cb2a561c644f383531296126402a8be103c6078469886bb27d65494043921100da4a0224cc4990a2e42a48808a3c875f1b541d7455786d244e21d7c5710aae14740cf8217075e2494acf81632aba281c3f988790f360de4910872309520dc41968dcd203e04b48c389b28e470ebc0b18a0710f21e6c910955d2c3612622abd55d075e546c407819f0ae214749ca86cf02c61b2c50388790dee187c88583530f364884268892503be) (ReplayFast.packedGroup 6 0xd340fb805f030a4dcc880805f032e002c1b883ed12962cda0fbc34d03ee4df402f41f78016017c0fb95ef17d907de4a5805e83a74ff46be405f80be219442490b720be017c43288530ff648740e9805f10ca214c3fd83a903ee2134421884b211a441c289831b2472248c48f921f0df22cd43658521167a27cc1a6816300a205c458581e529c6033c06189db0f2202549f592ec83a7017c43288530ff60ea41b9835303ee2134421884b220e158c289831b06e2165438b934b09de1bbc37c86cb2bee074c8629351061e43c41a88691004e007c377850309de1a5c38b82a52a06269483b87450c9907de0fb91c700bd07de02f8865109242dc82f83a900be0dc42f388af0f3a07dc91c8afa8bcf0d341d4805f10ca214c3fd837306a619e42cad3451675017e88083a900be002c2ca85e706364f4c5988521069a2c1c00593d3166215e448b917f2bda487429d81630fe61fd45239165220e210c36586df2b921bdc78b8b270c3e0f02410c139028e0bc413f86b28bcf002c1ab89d722fe14ec2968ba5069a2c1a2cac00b0752017c59b856f0daa44b202fd10100bd142e04a92a51fee4c7a02fc00b07520aac02f444f9f8a0c44796405f80be113c880850b00160ea44eb8b370ade4f4c9a58b3109fe13bc34b836b0daa1a442ca8b270bce1fdc58f851723a2460c43b8657245a2c1c83b80f3021a14e45964745812a41540e6828320f5179e57b8a7f05ee2c1a285c50b0bcd1bfe04b95e48bcf002c1d489d700160ea49a584ef166e4f4c598869706d61b543488595164e002c6c283790a2e1fcc58f908f232229fc583444f8752002c8808b3880bf440402f800b07520aae91c8b38833f187c82d405f80160ea41b8811b04520c6c8808b37122e246459c836b0d2e4d2ca5986ef21fe067c57b844f05f62c1c15286912a062694179825b00be09ec1409591254a4cdc02482aa80bf1bbc28184ef265e017c8788b64889f002c59b86d51b0a0de428b844e833f002c59b86d505fa482c0cf844f8fe6002c59b86d50ade423490f8b3100162cdc58f8a0721b2058c9f68b2687530ea48e383a9063623dc1ab844f06d2077c00582b306e644c43f987f50a7614b437f8701220e210cae48ba526a2285450493d31386221498386cb2c362812227c8f72c0a03cc5e4835700160da439f837106e644c43f887f30a7614b429b8701245a4504883874503d619f42278821069a0a942f38769142a0bbc80a8129050234ca410c00b170a029c4f7800b278e2dfcb058b750ce22f522f3c369069a1da47ea444f8e7e002c1b8832b202a420c3b443a98636179c1d4844f118a2084432884d1086144c47b88c323e61be44e186cb1109231643288530ff6538a1d4c31b0bce0ea4227c2b324da22ba1d4c00b075223dc50b43a9917e002c06494c717d20bec4cd8999179258144428be301e6429c3658d850016138428b844f07522f2a45fc2b3115f0dc41a8460183be15022f3c31b0c0222bc93685e6917b1cc444245e794160dc49a586ef03be431418790f106d21c5c9a89605021e2f2401e88f7031a179a457c865109a210c2898821069a253c37c86cb110a4f4c5364885979200f4b0285210af2429c8b2482191ee219442688430a262214457882123a22862457d34513392216432884d1086144c37c86d516922faa410d605179200f4432884d1086144c29090a715e2459c26c8791072e325a300c60106351e8633a87a08c0358140878bc9007a06341b488f703be002c1b8860113de285c45e834d2696431437794bd21e2179e2f386788c0320841b481df0e2e4d44b02810f179200f447b818d06e21a448e088852496431437794bd21e20d442f3c0110d22492c37784ef23821a5c38b82a52a06269432686e70bce065407482df04fa09ec0e645e78c5e092435986010bce5642326c0110dde16c49f1854301d2193416f824928512086005960501e62f2401e8b9313322f8c1a693d317da2fa42b786d5214e208437c887710f248b489490d92b561e44b0593ed179520862b7800b09c2145c5e593ed0f224364410955e914f429c9f6488586e20da48e0867906a1220e963911c90e703245eb437581da15dc7fa4325836a420218dc00b06e20c6c192822706ea4d0c8e38a388783129c33886b286eb0c6c1b8800b064a089c1ba8047078228c451e886510a61fec426884310960dcc1a991c114764d2c847938909de28d42ca844886eb002c1b88325044e0c6c0238a38864b0dc40058b1d03020da418d810906ea0d5c90e87f10fd24504192874504ae19f417a43758636002c1b8887302120da458e906309e20fb4432884d1086144c37c86cb06ea47cc224857927e10dd6005888486370c6c8e3800b078229444d780c905f645fc29683748637220c18d88651092214c85b87fb13e20f0482f94e314610c6e1e0800b14a226bc18d8a389107220c0058371045a4f74079811707da0f044874883801621ce1b883ed15090f0644183c110e60d34289873f001651745bd488380160f044398a3918e20d3454143c190e61cfc0058371069a0a9458e83690ed2229c43288492282220c0ff82f30cfa0f02453c00b230e2a0a439d101069a002c1b8887307da221654393451509220e1b8953290e728e4419d345147519e634b869114fd169e3b0849707bd14663b084a307bd)) (q (ReplayFast.packedGroup 6 0x1634159871106ea301c6de431b8016258c45e4279869e07ca02fc1f304f20d2c02f85e307d20c6c159903d01da26ac3b381ef0706373a18dc1d50636165202fc34b078a017c1f4c6e702f201d43b3816f271639e202fc31b0ece40f44d581ef0f4e08642388a3b146a15bc32b83e900bd0c6e28e85e684f307cc18d834f0a1609e21d4cd8b0626370a1bbcd631aee262c189833d1ad509e62ba81d503e2002c3b0827906ee54e41d4437783e209e42d3852b19fa002c1bb836316de2eb2295c00b19fa297213cc761056626345fe81ef0f4e44ec4e684e304f1142e0f881d50a160d3a28cc1d520a214ac3d2875e8a17002c3b091f703f614645268a570a3a297436d9498893b056ca114055a3ce015218dc1f30636149424e834f0a1648c2271c00b09c5142e0058213043a273c60b8b1289c7032406789f6893b149424e9231069d12761598213043a0d443b0851900160acc2928ddb139e03242c3871106ea09e218dc00b14660c6c9e98a5c86370d3c28e9231056614746ed82170ec2002c4d380c90a3a161c159871106ea07ec13cc51d0e2242cc25a85750b0e47dcab688a5101902de0f980b7063609e4542448981ba34d40c5818f1799118e193850a84f309e4005834b177909e60058bbd03aa07cc1598bed0ade1b542448463142e09e403a86e702de341490f8bdb106e20c43d7888f03da1c84061864f058e571c95a943684f32fb436a81f3056609e45ed8e670e3e2f2c44788432c3509e60058bbd0a422fb436a856f133207cc15984a10aee12ac2538bcb04f2586c43c9107225207b439081630c9e16c426a882d1ed61714add8b5f0482189479f83850d7109e625386d50186574caef807316be0904aba862510f221fc89487cd0e420b1413c44638daa15bc4cd899900162ef40ea95a123d61ea43d7846300e912265f686d50ade266c4cc800b177a07540f9821b23d6285c03a95a10f521ebc231c843112a1c7c3908bdb0c9e1094b0d8bca884b12ac891431b86360f1418d834b06362a1c36a84e30dce36c40bc87671cf10c6e005831b14c50fa632b846286370d3c44c8525001628040f8876106360f7a1a7c2b306a102de05b800b177a2ce4a578a84816f0d3c24e834f0ae202dc2448a3c869f002c531800b22f22c620f9c34f03e610941f48b9322a61d5a212c349084919360c181d52726221a2a9c70123321e0436591e8884b0d3c0f983e903e6002c4a5834d177d0a9e1538f7b05e507ce21281f3069e154c5c9835b03ee0d2c053455386921092270c16309c1031629080c522c913860ea852b20a21e94912442583e6002c1a781d509c20d3c0f9800b177a297c32685210af21c74005896112ca02440ea852b20a2419c40e852d0a6e1c1c43b87a5102a19f4912922302c6154c37b84d50a2e187c3e88397173a4fb45d3842508e219cc359464d80162eec8938bbc86430c5419041f3913e07ca295c35b0a55015e25a80568aa7414452d41f3869e154c0f98349224e029a2f3c7672141154e1a781f3078a154a2f1c1d52c3a16568f580748aa707cc9e9807509c740f44d9851d0ece1e9c850849714e62dbc53d43779132270a18dc00b2142125c46d8b6f176507ce00581f301210aae8938ba883e707cc155874309c6419a155c35303aa002c0fb831b14c2147489d89ff2c6214ac83392df103a41445d4852d0cfa210c3d2867515fa488cae689e083e707540058bbf14c60aac36a8899030e28041bb92ab03e6499c1a980f317660a94a0c437780161ecc3da8a070ede210c0b18bab0df24fb428b8ba0869f0d3c1a5800b01220d341a7c34f06ee252c269432f82f21b9c19787fe89a70d240534377869e002c269837717764c345de44d380162c5c9868b1886ef065c005832d06ee11240bc94db0dce05a472e43778ae2065c9f981df06d22f8438c85e30aa60ddc0b1874f0016024428e857100164c344ff935f0f52079406180cb209a2ea21bbc00b12962efa1a7c377113e134c2ca94af069e2c1a2cac37700164dda270d1eb1769134e1bb889f069a29421d4d1eb14b90dde00583a901220ddc52894af160d0dde1d480a700160244270821f06ee45e4b0e84d289c3002c0488a55146208643b2837689a72c2c2698b0487530ea41a484e089c7095c83c44e180162eec4b18b1514be259c5de88f71792581436a93d3251a27f45d780f3109e2ed427085171112429c5ce922d27da557c5d343c5a7a6587403a43a987520d240059179162e15bc58c928d27a61b540fb84e309c2145c58990fd06a62c342b888891126223c92d92530fd248b48a087ad1086273c98186f70cfa187c8bc800b1216243415287a10952540c1798b0f04ae03cc03480cb0646557c69881e506122c440b194cf07890ea61a483a8893b4f4c03a43a9801628cc3a7836903be269c0058a610ade298c94693d30daa145c52e90fd14ae15c49f9889317c21eb42a987190bc6058c0f285710016030c0658a59093a575218dc00b29b60aac18d93d3176d0c6e2b791168557002c9e98bb883ef15bca60400ba202002a02fc4292b91002e02f937d03ee1cfc02f819700160dc44a5831b0556017c0cb800b20f90c6e1f68b3683ef017c0b381f7032e002c1b88773089215e40c095ef167106060cb8b1d09e206040c893d527e107de0fb88ae83b706440ed919c83ef) (q (ReplayFast.packedGroup 6 0x1d843ad87888e9f2d248d5874e8f5b002c4048aee8f431d6c3b0800b0f121e2c8c3954f15351e76369835511011e2e0058aef29ca2a623c4c00b145a461c5174781824e04b465d476f8256352a3b2c00b145a029450d475f889213423a7c56726e914560c1851525e5170e2dc85c28e8b20043ee474389de1fba2e1c5c30cf511ce239847f08ea2e62367c0330d9d1c3638688fa8e3f0b6c0aa470d8016258a234c393072a11a2239cb9d08e62eba383c6bf29e11986006801701cd197609d86b48b6719742d986608cf3012c681817510590b3605982cd26e1193615980e68c4f533c5a5451980b61462312c1af0459178e2a288028b2b063410641c1945e01dc56841ad838206b4282456d8aee1e2a2b4c58d2c05122e973820c853f433c14f40d9883a1e6206ac48b09da5102001c0d500060362295c0b900cf046403387888a3300b403e406780ce046224ac5e521960e6a1eac3e50929035e32d90d301560afc06b40fd80b2049407e439d87c20f541ce40058c7242f4002450b8c72196c433886908a643245fa80030b410f561ea946c89c306fc11643f387e6435a24ac0330bba250c5c5946c88c7181431388410009026604c83810c624f9a215c0412a2d0e665488a8f07322a52214cadb07322b42205c9bb01f22afa1e2c6d309a10cbe2b58df6863b0b1470542c99c16381c1618e1283ef002c2b6856f175107ce6c38c3d056a311a0f6c5691dba20dc41887af111e07b429d9374819f15bcaca405f819e0d2c02f4197858a35b20c0c26b1e11017e0f9805f019e06040b3819703ee252c28d913f166d07de59c915317d9065e02f81f3019e06040ef82c91fe207cc15980cf00be059c0cb81f7063a03241978383248e38643e78d78865f397c6e7892526090c769868a14859307cc067805f02ce065c1c38385248e3acc70787bb02ea3a0c02482c11ad907de4a58bec8303060403a834b032e0cba0c0c7670ae214749c882b3131a40f42c387a71e8e11c4a738c6b05820d141ba8dce819f07cc02f800b019e2ef4005816705660d443b98bb50af2002c16481811629033e0678167032e0cb40fb8e5f02f20c6e25787a685930d6c3264279858231d20fbc2b316d9033e0cb832d05660d442c38711032e1dcc224851d06ea1d840fd84e31b9d02de882824d009e071a02fc279069602dc02f827905920c6ca57831d08164f4c03a8521043607cc159835d019e0e2c2d185450a8e3dac42c85bd0b7e43c4acc8462819f07cc13c82c9016e017c18d94af063a4f4c03a81f706ba033c1e2838508520d6c7d38637067a398a1e2c1f304f20b2405b805f063652bc18e93d300ea07dc067835d04360acc73383c51e0a13841ad842b0a8a151c24a44e18c6e02cc5c380ee892b0acc40f8347061e123e2de92c4885714841598663092a18dc40f8165076e3a821e2c35b1b8d07de05b805f04f20b2418d94af063a4f4c03a80cf096a07cc159857707160f140fb838508520d6c7a68fd519563e9c161834506863344819442986b637420fbd3d300ea2e24205821b091207da205d12713290f165c484ab0aee12d410d837b06fe0cd419c833b1afa31740b8954701ee12242078c110ab1033e05b805f04f20b2418d94af063a07cc06783c5224e2f621e2c0b700be09e4164831b295e0c740f982b30aee0e2c1e2838506f60d6c7a682c114050f1606183c503ef086c25395df03ee05421e3c18b1a6907de1ad88f503ee0b847bc8b5c878b030c1bf83371fa20b0463e431d859209e410d805f016e07cc1598b37063a4a3428b8e67163d0c6e54181f706b6470c51c42c984f20d2c02f80b703e6102c1e2805f063609e416494af166d0b2605b870100be07cc2058873056603b418d8279078e275c1598b270daa195c85288910fb210a41938af704820b22214cdcd02ca372a205c05f016e102c50a81f706b60c6c02f840b063a2852205c31b04f2017c05b81f3081652bc28c8b36881707cc18d80b7219a0c7613c805f016e07cc15983c727a601d42bb838b06390f1ea578278863b1b54946884f0a2e223c58f87e510864fb437b81630c3e0c741208af7064e421a1e2c873115607549c0438b8a424ad48368ea0863709e41a5805f063629bc13c80b703e62a0c4d78701214a224c40d838b14ee20d4444914101924c0c90f867d00ea429444987ad0cae15b4215893703ca0e5c214816308e20f1c9a0851f0a8613521bbc1751af90c6e02f89af06362a0c1a58278863702dc0f980c900be09e436a884f112620d490f80750daa213c44987ad03ca058c9f6876514cd09e602f80b703e6002c52f831b04f223dc58a800b174e075469d95c884f307cc02f800b06362e9c0678a5f056603b413c82291af20d4439a87330e620ddc95a8ea1298e2ed213cc1f30636017c0058279176a002c5d380cf298d09e6005805f03e6297c18d82790b1a0acc2908ddb0af212d4076800b174e033c4b1888517921cc4452431b80be002c18d8b15078a011c02f800b06362c5405b81f30a3227f21e2c31b00be08a40058b1503aa09e452f80b723d62ed4005896312ce0f1438643e9891e102c41185c8878b1cc42708b3c8637017c0058a5f03e60c6c8bd800b176a083c60b89fc86370c6c02f800b22f6297a18dc1f300be002c52f820f0566148413c8ddb063619c400589fd0192) (ReplayFast.packedGroup 6 0x2c5c0058a98878b01941f741fb88922b9a0b4c78b095e2efa06ac16900ca1a4c06a416982d207ec032938d00ca0df420d85e683f715040fd81691342289c1a5806520e2288c23d8a2d0bce128c28e80750da60ee6373903e83f705a40329071141e179c251821906fa13bc28e81fb262a01d4259834b0a360ee44da89c7138227240c185670da60efc2c143b980ea0d2c1dc8ae112e62b8a1dcc38308f640820fdc075069608645678a8f0ace1b4c0cdc18325f505a61e2857300ca41c40fd8671094614741dc8065271a0f14251882b03f614744c39071098e103c3af8671069a1c440488179242e1b2c0b48c17134d05a60b4850f106e1de43d781e501921fbc0cd87e707920f9c1638e6a881f13c427489bb15762afc23d8a2100ee19c41a694ab02f2103c402859f19b1131e03283c500164e34251882b03f6147428384f109d2261c338871d20e20d34a5587110eae103c90b86cb0b3e131c2d889a0898f05e42d887ef138605ac73784c707c633722d8c2fb1b09167e0d2859e89db13bc1f743c5878a0194acd90a1282e088a1e2c4ed00ca128c3d39071078a15062c7805e878b2aec5108ac513760f14aad44ed80ca42842768bf70a820194251800b20e216c45688a2f139229f457145b180ca41c400584a30a8216c403284a30f4e213a2d8cacf145a271c53e8ae08a83019485084f1271a088c251898720e2077c1a886752622027c00c801b0a81167e2f19311013e006485644258ace1e820fcc915107d0196032800b0eb61d842128aef03f2567454d41f980ca10940fc917900161d6c3b08aef0daa01cc8738a2e8aa71e2c51644258ec201940058553084a1fea07ac51b01ea1b6c5b4455380ca002c3b084252ace167a212d18700cb1d9c2c780650ec21d6c2a940658ece163c38e8065103623bc3ad8ac7084a28842d589730d021d7a212c81b0ece1d6c563870100ca27a455e856b0daa4a3c49a90fc835b0d4c17a40658ece206c546875b158e019438e8a21095e1092032c81b0ece1d6c5638a8d0e3a07e41a886d511de23b438e8b5509a21b342b8852521ba12d42c384a315fa19d40d98f0b0b6246642e287190d7e01940d68fd307a11b363668abc9037163c3ad805e854f415c153802890332c4c0058a94902b273c00589b490132c340058a8e8fdf27d400589bc8fcb3a4476483171d0109d66718eb904ea39fa3d1cce50f4635b23e6cd5d062237023a7c3111ffd1c0e44c8a8c84174e64105459ba24e2802155cabd05562eaa2b2c34520210cee36a90e685fb0dac5b241f983f21d6c3b3858f07ba0bf48bc8565067607e43ad87670b1e16aa2b2c1f90eb61d9c3b0859a867707e43ad87670b1e0f743ad858f00be1d843b3875b03f20bf44f485650b360cec340ca210a3623b4251851d0e0215cc1a881df0cea1b549cf8b4306a619f435982a52a0615b483082f30c224cac0ca9099061a0d1a19dc7010e9e1d7a17ec1f90eb61d9c3b0858f05fa0f7419d858f0d021c0c02f8a8c8e07163c02f8abd0daa1b362b590c68d032b1458b8ba903aa2264b1889fe8677163c1ee858f067616ae02f8a210fb22af219dca61162e0cec212c5ab0ebd0bf60fc875b0ece163c1ee858f0ec21d9c3ad81f90aca0bf4328855300be0d444768a8d0cea109455d85170cab0d6c9cf46518b1e166c02f862196aa13422cdc58f0aa7017c56242fd8b1e0bf41eec05f158d0bf617e84a3095e0f743af90bb0aa6088a2b2c4a311461a7423345538a36163c02f8351151a039436a91ef2432060c0a7816310ee03cc8dc855287bb12bc3af851d0ae60f7458b44af86761c0436987cd02d24c04546433b958a41ac58b42fd9442298c5309127146507e6005875b0ece1d842c382fd0b36149457e81f910f612bc54d88db031a3f741a8905d02c627540ef86d5066e0cec2b28ae9096a44ec85d85710ab2015c25484970d5602ec20b82df0b9621aa257c7610eb60bf42cd81f90a4a2bf425784a922f221ec0058a91151e16a62b5855b8a2e481a257c525217616a42a384af24f20d4c3f744af90f6200a0fcc00b15de156c23884af092e2b840fc859fa2f22a620fcc00b138e0d640fc912e8ab7167c29285a90ab6002c85d8ae71fba058c9d3459f80161694577459b85fa002c3ad87670ec21ffc2cd8903120e28bc2cf88db0ad61f9425484af0d4a1aac3568ad1139201dc6758ced19d2195432886210d0221bc86186cd0e064a0a3f2c7ff001621ec54d90bb15d21b4c3f2926f13911f9637387e48b3f002c43d88151535166e3b0875b05fa1ffc40d881d10b212bc24b86ab0b3e166c4278809096a00f4380800b118e26845128a271032287c8be93dd054a1404281810f20c215a242cd0bb109f202441ac00b1452208e1ab94ba903b21ec00588091435206e3ff887b094642ec401881595fa13c48be480380162d5454a47ff80162bbc3fdc80914591fbea5d94c306c51f967758ebf025e33ba3ecc6d50fa348642b593a28f4315ac1b142fd8eb61d8417e82130f411f3628686d3098b159c26247a180161e843d6ca9b2b3a2bba3d0d1870b491e26005958713691696005956715310bf63d687890ece1d6c2d287a1042e461c00586d51392146c1968d8525b6439c17e8ae9038204a4091812f155243dc31883fd1bfa504c6e447ad8f121d843ad87ac8f13)))) (q (q (ReplayFast.packedGroup 6 0x259a1d9ca9b00162c621d5d433180e331c3784379980e3334a19436599e6366c63e43599b560b1c78d433b962a002c54b431b91ee2802110c561105d087e3489326843b12142418b9683cf07c40f342198a3e0eaa10bc8712839084e0178ef4840b1a441b289770eba1a448db8365262a45cc2a2874283f70d9444b869112ed07be1608e928383373c7e882c52059066e32b8de08307379c6fd83111be505ae1b5940280cb557403241699dca108c77a40d589c60242052ccd3199501962a08169069605a405280d500ca05ac81e94b1137e272475e89c70fa226820b5c169014a035403280750dce05ac0c18aef0daa2934109418380ea086452681c115b105ae4e48b55138d05a605280d500ca08140b4816b0aea54e4ad78bfd0306236c57494b7145d060e0c18abd09a252dc5104183833607bc1ac913129c214ec0c195710db628a20f7ca8f24022a520cdca9129ca28920b5c06501aa0294102816902d60c6c373842503de066c36a8a9b1132084a0f7c70303f5066e0cd93cb008e085a0cdc21d033620d20b5c1ef02d505a64df89b5139226ec1ac8789138e15d41ef847102d244c41b989c30e2214ec29685370fe655c440b86cb294643d439e4205814a019410280d5137e272410f89c70ad6530c90383530a364a3c4d0421f937603544df80650b0e15d492e89a10a3652dc4e1851d03be1c441a680571372376c032851d0e2242cc3d384b50aea03542c391f7092e20342b286cb0e6e23e46c2421986e218820fdca21158e12bc26841ef938e22641f3416b8aa62b12052c541014a0d2406a811b014a01940b581ef01da087c0fd82190ae214743d394b10952125c1108657019a378c2fb81651019088650f84e71515087e052816b03f601940f78383023603547e886d5069240bc076898d155e059460341fb80ca07bc06a83830ae21e9c25a811b0b0e0d24076898d0eae20fc1a184970ac905ae052816b043e01d4a1f86e70db607ea0b5c0a506961504052807502d601943738aef0da6084e0bc8a2f081239e20b5c0a500ea05ac5aa81c083f7019477c41c1a96e28b20b5c541014a0d2c06a8adb01aa0d8c512897315b102960b580a50b1e0f72052c16b014a07040fd858f00be019406a8abd069a024406685251bb6161c2ba87111b6646ec3fe894908e2046c8fb956d157620e455f840b0e6e2dac603821283f707040b5858f00be134436d834d09a2035455e811b00ca024407680cd1bca47dc1d98aba838305ac03280a501aa07043d381ef0b1e017c55e8ac50ffa15ac36a90fd111248b42548abb16d6125c55f41c18ca205ae052816b038207ec032800b0f4e12a4568851701aa1c441a6883915721b2c2d84213a776209a0fdc065014a0704005816b03de084c3d641c1814a05ac0fd81c10e3a01940f782130ae212d429280d50b0e1c441a688391b66376c3ab86cb0e6e0bec11080cd1b22378c15e8dab068655b42b242218016451c54841fb814a05ac8c381fa842f002c2ad8a8e83f701940f782130b490706032921482d7002c052806501aa07040b5879115d22b4421481fb24ba1204286811b069a2ae406686db16ce169c57141fb81aa1e440058ad115d21434a5c8aee82d70294032816b24ba1c7408d80d500ca0d34076875703f6559c40c41fb85f6085c0058169152105ae06a80a502d607048bc81fb00162b9c2d48aca83f7208c0b483e6838347dc0e08065153a12a42a194c500ca002c5748aef0da603543c88ae308ee0ee20e0d1f7001602940e08ae722f2561c40c41c181aa0294032816b095228443738491038211dc36d903e8383002c2079135152505ae00581fb15b1029605280d50b1e05ac2d583dc82d7029408d80d500ca163c02f8abd158a0d3404880ed044102960b5800b0236035403281c10e3a02941bc851b06761e445718497296e0f1219dc00b067615ac90343c58f4e2ba21bcc00b02361d942ab8a2686772a442ab8ad2838305ac00580d500ca0cec1a681c086772b845168ad9092e52dc3d38ae68383002c08d80d500ca0d44076875705f60de43fa88430382088606695f283832b4cab68b4906c505ae032816b03821c741a6875705f611ec19692ad1db507060b5800b07a61ffc8c38a2f03820cea0b5c00b02360354032816b0e3a0d343ab80ed05f649c45648217819a36f20b5c0d500ca05ac54e84a90ae2085c23b832d2041085e0058ad915b607ee5aa836282d7002c5648a2315a21f6456740f5877e145c2c281870a61035603280d50a4a428206ac0f500ca03549e08217044212943d3816b0016112467e8a3282d703d403280d52782085c11084a50f4e286c5108a2902d207ec517416986b255f45a440f580ca035425287a701ea1dcc22440f580ca035425287a702f205a44f684ef2782085c110907101ea1d7c5468abb02d61b6c2c281830df503d638883ef01ea0f14a728ae8878b29d40c1858508da2b4420486fa81eb206454d816b0db603d473c867d0e6e1ad20cdc19b0ebe112440c958715d1066e90185670da6066c5468803153505a60b481fb80ca035427689ec82d305a403280d52782085c11084a500ca1e9c0fd875f0892461c57441fb8da607ec393879d095e2b1a0fdd203151a461c54d416980ca03549e08221042e27b425287a703f605a427783c4881f2b840058bb087cf) (q (ReplayFast.packedGroup 6 0x106e5418a870dda28ea081c3d90205101e4df8073141102966fc80a5024604a46a7409b8136424472681c686c332dc65684bf18390226044836082c305c40b043ed89ca557a064cb3701922a621b3c36700bd0f0e064805e854301cc02f42759c5a392c1398e7284cf09d41508cdf04ee3a2a0c0c3ed0786099c0c043ff8d5221421fccd471a6e12fc66e43ed878633fc1328d08878734741338f2c86df2d0498a435f8b7a0c3a18dcaef1532465c51642f9955228748cb8a88854309d4139827119d107769a28aa6833f4f4c552413182da144c0989197268a2bba0b6caed14564e845754131945e1954516410380e64df441940a18032028206ac07500e605bc9b295f710e903269bd807480e705b45e4816d01aa148425a818d054216342b1858f0016040c08d807306de25f441280f3019211f42cb884910962134429922d102e210c3cb851303ba117409883bd074614149a28ba90966559437e8b53072e067a0eec0c901aa01cc4be871703be12d4150858d001614dc20284070ab215dc8fe8ba882634f249a28b9e81930a8403980d512fa002c9a28bb080e7040c08d81df02da0354290807305421634005896d01922ecc43285790e223c0c23e884910961014916881709ce2e841d18bab019655941cb84d502c61c92081c03d02da035403982a10016040c4be8a13268a27fa081c96d07f1035606a926d00e60a84005937b17710356150800b26f6424a064c0730542002c4b6831a80e705b40c6858d0ac6077c06a852700e6040c0988711089a15e47819253080a032491484830196212c40b8427072e13540b890ac81930354039810302621134150800b02da077c08d81dd12aa16342bc87110a4e015c7818563069a581491380911bb603cc853864b174603248b2847d02ca23e488441dd869a4c1a098c10300e605b406a85270e7e0a84005831b12d204c41f689548263551c8b1410380e605b406a82a10ac6002c0ee857924a6113429384d70262040c1af817122ca489c36589f908ea5692098c4d70f1d040e22684d7020627dc453960480e705b45e4842507fe05b406a85270542158c00583c3175a068c23e922901960d34b0288491096214c04880f3245a205c3cb879502620be40398b4f0c6211221e1c3ff20a6212c1e191070542002c1a6809102de18521e1c5090e7e0a84005831b26d625a206ac16d17920352128c16f25d10356221811b03be0a840b6858d0ac6002c01e83c30b2e2124425922d102e117c388841b0a4215e47818405069a58141b480911bb60dd407993510192429c26a8397209e094406a960b172d0946338842d04a1035620d844302360a8400583c308be05b42b18597109a210c4258b991746144457880d48837110c00582a102360f0c2b1859702da58140798849245a4de420d445f8ac6165c424873f054205b4005831b04722564b02836901e6117c83c8350888705b45e484d281ab002c221834d01a9134e0b6818d007a077438884d303ba1c4401e81df054205b42c6856300160ffc7818103080a27d44fc9451109248b4273d0b52c09135e47b88b289a7004c01290ac8887148459e89f302c60e5c98543ff87fe270c8ea911e87ff23dc0b6431b8542002c18d9345177d0c6e18d82a102da06342c6800b084a14840ef9605179203cc01e90a723fe2ec4432847d1092212c429922d102e1e5c2218b9f27da2ea406592b12aca04c41de839700e643ac1ff88ad09b1110e25a853927922ea4202857727c61c642ac44258542002c8ff937b176d106e0058bad03464b5c5cd431b854205b4005831b03ba25bc1fcc103140107760b682a1001623dc8ff89fe8207077c0c6820f03ba34d4081852911050c6e150816d00160c6c150816d001623dc4ff83f913850fb62b18b028747149c20d849f0aee0e8c8b18425089656b4584837487872d1480e435f895a1ee2150d4af02d90796006801901ed05b69be816d065a07941f6800b268a29842c7822d27ad07969be858f07da002c0b6822d0b1a269c531851323fe2194530884b109a441c8468843243e297425a832d0df21b2c1a680910c2a03240b18d6d088637620b6d37d02d9076631c90bf054105b69a9816c83af12d44c44189a68a029a0b6c34b02da4d14543416d898e0fb44d893d300ea144c432884d10861be436c86d10d961bf442591071092450446f88dd06be134c2b1857f019256840f285350a7607640eb816302da1d0433e86030312139c08b9209178213c42a19164831319fc26b8189078620ea1f6c50707da13a2283d35309d34df408584e92386002c38881df0b1a163c58e834d09e2024419693d314ba15e47818ddb17a6192c6d9883e89d34df427444f7821213b61b482f289d3470c0058a63098e2982273ca79098f144c94643ed8b1e0fb2259c0cb0906144c3ca85af026107d649481f4842f158410b4425872a109220dc89d08350f5613b83d4895f1764a3644a98e361a12252c5270dfd128e03a8818885704dc215449189fa13da236c5d30d75112623b880a81ef03dc0ba44298b7644520afc0211785021604292b8803f007c0af442589562a0220dc4ab22550cc625d83308817010c68b440984c6148a1f7c32716e10f7e12b859287bb045c01e932a83eb19c42bd92f9091a07d4906929e826b04d442643c588fe27d21dcc8fd0016) (ReplayFast.packedGroup 6 0x1c34010c0650042009402f88fa80431d74010402580420e1c1a48091047608dc4098021070a1d8c11b82390d4e0a4420488e91262131c497402186960d2404885d1047608dc11c85c1047a009401088f51b2a066418f83130dca4edc7b84021822a174400980210b82039c19381a10dca05bc42b93af00f1039e01281150692004c010838918ee2f1a012c115069208dc0128013004208e411e837b0336039c1f7837683370d24048823b002607e208ac35d022a01944969345125d066611d8237047208f447a8d95063e3bf477d82b71af5045611c83490122090411e8237022a0e0c5a341898dca31720b7c349012208ec11b8025002608f47868f19062a05d40f94115846e08e411e82411e72130c78040eb869a024203fc645085100f600a823b26dd009e7e88fa3057240b200dc01b0106005c0e340238d36204a00bc015002e079200ec295246e0a3a00ac393007a1bd4013801d02de0054011889d01d200f403f956d0b7e03ac0488255089a0d2c114898a804f0e5400e807f007a1624013872b06863c0a013c07f003a15e41c88015004e42e46ec40eb869a00760cc801d12d6002c480401d833203ac1dc879f0b9e174c2df801d0d1211bc079846d04520624486954511dd00760cc80eb007a1da400e8bc901d606643cf82d5002a008c08a80e9045235e40c48957019623ba0c4c00b10f6239a00ec0eb03321da43cf82d5022a00f400a8395003a0d4411694c5013e0d5422d40eb8f3e066403f803d072a0e4c58080eb092e42eca9e8117044504560c4819b035206641dc807f17120d4428d803d072610fc08a84690cfa03cc0f689012b5221248a093030d3224220f6c00b00e6145448641a980fe15dc01e839120dd066e03f803d07220e540cd4199869201fc1c88015004e0664a248b890aee232a0ccc07f007a0e441ca8199033715dc0fa4199869200542e685bf0cf6095410f416f80fe15e401e8589072200541ca84b70e6e4bd4750935909b503ae03f956b007901fe0c483f7007a0e54075816f033201fc4b5895f12ae1b4c2af94c512a501fe005807f007a1a4c0b7819b0a26119c238939c83370fdc2ae8561132101fe1fb8015004e008c00e89010da601fa0b7c3b901d705bc47e81a902de1e7c01e8395298a06640758075252e23ca075c3490122173c2df83f70dc600542e68023116e22c40cc80eb0cf625c4066819a83530fdc480816f869202441fb80d5132e06a403a85cf0b7e1b8c00a802702fa095490f816f106238ac0f6888f058e1c821fbc3f700160624236923928fe0fdc91c83c287ef062423692391212239c9ae88fc831300f424b8188875707cc78683151e31087e1a48091043e16721aac00b2a7623c21a8c8d10016232216ac8a9001622d210fc387075507d6246844a833b3c7479583151c3d066601e848d03131a4c233416b85aa4af20a6c425029504d62898a3e814f558c7494091814e04d402f80a70e2e002c8db8090826b029c0058354814f029c0a6809128ae04d40a68091014e0d4c08483571572077c38b821e814f029c0a6c06503122ad2053c0a700ca2ad2053c091014e4c8c55c40a7929a029c0a6926d15150536ac08090826b019455a813515164d7455c814d26a608a209ac14d00ca067409a8371033104d60a68065026a2f24116414d83ea2ae40a6816b026907d60328ab506a24d74545414d80ca2ad409a814d012207d455c935d1516077c3ac41f5829a1d74048414d829a019455a89b903ea2abc2418513282a21248a090b70eaa2ae41a88b3f15150d4636b8134829b01941b88135014e1da4200887b029a2a2a0fac3f706e20d440fa813488031a3c3b443f7826a10041fb8aac8803019455a809113721214a888763014d0d9e9888400826b019409a8366833308440cc4367956a0d5604881898696062209acab113722ad423e81351572544c9fa413593722ac455a8135151611f43488ab5029a4fd40ce884d0a4a210c5a4413586aa4b3203bc0772552121409a419d86ce2ad428989b9080a2abc914884d1086463c2168211143e28349a2940f0df2058c053819d155910b61b38ab5137210145579229109a210c116818d0a2623ac9a286f9014e1b2c59e817102e64482202c36713722ad4298822d03be148428989b90b1a12d49a280a70e2252ac0eb8375080a2ac423e85991092213491688430df21b2c59e842722c606d40d9842d155a3724693811d2c1514c61088a1f281e14c21b3c00b00e602441088a5112960d9c0534535855e44f2298d0f7155914b63f887f9245a456ca33452580ea02440058ab28a472e9c0058ad68a3b002c569451180e623b2154c23b0551143e02f8aa48a0f2bcc0058a8889d34a8cae444e797223aba272c3131d0513767498ec1056a3aba09ec149027a11a49f44457a84a115a26bc07315f20f6452244d3884a0bca076c67901d912ce355871e890f4ad425395c70d7218bc4f542218b3a0884409445f85c2054a22ec2bf1f29085e380821688af1dd45e2444987120eac0a18f26871f4ad46d0422181664c12067ce931dea0b1c6bc40c78fc2277202ac1d50ac215fc3808055019e277449b8221018e222444984dd0a2245048ad853d26064b5422b838f1052121a221c103147509967be8fcf04ca09ac1368f451a5a0a2c81244278aee3a82212c10d1a81))) (q (ReplayFast.packedGroup 6 0x1a94269402380360c9c04a802104360d741c48f6b0692007425395d302a6532c17486b318c6008a010c01b064e02547b58349003a086c15782e107525744876401b809a129c0fd801b0696104c010803d00ea2d5402a403d955203545af40218042005402684ab094e086c01e848901ba020c9528dec810700540268577069606e40d88b4b018a07840b0403d802a01342bb84ab0a42129c1a5821b2ba60544041808d0372459c06295ad1a62533c01e837b068d023610d804d2ba6020c253815109560d2404880b70f92005405c83c70079015602684130696006c5ae892f16c22a9c06a856300e6128457c947716ad013602684130696006c03a814501aa067a026c04d00aa023405bc21b069202da046c21b06920244712859d011a43b45c34055809a086c1a48e670a420d2c02a8b87076e13641a4848f27f501561a4834b091e43c40268349221e086c0488055066e0dfc26e4055802a148410d81cf004a05cc69890690692399c1db817101ee0d2c24785c30712059437986ab0d3a3a843a5853f0a861514205834707a200f4235404d84360d2473385210696009402a804d076e0d7424793fb09b23a840dc817121e215142a3834702d60532026c0550a420d242d1834b02e60d24048838502ca13641d8804d0cf6190c1b240558a420d242d1821b00aa02361a480911c4a03bc2ce4055802a00941bd8623070a06041a583490a42168c00d821b012202340b992c7266e53d41bc805f009a136436592a71dea01545b08af906b6398a02ac6570ca62bd402a8b5a8303104c1a5801b028b0d240488aa7154a2a842b086570a26181a00fc3490b3a024200dd35304be006c13183490726007c1ff8145026e02bc87d90ed170e0e140c04145802a097c1c9835d0692024400d82630696007c10d8e6707fe071414c8f051eda0c3c3c9886d004a05147e582651a6218cc1a385ef0a8a3c647508540828b05140c5818084cb005400d825f07260d7400f826307fe071430783490696086c73382991e0a3db4187860d10da00947e581531e3e34c41c2834718ca09942a2840b0a420e3214cc5c32651071610d83491cce104c1a584f910a20e140dc81c5011a051435c83b702ca136403a857d053211b21ffc34910da0d2c30b826118ce0ffc2e1813b0d65007e12f83930696098c10d84a701ba038c00f815308ae0ba40348c67299a1adc952838504c9115e00f839304be006c428818100470054012834b04360e1422b84890dcd007e1c9825f00360094131821b0106025c95083ff003e0bc41a480230121007e00a80dd169612ec07180831a62129c1a484f918ae0e1429e86b90682007a22bc015004a086c1a48091070a1a9c24485411e310ffe30b835d05e50e4e12f801b0a75097e00d826304360d2422b809083171ab40a2885080370054012834b04c6086c1a4833707fe02dc1c4801b04ca062c27c86ad04be05440aa80b9078e2d2a12fc01509120e4a0c5c01506960ffc1a4821b04c602dc00d82650a4212d4012853905c2098464d82af21e6062c5a5825f038e01240a542658dce1504131946118ce09922a0c6db00e90ffe1a2833d06860cdc012834b04c6086c1a48385055e0ac429e85410eea154c0a984a710da0ffc2ab88510d460bd22abc2e318ce1ac21ffc26307fe170c1304553802a04ec170810505ca1adc5f986b50bda19ec66884bb179915061c2821b069205540a582e105ca15041ffc263284a0ffa2a0c2630692024435891a706f114f600a81b90c4d14ee1a4809104361f2229cc21b04c6006c633405182ea05e402889f2854b0a940484537961e002c5484531802a14142b481ff211514967078ed9062e3a0a100ce0f04023a0a128c065001614445a88b4f04a22d32288c065001614445a8451ba04e3d1c7d18dcf09be092e055824a8a2b08a476d45118016068c9b28af289cf314c65083131919130e1c3845b8692116a226c44d180912de032956e892f37341898dbe8583318460882c11915123664482b518bd0a661a4809105320d9403c80750a660ad47b08f51097e38b2237cde51bae12fc6b0446d9f6e38ec25f8fac88d3139c76044678002322415b8c0e88b71f24048444d856e3132216cfa106263e5a204c385065110166048c49058231b20cbc1971d650fde18a8ed887df0d240488ec1058a35e21edcccb058a34721dcce5b1fe60c5481543b59f82370c15b8f9a87530d2446082e107dd0e5602f8a96872718dc70181c68723133c2be4377862e396a1aacc4918b60ae462643518706204a1a6cc4b11c2300a16ac3830b390b1e16082c71fce0c4c7e0427984f20ea418982c31b5909e66f082c31b75088e5258e1d04f237341898d8283f33d8c1628d9283eb3e346d141ed9ede3f5c3e38fe083cb3e8c81682bf1b9d06a602194be83370aec7a341158ce60242012c021022a00940cd88cf11da01cc1ec890a8337008408a80250a220454010890b033625a4012851311da4dec432895d10962134883884315e20ed459e419ba68a009208ac02500160454289819b111a23920cdd1ff001607c411d823d120a1abc47241999d5e3a4c15d8d78822b045400588fe82df3a4c76583131df104560b7811500160094482935d11c905be11d823d03be3e4a08ac025001608ec11e86af2b022392012c0650049039e2c083da804b) (q (ReplayFast.packedGroup 6 0x1fdc26042aba44e0e4c1e381df06d2163416980252c0a0634293810f082e05142e28f2f21e608762a791db068d085e0328349078a085c1d88522842f0f1410e85af0b2e085c20382ab0762274a203c3b108fa1472155c3c50b2e01941d88406842f085c16982ab022e13b2155c3c5042e045415543c5843a16bc2cb821708e20d241e284770906120483a8814890311dc23a8483043a002c2cb89c088ef087400585970b7e0f1410e85af0016019423b8adf244e2a5a1e2c21d0016165c03283c50b361204566459b8b2e087403283c5001627121e2c349090611fc3f7421d8b2e01941a4821d0b36520c24183c48b3708741a482170b2e0e4c1e381150b36009403286008b370d24012848308ea27fc4fc9227139e26ec197859a843b0d2403282170b2e0ec408a8ba713ee087423e8ba3244e0aaa300cac3065e017a2cbc6010b5e165c10b82d30692019427b833a8c03165c10b84710c9e01941a48115078e0e4c5dd86010d6e0094032832f0ed1180630f86d52b71165e16982170692045427b847105ba009403283c707260aac19784750c02043437a82f50b2e4302300c40f0c02002c5d991271621180655f85af15250aae1d88349004a0f1c1c9832f0a6e16bc155432f816e492a10bc6930d220ec408a867d0c9e01941a482170a46017c5768ac315d60cbc380888922820d5c3a342178692193c30084750c0e2eac10b8ba88c0f002c56c91ff15b518061a4840f0c02002c301d18715c518061a48217176517de2d78ac28bcf019457b85af16a1068e9b281a28bc7019459685af175d17560328b270b5e2e9a2e9cc2118260c4461545d180ca275c2d789fc8b9f4cdc19645cda7a62a322e3cf071c360c5477f45c38d220bca2e0c00b134116fe03289c48b6f05c401445af8b5e002c03295812b3a16c60758aea8b5f560445f92392ace002c0328aec85eb0bc419b82f48adb19b42b693328b57089c744411d981a353408e8db48b5336a47f382bf1b750ed67c383b5057e36b22d3c4a70212169411b81df06d216dc14c45a5809601140a745a3801601cc5dd439d8bba0e722cfcdc51ac20c546f245999c963f1418a8fea8b2f0544a3d814e871b414c36e929285670acc1c6448f8566123a154c2b328750076159801c81230aa404844878566121a1c7c2b3071d0d261a480908b270acc2e141a585660692153c2a7012103b615980ec8b1f0acc330458985662f7a04cc2b301310e2e159838a8b0f0acc658458385664c121bac2b306e912a625480908b0329fc048457fab2202422bad061012115ce15993548ae30acc7c8456985663c122b3c2b310d915961598ee28ac70acc5554561856650e22adc2b3246d155e1598c6e8aa70acc9b8453d8566171a29dc2b31a0514e61598704836306c404845358566443a287c2b3234d13e615993b089af0acca1e44d385662ffa0b2c2b302c903c615980f089430acc499448b856627aa244d503012105b60b6809088d70acc416445f8566543222bc2b32a61040e081809088930acca10442d9cd2024220dc2b32699104e159942488070acc9d943ff856645c21f4c2b321d90f3e15990da85b30b6404842558566095216ec2dd01210b5e16b809085a30b4404842d385a60242165c2cb01210ab6156809081bf037c048424f8566093a126c2b304990f1e3338090876319d404843a9856619ea077c2b301dd0b7e16f80908493092404843938cde024206dc0db01210386070809081cb0394048438da60a24ac6528577016108861a4822101210d7607180d486a310b478742c993c601cc4db42c7870e204a011c2c7069202440118350858f0d240488c450047008c0b1833d058e35f419e838704010b1e163838507060d240488ef505860faa163c38507063a4a011c01b069202440118383059109e6163827885f3256ca2542c985921672011c3490122006c1ae833706964d4c1c68023072608541c382f8874b192402642f980360d24048844905f2222c26b439380360d24048821f059345c4164438d86920e4c1c683870d5a087c701845f051d0e3619b8389071a087a1c9c349052e380c10f438d8286051c147836f85c61ad21aecb5922e207ca011c34b00460194287402380ca0d24048805f15ae2bac32b82411e8100860108022802b005429a4359802a44f2154c0150551044600a8110863700541b74205802a0812105c01504150a9e00a82a685d300541f44299802a122a132c0152285057e00a815e83a300540e84195802a065212fc015214d091e00a8bcc810b0054042421b802a20420fdc0152659073e00a8600838b00548b940f7802a03da0d8c0151349067e00a92e6831700542014181802a0f3a0b6c0152671022e00a808a82d700548fa4161802a18a20a2c015048d04c600a83a482070054a6a40ff802a34c206ec0150e1d035600a80fe818b00545a540b7802a2d02046c0152131020e00a887c809b00542ea4029802a00a2011c0650036017c0b691c3152d00868e1802100ca006c011804c80ab00542538577096a428a026c04d0262286a026d1ff083500f66178c51057a0d62011c021003647fc081831a804300840328bed15de01cc59d801b07b22a1a010c065268a017c576401b8436006c19380952a863dac1a4809106ba0e240108023007a05543558910807b01248768f050e96) (ReplayFast.packedGroup 6 0xbcc3a9828305021da435b80310312050408941898452044a031c061000e0e4c1698025069206c419a8f2f04ba0caa030c21700c21aa4353902080c30454032834900c21da434e8393078e0094197406185b23f4416981ba806f113c72540078312018c0308007010e1aac354869f05a60b6416e8065069208a408d84ad006d062603080070d560b640534037806e00ac1db8d5a806f00c40c4819306061f7c3ed90c908a600dc1888cf90bbe39ca01bc0371e35064e13a83111eb609dc67f41899b8a3e74692900d200e09dc642414589d613f40e4406380c2001c355808705b201941a48d7d014e06fc0a4822a80c3001c355806100c605140dc8fd0828b1aac0438065069249fa031c6ab0d520b4c16c82dd00633f947968dbd1f2a3474125803080c3001c35586a90d3e0e4c08a808705a60b64032834900c208a40c4806303260bc40a2828105a60b640ddc2dd0a350516021809d04c206e40a241938692001c34f82d300ca021c03082290312018c35586a905b20b740c981b90a3506a604683468327010c49284932635062634f86ab0d520b4c16c82dd04ce044e6788ef71d5e22846bc40618726001c25691b50936046c08983490d561aa434f808705a60b6416e806500c2064c11381410311064e13383030fbe1f6c8648453045e3a941198d6e831300941c9811505a60b6416e82f1029606d40db81a7028a06c425c8c5d19521afc3bb41458b8a0622030c4ad004a1a7c1c983c7065e1aac04382d30086018c09f814929ba0bc40308145012a06ec621953e828b0454032834928960a048ca411386921aac04382d900ca044c0a281490d560b64749414584523a4a089c6a90d3e0e4c16982d905ba01941a48145095a46d408941458452337c7478e7d1ac6099c450411386921aac354869f05a60b6416e811b095a3c6c01b84530fb60c142d788091ea23d6c1f28cfe806f08cc14e863b1b19001e043821705a60b6416e80650692001c0898647028a00dc0c98227045206cc08d80091e7a09c418187df0fb64324229822f1f5208cc6e94193800e044c1a48217010e051476880378c8e04541a48087042e0b4c16c82dd00ca31a40c981b90b5605e47538d711dbe12f411980370bd61f4c86490cf09be08bc1cf8ee704c60f4c9904193810e085c16c82dd069200240aa88b91d123b7c4c982710bd620542d78234828b01947e48c691d6d044e10b82d90226064c792411385b2085c3458349010e0b4c16e80650226362478a8e27015608cc01a87d508a643443ed8e89028a034400583048227085c16982dd0f9a06a41888f9904661f4c86481130d4e400a0d4c21705a638dc11987d3219210b43538e6e83273ef41888e42828b046c094822b037e0022089c4df0e9e10b2003c21705b2051416c82170182021c16982dd00ca0d240038113044e08a40da811b14960d4479e8497130208ca003c2d9042e030404380650692064c7928f531e7a09dc00381b90b55064e16c821704d2064c08a83490352098c0328bf90ed20cac79041a98326045403283490d1a1da435b419387260f1c012916f016e440a0a7c0ab08a1051635393bc827b06d40b740e781ce3cdc10c900e822f045c7a583151e61045e18b83111ff1043e7278e230626398205dc2771701024e6db8e92810f045c354869f0176021c08a802500ca0d241b493dd22f645f47e386d70912076c105810f0c8212c49898945074e024a08bc087042e3bb434e86a70176021c10b82d905ba0094032834922f60da49ee848903b6082c9898d0d1dce3ba46b88e8904c64f840e740bb810e45ec05d40c1827a3d5c79983151c4d02ee06080bb022e043c32080870b1a085c169802506920da40ef83470a8a18fc38c83930d5605147978ed104ba0ca209ec19320020c4473641139d123b141898eea8183021c08a802500ca0d241c9826522f6552a05dd3dd010f044c101811303fa07fc08b8109018202ec2c6821705a60b640128065069208b41a385450a9e1c641558087096206dc34541138182085c1698369054e4822060c369072602ec16983490b1a009403281df068e153c38c808d1e2e3cbc30d84f70c32189205dc2d3022a044c1a081df06d2476c2c6802500ca04f405d85590afa06a4060818d2c0a070c0a740bb86d204f41e38349082e02ecb02832c827b1a4c5c74113a3b604542c6821705a60094032834906d2077c1a083c7054e2c749048bc90226043c20b85590afa14840d4813c854f07fc179869d0d3e408214dcf59207e0c5c7374219862e3952104ceb71ae2047c6f5419386260c5c728414f822604f604385c50e320f4469f8346818301941b481df069246740c981db05a60b7401285430a8a0d1c68681cf05e60bb410484c101821a7c30b813d029d073e1a4806506d2076c0ef919d042e0b4c16c82dd004a042408b81ff07ba12c40158eeb1d4e35c474485e901560a6c3e98ed121920ca41318cf88353147c25a81df06d216341698025035258140c6825f055615141a38087061a073a043c393010e06c20e7c025039e343410c41a987260f1c28f84b50692077c1b4858d05a60b740128065233a076c280850303260a9c1e28545068e34340d482190a62082a0d4c51f02ea06a4266804328e10f1628f81df0b1a00949f8880f02890a9e91383690692105c00780bb054e))))) (q (q (q (ReplayFast.packedGroup 6 0xfaa203c40507d626ec1a594af138e26d43809137113644a475e89dc880b16441f5c0650e7e0f6e02f89c4824712e425d830f07b503ee032822c80b322ec091805901f61f521eec28906550f6e60d8cb3062a32421e3c4b512a1014e029804b18022fc46198c2d04f60a246138c25186e0f1609487c487630f1416d83b0878b3084495834f0ba6304c19e8317005e30fc39b8c3887630b340178c3885770e0c3e441f5880a113415d82b5181503c607883c503ea0d241c3836501e20df41e283c706960d241c3848f27f6164c01285f904aa115c959808d0762502c03a8533056e11b21d8c01107610f564398ad7019a27121e3c0f103ea0e0c1c38dce878b190c078834907060e1c1a58479075217e4163435f98be31842ac42c7867a3172078c34901e2190c1a583a90bf217d41638385067a064a163c0f10c860d241a583a90bea17e419e816e81e30d24163837b06be104c22f80f106ae0684008940b0b9618fc1d8c5471d3d0b1e163835f83ea116a163c34908be011430484b32c5d03c60788349130a17e420992b3075237640d041f585b6001c5ee801b07fe0d7c0fa833d08f225020fac35f000e2f7400d83ff05b607d41638c7286bf0b1c1c18385000e2f7400d83ff05b6024a163c34b2a3603c20fac2db01b905962fa93fb21d2334424740dd86920e1c3e48165003603741c283870a4a01240ba815b0325059606e82c7070a0e1c1a484c317ba14ec22384450a4a160ca118ea1124903761a48763058e0e141c3837f0bea4ff4279880f03ea059406e834703c20d7c41f854b0ac208021afc34900361f2410080e302e90b1e163834882230934127801106bd0356088852a811f0a942e14085811e021406a40bb817633da00bc025002d005611d8014819303241f343a787d63aca1cec4d3000d037601280dc847304e4b124069847201a2186c23b06190d9e1e384a886a32d6416f416582ca001a078c0f1000d08f611e86c30099001615c800484db09b423140f7804a03da125d1271345004e007801300220d9a07ac0f908f603d2104cadd08f62b2a096c209049635240968de88497049cae14121933e3adc6f5812319cd047654683c90945002608e800902420d44667411d823a092a0d8c1b1009a18bc359423180e62a7a034c0af00d200a2006c357001a0d3a0f6c2310f96210430285dd2c3d017668c8fd71ede3f840f680cd0f890036398800d0aae13e402284d700ba09ec14483a71fd20ec42ab84f9008a135c006805d04f60a2439883a725663f941ce8fda876f39047178ce11c890ec62ab84f9008a135c006805d04f60a243988d1d074f0e9c1ed8d44874f4acc1d38de302523e1482187c520750e9e1628ddf1bae0b141d2cce11b310e7e40086ce873b33847b943939b560ae46f1435780ba0e0c2ab8385001a07e66bc8ef5058a3b0202ec1f900ba0e1c2ab800d038107e602e8731069d07060cb8ed480bb155c00681c0805740a41ea8dfe801b1cdc00681f503f1003639b800d09f201142ab85fd00560174a7890e30d7e1b0424786e7071e13c41ab8065069e0e0c1be8347073a0e4c904439d844a4bb41c9c2e10e5e50c4403435780ca0e1c3f64351981a1e0202ec7370a8a0d3c1be805d08f20f3c1a3405d8e6e0172015c02b03eb1cdc0b2805d8aee1b9a015c73709ae098c27c802b2566155ca78848f069e106402e869d0d560e1494d8ed11d9e3b5c1ce8ed280bb155c39b800d069e13e402294f1091e1b042fe90e311b2135c1a8805d03ea0d1a02ec34f06e20cdc1c4827b05121adc172806d1bde0fac778805d1d390d461a7869f00620d5c2758337071e2172006d2b30aae135c2a38555001a1cdc1a194f1091e112c355869f094e07e41a8834f06af07d4a8f838886a301949fb41f987161b9a0fac37b18d5003600683430aae24441c18bc481330ae40fc81f51b4a338465f400d8aae00340ef8065044e0d0c5e2400d8a8e0e2c373873109ae155c1a1891105121ac427c85fd0dd21afc1a8854b0aa2003413d80990d72126c2ed81af17890d460ef806504522f12190c3b309460d5c2e6430d8c160e92182c2872b1d0bb63b48e2c854f0a9c2b142dd85662f7216cc9fd00e626ea132c06504c90b4e31b8343068a3342155c73d242e0a9e2bc8570853b328c1898c5484eb17bc69441e9830e49d43d987b5220e210c3f581e906422dcc02f41e983aa002c032834903d2330c2b780eb177509c6003857e84d30194575918715d9099e2908ea1236a4592132c1b304590976195832d03720a4a128c1b9036a0552092c4cb0dcd0486093812119810476092811c84973534097876e839f073c4e5419d88fe11d458d4117833a045c71e83131c91045e1888c4e821f045c08742358e6e1ccc07342339e3638ec18b8fb684570cd49cc830e840f4a9c19f8335040d08667968e4b062e3faa10bc25103fd082e3f28e0d1c2d07fe54485af153d06ee0dd940c839f16bc4ef41bb98be0c4c65b41939db21394761418998c21e64657411586920caa089c32b05060bba043cc9518c20c4c65c406187be3dd2003c3b1000d00c621d842e800f085c16c80250726001c018869d1e2e1a7c361829b00621a7c34e8061010e085c1a48eed00c701946344031800e0cd41a480610656098c00380630d8a1b1c08a808705a60b6416e806505de) (ReplayFast.packedGroup 6 0x19405083df06ee056407582f303ba39ec10b42f99eea0564525816300ca03ac3b482f31cf6284c10b83df036604ea179c06505f20f7c1bb81dd05df089c0c941dd80e60772168cc451c3a0cdc18f8fec83c316f487882bb03c20d3c11187350f9e3a84a1141e18b7a43c4032857f0f9e508c16885211d4227cc2a381e085d7006c2138bdc85770e1c0c9407b8bde17cc2de85b912822354187833d00321a84317807a84ab301c12683931bc6003495982eb0576375c12a85f31bbe373c182827b074a332a126c2c5056e3ed40069045049a013c19e8450849b0b14959903b04aa09342f99043205a0c1413d8d45078a3e1215dc04f05750bae29a82bb867a167a0bfc17f161e2c34589855f162909c615c8f1483f711dc55f419f833e07ea135cd571c6509762bb838e84b7373418a8dbe848b4abc1ac424384860c541db8cd484873eec7b38d1119c23efa120c1890772098c144827b048609046a190411f0607b481c42439ce2399466d83c51c61090618a8ffd200a3ddc0f68d2283133f9c72383151f810266959800d031202646ab82b91ed237544888305199207d46cb826b03da3774102c2890a1d07d613d8110813300340c492b31b4e36a46aa83151b3a24441828111051209ec04c4189856e0b140c441ef8ab20d7c18b8c1c8357019458a8a8d26f6128a0c4cfb3035638e429a891125663eac18281891a1d06ae9598fab062a3e7c7cd83051a1e04440c4c263051209ec7d881ed1ec905ae91c834e829b02e40578350817b02f4857413b808e0496032833b261e128a067c185139101c6867885a80ab0d2c02a40298052329409d81b5024a01540758403069601c42b8858300aa1cc40b5883d094e0b940a940718e621cdc06780ea805304ec0da805501d6100c3988737019e0154398873706960cac01286e1027605cc0b886df036a06ac09280eb042602cc15880290b06013412d810500e104ee02a834b0659049602a834b03720cb2046c343068a0b9401886b680d7112c2d7843a80d3076c0ba405580d20cb41a483570dce0e0c1c2837100d212d425e880f20ca0494012895b124a01ac02487cf07fe160c0ab815b0832046c2b68055094e1b9487486bf0276023416985050d6a1ae41e882e507e24942046cc23185230d4122824104860c1c3a283a080d70d241ab8383070a0e9c0f78d7880d31b9c0b9817100d201ac2d6808d069e09c2046d0650dce05c4034806b0bde1b9445681730b5a00940da84b5101e04941a4837b064e3db40fa82af0052022cabb86a928f901a63738173101e01a41a4837b00360c9c2c1858f08360abc46b4069a0ca1b9c0da81b9096a12f4032834f000e0b5c15280690d2202340c4406b836a4384032806b069e001c15282df0e0e4d2c3b48f5e80d71b9c0b98025037206d40a681ab096a203c0928349070a0dec1028357064e54ac0fa82af00520b0428295d700d6214411ec06d085d07d60fa83512bae0aec17741898ed203667498ee52afe33c44bd8ef0811b1a443b486870d1a009435185ef0dce419411e808d097a04ec3e781b503723bb47498ef51dca55fc06c413b82b205c49b0834680d30124012962d031201a4212813b02b21ad40f0c2fd0ed10626179836b0ed2124c3584069ac5a0124057962503121ac43b482fd04ba078403441898f62106409280250bde22b43739065065e12f4267906f0ed21ad424f932104c60a0c0c482ef06d2019a0b5c72b0e6e1cc417586b10d6a1214249813b02d5124e82582f082d7009419586b10c560a0c0b582f10a5e5892242c7310e6e0bac35885ef0d6a1cac4958ca51c6a508c3d58159090a41244e8843d093e1634319811905060bd2242c13b13f60bd2175c7310e6e1cac012868d0d0e05ac0bc81b9036a03aca118159194a12742b88583068e129c17542bb8d0e1a3401280070e6e17d478b823d0d820aec1a7804906f60d1c2a5935900360b7215dc985000e0aec1ce44838c86001c39d83a901e2001c335834e86ef2d440058aa486eb1c4464f8c9d1e821cc439a902b06ee0c4c7f9833d02b60cfc52484a1054e508c21387ce82cf059c4ff8375268a27f21bad55d0895059e4dd8483139e112c38588b3090a270c03285d101d608a49518cc302c6059c12585210b0e2cf452387310e6e0dd419b81c4891f41cc3a6863d016d12169e989ba8907019416c44818a2207fa23dd089159911e627189bb019a2af211dc23b05620cba1fdc4ef09fe0fec94c42ed88c60b6212cc2ed04b23d4223bc00b0c062b8223ac5432c5508c61188b5088c7572c2428c9886eb00bc4c58c3b06e9116e874834688a3402c18a8e76889f3e7471d83151f6d11367b48d5e88970614500443b830a276a1edc06507b510be0c289e4885b01945ee834f04521624a554407830a280400589c8880b0f9442f886310021dfc8a680cd0a3108de11b85fd03890fae2c5871700ad092e202824b268a26c2125c24b07d646944d943eb87d6268c032935d135d101603289ae87d726840058073134e1edc4d7424b8b82269a0c2c40707d610141a58185134226c4039824a830b10140c2834b07d64dcc8ff89c6880b10b41f58073080a26ea216c42d080e0fac4e7854d134510b620383eb0b5e465c4d3440787d6101c2168073085e0d2c9ae89d8885f0fac203807326ba2052216c407098e)) (q (ReplayFast.packedGroup 6 0x44045806b1afa00fc1a78ca90e561ce42f7802507d2021420c86e91eda025c79384808117004401f834f0e6e32a439587390bde0094032833f067a1b0c01e86e9096a128404282271c21021625a8b830a4205c40b9818b010900fe075803e810b09d4256808a80df18e424a404d800e0b7a01fc04d000e004401f8c5d067a01bc24e82de80df00440328349007e317419a833f067a32a4026800721e201bc28a84c1002231740ad8007004a0b7c0a68049033d01be36284b502b6009416f885501b6040c29080c5031e54942828f6d00de0a3a01fc04d0bde419437590e90dce1b94267803e80ff05cc2db403f802232a425e804d000e00fc7b68263017a3f4400380111e8e406c3cc822f0832534c3df90490fba51ba01fc01107a63ca47a3803f203501ae1138eda80c3056c19a94bd0e9901360088c73009a17bc07590e2809b00446be402da1a6000a00cc7a31d663b5c7518c851ad9005e7918f4f05723c4a008c019066a006419e86a10022005c08940198d4e018400b8019004a00b438b8755069e1a5c0488160805b013435386ad014201fc0308011005a005c032876900d60194114820b037204840a680eb0b061672026c08500c2004400b801900ca03043b48729009a18ac195404d804a01340ef82b1127d03063aa834f0d2e024435740a18022005c196407f810a0184008802d002e006401280650d5a1a8435380a10b161c5c3aa834f06560cb4318862b14260134048847506ce0b7c29781b101c2099c03f80c101d2002c2d78a91033a0cea074c065006a05fc23981a30ba901fe0de807e8143004400b832d0032005c016801100c2021435680650ed203a4012861f021e058c0dc8251036a01240a9810501420402082c02501420412087c0eb0c3e045c59e810f023a049402f813583460754274412580ca04d4268410f804a019430f800b0b5e0bdc19d84a30a0e1b6c2ae86310c5606541cc8b62820b011c08e41018b5e0492074c32d004a1ee2042c061002200b400b80650972172c8b786a70ed21cd439486ad0d421b24195832d05060a34318808511ee03ac042832d09fe13ec27780e90202058c12881b5027627cc25083430672207a080c025021e0ce419b8559299e0d4417881010dea0414123841681d30cb4195806501d231a40d6813904f23e0418f85c681d34cdc0a995df0092011c0128321014305c42124085865a13fc27d850309de0194075808506a20cdc05082290b39028603290f905421e6c0da80cf022e030417d8462810b019416e8bdd022e03040e492dd04520bb415082fb019d018600b806521be1cc435f87ec8023018400886c321bd0046030802d002e0064012806503c20d3c3b48341067a0cfc19a80070d5a1a842c582df0ea6476c27785030dde02dca5e90f10d0611d42068415002234f43c280e902da021469483fb02ba3fec2158a4e810b00941478095010a02820b6c025050a07340b680a083c300b4399806101d60cf462240bd816202f20c8c58d032102f605e82de80c3087c075821f005a01843998c4482c345bc34b90d505fa49140264061843e1cc400c802500c2435411d4061805a087c39889410e66096c0328017044618dc1a184e70e6a1ca403d84a1066e0b74702801503c2109c52586a10d5a0ac400c80610d92058417a82850e660dd41618f3b1be233dc7a184591e79058629c853d223101860f0807b12820094306819502c218ac3078611042e102c0304015ac0e076c00a425b81d6087e00b8019004a01941a787690d421c5c10f82ad066e02dc3a9421f802e01943b48717069e001c00c802503624d2a0f0c06505dd06c63a480b7068e1554341419180ca08a4618417d832206344bf409181220cf48b7415d861e43c40ae8ffb014100b60be876d005a078414580170032019435686a107f603ac19a93490ed105560aa825a82cf20542d7816682fb1a8413f802d03c20cd4244402d83c2005c032802d009e53e410f87690d5a1a84315817d115a4d2a0bec2cb004a001c8b781b10d06155417e407f88ea01fc2148411066205f203fd4dd26b201fc0bc425b8f46033a10fc1e101d500b600b83dd005904d68f98ac2805b078400b806501d600b445687ec81a301942d7833b026a0f9a01ac06515864d14562402d85ae001c165828b04b60ee46d780ab0c722fd43e987d50fae114c86790d1061600d466b8e5d1c7e00b4094876b01a6395c20c842107e6396201ac2cb1b5e0b5c12d80ab000e0ee43c182d704b600d400383b9059636bc31c80ab051603446968fcf203204a4069841908420fcc80f40d1806a02ac14583151f723fbc68f876d0252098c068800b05fd078600b8019040a0d3c2ad848b001a1ccc0bdc911067a055e1dc825b058a3e9200bc01906920e143538017067a03dc245891081ef0cf406e40178d4e1d8c1bf8385070e0d2401281e121be00340bd88ad0b8a1b04373821f01ba0d0c05982011862133c26580490c6e160c21e82e901ee005c0ab850507a20fc40a982e50e26008210fc349001a087a0f0c6a7070a0e1c1a4801903c2156c24583b904b60b141d3425b84b635620f0c3850575077600d8178814301941138524803300641c2862f065501ee14e8c8e803317cc2f785bd00f643c452585f10bda16ec2dc802502c218bc15d81e1003209847ba82d105f2) (q (ReplayFast.packedGroup 6 0x178c0588523278e1e941b582a5216e4b4c2e140b18956041c09883cd01fd026603281d523d6002c5da802501ea2dbc5ce83a30a45025e0ea800b1776144c5bc818725e62ea407980f907962ec2047c01300660d3c0058065012e02645dd818701425114079836b011d0286005834f177e0d6c0f44099806615bc04b858500260d3c005801100ca4d1402f818701322ebc0508b9d094a13fc9a540a18daa145c1df83d70df10266003801300220194200942e812f004c019800b00ca01a61f39345162900ce01985af002601a4048c3e70daa0342034c06906d25814079806517922b7c0488ae500ca004c575834f000e00443b4934b0d2e1a4428685810d66474438a847110ee21e41cb922d2252416cad5847a8123004cb02834f000e004403280910ed101a6009834f000e004403280690ed10256509836d09820246290836d14260094099934b0d221a5c152825f0d661bbc2c086af1a7a4f8c1878475096255e4a14406986da284c26080f302664d2c3488489054a1acc37782570d5e11c48f9830921e24fd4a88884915ce271c20787e9245a4f8c19183ed15b1018e59c8b3b16464a5c595404b8d221aca019c0350027004c075402f801642c41b987f9245e456c56d92a922c62b42016c02d0b65005e1968ed4802b06fc14383288027005401787630e661cc40258351188a004c1d5804900c606d429c817526c2418a009c7310e6a1ca43998763002a0044017802b0096311478c8351067e0cd404881f3062e025459e8069037e0c5c1a88065002e12fc00982290946051c2d783fd09a22ed45cd81a308fe00cc7aa4013838601942ca820f01e6106c0b5842d17ba101c00982a10b921344572820915ba14b4a714095802a1ccc0258763065a3112048c1b510a901a61aa84a080971d8c00a802f0e6601a40258091036a2442048c32d1221012e03487310e6a4acc3b1804f012e01f429a80110e6600bc00a802b0e52160c02d8143068e012c031829505ce2082034d2b300221cc439a8733002a00ac3948dd900ba012c3aa87630179012e025858d016215cc2d3855280bb4acc0608099122216a418281f500ba260c2f082bf1f1a3d8c7c78d0b04de1014b10405d80ba36e2015c001005625d403482b9024501a64ba8c19190e0c548ed8c80805700041a88f19125607cc18b8c590572312a00ac7330e62025419e8015125625d413c834c802b1d8c017809506860cdc39987290e6a1cc4008802b002a14d402881a70b0e0c94170820d0eaa02f200ac343066e0cf40328051036606d4111807b1c0a0a5c52582a70142158425082c301760ff400a8ea1042d0146032822703b6014458e402b8ec600bc04a87330e6a1cc400880650056024403181b5018a2c72015c337256614d40278069036a00ac80b406980ca01a4113402ba0463f340d983251a560b84171802a812b1d5404a87310e660cf405f815725663764017876300220d0c19b833d25660c1405e82a1024a0cb41078595080e0b8417d818904863f8c7ec8d1b19c23dc205ec065017902fe1a183370e6202549598dd9005e1d8c01280650166012c29c82990eaa02f605f81250b5e0cec1d984a3064218b45a440958e661cc419e81171282025416182c5182a02f41a18337005e1d8c399801100ca0384114814702861acc171829306550386196820f0b2a10b449e405189e20142062c4f102f902fe005805f026a06aa017c02f017d030604c85a9076a0c5413540a19256012421e843900f900ce20e8271213500be39a872900660284060802f018a1d8c398802500220cdc1a180e11d163084611820b0326158c250843d06ba3a1c74483e106561d8c1c0804710110386019802f066e030406280110552340425383c105c60b940a982871d863b3418f8e9881b73b0c1fb8e0e818b00cc39880bf018a00bc05985830aa6082a062c03301830cf401740bf8e66167406080110e6200cc05f92b30a6a098c6b98d6f032e0c1413d8cbd03da3592060c0110e6200cc05f80c10a6a098c95982c51d723ad40cb830504f6338c0f68e9681831ccc2ce40bf817e0b14017833d063a3afc18a8eb0817f00bc19e8d771ad60c546a840bd9b1e1c8c6a98315067a3602050c03305860af411f87330e62446c19e8d68812b02540509009062239d2050c3170626394a04acf5d1c520c5479a40918e660dd203ed3591d422bfa019c0330e661ca439a87311de630ec61c8e8d062e0c4c7098ec7067a262c058849d00b60fa426487c080b71274750885480671ccc39487350e620044959809104c63bbc7798c3b18723b8476a828704f633ac74d8095009600cc08d908508321f1a019c05b07ca00cc3bd807c812b33ac6ba809507ca146436d839f0ef9025e4928587194902463998011012e024477740978552563c04acebb1aea04a467540918222093c2dc82a92b1e14d495987630e661cc42268091012a1f1474d849122fa062404c827705c215940e74095a072399418a8ffc8123350c66d83151a45022e1a58020810b1ad441e849b206d01ae01f834f0e561ce439b85ef078e0044654808b010a01ac39b8c4480d732a41bc808b00ca0cf41a18d7d00d615641f48095051e10c41b7408b83c602c42ac80bf00790216008808b1afa00fc1a7873719521cac39c8091010a43840ac84a0812300441bc408580ca) (ReplayFast.packedGroup 6 0x1dc028801d07060d2418292b3067a00440d084db0aee34041f7809480ef014400e8383069208141828345068614d44ba81a100a6018c172814b02a618dc21e84eb04b9018e00886b080a70d2400882cd03f100760288349067a0cdc008838900a6055c2ad85350d621ae4172801d00c60b8c192406380ca1eec8318224803b0d240a482e30039014e03f82cc80a30d1400880630596014c0288985242e0d3a028c07700a20cf404d407780a6014403182cb25660d1419b80250022109c87c8077242e17e424780bc80a7014403182cb067a00941a7809308ae104c22f873b008a014c06d8205013a051499b91cb206e086c349861c813b0cf4031805101260b2c22b809b865a036a049c09300c60b2c0288011049a3b0204cc0110b9e4c52049c0631a0200446bc805180c60b2c049834f066e01440da8011068a261439e85790556485c0b192b30022534c1b18065261e148a049c0990126030c03182cb25660d141a1833d066e004415782b101364d3c2cc82550bf2117c24183a9281602f42c6960705422f248d483610c69026e19e80630596024c0618099056203ec157834506860044032859904aa17e424183a9044e1634196810b194e46a204cc06305960d3c1a280112435024e0318345067a004403b8093242e0b6c2cf407780ee018a049c063067a0044680859e80c70a94008833d01ce0cdc1a7806300a205ba031c011067a018c0734021867a0082044c0111926317c1888c1c80ff004416d8d67010101ce00880a680db0044521406980220de2031c13d18b9013e00880650452024a025c01100ca08a47af404380221142010c01102dd00660088092802f00446be4013954e01cc5ae4011802e0e141c3834900261d7400892b3001a00644c281c10042160c5ee8033924a109c652401f801a05ea008c011002e1d741c38013003200841104011802e007c0f880dd002600441c383850eba03c43558665068600cc1a2833d003619b41a480250032064c0e58c3111b21b9c26784cb101e42540b285c902be14ac025812d085d00ce00b86ab003e03743ae8385070e004c008801902f212d40198c3105a500ce0788343004a05e4098892512b607c4019804f05c20a44021404f82a204b412583db07b2033a021c04312b6008404e4033852e574c08c81cb0479007e00b838506fe0e1c00c804f273252bc63c87cf0eba0a8400f86ab02a9007e00b8033009e00641bf94af070e4e643e7801e809f005c3ae801700ca0e1c1c2839500c600cc06e833d0026019402781930d9647fc0344063802e00640b1801300ca01b41ca806302e2005c009801902c601b40328387070a0e54031852102e612d400d843b006603741a2833d069200940c98c31044254ac16e86ab01aa04b2019c01700320dfc1c38033273252bc3dd4033802e0d2400692b30032058c0098065006601b41ca806305d60d2401080ec80db1d7400b404f81122cda019c019002e0d244c2838512220d141a180330eba00640278985002e0d2400692b302c60e1c0098065072a018c8b1842716ee075c4ad95c70876027c08c806c80c7019403a80c9078614248928701153500ce008801706920e1400c898512220e1c3ae80330d660b940a8812d087500ce00b8065070e0e143ae839500320d2429a804f002611c4019806301121b5403f408988862a6203fc0c700d32a6c0bb8a3c80c7058c012804b00ea57dc064809b0a121314031404b80fe148404440338692261415789108033005c1c283870692004c019869d0096003416d841308be036c1318045067a0062025c52527fa0802019c017070a0e1c1a4803301ee0802019c00d01b60cf4708401780ca00cc025822700260d3c00b82cb05ae01a4009801100ca1da4348873f1ada3b4c751814f1dad025e07f81a880ef0d3c1654017802601943b48017012e001c01980ba802f025c15280c5012e00cc06080070066005c00980bf0132098c03b80d101621b0c37286e70bf612f43cc8ea481a3179428540bf80660cb47594077802202fc75480d100ed02fe2f2809904c6012c019863901c221143e987d708a6432418587db28b61964180856b001616bc05f8ab71435038604c82630076501c67c40d1802602c436186e50d4a17ec753841d1d4901de04c8263009600cc03b832d1d4501de42287d308a6432443087db0b4208bc18183010076002c2d78e15017e286c03b84ae818b025c003809904c6012c0088e7f1d163a342ec80c506120cf473e8639108a1f5c229830b0fb6196c32c83030602002c05f922910961f8c36a8318818b00cc060c32d040102ee1a780bb009215fa05dc34f054a15fc9ac885505f90266009834f01321db405d40998066012c04c8065044e004406040bb854a00cc025809900ca089c008800701760b5c060c409039502ee03280330096089c20480ba817f01942fb833a81773b546b68ea30ee23b3a04cc5e703fe026428340b19d5a0c5c70440998b5e0f64520409780260d3a04ac2410899023e1ed8185071a2862034c0330659012e00980650ed200cc009801100ca249c116804b0d4a0504527404b869e001c025403380d200cc150801300ca002c03985a3069e001c00894b3012a2ed2034c01300ca1da404780130066002c0328069069e002c2c58167004a01940ea91eb012e4d145da81870132)))) (q (q (ReplayFast.packedGroup 6 0x373a00ac039000600446e78349008200542ab82db2566013402a855317ba00cc235854080ab00541a482db002200240a18212809b00240088fb7208a0ae47f54015802a00ac1a44015807203c42238445002a01160088c7300b6317200ac0f1087e0d2401c801111b21cdc00a8ca91d2a0114ad682dc808b050c1c44039807256dc02283490706014a015c00900223a140158eaa808b0114294804c80a7002400884dc809b00e40228143026e046cadb800900223abc7498def1d820ccc15a8281051a3a742da8ef0808b0cac01c804d2b6e0114004801104c60a347578ec11de23864749803b056a4b4400387bd2bd23bd2026c06509c100e60018011009a00e419981bf1af10016004801100090136004801106920c141b2404583720114196404b82860992022c00900220d241c183051d5e53dc1d3403980120044143800586ca0132001c00901860014003800305bd00b60088182803b004476d40158022074a002c0110186000c00483648007030c02280510692000c00a80048007000c00880c3008a0144003801d0eda094c2eb802d1dea3b9431c80390846035a016c0030156011400e82530bae1db4a8480c300a2001c1a4802d00a6012c0018011018601140288007003a1db412985d7005a015477a86390692014c055871d1a72197a02ac02d01860114028834900ca1384002404b800e0d24004801100ca076402590450daa168a029c00b0022019406582d9045205a2016c01101860a2c0228051000e00743b686b902923b04772811b0016000c022801d0eda030c0288007002200e40168423083e052477a402d81561af40694003808a00743b69509018601440038349051600240088fb51f2a014c7db8fad0072015401680030016019c09f8df50d7a02a2033c0090022019416c82291d5d00b60048011008a00747ca80c30236047c7578df52a2e06fc0024003800600b43c386dd00e1015600880070d71014e00480110186011402880071f6a106421084231f5e0fd47d6405188be00a200ec0c3050e001600480111fa23e8c15b800705be40b41459027000a1db43b8901a800b40b42ec863904c609f47bf860504da00141e9841921ae534a000c0090022007435c8029000201447da8f9505863a14959800d09160a8c2de822b089d0146014801100564acc006848b054616f402882b9208a08ac0214051802208ac2cc402b801200447428d9f213900060148009002210b4000802b001a1232014c009002209547f4845d1b7900760ef82a10b1a00240088029069e101c338873717ba0d94959845f08ae161c022801d00421342018c44f0b3e0adc2cc40298012004407d846903be163416d8031005224942c140318e6e23640b2402980220cb463940218a660fe4094846e803b0044004836508be011400692b308ce0bec6de85991a3a14cc066834102563f7c0188362801300241524017802232e41af8317183d002600e800909a60074006801700d100760048050802f0024028801d0166002400b834f001a0fa42c1817900520cdcb03801100d64cd200ec009069e1ce439b800d00220cf491c80530bde1ae404480210039014e004800d002e1cdc19e923900da1ce40598345004a00441e3801d0042569c81b80e3048a02f2010c147094e126ca3e9036803b00241a180b3068a2f7420381a5003a10b4a3e843c803b002419b801100ca1ad417284c10452048200bc345004a004425a801d0e6e1b8436f8739067a0cdc1a180170cc613ac48d81d11e2e3c7c0428588802f02cc07780170c990076004834e802f20f418693348013004400e834301e200240598437088e111419e83451236005c46c8559004213540148ca880430074004834301660d1419e801706961b9a00bc0f1086e111c48d844505b6457402981dd0b0500260088009001a01cc2a08cfa80130084004833d002d00261a5801d08ae008402a834501e20d0c00883370cda0e2403b84b500ce163410882150062256c03d808b288e002404682c70dca3db40088f27054243dc50e408b802200841c482150422007422b808b18f64c6483182e527bd022e14782e1001101ee15080ce80cf007403380550115019e00e80f100ee00440108337071219b419e8457068a0d0c0328225036606dc0d3807b0dca203c35f82c10022008419b838900ca089400e834301e20d140eb8577096a19b402a8643004a0e8c018877702be019c17a828f00121a6c428842e80f715dc25a8ea100f6110203bc01d08ae008400886e7058d01561a280f1004a004419b866d091d008600e802108ae0e0c008833d005205ba010c02103420154039c01d01e20034b1382ce80c70094008831a80430cf400e84130041015619e8021870601ca00ec011003a00341bc801d001a0cf4008802107060154053402181660074006833d26a6022c00885831af9007619e801d004202e4172806300ee04e41c18583128101de008865d0b06082a010c01d067a0084031c2d50445008600e833d00a602cc0108345068601241f4892b0b06006c4ad81790aee458c031838300ee054c21e84992a5d01de14680a280c7007419e801118b9008600e833d0022018c0108383044602cc0408582804300740104063803a0cf4029c9410706082a00ec05106920074102806305ca014400e8383069201dc2b2805280ef) (q (ReplayFast.packedGroup 6 0x15a4187401b802e00642ab800d091616f4008856900120c3c2274019802a00aa00bc015001a159c002834f0e220024012801112560124153857107fe03fc29f854918fe32d41c582bd06bd005600680050022019400a83ad0b1a32a46348c42802b00141a787370e760b6c006871100020024008823500ce08cc03c833f0776005405a864108aa005c00c8139028e0a6c10c82b51be63d4471680ad01fa0f8c14f878c803300141a782db0e6e006200bc005069e0b6c39b8009002208cc7b082b5043100560088017003a1562006c005069e1c44008857b001a005416d84370e6e006c11a833f002e334400ec1ef196d006e0068015088a00141a7873705b60004071857b0e220044495805b00fa021c6684015801a00141a787110022485c2ab802a801b0034002834f00220024338803c801b0004002834f00220094014800d00a219dc33484572c4e004c19a831b0b4e02f2009c009002200c2002c34b000200140788023005201fc01c4005802619b40028445088e000416d80e300360024029837d070600ec022885526b2116a009c02b0002001400884870ee90016014800900220d94028800d2566115cb1380750a6611b415b85411bc900060018009004a0044009801d00020d241be834b06ca0144014800d2566115c2fc864f01e20714b1380750042023a000c01d002600240088065045a08a4a32801f054200141a781df0e22000409285870a423c0c01e8737167a27cc0da843308f2373a000c015003a007c203800529c61fd4421851300ca08a437e861f00010056002834f0e220074032822903be007c1508407045a5194009800900222b0ca7187f510862d2457285870a423c0c01e8737167a27cc0da843307aa373a002c0eb003e101c00980030022029400e80650452080c00f84070026001400a8003002200cc195827b0911001600e801f00ca08a4150802d0406077c116840728ca004c01780050006004401380339b9e34bc0948fd0804f002410e8025065609240d78613004e06a2017c67d01e60ef423281fb08fa11849168e20805b01941348ac2804f184ca94401f803a01941168229031a004c0018009004a004438b8015003e1abc3a88a6500c213bc0e6832b0d2a092405b401f80221c5c00486af0ea229941e780610222112402e8289003d00760098003002235e4678801d239a004420384f502cd0076004801108d20d2200ac005002700b420c801d008200540098027000600446208c43005e4cdc0e391cb014e081c95383350a0a026429086e7017a03aa017c0111d26000c67880091d5e00bc003957f00de3bd2017c011188600240198212805b007402080150026000c0088bdd01d61b9c25e802d014e00bc32390e90bde0362017c0270dce14840208015002600440328c43014e0e4402b402d97de007602080150026000c0048011005a001c7578e932afe3bd4a35801c805b010400a8013004e00441a7853b17ba0ec43889217086e1114a5584272846013a00ac01105ae155c16d834f17ba1c4490b4013805a10640258007004e000c0048011002606d47938fa31e8e034481640138082012c01680df0026009c032822928ca005425a85771706211c21a80eb03be56b42ac402d8026012c00a8b95002601040328229001200b468686ae805b009c0208065045200bc2908b95164a004c0258009080e00b405781fd0406567c2a28d0d068d00b60168521000e06340048025010616542a38574805b0a840328353005a2b5c57694c30b6100b628986cb0022343401b802d0df2049c5fd402f972a2c94009804b004e01040328229031a000c0128011009206dc0da8239284600fc7938083099e0a5c164837704620d4c1f590b126461e42009c04b004e01040328229031a000c012801100aa2c945ca8063284601240da8239209200fc79380130106535c14b82c906ee08c41a9802e80c701ac0348027002231cc0e180e700aa2e54025804100ca08a40c6833f061e03ac19a85bd0b96083403194130542136412c8b7d096d01ae03480670022012c10c80090466001c18b85e91cee51aca21406980ce004402580090466001c0018f61208a3e2c31c9407073501560258007004e0104032822928ca0024008841900aa077c00981b50386039c119821922ce0d041958263037610f414d8067025e47547b0806f2089019e001801119fe337418b8d468027000c0088065007e3c9c14b95f500250156075804b80825194032822900220d3c5ee81df0e2215ec159804b01ce1cf41848437281a4bd2025c041069e1c44032822903be14ec0048d0d127d01060138009004a0d245ee858f00720df41c1834b008200ac01d8447088a19b4024804521c6203c04b40418692155c16d92b3009a109c2a04027804e00e401383490a761f3c1c1834b0076155c16d80ed0a82013201dc0110056074c639403986920024008821305b6014a013c065045a0044a99401d80060044678800707363bd200ac0eb0dcd000e00a8003004e012c01c801c804f004401380391e8e397c01d8041000e00e4008902d1fa2009c7a380091f4600fc42290270fa609cc9654041804e00ac01380030082050c02940418006005401c8041032200ca020c027002a00e4008839d18e500ce1a7872d05b9009e00180390012004416b82db004d000e01c80030022) (ReplayFast.packedGroup 4 0x21e485b8a072556058c1a98181046e003a00ac00b000a0d240328bbb0daa0004003801123a21bdc28b861f2b262e72009c00506924d1400980eb07cd004e432884b211a487c0058005268a00341a4800100ca079c0758bb70a42028400588651096423490f8bb70a26495c0b1884d108600940088b730d960604007c5ff09b10036002800706920024032800d0c3e0d44007833b00264d141f34013800a03aa007c001000a039406183c90692011c0ea8147001e3314005800706920094008806500be2ed41d7935a801f002c03281f703d61ea4883884310961bdc43286d5177500360058005000e002400683510002001407280070692004403286b915aa0204358849b008e19f4588833b0a6e244c586400d801a001408a400d800a001c1a4800300120044032902d1a5e3e8c7a38f49052e18e42f2839b06ee1f0c9a2830b0cb100160068015001e0054014800500ca00340098c69002a002400884570331004e0068015000a0004009820f065a003a009cfc70001003e004801103ca373c7d18457033500360028013067e0054006834f00020024008801708ce33d41b292f500a2003c320849b021a169200bc0150051004e00a8005069e00a439b8012802b005400b80190aae006c00e80110b32013415c8042803b0064006848b0b7a))) (q (ReplayFast.packedGroup 2 0x4004801100263e8a006c00b000a0d240ef81f10002003400780138e120cb2007c0111c02002c0848000801b02b402c400b800a03ac0028349001600340488a8c801b00141a4800b0b5e03ac01a400b800a0d2403280010016004c58a81e703aa47ac5da852100be0034012801101d62eec36a801510ee) (q (ReplayFast.packedGroup 1 0x2003c0111fa1000e00580050692077c003800100220024001800d002640b2001c00b000a0d240ef8001000600440098d2e8013002c002834903be) (ReplayFast.packedGroup 0 0x50692000c000832d000d000600581df0e12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36478 : (runProg 6 (evenMask 217) (s36478,get4 s36478 0) p36478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h60 h64 h78 h87 h88 h90 h91 h93 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u26 Z1417 26) 27) 60)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s36478 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7721,(R u1 Z3 1)⟩,⟨Z756,Z4867,Z756,Z756⟩,⟨Z1888,(R Z6038 u16 16),Z1888,Z1888⟩,⟨Z2574,(R (R Z7136 u28 28) u64 64),Z2574,Z2574⟩⟩,⟨⟨Z167,Z3863,Z167,Z167⟩,⟨Z1023,Z5046,Z1023,Z1023⟩,⟨Z2062,(R Z6450 u88 88),Z2062,Z2062⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7296 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4184 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1223 u23 23) u56 56),Z5214,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2239 107),(R Z6794 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3108 45),(R Z7401 u28 28),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z512,Z4644,Z512,Z512⟩,⟨Z1657,Z5486,Z1657,Z1657⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6935,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3359,Z7552,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R (R Z7758 u28 28) u64 64),(R u65 Z29 65)⟩,⟨Z823,(R Z4911 u78 78),Z823,Z823⟩,⟨Z1959,(R Z6234 u16 16),Z1959,Z1959⟩,⟨(R u60 Z2636 60),(R Z7192 u28 28),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z190,Z3885,Z190,Z190⟩,⟨(R Z1067 u29 29),(R Z5080 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2088,(R Z6562 u28 28),Z2088,Z2088⟩,⟨(R u120 Z2871 120),(R Z7321 u16 16),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z357,Z4251,Z357,Z357⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5283,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u107 Z2272 107),Z6833,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7426 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4733 u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1756,Z5760,Z1756,Z1756⟩,⟨Z2479,Z6963,Z2479,Z2479⟩,⟨Z3437,(R Z7595 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7844,(R u65 Z62 65)⟩,⟨(R u26 Z894 26),Z4942,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1986,(R (R Z6290 u16 16) u64 64),Z1986,Z1986⟩,⟨(R u113 Z2713 113),(R Z7231 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,Z4044,Z244,Z244⟩,⟨Z1107,(R Z5151 u78 78),Z1107,Z1107⟩,⟨Z2176,(R Z6719 u88 88),Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z388,Z4344,Z388,Z388⟩,⟨(R u94 (R u93 Z1499 93) 94),Z5319,(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨(R u109 Z2314 109),(R Z6873 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7449 u28 28),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z609,(R Z4761 u78 78),Z609,Z609⟩,⟨(R u43 Z1801 43),Z5790,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2510 113),Z6986,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,(R Z7639 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z986 u91 91),Z5019,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2021,(R Z6348 u64 64),Z2021,Z2021⟩,⟨(R Z2760 u56 56),Z7270,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z285,Z4116,Z285,Z285⟩,⟨(R u87 Z1186 87),(R Z5176 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2212 43),(R Z6766 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2989,(R Z7379 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z455,Z4569,Z455,Z455⟩,⟨(R u93 Z1602 93),Z5417,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2332 45),(R Z6916 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3304 120),(R Z7488 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4793,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1849,Z5842,Z1849,Z1849⟩,⟨(R u49 Z2527 49),Z7032,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3550,(R Z7678 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3652,Z7728,(R u1 Z14 1)⟩,⟨Z774,Z4878,Z774,Z774⟩,⟨Z1913,Z6052,Z1913,Z1913⟩,⟨(R u49 Z2588 49),(R Z7175 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1030,(R Z5057 u78 78),Z1030,Z1030⟩,⟨Z2076,(R (R Z6490 u64 64) u88 88),Z2076,Z2076⟩,⟨(R u120 Z2818 120),(R Z7301 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4188 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨(R u43 Z2243 43),(R Z6805 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),(R Z7410 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4656,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1676 u88 88),Z5493,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6940,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3378,(R (R Z7568 u28 28) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R Z7763 u28 28),(R u65 Z34 65)⟩,⟨(R Z827 u78 78),(R Z4915 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1967,(R (R Z6248 u16 16) u88 88),Z1967,Z1967⟩,⟨(R u120 Z2660 120),Z7198,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3980 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1072 87),(R Z5087 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u120 Z2092 120),(R (R Z6568 u28 28) u64 64),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2878 120),(R Z7327 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z365,Z4274,Z365,Z365⟩,⟨(R (R Z1460 u90 90) u91 91),Z5290,(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u45 Z2297 45),(R Z6843 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u94 Z3188 94),(R Z7430 u88 88),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z593,Z4742,Z593,Z593⟩,⟨Z1771,Z5766,Z1771,Z1771⟩,⟨Z2483,Z6969,Z2483,Z2483⟩,⟨Z3454,Z7612,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z4957,Z922,Z922⟩,⟨Z1990,Z6300,Z1990,Z1990⟩,⟨(R u113 Z2720 113),(R Z7236 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z261,(R Z4052 u78 78),Z261,Z261⟩,⟨(R Z1121 u30 30),(R Z5157 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2196,Z6727,Z2196,Z2196⟩,⟨Z2942,(R Z7351 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z397,Z4362,Z397,Z397⟩,⟨(R u94 (R u93 Z1547 93) 94),Z5325,(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,⟨(R u109 Z2319 109),(R Z6885 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3244,Z7464,Z3244,Z3244⟩⟩,⟨⟨Z613,(R Z4767 u78 78),Z613,Z613⟩,⟨(R u107 Z1819 107),Z5806,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2514 113),(R Z6995 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3501,(R (R Z7646 u28 28) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z5027,Z993,Z993⟩,⟨Z2044,Z6384,Z2044,Z2044⟩,⟨Z2768,Z7278,Z2768,Z2768⟩⟩,⟨⟨(R Z295 u78 78),(R Z4126 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1193 87),(R Z5182 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2226 107),(R Z6774 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7385 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z472,Z4582,Z472,Z472⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5467,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u45 Z2336 45),(R (R Z6920 u16 16) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3313 u124 124),(R (R Z7502 u28 28) u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4804,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1858,Z5856,Z1858,Z1858⟩,⟨(R u49 Z2531 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3572,(R (R Z7684 u64 64) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,(R Z7742 u28 28),(R u65 Z21 65)⟩,⟨Z809,Z4892,Z809,Z809⟩,⟨(R u109 Z1930 109),(R Z6100 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),(R Z7181 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z181,Z3877,Z181,Z181⟩,⟨(R Z1037 u88 88),(R Z5065 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2080,Z6518,Z2080,Z2080⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7305 u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u87 Z342 87),Z4224,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1315 26),Z5270,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2247 43),(R Z6818 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7415,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4688,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5501,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6945 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3392,(R Z7574 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7807 u64 64),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4922,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1973,(R (R Z6256 u16 16) u28 28),Z1973,Z1973⟩,⟨(R u120 Z2673 120),Z7211,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3992,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z5095 u78 78),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2097,(R Z6669 u64 64),Z2097,Z2097⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7332 u16 16) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4310,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5298,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2306 45),Z6857,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u94 Z3197 94),Z7436,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z599,Z4749,Z599,Z599⟩,⟨Z1777,Z5772,Z1777,Z1777⟩,⟨(R u49 Z2490 49),(R Z6974 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z7623,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,Z4961,Z932,Z932⟩,⟨Z1994,(R Z6309 u28 28),Z1994,Z1994⟩,⟨Z2742,Z7242,Z2742,Z2742⟩⟩,⟨⟨Z268,Z4084,Z268,Z268⟩,⟨(R u94 Z1129 94),(R Z5164 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2201,Z6742,Z2201,Z2201⟩,⟨(R u60 (R u26 Z2950 26) 60),(R (R Z7356 u16 16) u28 28),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨(R Z403 u88 88),Z4554,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5377,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u109 Z2324 109),(R Z6901 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3262,(R Z7473 u64 64),Z3262,Z3262⟩⟩,⟨⟨Z617,Z4775,Z617,Z617⟩,⟨Z1833,Z5822,Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z7015 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3519,(R (R (R Z7651 u28 28) u64 64) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,⟨Z1001,Z5034,Z1001,Z1001⟩,⟨Z2049,(R Z6410 u28 28),Z2049,Z2049⟩,⟨(R u120 Z2774 120),Z7283,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4156 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5193,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2230 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R (R Z7391 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z489,Z4592,Z489,Z489⟩,⟨Z1625,Z5473,Z1625,Z1625⟩,⟨(R u109 Z2356 109),(R Z6926 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3322,(R Z7510 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z724,Z4811,Z724,Z724⟩,⟨Z1873,(R Z5966 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2551 113),(R Z7072 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,(R Z7691 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7752 u28 28),(R u65 Z25 65)⟩,⟨Z813,Z4903,Z813,Z813⟩,⟨Z1943,(R Z6186 u88 88),Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,⟨Z1042,(R Z5071 u78 78),Z1042,Z1042⟩,⟨Z2084,(R Z6549 u28 28),Z2084,Z2084⟩,⟨(R u87 Z2833 87),(R (R Z7310 u16 16) u28 28),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z348,Z4236,Z348,Z348⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5276,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u43 Z2251 43),(R Z6825 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7421,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z567,Z4706,Z567,Z567⟩,⟨Z1742,Z5754,Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6958 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3432,Z7582,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7828,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4932,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1982,(R Z6278 u16 16),Z1982,Z1982⟩,⟨(R u49 Z2688 49),Z7223,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1099,(R Z5101 u78 78),Z1099,Z1099⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6712 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7338 u16 16) u88 88),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z381,Z4332,Z381,Z381⟩,⟨(R u94 (R u93 Z1495 93) 94),Z5306,(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,⟨(R u45 Z2310 45),Z6869,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u94 Z3203 94),(R Z7445 u28 28),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z605,(R Z4753 u78 78),Z605,Z605⟩,⟨Z1781,Z5778,Z1781,Z1781⟩,⟨(R u113 Z2506 113),(R Z6978 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R (R Z7633 u28 28) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z959 u23 23),Z5013,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2006,Z6334,Z2006,Z2006⟩,⟨(R Z2756 u56 56),(R Z7251 u28 28),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z273,Z4100,Z273,Z273⟩,⟨(R u94 Z1139 94),(R Z5170 u78 78),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2205,Z6758,Z2205,Z2205⟩,⟨(R u60 (R u26 Z2961 26) 60),(R (R Z7360 u16 16) u28 28),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨(R u65 Z437 65),Z4562,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1582,Z5391,Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R Z6907 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3294,(R Z7478 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u45 Z627 45),Z4782,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1841,Z5830,Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z7023,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,(R Z7671 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z160,Z3859,Z160,Z160⟩,⟨(R Z1015 u28 28),Z5040,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z2054,Z6434,Z2054,Z2054⟩,⟨Z2780,(R Z7292 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z309,(R Z4168 u78 78),Z309,Z309⟩,⟨Z1213,Z5206,Z1213,Z1213⟩,⟨(R u107 Z2235 107),Z6786,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z7397 u16 16) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4620,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5480,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z6931 u16 16) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,(R Z7523 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z749 u16 16),Z4861,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1884,(R Z5984 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3618,Z7710,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7722 u64 64),(R u1 Z4 1)⟩,⟨Z758,Z4870,Z758,Z758⟩,⟨Z1889,Z6042,Z1889,Z1889⟩,⟨(R u49 Z2576 49),Z7161,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z172,Z3864,Z172,Z172⟩,⟨Z1024,Z5049,Z1024,Z1024⟩,⟨Z2064,(R (R Z6456 u28 28) u88 88),Z2064,Z2064⟩,⟨(R u120 Z2815 120),(R (R Z7297 u16 16) u28 28),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z331,(R Z4185 u78 78),Z331,Z331⟩,⟨(R (R Z1224 u23 23) u56 56),Z5215,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2240 107),(R Z6796 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3111 45),Z7405,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u43 Z519 43),Z4646,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1663 94),Z5487,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6936 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3372,Z7562,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R Z7759 u28 28),(R u65 Z30 65)⟩,⟨(R Z824 u78 78),(R Z4912 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1962,(R Z6236 u16 16),Z1962,Z1962⟩,⟨(R u60 Z2642 60),Z7194,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z191,Z3886,Z191,Z191⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z5082 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u120 Z2089 120),(R Z6564 u28 28),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2872 120),(R (R Z7322 u16 16) u28 28),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z359,Z4252,Z359,Z359⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),Z5284,(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u107 Z2273 107),Z6835,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7427 u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4734,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1768,Z5761,Z1768,Z1768⟩,⟨Z2480,Z6964,Z2480,Z2480⟩,⟨Z3439,(R (R Z7596 u28 28) u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z7845 u64 64),(R u65 Z63 65)⟩,⟨(R u26 Z900 26),Z4946,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1987,(R (R Z6292 u16 16) u64 64),Z1987,Z1987⟩,⟨(R u113 Z2714 113),(R Z7232 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4046,Z247,Z247⟩,⟨Z1108,(R Z5152 u78 78),Z1108,Z1108⟩,⟨Z2177,(R Z6721 u28 28),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7343 u16 16) u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z390,Z4348,Z390,Z390⟩,⟨(R u94 (R u93 Z1500 93) 94),Z5320,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨(R u109 Z2315 109),Z6879,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7450 u28 28),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z610,(R Z4762 u78 78),Z610,Z610⟩,⟨(R u43 Z1802 43),Z5794,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2511 113),Z6988,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R Z7641 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z5020,Z989,Z989⟩,⟨Z2038,Z6350,Z2038,Z2038⟩,⟨(R u120 Z2762 120),(R Z7271 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z286,Z4120,Z286,Z286⟩,⟨(R u87 Z1187 87),(R Z5177 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2214 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2993 u124 124),(R Z7381 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z459,Z4570,Z459,Z459⟩,⟨(R u87 Z1606 87),Z5464,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2333 45),(R Z6917 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3305 120),(R Z7489 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4794,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1850,Z5846,Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R Z7033 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3564,(R Z7680 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R Z7729 u64 64),(R u1 Z18 1)⟩,⟨Z775,Z4881,Z775,Z775⟩,⟨(R u109 Z1918 109),(R Z6056 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z176,Z3874,Z176,Z176⟩,⟨Z1031,(R Z5058 u78 78),Z1031,Z1031⟩,⟨Z2077,(R (R Z6492 u64 64) u88 88),Z2077,Z2077⟩,⟨(R u120 Z2819 120),(R Z7302 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z335,Z4214,Z335,Z335⟩,⟨(R u27 (R u26 Z1258 26) 27),Z5221,(R u27 (R u26 Z1258 26) 27),(R u27 (R u26 Z1258 26) 27)⟩,⟨(R u43 Z2244 43),(R Z6806 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3134 109),(R Z7411 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4668,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1678,Z5494,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6942,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3380,(R Z7570 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7764 u28 28),Z35⟩,⟨Z828,(R Z4916 u78 78),Z828,Z828⟩,⟨Z1968,(R Z6250 u16 16),Z1968,Z1968⟩,⟨(R u120 Z2661 120),Z7200,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3984,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),(R Z5092 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2093,(R Z6628 u64 64),Z2093,Z2093⟩,⟨(R u120 Z2880 120),(R Z7328 u16 16),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z366,Z4280,Z366,Z366⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),Z5291,(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u45 Z2299 45),(R Z6844 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u94 Z3191 94),(R Z7432 u88 88),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩,⟨⟨Z594,Z4743,Z594,Z594⟩,⟨Z1772,Z5767,Z1772,Z1772⟩,⟨Z2484,(R Z6970 u64 64),Z2484,Z2484⟩,⟨Z3455,Z7614,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z925,Z4958,Z925,Z925⟩,⟨Z1991,(R Z6302 u88 88),Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z262,Z4056,Z262,Z262⟩,⟨(R u94 Z1126 94),(R Z5159 u78 78),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2197,(R Z6730 u64 64),Z2197,Z2197⟩,⟨Z2946,(R (R Z7352 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z400 u88 88),Z4363,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 (R u93 Z1549 93) 94),Z5326,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,⟨(R u109 Z2321 109),(R Z6889 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,Z7466,Z3258,Z3258⟩⟩,⟨⟨Z614,Z4768,Z614,Z614⟩,⟨(R u107 Z1827 107),Z5810,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),(R Z6997 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R (R Z7647 u28 28) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,Z5028,Z995,Z995⟩,⟨Z2046,(R Z6402 u88 88),Z2046,Z2046⟩,⟨(R u120 Z2771 120),Z7279,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z296,(R Z4132 u78 78),Z296,Z296⟩,⟨(R u87 Z1194 87),(R Z5185 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2227 107),(R Z6775 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2997 u90 90),(R Z7386 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u26 Z475 26),Z4584,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5468,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u45 Z2337 45),(R Z6921 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,(R Z7506 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4805,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1859,Z5862,Z1859,Z1859⟩,⟨(R u49 Z2532 49),(R Z7062 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,(R (R Z7687 u64 64) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7746 u28 28),(R u65 Z22 65)⟩,⟨Z810,Z4893,Z810,Z810⟩,⟨(R u109 Z1931 109),(R Z6170 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2612 113),(R Z7184 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z183,Z3878,Z183,Z183⟩,⟨(R Z1038 u88 88),(R Z5066 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u120 Z2081 120),(R Z6530 u64 64),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z7306 u16 16) u64 64),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u87 Z343 87),Z4228,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1316 26),Z5271,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6819 u28 28) u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3143 109),Z7416,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4692,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5502,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),Z6946,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3393,(R Z7576 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R Z7814 u64 64),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4927,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1975,(R Z6266 u16 16),Z1975,Z1975⟩,⟨(R Z2678 u124 124),(R Z7215 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4010,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,(R Z5096 u78 78),Z1095,Z1095⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6694,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4329,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5301,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2307 45),(R Z6862 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u94 Z3199 94),Z7438,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z602,Z4750,Z602,Z602⟩,⟨Z1778,Z5773,Z1778,Z1778⟩,⟨(R u49 Z2491 49),(R Z6975 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,Z7628,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z933 u90 90),Z4964,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1995,(R Z6310 u28 28),Z1995,Z1995⟩,⟨Z2743,Z7244,Z2743,Z2743⟩⟩,⟨⟨Z270,Z4088,Z270,Z270⟩,⟨(R u94 Z1130 94),(R Z5165 u78 78),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2202,(R Z6747 u64 64),Z2202,Z2202⟩,⟨(R u60 Z2958 60),(R (R Z7357 u16 16) u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z404 u88 88),Z4556,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1572,Z5380,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6902,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,Z7474,Z3263,Z3263⟩⟩,⟨⟨Z618,Z4776,Z618,Z618⟩,⟨Z1837,Z5823,Z1837,Z1837⟩,⟨(R u113 Z2520 113),Z7016,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3521,(R Z7663 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1002,Z5035,Z1002,Z1002⟩,⟨Z2050,Z6422,Z2050,Z2050⟩,⟨(R u120 Z2775 120),(R Z7286 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z300,(R Z4160 u78 78),Z300,Z300⟩,⟨(R (R u87 Z1198 87) u88 88),Z5198,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2232 107),Z6779,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7393 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z500,Z4596,Z500,Z500⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5475,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6927 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,(R (R Z7511 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z746 u16 16),Z4812,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1875,Z5972,Z1875,Z1875⟩,⟨(R u113 Z2552 113),(R Z7081 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,(R Z7693 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R (R Z7753 u28 28) u64 64),(R u65 Z26 65)⟩,⟨Z820,(R Z4904 u78 78),Z820,Z820⟩,⟨Z1949,Z6218,Z1949,Z1949⟩,⟨(R u113 Z2617 113),Z7188,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z187,Z3882,Z187,Z187⟩,⟨(R (R Z1063 u23 23) u29 29),(R Z5072 u78 78),(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u120 Z2085 120),(R Z6552 u28 28),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2867 120),(R Z7316 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z353,Z4248,Z353,Z353⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z5278,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6827 u88 88),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7422 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4708,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1744,Z5755,Z1744,Z1744⟩,⟨Z2475,(R Z6959 u88 88),Z2475,Z2475⟩,⟨Z3433,Z7584,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,(R Z7829 u64 64),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4935,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1983,(R Z6280 u16 16),Z1983,Z1983⟩,⟨(R u49 Z2694 49),(R Z7226 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4024,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,(R Z5148 u78 78),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6713,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,(R (R Z7339 u16 16) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z383,Z4337,Z383,Z383⟩,⟨(R u94 (R u93 Z1496 93) 94),Z5312,(R u94 (R u93 Z1496 93) 94),(R u94 (R u93 Z1496 93) 94)⟩,⟨(R u45 Z2311 45),Z6870,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u94 Z3204 94),(R Z7446 u28 28),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z606,(R Z4758 u78 78),Z606,Z606⟩,⟨Z1782,Z5781,Z1782,Z1782⟩,⟨(R u113 Z2507 113),(R Z6980 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R Z7636 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z968 87),Z5014,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2017,Z6336,Z2017,Z2017⟩,⟨(R Z2757 u56 56),(R Z7253 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z276,Z4104,Z276,Z276⟩,⟨Z1140,(R Z5171 u78 78),Z1140,Z1140⟩,⟨Z2206,Z6760,Z2206,Z2206⟩,⟨(R u60 (R u26 Z2962 26) 60),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4564,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1591 27),Z5396,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2329,Z6910,Z2329,Z2329⟩,⟨(R u120 Z3298 120),(R Z7482 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4783,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1843,Z5831,Z1843,Z1843⟩,⟨(R u49 Z2524 49),(R Z7026 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,(R (R Z7672 u64 64) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨Z1017,Z5041,Z1017,Z1017⟩,⟨Z2056,Z6442,Z2056,Z2056⟩,⟨Z2785,(R Z7293 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R Z321 u23 23),(R Z4170 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1215,Z5207,Z1215,Z1215⟩,⟨(R u107 Z2236 107),Z6787,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),Z7398,(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R Z509 u90 90),Z4624,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 Z1652 94),Z5481,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2363 109),Z6932,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,(R Z7526 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z750,Z4862,Z750,Z750⟩,⟨Z1885,Z5997,Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R Z7127 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3619,(R Z7711 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,Z7723,(R u1 Z8 1)⟩,⟨Z772,Z4871,Z772,Z772⟩,⟨Z1890,Z6044,Z1890,Z1890⟩,⟨(R u49 Z2579 49),(R Z7172 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z173,Z3866,Z173,Z173⟩,⟨Z1025,Z5050,Z1025,Z1025⟩,⟨Z2067,(R Z6476 u88 88),Z2067,Z2067⟩,⟨(R u120 Z2816 120),(R Z7299 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4186 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1225 u23 23) u56 56),Z5216,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2241 107),Z6800,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3113 45),Z7406,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4648,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u94 Z1664 94),Z5489,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6938,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3373,(R Z7563 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7761 u28 28),(R u65 Z31 65)⟩,⟨(R Z825 u78 78),(R Z4913 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1964,(R Z6238 u16 16),Z1964,Z1964⟩,⟨(R u60 Z2648 60),Z7195,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z192,Z3970,Z192,Z192⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z5083 u78 78),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2090,(R (R Z6565 u28 28) u64 64),Z2090,Z2090⟩,⟨(R u120 Z2874 120),(R Z7325 u16 16),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z360,Z4254,Z360,Z360⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5286,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u107 Z2275 107),(R Z6838 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7428 u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4736,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1769,Z5762,Z1769,Z1769⟩,⟨Z2481,Z6966,Z2481,Z2481⟩,⟨Z3451,Z7608,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R Z7851 u64 64),(R u65 Z64 65)⟩,⟨(R u26 Z901 26),Z4950,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1988,Z6296,Z1988,Z1988⟩,⟨(R u113 Z2718 113),(R Z7233 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z249,Z4048,Z249,Z249⟩,⟨Z1111,(R Z5155 u78 78),Z1111,Z1111⟩,⟨Z2178,Z6724,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7347 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z392,Z4352,Z392,Z392⟩,⟨(R u94 (R u93 Z1501 93) 94),Z5321,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u109 Z2316 109),(R Z6880 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7451 u28 28),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z611,(R Z4763 u78 78),Z611,Z611⟩,⟨(R u107 Z1815 107),Z5795,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),(R Z6991 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R (R Z7642 u64 64) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,Z5023,Z990,Z990⟩,⟨Z2041,(R Z6356 u88 88),Z2041,Z2041⟩,⟨(R u120 Z2763 120),Z7274,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z289,(R Z4122 u78 78),Z289,Z289⟩,⟨(R u87 Z1190 87),(R Z5178 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2223 43),(R (R Z6769 u16 16) u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z7382 u16 16) u64 64),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z465 26),Z4571,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u87 Z1607 87),Z5465,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),(R Z6918 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3306,Z7497,Z3306,Z3306⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4798,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1853,Z5852,Z1853,Z1853⟩,⟨(R u49 Z2529 49),(R Z7036 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3566,(R (R Z7681 u64 64) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R Z7731 u64 64),(R u65 Z19 65)⟩,⟨Z776,Z4882,Z776,Z776⟩,⟨(R u109 Z1924 109),Z6077,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),(R Z7177 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,Z3875,Z178,Z178⟩,⟨Z1035,(R Z5063 u78 78),Z1035,Z1035⟩,⟨(R u120 Z2078 120),(R Z6494 u28 28),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7303 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4216,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u93 Z1299 93),Z5268,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6812,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3137 109),Z7412,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4672,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5497,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6943,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3385,(R Z7571 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R (R Z7765 u28 28) u64 64),(R u1 Z36 1)⟩,⟨(R Z829 u78 78),(R Z4919 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1970,(R (R Z6254 u16 16) u28 28),Z1970,Z1970⟩,⟨(R u120 Z2666 120),(R Z7201 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z206 1),Z3988,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1077 93),(R Z5093 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u120 Z2094 120),(R Z6650 u64 64),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2883 120),(R Z7330 u16 16),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z369,Z4294,Z369,Z369⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),Z5293,(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u45 Z2300 45),(R Z6846 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u94 Z3193 94),(R (R Z7433 u64 64) u88 88),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z596,Z4745,Z596,Z596⟩,⟨Z1774,Z5768,Z1774,Z1774⟩,⟨Z2485,(R Z6971 u88 88),Z2485,Z2485⟩,⟨Z3456,(R Z7617 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z930 u90 90),Z4959,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1992,(R Z6304 u88 88),Z1992,Z1992⟩,⟨Z2731,(R Z7238 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z263,Z4060,Z263,Z263⟩,⟨Z1127,(R Z5160 u78 78),Z1127,Z1127⟩,⟨Z2199,(R Z6732 u16 16),Z2199,Z2199⟩,⟨(R u60 Z2947 60),(R (R Z7354 u16 16) u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z401,Z4364,Z401,Z401⟩,⟨(R u94 (R u93 Z1554 93) 94),Z5373,(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,⟨(R u109 Z2322 109),Z6895,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,(R Z7467 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z615,Z4769,Z615,Z615⟩,⟨(R u107 Z1828 107),Z5817,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),(R Z6999 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3512,(R (R Z7648 u28 28) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,Z5030,Z996,Z996⟩,⟨Z2047,(R Z6404 u88 88),Z2047,Z2047⟩,⟨(R u120 Z2772 120),Z7281,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4150 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5186 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2228 107),(R Z6776 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2998 u90 90) u124 124),(R (R Z7387 u16 16) u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4586,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1614 93),Z5471,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2338 45),(R (R Z6922 u16 16) u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,(R Z7507 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z696 u30 30),Z4807,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1861,Z5868,Z1861,Z1861⟩,⟨(R u113 Z2549 113),(R Z7066 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3578,(R Z7689 u28 28),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R (R Z7747 u28 28) u64 64),(R u65 Z23 65)⟩,⟨Z811,Z4896,Z811,Z811⟩,⟨(R u109 Z1936 109),Z6174,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2613 113),(R Z7185 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,⟨(R Z1040 u88 88),(R Z5067 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2082,(R Z6532 u64 64),Z2082,Z2082⟩,⟨(R u87 Z2828 87),(R Z7307 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4232,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1317 26),Z5272,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2249 43),(R Z6823 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),Z7417,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z559 u91 91),Z4702,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5508,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6947 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3395,(R (R Z7577 u64 64) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R Z7817 u64 64),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4929,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1976,(R Z6268 u16 16),Z1976,Z1976⟩,⟨Z2681,(R Z7217 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z4012,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R Z5097 u78 78),Z1096,Z1096⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6700 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7336 u16 16) u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4330,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 (R u93 Z1493 93) 94),Z5302,(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,⟨(R u45 Z2308 45),Z6863,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u94 Z3200 94),Z7440,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z603,(R Z4751 u78 78),Z603,Z603⟩,⟨Z1779,Z5774,Z1779,Z1779⟩,⟨(R u49 Z2495 49),(R Z6976 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,(R Z7629 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z87,Z3765,Z87,Z87⟩,⟨(R Z934 u90 90),Z4965,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1996,(R Z6312 u28 28),Z1996,Z1996⟩,⟨Z2751,(R Z7247 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z271,Z4092,Z271,Z271⟩,⟨Z1131,(R Z5166 u78 78),Z1131,Z1131⟩,⟨Z2203,(R Z6752 u88 88),Z2203,Z2203⟩,⟨(R u60 (R u26 Z2959 26) 60),(R (R Z7358 u16 16) u28 28),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨(R Z405 u88 88),Z4558,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1578 27),Z5384,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2326 109),Z6904,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3292 120),Z7475,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u45 Z622 45),Z4778,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1838,Z5826,Z1838,Z1838⟩,⟨(R u113 Z2521 113),Z7018,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3524,(R (R Z7666 u64 64) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨Z1005,Z5036,Z1005,Z1005⟩,⟨Z2051,Z6426,Z2051,Z2051⟩,⟨(R u120 Z2776 120),Z7288,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z304,(R Z4164 u78 78),Z304,Z304⟩,⟨(R (R u87 Z1199 87) u88 88),Z5200,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2233 107),(R Z6781 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7394 u16 16) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4600,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5476,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),(R Z6928 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,(R Z7512 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z747 u16 16),Z4859,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1876,Z5976,Z1876,Z1876⟩,⟨(R u113 Z2553 113),(R Z7106 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3616,(R Z7695 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R Z7754 u28 28),(R u65 Z27 65)⟩,⟨Z821,(R Z4905 u78 78),Z821,Z821⟩,⟨Z1955,(R Z6230 u64 64),Z1955,Z1955⟩,⟨Z2626,Z7189,Z2626,Z2626⟩⟩,⟨⟨Z188,Z3883,Z188,Z188⟩,⟨(R (R Z1064 u23 23) u29 29),(R Z5073 u78 78),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z2086,(R Z6554 u28 28),Z2086,Z2086⟩,⟨(R u120 Z2868 120),(R (R Z7319 u16 16) u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z354,Z4249,Z354,Z354⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z5279,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 Z2269 107),(R (R Z6828 u64 64) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3158,(R Z7423 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z587 u16 16),Z4730,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1754,Z5756,Z1754,Z1754⟩,⟨Z2477,Z6960,Z2477,Z2477⟩,⟨Z3434,(R Z7587 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7839 u64 64),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4936,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1984,(R Z6285 u16 16),Z1984,Z1984⟩,⟨(R u113 Z2708 113),(R Z7227 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4030,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1102,(R Z5149 u78 78),Z1102,Z1102⟩,⟨Z2155,(R Z6715 u16 16),Z2155,Z2155⟩,⟨(R u49 Z2902 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z384,Z4339,Z384,Z384⟩,⟨(R u94 (R u93 Z1497 93) 94),Z5317,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u45 Z2312 45),Z6871,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3205,(R Z7447 u28 28),Z3205,Z3205⟩⟩,⟨⟨Z607,(R Z4759 u78 78),Z607,Z607⟩,⟨Z1784,Z5782,Z1784,Z1784⟩,⟨(R u113 Z2508 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R Z7637 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z969 87),Z5015,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2018,Z6342,Z2018,Z2018⟩,⟨(R Z2758 u56 56),(R Z7255 u28 28),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z277,Z4113,Z277,Z277⟩,⟨(R u94 Z1141 94),(R Z5172 u78 78),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u43 Z2210 43),(R Z6763 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2965 26),(R (R Z7376 u16 16) u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4566,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5410,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u45 Z2330 45),Z6911,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u120 Z3299 120),Z7484,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u109 Z659 109),Z4784,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1844,Z5837,Z1844,Z1844⟩,⟨(R u49 Z2525 49),Z7027,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,(R Z7673 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z1018,Z5042,Z1018,Z1018⟩,⟨Z2058,(R Z6446 u64 64),Z2058,Z2058⟩,⟨Z2787,(R Z7294 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z323 u23 23),(R Z4172 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1218,Z5212,Z1218,Z1218⟩,⟨(R u107 Z2237 107),Z6788,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7399 u88 88),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4628,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u94 Z1654 94),Z5482,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R Z2381 u78 78),Z6933,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3352,(R Z7529 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z752,Z4863,Z752,Z752⟩,⟨Z1886,Z6006,Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R Z7131 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3620,Z7714,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z7726 u64 64),(R u1 Z11 1)⟩,⟨Z773,Z4877,Z773,Z773⟩,⟨(R u45 Z1892 45),Z6050,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2587 49),(R Z7173 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z174,Z3868,Z174,Z174⟩,⟨Z1029,Z5056,Z1029,Z1029⟩,⟨(R Z2072 u56 56),(R Z6486 u88 88),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7300 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z333,(R Z4187 u78 78),Z333,Z333⟩,⟨(R (R Z1226 u23 23) u56 56),Z5217,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2242,Z6801,Z2242,Z2242⟩,⟨(R u45 Z3117 45),Z7409,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4652,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u94 Z1667 94),Z5492,(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6939,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3375,(R Z7567 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R (R Z7762 u28 28) u64 64),(R u65 Z32 65)⟩,⟨(R Z826 u78 78),(R Z4914 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1965,(R (R Z6246 u16 16) u88 88),Z1965,Z1965⟩,⟨(R Z2651 u56 56),Z7196,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z193,Z3976,Z193,Z193⟩,⟨(R u87 Z1071 87),(R Z5086 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u120 Z2091 120),(R (R Z6566 u28 28) u64 64),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 Z2877 120),(R Z7326 u16 16),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z363,Z4256,Z363,Z363⟩,⟨Z1456,Z5287,Z1456,Z1456⟩,⟨(R u107 Z2277 107),(R Z6842 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7429 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z592,Z4741,Z592,Z592⟩,⟨Z1770,Z5763,Z1770,Z1770⟩,⟨Z2482,Z6967,Z2482,Z2482⟩,⟨Z3452,(R Z7611 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7852 u64 64),(R u65 Z65 65)⟩,⟨Z906,Z4956,Z906,Z906⟩,⟨Z1989,Z6298,Z1989,Z1989⟩,⟨(R u113 Z2719 113),(R Z7234 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z255,(R Z4050 u78 78),Z255,Z255⟩,⟨Z1114,(R Z5156 u78 78),Z1114,Z1114⟩,⟨Z2179,Z6725,Z2179,Z2179⟩,⟨(R u113 Z2937 113),(R Z7349 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z394,Z4361,Z394,Z394⟩,⟨(R u93 Z1518 93),Z5322,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2317 109),(R Z6883 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3237 u59 59),(R (R Z7452 u28 28) u64 64),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z612,(R Z4766 u78 78),Z612,Z612⟩,⟨(R u107 Z1818 107),Z5805,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),(R Z6993 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R (R Z7644 u28 28) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z5024,Z992,Z992⟩,⟨Z2043,(R Z6364 u28 28),Z2043,Z2043⟩,⟨(R u120 Z2764 120),Z7276,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4124 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1192 87),(R Z5181 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6773 u16 16),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7383 u16 16),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4572,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1608,Z5466,Z1608,Z1608⟩,⟨(R u45 Z2335 45),(R Z6919 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u120 Z3310 120),(R Z7501 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z693 u16 16),Z4803,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1856,Z5855,Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R Z7052 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3570,(R Z7683 u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7732 u64 64),(R u65 Z20 65)⟩,⟨Z808,Z4889,Z808,Z808⟩,⟨(R u109 Z1925 109),(R Z6098 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),(R (R Z7178 u16 16) u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,Z3876,Z179,Z179⟩,⟨(R Z1036 u88 88),(R Z5064 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2079,(R Z6496 u28 28),Z2079,Z2079⟩,⟨(R u120 Z2821 120),(R Z7304 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4220,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5269,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2246 43),Z6814,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3139 109),(R Z7413 u28 28),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5498,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2435,Z6944,Z2435,Z2435⟩,⟨Z3388,(R Z7573 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R (R Z7768 u28 28) u64 64),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1972,(R (R Z6255 u16 16) u28 28),Z1972,Z1972⟩,⟨(R u120 Z2667 120),(R Z7203 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3990,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z5094 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u120 Z2095 120),(R Z6652 u64 64),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u120 Z2887 120),(R (R Z7331 u16 16) u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z372,Z4306,Z372,Z372⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),Z5297,(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z6847 u28 28) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,(R Z7434 u28 28),Z3195,Z3195⟩⟩,⟨⟨Z597,Z4746,Z597,Z597⟩,⟨Z1775,Z5769,Z1775,Z1775⟩,⟨Z2486,(R (R Z6972 u28 28) u88 88),Z2486,Z2486⟩,⟨Z3458,(R Z7622 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u90 90),Z4960,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1993,Z6306,Z1993,Z1993⟩,⟨Z2734,Z7240,Z2734,Z2734⟩⟩,⟨⟨Z267,Z4082,Z267,Z267⟩,⟨Z1128,(R Z5163 u78 78),Z1128,Z1128⟩,⟨Z2200,(R Z6736 u88 88),Z2200,Z2200⟩,⟨(R u60 Z2949 60),(R (R Z7355 u16 16) u28 28),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z402 u88 88),Z4366,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u94 Z1560 94),Z5376,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u109 Z2323 109),(R Z6900 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z7470,Z3261,Z3261⟩⟩,⟨⟨Z616,Z4774,Z616,Z616⟩,⟨(R u107 Z1830 107),Z5821,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2518 113),(R (R Z7000 u28 28) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3517,(R (R Z7650 u28 28) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3821,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z5031,Z999,Z999⟩,⟨Z2048,Z6406,Z2048,Z2048⟩,⟨(R u120 Z2773 120),(R Z7282 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4152 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5192 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2229 107),(R Z6777 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),(R Z7388 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u26 Z478 26),Z4588,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u87 Z1618 87),Z5472,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2339 45),(R Z6925 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3321,(R Z7508 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4808,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1862,Z5957,Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,(R Z7690 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7750 u28 28),(R u65 Z24 65)⟩,⟨Z812,Z4897,Z812,Z812⟩,⟨Z1939,Z6182,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R Z7186 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z185,Z3880,Z185,Z185⟩,⟨(R Z1041 u88 88),(R Z5068 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u120 Z2083 120),(R Z6545 u28 28),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u87 Z2831 87),(R (R Z7308 u16 16) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4234,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1327 26),Z5275,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6824 u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7419,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z565,Z4704,Z565,Z565⟩,⟨Z1731,Z5753,Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),Z6955,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3399,(R Z7578 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R Z7822 u64 64),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1979,(R Z6274 u16 16),Z1979,Z1979⟩,⟨(R u49 Z2682 49),Z7221,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4016,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1098,(R Z5100 u78 78),Z1098,Z1098⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6710 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7337 u16 16) u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z380,Z4331,Z380,Z380⟩,⟨(R u94 (R u93 Z1494 93) 94),Z5305,(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,⟨(R u45 Z2309 45),(R Z6868 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u94 Z3202 94),(R Z7443 u64 64),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z604,(R Z4752 u78 78),Z604,Z604⟩,⟨Z1780,Z5777,Z1780,Z1780⟩,⟨(R u49 Z2505 49),(R Z6977 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,(R Z7632 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨Z936,Z5012,Z936,Z936⟩,⟨Z1999,Z6332,Z1999,Z1999⟩,⟨Z2754,(R Z7250 u28 28),Z2754,Z2754⟩⟩,⟨⟨Z272,Z4096,Z272,Z272⟩,⟨(R u94 Z1138 94),(R Z5167 u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2204,(R Z6754 u28 28),Z2204,Z2204⟩,⟨(R u60 Z2960 60),(R (R Z7359 u16 16) u28 28),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4560,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1579 27),Z5388,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2327 109),(R Z6905 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3293,Z7477,Z3293,Z3293⟩⟩,⟨⟨(R u45 Z625 45),Z4779,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1840,Z5827,Z1840,Z1840⟩,⟨Z2522,(R Z7021 u64 64),Z2522,Z2522⟩,⟨Z3525,(R Z7669 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3858,Z159,Z159⟩,⟨Z1008,Z5037,Z1008,Z1008⟩,⟨Z2053,Z6430,Z2053,Z2053⟩,⟨Z2777,(R Z7289 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z307,(R Z4166 u78 78),Z307,Z307⟩,⟨Z1212,Z5203,Z1212,Z1212⟩,⟨(R u107 Z2234 107),(R Z6783 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7396 u16 16) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4616,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5479,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2360 109),(R Z6930 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,Z7518,Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),Z4860,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R u113 Z2554 113),(R Z7112 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3617,(R (R Z7696 u28 28) u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7757 u28 28),(R u65 Z28 65)⟩,⟨Z822,(R Z4906 u78 78),Z822,Z822⟩,⟨Z1956,(R Z6232 u64 64),Z1956,Z1956⟩,⟨Z2628,(R Z7190 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨(R Z1065 u23 23),(R Z5078 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u120 Z2087 120),(R Z6556 u28 28),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2869 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z356,Z4250,Z356,Z356⟩,⟨(R u27 Z1371 27),Z5280,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2270 107),(R Z6829 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3179 u64 64),(R (R Z7424 u28 28) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4732,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨Z2478,(R Z6961 u28 28),Z2478,Z2478⟩,⟨Z3436,(R Z7593 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R Z7842 u64 64),(R u1 Z45 1)⟩,⟨Z883,Z4937,Z883,Z883⟩,⟨Z1985,(R Z6286 u16 16),Z1985,Z1985⟩,⟨(R u113 Z2712 113),(R (R Z7228 u28 28) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4032,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1105,(R Z5150 u78 78),Z1105,Z1105⟩,⟨Z2175,Z6718,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z4340,Z386,Z386⟩,⟨(R u94 (R u93 Z1498 93) 94),Z5318,(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R u109 Z2313 109),Z6872,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7448 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z608,(R Z4760 u78 78),Z608,Z608⟩,⟨(R u43 Z1789 43),Z5788,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),(R Z6982 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,(R Z7638 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z981 87),Z5016,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2020,(R Z6346 u64 64),Z2020,Z2020⟩,⟨Z2759,(R (R Z7256 u28 28) u64 64),Z2759,Z2759⟩⟩,⟨⟨Z283,Z4115,Z283,Z283⟩,⟨(R Z1144 u88 88),(R Z5173 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2211 43),(R Z6764 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2978,(R Z7377 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),Z4568,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1601 93),Z5411,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2331 45),Z6913,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,(R Z7485 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4789,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1847,Z5841,Z1847,Z1847⟩,⟨(R u49 Z2526 49),(R Z7030 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3547,(R (R Z7677 u64 64) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z166,Z3862,Z166,Z166⟩,⟨Z1019,Z5045,Z1019,Z1019⟩,⟨Z2060,(R Z6448 u64 64),Z2060,Z2060⟩,⟨Z2801,(R (R Z7295 u16 16) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z328,(R Z4182 u78 78),Z328,Z328⟩,⟨(R Z1222 u23 23),Z5213,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2238 107),(R Z6792 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,Z7400,Z3105,Z3105⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4632,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u94 Z1655 94),Z5483,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6934 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3357,(R (R Z7530 u28 28) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z755,Z4866,Z755,Z755⟩,⟨Z1887,Z6008,Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R Z7133 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3632,Z7718,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36478 ok36478)
