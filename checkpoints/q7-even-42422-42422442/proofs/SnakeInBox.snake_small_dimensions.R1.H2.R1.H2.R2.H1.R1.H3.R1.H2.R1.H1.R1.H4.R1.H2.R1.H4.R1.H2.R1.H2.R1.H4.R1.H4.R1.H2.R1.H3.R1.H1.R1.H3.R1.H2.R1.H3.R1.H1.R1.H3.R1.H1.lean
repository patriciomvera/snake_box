import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204511707358) (lf 57349) (lf 57349)) (node (lf 1384615) (lf 1135014321366990912) (lf 1384615) (lf 1384615)) (node (lf 8412670172896167502018) (lf 950357388916310052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8302034753247350751392) (lf 93469226172458) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 756683911430455428) (lf 3162419) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103915460059301) (lf 9372080975723843518480) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323595) (lf 91268592222216) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145191) (lf 9002812838871671652388) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175854093) (lf 3195245) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 112163608428616) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858316945) (lf 846770197829599244) (lf 114912858316945) (lf 114912858316945)) (node (lf 1957999) (lf 107756703383600) (lf 1957999) (lf 1957999))) (node (node (lf 3959676955) (lf 12886237248) (lf 3959676955) (lf 3959676955)) (node (lf 139101174472877) (lf 8855392017465150701620) (lf 139101174472877) (lf 139101174472877)) (node (lf 5973385289) (lf 6272631656766815633428) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101521842143284) (lf 127556503011396) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1335443) (lf 3293449) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 1135039060579942512) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 134154579509296) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 127554087092272) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 11476983951) (lf 102265856147496) (lf 11476983951) (lf 11476983951)) (node (lf 8707800064226900869260) (lf 97865662087176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 107763145932836) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417992841) (lf 3252619) (lf 88520417992841) (lf 88520417992841)) (node (lf 846776247694688404) (lf 138552290541646) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 132506252353681) (lf 103363488710668) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114734831) (lf 13959299120) (lf 17114734831) (lf 17114734831))) (node (node (lf 105014166282383) (lf 16107724912) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581247) (lf 9372026958916594040896) (lf 1581247) (lf 1581247)) (node (lf 1007643) (lf 81367618945044) (lf 1007643) (lf 1007643)) (node (lf 8523800691) (lf 134156257230956) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11074084997) (lf 3375385) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 7379409277394614468624) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 14161576004) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 882809991307231294) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3440975) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695672361) (lf 116559775957036) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405532684431) (lf 134149546344456) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722662989) (lf 103365501911082) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 7600869293167915466782) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 9003074034455920082956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 8781695112063214223410) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 303139) (lf 1134996726899245086) (lf 303139) (lf 303139)) (node (lf 35738356228145) (lf 14161084424) (lf 35738356228145) (lf 35738356228145)) (node (lf 9224371956932425629850) (lf 936830091722686484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816755))) (node (node (node (lf 11208351879) (lf 3162407) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 8265006115321614434320) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 8559955857719852957704) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 765702100364902436) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593097067841052682) (lf 3408225) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11289920812058490978322) (lf 109963645616186) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62127843434513) (lf 1062937482385784844) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 8707746001783609655338) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080563219) (lf 1135014318145765392) (lf 2080563219) (lf 2080563219)) (node (lf 105015911211163) (lf 7527172394363048755240) (lf 105015911211163) (lf 105015911211163)) (node (lf 974931) (lf 114358739402766) (lf 974931) (lf 974931)) (node (lf 132507124990160) (lf 1099008059235991608) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 95119098552453) (lf 954862087988478004) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 14966489108) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 130851816718356) (lf 778319) (lf 778319)) (lf 139104664527037)))) (node (node (node (node (lf 1106053) (lf 1148555359906676926) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 954873085252239432) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 1062972118612672548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843877) (lf 882798996190953514) (lf 843877) (lf 843877))) (node (node (lf 900812294115631238) (lf 3391803) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130304812884139) (lf 102265185058846) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886871693) (lf 93467615510536) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257833) (lf 882795691481956388) (lf 15638257833) (lf 15638257833))) (node (node (lf 26939175837705) (lf 3162479) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864341) (lf 131954818023496) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353743) (lf 9002776796880513089548) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438291535) (lf 134148203675696) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12550627475) (lf 13690830915) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730668) (lf 8855446063959214129210) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 729161) (lf 846766899831537684) (lf 729161) (lf 729161)) (node (lf 139104664576213) (lf 8707908152260916215888) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 872488965) (lf 3244301) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 94567664025616) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 1062972119552196658) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 1310768) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 16040419471) (lf 113260972589096) (lf 16040419471) (lf 16040419471)) (node (lf 1695823) (lf 1044909887320424456) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 129753378816036) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675319459988) (lf 138552693194836) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8855446076609906966672) (lf 936852085981970444) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040943823) (lf 1071986461069115440) (lf 16040943823) (lf 16040943823))) (node (node (lf 8191210140627843072142) (lf 16913031292) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 8265069196502723313736) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 1062930883168043028) (lf 1810635) (lf 1810635)) (lf 1999080))) (node (node (node (lf 13221601413) (lf 3522841) (lf 13221601413) (lf 13221601413)) (node (lf 127554691580040) (lf 7084306408210998558736) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107668906121) (lf 6051162634893771505672) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 13154648132) (lf 15638241477) (lf 15638241477))) (node (node (lf 774698310208405636) (lf 3211601) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 139649520484396) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125265038) (lf 6272559594774731063308) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 1098971775351783466) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5704425477) (lf 10939924496) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957843482) (lf 8855274911780210950174) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510330671253) (lf 8707529813608332689422) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992464) (lf 134152364916786) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1351843) (lf 878307491728326696) (lf 1351843) (lf 1351843)) (node (lf 175926223028272) (lf 116007872430092) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389402717) (lf 12617678868) (lf 8389402717) (lf 8389402717)) (lf 16846250171))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 7822320286348798918672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 765699906710355976) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 93469494558756) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3514795) (lf 9731956871) (lf 9731956871)) (node (lf 16308936883) (lf 123157785346106) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 6567779557548658819084) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 9003074050948594499626) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1302679) (lf 11275624488) (lf 1302679) (lf 1302679)) (node (lf 9224227824150620029082) (lf 7527082324569524437036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 974871) (lf 747685509006147604) (lf 974871) (lf 974871)) (node (lf 16846332147) (lf 13154877508) (lf 16846332147) (lf 16846332147))) (node (node (lf 125906229502117) (lf 878307492936286266) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 14966587440) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 801730904363253796) (lf 1827023) (lf 1827023)) (lf 1139548161054703804)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 927853686511222860) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912860231) (lf 122606955462698) (lf 6912860231) (lf 6912860231)) (node (lf 106994141370981130044981282) (lf 1098971778305130538) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3408193) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 113260301500446) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 855758700152225800) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 936852087592583204) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035244958226898321416) (lf 3408241) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702859460787) (lf 116561923440716) (lf 134702859460787) (lf 134702859460787)) (node (lf 132505178579145) (lf 103363488645132) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541540430) (lf 882809985133166640) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10551960965571011592206) (lf 14228414548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244511) (lf 8265042170506912530496) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 90169885884436) (lf 15101272265) (lf 15101272265)) (node (lf 16980549813) (lf 129756331606096) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 109960827043856) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 1826872) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 1062947379332612146) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797105876965343236) (lf 3490121) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040583311) (lf 138549740404776) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929465414) (lf 8707718961494147710984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 11140530214) (lf 15906726059) (lf 15906726059))) (node (node (lf 936828446616682632) (lf 3473789) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12752142486) (lf 139653010145376) (lf 12752142486) (lf 12752142486)) (node (lf 1745107) (lf 8707718963693170966540) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 16375513136) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 123708011454623) (lf 878296495940796446) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325179) (lf 8855365009061525962828) (lf 17114325179) (lf 17114325179)) (node (lf 1827019) (lf 801722101290909716) (lf 1827019) (lf 1827019)) (lf 2056315))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994520700901422022666) (lf 9297915697060171284496) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262138234951729288) (lf 8707493781512778776584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 1099008062188847212) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3424597) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132547092496) (lf 112162266251316) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412365) (lf 8559955859918876213260) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824868412175078228012) (lf 103365501976618) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117110136283269) (lf 878294295977984016) (lf 117110136283269) (lf 117110136283269)) (node (lf 105016045559979) (lf 8265060166213724373022) (lf 105016045559979) (lf 105016045559979)) (node (lf 8117540287063797563540) (lf 10738581518) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 1062953972912341048) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1351717) (lf 1144021519011135528) (lf 1351717) (lf 1351717)) (node (lf 106115624304800) (lf 14161117196) (lf 106115624304800) (lf 106115624304800)) (node (lf 15101305045) (lf 8707745989688981749780) (lf 15101305045) (lf 15101305045)) (lf 1711436586065756268))) (node (node (node (lf 40134926016521) (lf 3244331) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416811) (lf 7600977371862391160848) (lf 59926672416811) (lf 59926672416811)) (node (lf 51132727140365) (lf 936836692550746120) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908841) (lf 855774093315014692) (lf 1908841) (lf 1908841))) (node (node (lf 13892722831) (lf 3309923) (lf 13892722831) (lf 13892722831)) (node (lf 16308986035) (lf 109964048269376) (lf 16308986035) (lf 16308986035)) (node (lf 53331750363153) (lf 8707601870102859120652) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307497500845) (lf 97860293378096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1261038683465875464) (lf 11543273516) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 106115557187765) (lf 8855392013067104190508) (lf 106115557187765) (lf 106115557187765)) (node (lf 1777815) (lf 87970862792724) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 15973449838) (lf 2007157) (lf 2007157))) (node (node (lf 8412490009117514285188) (lf 1080971125435793466) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 116011228725310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 1044925284241702948) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139544861982818492)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503843527) (lf 122607492284464) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 12617777200) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3522881) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 138549069316126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 7231925392399170682888) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 8707718976887310499876) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035389090457605734408) (lf 3506545) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103915996881045) (lf 139651667968076) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 1098955282677366796) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203907735783) (lf 13153894448) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86441664369572064459407374) (lf 15033983072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575611) (lf 8855355995265201438784) (lf 12953575611) (lf 12953575611)) (node (lf 1007709) (lf 8560054943508725055508) (lf 1007709) (lf 1007709)) (node (lf 139104664461525) (lf 129757942218856) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 4630683653) (lf 4630683653)) (node (lf 89464347826477860678582280) (lf 123154966773776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 1827004) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 114359947362360) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270329483268) (lf 3490125) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130854635782286) (lf 105564659515436) (lf 130854635782286) (lf 130854635782286)) (node (lf 100949364644899552838074382) (lf 114358336749576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 127554489745446) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 6641584558137745408030) (lf 35737953542185) (lf 35737953542185)) (node (lf 1744981) (lf 107761535320076) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 11945836594) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 123158188531870) (lf 900827138461597726) (lf 123158188531870) (lf 123158188531870)) (node (lf 2089151) (lf 9298240000213807661152) (lf 2089151) (lf 2089151)) (node (lf 1728667) (lf 9002812830075578630164) (lf 1728667) (lf 1728667)) (lf 17114833147))) (node (node (node (lf 9597689991) (lf 3195173) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 9297969740255699828752) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5302231115) (lf 720657313366704136) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 7010510435711887654948) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789794827) (lf 3359067) (lf 43432789794827) (lf 43432789794827)) (node (lf 11216124835161333628944) (lf 131953475846196) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62127843434569) (lf 765699906978791436) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 1062952877561839658) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087049461892) (lf 900827137522073616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399648923) (lf 9372026940224896368670) (lf 103916399648923) (lf 103916399648923)) (node (lf 729159) (lf 12617629710) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 1062977062656868408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88255274378863047984037892) (lf 1080971124496269356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953567392) (lf 1044957719029415956) (lf 12953567392) (lf 12953567392)) (node (lf 16980353237) (lf 8781695095570539806740) (lf 16980353237) (lf 16980353237)) (lf 1711436585663037532))) (node (node (node (lf 110510650499207) (lf 3211569) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055082509) (lf 8265069165716397735952) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 738665108900970504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 801730897383931940) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892837519) (lf 3228009) (lf 13892837519) (lf 13892837519)) (node (lf 31339638579237) (lf 123158187999296) (lf 31339638579237) (lf 31339638579237)) (node (lf 101553901350691461164236816) (lf 91268860657676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8855504637150434525356) (lf 1098976173398310960) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056277933621256) (lf 12482723875) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 139100906021045) (lf 7822338320538517733428) (lf 139100906021045) (lf 139100906021045)) (node (lf 1630359) (lf 1062937482922655764) (lf 1630359) (lf 1630359)) (node (lf 68727329169461) (lf 114361960628286) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1324080283297005574) (lf 918841539252813888) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 125908377215173) (lf 1826976) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 11007164452) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544902398014))))) (node (node (node (node (node (lf 90117) (lf 140204511576254) (lf 90117) (lf 90117)) (node (lf 11342766215) (lf 1144021520621748288) (lf 11342766215) (lf 11342766215)) (node (lf 7822338331541218279556) (lf 950363985986175012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764448) (lf 801734202898137130) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 900799099506311300) (lf 3195187) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 92369580261406) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 765686706665242632) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 97867541135396) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 26939175854089) (lf 3244397) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 113263120072776) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573321) (lf 7010528436916257636364) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574827) (lf 127550328602672) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671579283) (lf 13087801408) (lf 10671579283) (lf 10671579283)) (node (lf 139100905971885) (lf 9298167918430513791028) (lf 139100905971885) (lf 139100905971885)) (node (lf 729173) (lf 738671705970737172) (lf 729173) (lf 729173)) (node (lf 16980549875) (lf 129755526299716) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 1144052856904466556) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 1728560) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 129753110380592) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 16040419495) (lf 105564391079976) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898132620) (lf 103363220275208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742763) (lf 114360215797796) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 1098981675319574692) (lf 139651802185806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8855446076609906966728) (lf 1062926485121597452) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 1062977062656868400) (lf 16175194319) (lf 16175194319))) (node (node (lf 8191075032088930599054) (lf 16912449571) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 7600977402648716738632) (lf 12953575583) (lf 12953575583)) (node (lf 104576584825608356753915930) (lf 855765297221992468) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 134156391448686) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221568645) (lf 3408153) (lf 13221568645) (lf 13221568645)) (node (lf 92919873962120) (lf 7526983229984559317008) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107668906181) (lf 16376291444) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 12751994942) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787525) (lf 3457359) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416605713) (lf 123156845821996) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297862) (lf 8707502790911056789516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 855777391849898026) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7748434236364146507923) (lf 107213658325027) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 7822230222052832739358) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704738771141) (lf 129751768203276) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695729) (lf 8781713126461723738162) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 319523) (lf 1135014319085289502) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 950349690724188172) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810525) (lf 1062930883168108564) (lf 1810525) (lf 1810525)) (lf 17114816747))) (node (node (node (lf 13355835527) (lf 3211559) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 8855301925681393827856) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 8707529810309797806088) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 7010528450110397169700) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3440993) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031319405306755432466) (lf 112162668904506) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750395977) (lf 10738565132) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 107763548586026) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546515) (lf 1144021517400522768) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610987) (lf 7822320299542938452008) (lf 138001528610987) (lf 138001528610987)) (node (lf 778263) (lf 127552879132686) (lf 778263) (lf 778263)) (node (lf 132507124957392) (lf 15838576696) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 99517145063557) (lf 954870335466537012) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 116009483894820) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 134150351650836) (lf 1040479) (lf 1040479)) (lf 139104664395965)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 1368199) (lf 1080973874818842696) (lf 1368199) (lf 1368199)) (node (lf 1630279) (lf 1098994318561935396) (lf 1630279) (lf 1630279)) (node (lf 876645) (lf 936842191719497770) (lf 876645) (lf 876645))) (node (node (lf 900812294115631236) (lf 3506491) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130303739125901) (lf 105563719991326) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 801715503818473480) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 1062939679261130788) (lf 16175145189) (lf 16175145189))) (node (node (lf 44531361882121) (lf 3285391) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987297813) (lf 138551887888456) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573265) (lf 93467883945996) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503584177088541573222) (lf 458800) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12550627467) (lf 13691805772) (lf 12550627467) (lf 12550627467)) (node (lf 1135011022429913260) (lf 9372026955618059157562) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272277) (lf 7010501419716539875348) (lf 15101272277) (lf 15101272277)) (node (lf 139104664576181) (lf 8781695128555888640080) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 98965710602256) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 14966734898) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1597603) (lf 97867272749106) (lf 1597603) (lf 1597603))) (node (node (lf 42332338626571) (lf 3408201) (lf 42332338626571) (lf 42332338626571)) (node (lf 12819161231) (lf 116559507521576) (lf 12819161231) (lf 12819161231)) (node (lf 61028331806735) (lf 1062924286098341896) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 134151425392676) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817677) (lf 3391869) (lf 114909770817677) (lf 114909770817677)) (node (lf 12819259559) (lf 139652204838996) (lf 12819259559) (lf 12819259559)) (node (lf 8855446076609906933904) (lf 1062952875548573708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140203773452495) (lf 1099008059235991600) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8191210140077751713934) (lf 17046986878) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 8855365006862502707272) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056413) (lf 1071938082557001748) (lf 2056413) (lf 2056413)) (lf 1999064))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 127554691563656) (lf 7527028265980833103888) (lf 127554691563656) (lf 127554691563656)) (node (lf 8560262142083443769540) (lf 6567671468958578475016) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 1071971071261786192) (lf 15638241445) (lf 15638241445))) (node (node (lf 918813498284261508) (lf 3293521) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62126769446953) (lf 102266661453876) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092016033906830) (lf 666609713886167052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630988) (lf 11408900138) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5704687637) (lf 9664225296) (lf 5704687637) (lf 5704687637)) (node (lf 11585104749883086422042) (lf 8855301933377975222302) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 134705007206549) (lf 765699907113009166) (lf 134705007206549) (lf 134705007206549)) (node (lf 111225344864161882050265136) (lf 107764756545592) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1368227) (lf 900827139132686376) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 122604942196748) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 8707718968091217477652) (lf 6241820749) (lf 6241820749)) (lf 9372081034555501134010))) (node (node (node (lf 4899020805) (lf 3424553) (lf 4899020805) (lf 4899020805)) (node (lf 1417261) (lf 8265042144118633463824) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 87970057420808) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 801730896981262372) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431687) (lf 3539297) (lf 113809185431687) (lf 113809185431687)) (node (lf 102816485367955) (lf 131953878499386) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395921) (lf 738667308461096972) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 129753781469226) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237127) (lf 13087604776) (lf 1237127) (lf 1237127)) (node (lf 9224227824150619963546) (lf 9297969755648862617644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777875) (lf 765699907515662356) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 13960183888) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229436549) (lf 900827140340645946) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505183301) (lf 116010423418930) (lf 55530505183301) (lf 55530505183301)) (node (lf 2089183) (lf 90170691354660) (lf 2089183) (lf 2089183)) (lf 1139548161054572732)))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 1080976073842098252) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893181639) (lf 1062972119015325738) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 11409817642) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 3440961) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884109) (lf 116558836432926) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 882780298319101960) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 1062952877159186468) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389073414974177288) (lf 3441009) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517816152213) (lf 123158993305676) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 855760899175481356) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735787) (lf 1062953972912341040) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960982613777399830) (lf 14227767363) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 8855337980866691924032) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843417) (lf 765693303735009300) (lf 1843417) (lf 1843417)) (node (lf 16443547861) (lf 130855843250256) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483134469) (lf 3293455) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 112159850332176) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877768) (lf 1540179) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 11946688562) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3375437) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 104465014505614) (lf 139649252048936) (lf 104465014505614) (lf 104465014505614)) (node (lf 100948774286038799349235726) (lf 104462731952136) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 12617826342) (lf 16846282987) (lf 16846282987))) (node (node (lf 936836693155233932) (lf 3506557) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 11946737814) (lf 138554572243056) (lf 11946737814) (lf 11946737814)) (node (lf 1728707) (lf 104463000387596) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 103366038847538) (lf 1974385) (lf 1974385))) (node (node (lf 123708011454609) (lf 878300893987373086) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325087) (lf 8855446073854818779212) (lf 12819325087) (lf 12819325087)) (node (lf 2056415) (lf 846774596413046804) (lf 2056415) (lf 2056415)) (lf 8523849851))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380184383522) (lf 7600833256674315042832) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769480) (lf 76974940848136) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 15839002732) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401540) (lf 3473749) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124835161333661736) (lf 113261777895476) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843434573) (lf 8707529812508821061644) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623227781164) (lf 1062942977796014122) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 98966046916740) (lf 878300893047848976) (lf 98966046916740) (lf 98966046916740)) (node (lf 105016045559963) (lf 8855355976573503766558) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003002018649834406036) (lf 90169483231246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 12751192120) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 29140078370853) (lf 900827139401121836) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953567420) (lf 14966423564) (lf 12953567420) (lf 12953567420)) (node (lf 15101305037) (lf 107762072190996) (lf 15101305037) (lf 15101305037)) (lf 1711436586065756252))) (node (node (node (lf 4899282953) (lf 3309867) (lf 4899282953) (lf 4899282953)) (node (lf 24741897609229) (lf 8265060158517142978576) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 1044923083607834632) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129453998121) (lf 1071946878650023972) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 133603213598867) (lf 112163071557696) (lf 133603213598867) (lf 133603213598867)) (node (lf 62127843385361) (lf 8781388846397831544844) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127393965) (lf 1044932977064558640) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1261056275651919880) (lf 13087637548) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115557187757) (lf 8855446056262632734764) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728711) (lf 855771900063236116) (lf 1728711) (lf 1728711)) (node (lf 68727329415253) (lf 16376103028) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8412526037914533249156) (lf 1135014320964337722) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 129757338665068) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 1062939682751217700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087)))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 1080980471888609364) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 14965735472) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 104464342564912) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674252) (lf 139648580960286) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629901) (lf 8560090965708674318344) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638012073) (lf 104464611000356) (lf 15638012073) (lf 15638012073))) (node (node (lf 79724190736521) (lf 3178869) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 116562057658446) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353737) (lf 9395634188) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058063) (lf 1044949469739221040) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88521357615247) (lf 16107044899) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575611) (lf 8265069192104676802624) (lf 12953575611) (lf 12953575611)) (node (lf 761883) (lf 8707628896098669903892) (lf 761883) (lf 761883)) (node (lf 139104664461493) (lf 130857453863016) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 3490065) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 131951059927056) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 1062972120357503038) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 134151156957240) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743115) (lf 3539277) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635749518) (lf 109962706092076) (lf 130854635749518) (lf 130854635749518)) (node (lf 131405666967755) (lf 127552476479496) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 129753513033766) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 6641602572536254922782) (lf 4362543157) (lf 4362543157)) (node (lf 64327135043605) (lf 8781587004781436207116) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 12617924658) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1008911880453079184) (lf 918841536971112478) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17114325151) (lf 9372026976508780085344) (lf 17114325151) (lf 17114325151)) (node (lf 2056395) (lf 97866467393556) (lf 2056395) (lf 2056395)) (lf 16980599027))) (node (node (node (lf 10134560903) (lf 3227941) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 7379562399781945344016) (lf 12550774955) (lf 12550774955)) (node (lf 5167996939) (lf 6272559592575707807752) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 91270471270436) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794823) (lf 3391835) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466419) (lf 138550545711156) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 87970325856268) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639757) (lf 12617859114) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 116560313360516) (lf 918841536031588368) (lf 116560313360516) (lf 116560313360516)) (node (lf 138001394393267) (lf 6862999535715749363752) (lf 138001394393267) (lf 138001394393267)) (node (lf 974937) (lf 104463134605326) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 1071984262045827128) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88255274414891845003001860) (lf 1135014320024813612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953551008) (lf 1062965520469164052) (lf 12953551008) (lf 12953551008)) (node (lf 16980353229) (lf 8781713109969049321492) (lf 16980353229) (lf 16980353229)) (lf 139105067245805))) (node (node (node (lf 92918464454789) (lf 3244337) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416805) (lf 8855364976076177129488) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 7010501413119470108680) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 846774597486788644) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600770206283894702214) (lf 3309929) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638579221) (lf 131954281152576) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858317001) (lf 765688905688498188) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368015970476) (lf 11945787440) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269787) (lf 12483584058) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 9298077846437966217268) (lf 139100906021037) (lf 139100906021037)) (node (lf 999917878626533526) (lf 1071944682177413140) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 13724936101522781798452) (lf 129755123646526) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1324114368224616482) (lf 954870336271843392) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 117111478853765) (lf 1004396186398179364) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709890896033) (lf 765703206855852070) (lf 123709890896033) (lf 123709890896033)) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 90119) (lf 1148555359906676926) (lf 90119) (lf 90119)) (node (lf 15503532199) (lf 918844288233209928) (lf 15503532199) (lf 15503532199)) (node (lf 8412634141899923931268) (lf 1004407181514620964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714698912) (lf 93469226237994) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7379454313395251101828) (lf 3309875) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 94568603549726) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 6567806576947399835656) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404841) (lf 103365099323428) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361898505) (lf 3309933) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 116561655005256) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178595529) (lf 7231889365801174908940) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 129749620293680) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671579275) (lf 13423370312) (lf 10671579275) (lf 10671579275)) (node (lf 864795044787683500) (lf 9298239976024551850036) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510288969) (lf 6567779561946705330196) (lf 6510288969) (lf 6510288969)) (node (lf 16443662549) (lf 130855037943876) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 86871082516496) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166948361) (lf 1826864) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 130852622024752) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 12819193999) (lf 109962437656616) (lf 12819193999) (lf 12819193999)) (node (lf 8707854107422429315212) (lf 855758700152291336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 127554355527716) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817679) (lf 3187075) (lf 114909770817679) (lf 114909770817679)) (node (lf 1098981675319574676) (lf 123159530176596) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8265082710607389065360) (lf 1098955282677432332) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773485263) (lf 1071984262045827120) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8191210140627843104918) (lf 16912769148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 8265060189303468556360) (lf 17114341567) (lf 17114341567)) (node (lf 1827037) (lf 882786895388868628) (lf 1827037) (lf 1827037)) (lf 16443580633))) (node (node (node (lf 10000375941) (lf 3424537) (lf 10000375941) (lf 10000375941)) (node (lf 127554691580068) (lf 8264852992934283558928) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595131529) (lf 16376389748) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 936856485370658884) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552868493) (lf 3490127) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191291231262545068174) (lf 720657313635139596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 882798990016774186) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 107214866432035) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 8855247890182446678046) (lf 34638576050203) (lf 34638576050203)) (node (lf 134704738771093) (lf 130851279847436) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722499121) (lf 9003074055346641010738) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 352291) (lf 1144021518340046878) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 1004392886252634124) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321749) (lf 1098959680723943444) (lf 6510321749) (lf 6510321749)) (lf 17114816699))) (node (node (node (lf 13356032135) (lf 3227943) (lf 13356032135) (lf 13356032135)) (node (lf 12550758539) (lf 7527172381168909221904) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 81372987424776) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 8707628904894762926116) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 3473761) (lf 9731956875) (lf 9731956875)) (node (lf 12550840499) (lf 113262180548666) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 6272631652368769122316) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 114360618450986) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237139) (lf 10940039198) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 7600977385056530694184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 974919) (lf 129751902421006) (lf 974919) (lf 974919)) (node (lf 132506990739664) (lf 16375513144) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 125905424130181) (lf 1135006073083625524) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 122606553661476) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 765702107344224292) (lf 778271) (lf 778271)) (lf 139104127525053)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 1892519) (lf 1135017070347386952) (lf 1892519) (lf 1892519)) (node (lf 5302198343) (lf 14161313828) (lf 5302198343) (lf 5302198343)) (node (lf 876647) (lf 1044928582776586282) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 109961766567966) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 74770549178376) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 1098968476816965668) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44533509398541) (lf 3342703) (lf 44533509398541) (lf 44533509398541)) (node (lf 103915996995749) (lf 139651399532616) (lf 103915996995749) (lf 103915996995749)) (node (lf 132505178595473) (lf 801717702841729036) (lf 132505178595473) (lf 132505178595473)) (node (lf 13503521126143666995278) (lf 129754989428784) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 837756402512576650) (lf 13826023502) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1135012671898681516) (lf 7527172407557188288576) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 14564368585) (lf 8707601874500905631764) (lf 14564368585) (lf 14564368585)) (node (lf 16980549861) (lf 127557308317776) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 102264245534736) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 129757338239032) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 855781796473192498) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3424585) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583335) (lf 123156577386536) (lf 16040583335) (lf 16040583335)) (node (lf 61028197556239) (lf 9127264264) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846266603) (lf 93469628776486) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817673) (lf 3416479) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819161239) (lf 131956428636256) (lf 12819161239) (lf 12819161239)) (node (lf 8855446076609772716176) (lf 12617613324) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718439) (lf 15838576688) (lf 17114718439) (lf 17114718439))) (node (node (lf 106113677910161) (lf 17047249022) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564859) (lf 8855446071655795523656) (lf 1564859) (lf 1564859)) (node (lf 1810587) (lf 1098959680723877908) (lf 1810587) (lf 1810587)) (lf 16376463576))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 7822176171160722800656) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 7010393326728413020168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 13959954512) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695639569) (lf 105565196386356) (lf 62125695639569) (lf 62125695639569)) (node (lf 1712209) (lf 666609714423037964) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 8707664936990316838954) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10182981059645083369476) (lf 13087408144) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124557991190806554) (lf 8265042151815214858270) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134704470204565) (lf 87970460073998) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 129754989428792) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1400995) (lf 918841537642201128) (lf 1400995) (lf 1400995)) (node (lf 175926222979120) (lf 1062972117002059788) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369941) (lf 104463537258516) (lf 8389369941) (lf 8389369941)) (lf 2072701))) (node (node (node (lf 2751602697) (lf 3162411) (lf 2751602697) (lf 2751602697)) (node (lf 26941055131685) (lf 8855337954478412857360) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 103364831543304) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 90163711967268) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 3162467) (lf 10671497359) (lf 10671497359)) (node (lf 133603213615283) (lf 138550948364346) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843418129) (lf 846766899294666764) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127590605) (lf 130853293113386) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825393685) (lf 11543085091) (lf 3825393685) (lf 3825393685)) (node (lf 9224218816401005428890) (lf 8265060173910305767468) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827033) (lf 87970862727188) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 15570796648) (lf 16846315699) (lf 16846315699))) (node (node (lf 6641602578041397330052) (lf 918841538850160698) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 14161281080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 855774099891798052) (lf 1826975) (lf 1826975)) (lf 1139548160517701820)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 1135019269370642508) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 14161362986) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 97867272699952) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 3473729) (lf 5033517067) (lf 5033517067)) (node (lf 846771849111306380) (lf 123155906297886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 1062924286098276360) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145161) (lf 12617809956) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035389090457605750796) (lf 3457393) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573477) (lf 131955086458956) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353741) (lf 882782497342357516) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 12751192112) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10551960982613777399822) (lf 14228676692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 7600977398250670227520) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777865) (lf 765693304271880212) (lf 1777865) (lf 1777865)) (node (lf 16443547829) (lf 134154378182736) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630618117) (lf 3375377) (lf 4630618117) (lf 4630618117)) (node (lf 89464347790445215167578120) (lf 113259361976336) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 99135754527527676485861384) (lf 1728700) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 12617777208) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270329483274) (lf 3391821) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 130854635782310) (lf 98967589650476) (lf 130854635782310) (lf 130854635782310)) (node (lf 100949364644900102929465358) (lf 7674728314962298044424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 107763280150566) (lf 16040943819) (lf 16040943819))) (node (node (lf 936836693155217544) (lf 3539325) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12752044182) (lf 139654083887216) (lf 12752044182) (lf 12752044182)) (node (lf 1990867) (lf 7674728317161321299980) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 1062947375842525234) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105563922088080) (lf 878304192522305566) (lf 105563922088080) (lf 105563922088080)) (node (lf 17114325179) (lf 9298167931624653324364) (lf 17114325179) (lf 17114325179)) (node (lf 1728715) (lf 7010564470111323176980) (lf 1728715) (lf 1728715)) (lf 8389615675))) (node (node (node (lf 2617319431) (lf 3522847) (lf 2617319431) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 8264916043329066860560) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443753096) (lf 8781289765007005958152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 15973220462) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3490133) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 116560312827956) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523155985) (lf 81373255860236) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091627) (lf 11408965674) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 116558232961156) (lf 878304191582781456) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001528627387) (lf 8265069173412979130398) (lf 138001528627387) (lf 138001528627387)) (node (lf 9002984002601856041108) (lf 93468018163726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 13153894456) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 24741763391493) (lf 918841537910636588) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115624304800) (lf 116009215361044) (lf 106115624304800) (lf 106115624304800)) (node (lf 16980386013) (lf 114359142055956) (lf 16980386013) (lf 16980386013)) (lf 1711436586065690716))) (node (node (node (lf 79791760605864921497911300) (lf 3326251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 8855355968876922372112) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 1062937482117349384) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 1098968476816900132) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892706443) (lf 3178857) (lf 13892706443) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 113262583201856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62128917192721) (lf 9002749775282748817420) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368016167116) (lf 1062947375842476080) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1261056277933637652) (lf 12080930868) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 139101174472891) (lf 8855274923874838855732) (lf 139101174472891) (lf 139101174472891)) (node (lf 1728663) (lf 882793497827508244) (lf 1728663) (lf 1728663)) (node (lf 68727329415221) (lf 107764890763326) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8412526040113556504708) (lf 1144021520219095098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 134155385176180) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 1071946882005975076) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 69827243663423)))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 1144030866671910996) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486430125394151096454) (lf 116011227922480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 107762877497392) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 94569274638376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132676) (lf 8707664918298619166728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 7674728330355460833316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 88520417992845) (lf 3195253) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702859460757) (lf 123159127523406) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085524113) (lf 8707664920497642422284) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194343) (lf 1062963868517138480) (lf 16175194343) (lf 16175194343))) (node (node (lf 105014166282395) (lf 16107462768) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691405471) (lf 8855365002464456196160) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007691) (lf 93468420816916) (lf 1007691) (lf 1007691)) (node (lf 139104664330421) (lf 134155988795496) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9463472261) (lf 3522833) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 138548129792016) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013061) (lf 14161526846) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 1310776) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787531) (lf 3359055) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605737) (lf 112161729380396) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967695) (lf 129751499767816) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 801734195516145706) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 7379508364282998194206) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632900) (lf 114358605185036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 8707718984583891894322) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1008911880453079184) (lf 954870333990141982) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17114325151) (lf 1004384089891045384) (lf 17114325151) (lf 17114325151)) (node (lf 1663131) (lf 103364025581588) (lf 1663131) (lf 1663131)) (lf 16980599019))) (node (node (node (lf 11208302727) (lf 3309861) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 7527136352371890192400) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 666607514862911496) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 765702099828031524) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961376916589078724614) (lf 3318163) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11289668610479358230546) (lf 139650057355316) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 62128917192783) (lf 855771899526365196) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 8707718980185845383210) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 7379562412976084877352) (lf 103916399583387) (lf 103916399583387)) (node (lf 729111) (lf 7674728318260832927758) (lf 729111) (lf 729111)) (node (lf 132507124990184) (lf 15570108472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 88255274414894044026257412) (lf 1144021519279570988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 1062972117538930708) (lf 1597507) (lf 1597507)) (node (lf 1135030266232471756) (lf 9003074038853966594068) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 139105067245757))) (node (node (node (lf 110510650499205) (lf 3309873) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416781) (lf 9298113855443775946768) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 8707601867903835865096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960348811304) (lf 7010564478907416199204) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 138551351017536) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709085573325) (lf 6567806579146423091212) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298226494919463764140) (lf 12616925232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080595987) (lf 12482797626) (lf 2080595987) (lf 2080595987)) (node (lf 106115557138605) (lf 7822347327737772490804) (lf 106115557138605) (lf 106115557138605)) (node (lf 1777753) (lf 1098966279941685268) (lf 1777753) (lf 1777753)) (node (lf 13724904574675183108148) (lf 8707800059272789360708) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10847144904496058220550) (lf 1008913531800387648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377247941) (lf 116009482977316) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 91270202916902) (lf 123709622460577) (lf 123709622460577)) (lf 14093884494345342271550))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 140203706269886) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 927851487487967304) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 1062965521542905892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976446263456) (lf 103365502828586) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 900812293645844612) (lf 3359035) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 103915460059277) (lf 98966650126366) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 765686707202113544) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257865) (lf 855774093315080228) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 3342701) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864357) (lf 123158724870216) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858284177) (lf 8707628891700623392780) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826438324303) (lf 130849266139184) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12550660251) (lf 13690830883) (lf 12550660251) (lf 12550660251)) (node (lf 1135012671898730676) (lf 8855301948771138011194) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 794713) (lf 738671706507608084) (lf 794713) (lf 794713)) (node (lf 16443662517) (lf 134153572876356) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1089541) (lf 3195149) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 92368640737296) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 1062965522482430002) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 134151156957232) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583339) (lf 112161460944936) (lf 16040583339) (lf 16040583339)) (node (lf 8707854109071898083468) (lf 882780298319167496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8255266859) (lf 9003074047650059616292) (lf 8255266859) (lf 8255266859))) (node (node (lf 88520417976457) (lf 3219847) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098977826827436180) (lf 131955623329876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8855378520966094717072) (lf 9395699724) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718443) (lf 15570108464) (lf 17114718443) (lf 17114718443))) (node (node (lf 8191210140627843104910) (lf 16912449603) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 8855355999663247949896) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 1044916484390125588) (lf 1810643) (lf 1810643)) (lf 16376463576))) (node (node (node (lf 11074117765) (lf 3473689) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 8855148803294062952464) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 5460866824533992112136) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 1062957274937262148) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3539279) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672337) (lf 138550008840236) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092566125297806) (lf 6051198665889813790732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 1062942977795948586) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5704425491) (lf 9663963152) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751532957909018) (lf 9297969747952281223198) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134705007206597) (lf 134149814779916) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129454063665) (lf 129754318340146) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 417827) (lf 878304193193394216) (lf 417827) (lf 417827)) (node (lf 175926223028280) (lf 1004396184787566604) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510321741) (lf 9932570644) (lf 6510321741) (lf 6510321741)) (lf 16846315707))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 7600959357463881646096) (lf 15772115115) (lf 15772115115)) (node (lf 8634004080183119200394) (lf 738678308946083848) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 9002776810074652622884) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 3490145) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 738667307924226060) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104396091597) (lf 127554758180906) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029098) (lf 8855355982071061905448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 581655) (lf 738678309751390228) (lf 581655) (lf 581655)) (node (lf 7852679219) (lf 12752224318) (lf 7852679219) (lf 7852679219))) (node (node (lf 99517413499013) (lf 1135014320561684532) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 122606956314666) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 90170691289124) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1144024269602144328) (lf 1384489) (lf 1384489)) (node (lf 4899528711) (lf 14966620196) (lf 4899528711) (lf 4899528711)) (node (lf 942183) (lf 1062942981286101034) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 112160789856286) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 103363220209672) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 11006312484) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44533509398537) (lf 3375473) (lf 44533509398537) (lf 44533509398537)) (node (lf 103915996995733) (lf 113263388508236) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556937) (lf 76969572433932) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541573198) (lf 1540144) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1302559) (lf 14227767331) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7600959383852160712768) (lf 1564735) (lf 1564735)) (node (lf 1777877) (lf 9002749779680795328532) (lf 1777877) (lf 1777877)) (node (lf 16980549845) (lf 8781713142954398154832) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 105562780467216) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754491495030974873608) (lf 1728568) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1876069) (lf 936846589766008882) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3457353) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040386703) (lf 131952670539816) (lf 16040386703) (lf 16040386703)) (node (lf 61028197523471) (lf 12617580552) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 11140464678) (lf 15906726091) (lf 15906726091))) (node (node (lf 720655664502898824) (lf 3441021) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12752142502) (lf 138553498501216) (lf 12752142502) (lf 12752142502)) (node (lf 696403) (lf 7231979437793722482700) (lf 696403) (lf 696403)) (node (lf 17114718415) (lf 15972810800) (lf 17114718415) (lf 17114718415))) (node (node (lf 123705863954577) (lf 878294296917508126) (lf 123705863954577) (lf 123705863954577)) (node (lf 12819325087) (lf 8265069198701746569292) (lf 12819325087) (lf 12819325087)) (node (lf 1827027) (lf 9932505108) (lf 1827027) (lf 1827027)) (lf 1900760))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 32438613270539) (lf 8855193839290336739344) (lf 32438613270539) (lf 32438613270539)) (node (lf 8560226109437932765320) (lf 7674476113383164837896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 15570567272) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401546) (lf 3391829) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 62126769446929) (lf 109963242962996) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523156041) (lf 7231790286609372577804) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623630434348) (lf 97867943788586) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117110136283283) (lf 878288798419763216) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559987) (lf 8855337962174994251806) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002018649834406084) (lf 936836692953399310) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 1540152) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1466531) (lf 1135014319756378152) (lf 1466531) (lf 1466531)) (node (lf 106115691421857) (lf 1098994316951322636) (lf 106115691421857) (lf 106115691421857)) (node (lf 8389369933) (lf 7674728321559367811092) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675347548))) (node (node (node (lf 4899086345) (lf 3195179) (lf 4899086345) (lf 4899086345)) (node (lf 26941055131661) (lf 9298059812248247402512) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 882793497022201864) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071984270166769830) (lf 103365099257892) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 113810124972175) (lf 3195235) (lf 113810124972175) (lf 113810124972175)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192777) (lf 7010501415318493364236) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 134151828045866) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825377289) (lf 11544059948) (lf 3825377289) (lf 3825377289)) (node (lf 9224227823600260169882) (lf 8265096202707324796972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777863) (lf 801728704534691860) (lf 1777863) (lf 1777863)) (node (lf 1126034063570387122) (lf 15839232108) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 8412526040113757855906) (lf 954870335869190202) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 14966587448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 936838893184614436) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 1144026468625399884) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512007) (lf 14966669354) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 10737877040) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 131951999451166) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 9127198728) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145129) (lf 8560145024297365651492) (lf 16175145129) (lf 16175145129))) (node (node (lf 10035389090457605750792) (lf 3482023) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322573461) (lf 138552156323916) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 1062926485121531916) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194347) (lf 1062957271447273520) (lf 16175194347) (lf 16175194347))) (node (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 8265060184905422045248) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 7231889370199221420052) (lf 761931) (lf 761931)) (node (lf 16443416757) (lf 8781713156148537688168) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 2483200005) (lf 3440913) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826474012186542088) (lf 116557896908816) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 114912455614661) (lf 1540191) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 104464342564920) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270128132100) (lf 3457357) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130853293572238) (lf 102266124582956) (lf 130853293572238) (lf 130853293572238)) (node (lf 100949364644900102929432590) (lf 107761266884616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 114360350015526) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3359103) (lf 3422724115) (lf 3422724115)) (node (lf 104465551376534) (lf 139654889193596) (lf 104465551376534) (lf 104465551376534)) (node (lf 1728659) (lf 8707745985290935238668) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 1098976173398360114) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 123156108132496) (lf 878307491057238046) (lf 123156108132496) (lf 123156108132496)) (node (lf 1564831) (lf 8855446074954330406990) (lf 1564831) (lf 1564831)) (node (lf 2056403) (lf 8707664924895688933396) (lf 2056403) (lf 2056403)) (lf 8523833403))) (node (node (node (lf 2617368583) (lf 3178789) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 8855247882485865283600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663051) (lf 78074452492296) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 16375873652) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3539285) (lf 43432789811215) (lf 43432789811215)) (node (lf 11216124835161333661712) (lf 123157382692916) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750412361) (lf 738678309214519308) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 936852087995236394) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 116560313360530) (lf 878307490117713936) (lf 116560313360530) (lf 116560313360530)) (node (lf 103916399648939) (lf 8855446048566051340318) (lf 103916399648939) (lf 103916399648939)) (node (lf 9003002017000365523092) (lf 9529851918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 13959299128) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88253503491431971867082756) (lf 1080958479508570156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304800) (lf 1004410478975811604) (lf 106115624304800) (lf 106115624304800)) (node (lf 14832804045) (lf 8707908119275567382548) (lf 14832804045) (lf 14832804045)) (lf 14020088513050675347548))) (node (node (node (lf 92918464454791) (lf 3178801) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 9298077826646756917264) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 10738532360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040680) (lf 11006246948) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480967) (lf 3211625) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 90169349013516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298240007368016167084) (lf 1071954575231434800) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1261056277933637640) (lf 13087703092) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 103916399665325) (lf 9297996781644673400884) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826967) (lf 936836693356052500) (lf 1826967) (lf 1826967)) (node (lf 68727329300533) (lf 8707800055974254477374) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1368103) (lf 900827140743299136) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 1728672) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 1098968479770247204) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544902529118)))) (node (node (node (node (lf 1597579) (lf 3227913) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 122608297689136) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 114359947362352) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 12819194023) (lf 98967321215016) (lf 12819194023) (lf 12819194023)) (node (lf 8117504253868195217548) (lf 8781451894593591590920) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 8707745998485074772004) (lf 1925227) (lf 1925227))) (node (node (lf 114908697059469) (lf 3277173) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 131955220676686) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178546321) (lf 97865930522636) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203907735759) (lf 1071971067906097200) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521357582479) (lf 16107044931) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117051) (lf 8855446067257749012544) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 801722100888240148) (lf 614427) (lf 614427)) (node (lf 9298262528114529304756) (lf 130857722298476) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 139647641436176) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 950373883738456132) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 1540256) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3408207) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055115281) (lf 113261241024556) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405532717199) (lf 130851011411976) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 93462246850602) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 7527082316872943042590) (lf 4362543145) (lf 4362543145)) (node (lf 102762089264516544363790356) (lf 127552744914956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 8707908135768241799218) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 123158188531856) (lf 1080971123556745246) (lf 123158188531856) (lf 123158188531856)) (node (lf 1581121) (lf 1004400582565707784) (lf 1581121) (lf 1581121)) (node (lf 2056347) (lf 855765297222058004) (lf 2056347) (lf 2056347)) (lf 16980598971))) (node (node (node (lf 13355786375) (lf 3326245) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 7600923328666862616592) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 666607515399782408) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 6567806592340562624548) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961593089371192508422) (lf 3375457) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11289920815357093109794) (lf 105565599039546) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 53331750412305) (lf 882793497290637324) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 7674728333653995716650) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 253975) (lf 1080971122617221136) (lf 253975) (lf 253975)) (node (lf 138001394393259) (lf 8855301938875533361192) (lf 138001394393259) (lf 138001394393259)) (node (lf 680007) (lf 8707800029585975410702) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 1071986461069115448) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99517413531813) (lf 878307492533633076) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 14161182740) (lf 565315) (lf 565315)) (node (lf 794719) (lf 129752305074196) (lf 794719) (lf 794719)) (lf 139105067180221))) (node (node (node (lf 110512261177481) (lf 3326257) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 8855446040869469945872) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 90169080578056) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282160193960214593576) (lf 8707664933691781955620) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9346855575561) (lf 3178861) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 139650862661696) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 765688906225369100) (lf 132505178595533) (lf 132505178595533)) (node (lf 9298240007367613317292) (lf 104457765847088) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080595979) (lf 13087752250) (lf 2080595979) (lf 2080595979)) (node (lf 139101174472885) (lf 9298086853637220974644) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510288981) (lf 10738630676) (lf 6510288981) (lf 6510288981)) (node (lf 112434676543674628493180980) (lf 114362363281476) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10847144904496058220550) (lf 1080971125838446656) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747289221) (lf 122606552743972) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764496) (lf 11141382182) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 115457101795695841518534718))))))
set_option maxRecDepth 524288 in
private def p37767 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c837511382be42b2888c5eb077a1c84403408b82ce105c2bd408981120024045510f8bd60ef4401510d8baa1faa846c68b2119442e42589392213223c1e4503d8cc6191481e510787723d9a882c55d0be9440e33887aea2031e143c990ff8e4e1cb431650fd8772200a87dc7870f2a18b287cc721100143de3d887d2a1db17ac3c1878d0f7243b287ac7af0c8e1e7a879c2e506c943c63da87d2a1df0b941b450ed900243ae38987190c5943a646f89391096439e0af8192a1c3178c87050e59272237a84bc5e3212d438e0b481a4a1c317d446f8939212f212c49b9096a13b178c84e50bb8bce42ea1eac3a307a9210e19d8842a137160c297909aa1bf3ec486ec3c7119f239c4748896908714bc2c1815f029605d44208843127224b442588cf0326166c2a050c98b8a432286dc5950d2a1eba86cc39b07a9435e46f90d5927224da869c6950ec943462ed86e70fd9433e1d790cd82d2432e1728330a193052c84f50c3875e17b486150c791be3ec2862c2670c59430e0b48fb2a1831a543b150bf87420cc285ec5870be942ee2c785d10c0542e63fc90b7926e24e444783c6a16b0e542f2909d8b9241fc84e892b0ab624b447085f4a123179c84850b3876e0cc2858c41308a542be496892aa15b17941c88181032542ae46a88e912661f4a854c435214f233c852c92d1155428e3e990a1918a3ec2468c92311a1427e297857f0a823f4c7d8509d8bc61ecc83f87f9125624b449d509b8a8205d484cc8cf125a210a84bc1930ad21fe284ac7c50762200a849c7c50bd60e7c40150918b26421a847c7d30bea2316462892aa11b17ac340862d0f861c4c400508b8a621e4c35a862ca1131e0c3c6862c90a723a442950878baa180a842c3c72107212c840c939111d41fe3d987d28dff179c37f507d8f2e41ee2c787aaa0f306140d241d98076076283bc5d707e61542430c07510c2249440d466d8cda15ea83ac6230c4e050417a5073808a0342838c09b019141be32286f8a0db073404d828704d141ae2bc8330a0b30a4c82c50698d62026c1458268a0cf1f8432686fc81a7028c2e040cf819e002c06950658b2a15ea18bc1cf062d418e3529060862f04f418b8ff4a0c3024c12a505f8ba2154a82ec5950d361eb282dc3df08ea0fc282cc04501a240bc1c650578b823ea424380d0a0ab400442b48a591ba2292829c48909361702828c7e10719413e09e904d808a054a825c6a30da1412620b8024a08f0f7c29d83eea08b023c08080aea08707041368250a08316342bd503f8c8e1a7281ec7530d393f560268fd491f3248447c503b831606240124827924e209a81cc5db0fd540de438881103f907ee0e1866103f540d61008248901b203400350338ca21bda818c921120540be3f287df1f51220648e892711ed10261f08499081121261ef863f0a760fc224ac1c900960c640fa4485892a12142e04819924a22023f8c177103221223f4c7e90b561fc2816c3e1081140ae331869c8eff0f7c1f8877f1fd7228c48fc90b123d22767f58900901704dc3b381c7113a202c44082e0a0530724023828d03d9409e351886d838a21b2812c8271fd7249c43c486d812211d4436490783923faa436c6cd11fe202c4368254902b20544835023924a2182810c09108ea3fa412b501f8392013c32b81f2a03b18e41ef803508ea0fc43bc86d090cb23fc366481190222192479c611102a23ca260c3e300c61304334841ca0371a8c12950198dea405e35686af0b8140560258152a02721844928876a02305ac19a500f812209bc128500d90c621be493886e85bb04dc16e500ba0022092804c3e1009e195c202500787c2013c32b8406a00b163c2aa5003838607ea800c92510d93ffe35886f89107249c44144a78ae20cd2250c4a70b5212827fec6d1016e3fee482882b91ba20aa7fcc8291fef24844504ff58ed60bd27f9c1c9009e195c0f84ff19206216e490885a9fdf1aec05282689fdb04f43b5835705e93fae32a876b05ea00340fa4fe98d9a29ee436892511fd1bfe2e8858b0c011bee37d86150dfd07f60e2805703f929c649c884a94cf299c7f48a7109ca133c53d4a679fd629c453684d314cd3fae7f58ba709aa2eaa7f5c4ed09c22e8a7f4c4f309ce136c5d84a7194e229d426c8a6488ab015422a4fe7814a1702457c917115d3f962f385910a3a18027f1c5e70a62162c2bd4fe18bce164c3014fdf8bce13f422e84c4888717a47e44439888610e42bd4fdd8d6a1cc27edc36d1fb31f243e3862c9faf1bbc0d581850049115632f81fe889f11542b7844e9fab0f842a6865308111ad635a86b30b813f4e470867f925a233a33ec67f0c1219f27e8c185014d231649688e088f3116423c4817902e23122b1c5690ac61fe27e7c5e90826117427d84c49f9b1efc12d837b06d53f2e2f385031f93104c2644fc78826179c28184c49f8b1f144024fc38bce143c2e985fe9f83117424e48098bd61f1440482a906d53efe3e2876d05e93ef60bb884b127221027ddc7f91f73214c474893e9f6f1aec2e0436786ba028c134436586ce16fc1b24fb58cba1a9438646ef82c6060c0d546db8db61bb431646dd8dba1bbc3164fb3830e06927d8c5df0afe17142fa4faf8bbe13d42c385f89f5b171c2ef84eb1f57161c2f84fa9813202742e04fa7838207627d2c0450195) (ReplayFast.packedGroup 6 0x178425b44b18bc212c225ac5e10969076e0e081da83af07040eb483b91d220ea458c8e91161001e4908006903f248440f48d9924e2362406c927101923c6493891c913f249c44f4859924e2162477c927120122de48b88b69073245c41c486b924621aa407c92d101d22d649688b48b4724e42d148879272221a446c88d1219237644688fc914f223445348cb91ba232a419c8dd1065208646e8820907f242c41f4611924a1842476c925121120be492882e8c2323b430848db91e2184246cc8ef0c21168e46c85a2901f236c2d14007901e001a8bcc7b7030245e290ac65f03ff070c0ff45f18bbe17c20c9c5e50325484e2c385f38bbe17ca88fc58d0bae447a3fec5e30ff944de2f39136a37f14148df50798bda41e2424c0391091418e0e290629feb073c7fa4907862a241a7e2c5eb1f893efe0e78fbe83eb07240fa41f3839207ca200c3e10801101e1f084068edf14d43b74367839a0d9a0a1c537028507be0e481ee83e307240f841ed839207b2302c5e70c09180e2f386028c03179c30045ff8bce17fa2abc5310aad154629885508aab14c42aa446787ca119a201c3e1080510161f08404898b17a426246078bce181a20ec3e3083909a60e68268898f17a426344c38bd2130a264c5e90991132e2f484ca900317ac40048058bd6201217ac1cf05e906a62f681a8834717b40d141a58bda06920d3c5ed034d201e2f58806a3bf16448ef5173875e45ca908c3a522b941a60e690689fdf07347f74fc38b223f0a377c5ed0ddd483e0788fdea41b19c43d4520b8f861f0438c908d21f61ea20d5c5ed03554826174862ca40f10542bd520589d2480e3618f90a40306442cf84b2a3ff104c2838452a3fb1bec8fdc6c31ca547e6361845908ed3eae2c385df02ee44cc7d551f78fe223aa8fac59523e71a543d351f1807a02028f7c12d011147b61dd90e2a3d7144c22651e98f321e2487551e78bd2104c2bd51e58ce610ca8f1c3af23c305a419851df8bce174c2878600a34b179c2ca851b0c0d40c63d991d30fa522863669031114122b63a791a51159477649988b991d222e28edc89b126545262f39148a14b103423c842d214a22d28ecc64b0d39475e33887aca11f177c84751d58f561ebc3c3908ca3a71dc43d545f58bbe17d2495c92d12561f4a3a5c7a70fce19c435f874aa1cf179487351d189ae469a8a1c1c92285473e1658f0ea39b21140bb50878bce421a8e5c7bd0f7618b28e4c5010939471e49188aca38b42243d351c38ab642e28e0c5d522c546fe3918fc8a36b17ac39091b4a37b1ee487cc5eb21f143868708fbb8aba156c7dd51bb8f7243f62f590fca37317ac38f8800a24b17b42098507224946ce2f691b2a36f1ee488751b5877a20128d9c3bd034946c645e88a89f9317b47e451af818600927e4c0f91f9114fe297853e8a9f153c88f83f90df146b68c983cca357179c30185ff235314840da51a7881a10ca8d2c9231225154e2c78552a347072419146658cca15ea8cec323233a0c92409c00711ba204a85ec5e5217946860af8174a12b17ac84a519f8a5e05142a0519d809607c2423c8af108d23560788fc6913723a446a483d913620f28cdc171108a20da8ccc839122e22541e648bd927222f28cbc7bf06f21e443f551958d6a198c39850ef8f7e0de487741799f5200f4064417182f215740b8519382ea464642288928aa714c42a9511f8a62447a83bc53120ed245648b8914a31f15c43d5518d8bb61b9c3f3518b8d021e9a8c4c57b0f4e1a5420e51878bb61f9a8c2c7bf0762200e2f588029f670ebc0b48fb2a30706e471f51818f221eaa2a9c78f0aa53ece0c385ed1f6644140d548e791ce23a444b83cca2ff141422150818bca42028bec39102be0f1c84190aca2f742bc44848098762061c4049172a2f30e5c7ddc5e31f7542e62f190b8a2ef0a8c197517582a2053c01251738bda05a40c381aaa2e311742e0516f8f1218b286bc5df0b921ecc86b516d82be426a7ddcfbb032545762f5915ca2d716ac2d68368926f24dc1e450e38b5a169487151698762432a8b3c7b5215522264968888a2cb14bc1f4853ca2c7179c28d85910bfd226644d8898a2c324f4461c9171185457e3738519094545763dc8802a2b71e742ec87eaa2b30b3c1e650d78ff2435c2fa51519fb245428abc30902e517c62c284ef0be145560778fcea2a714d42e05151875a0da41b582f12189453e333869ca29b01bc65c514b8a1a13228a4c5d30a2a17fa36ac68b0daa18b28a3c56702e5451603781728dab1b543de87e6a287192c0f751418b0a13c42f945538bb2154a89fc0f11f9d44f616d8330a20b03b40df484b911e225c49c88e91096239c8828192a1d3164c82fc53120bd42f687490bc90ab226c42a513b85ca44e61d68330a26f174c28b8600a26b164c3d5513391c621164918844a12f24e484b5131925a24ac3ea5085911e225c49c88e91096239c0c9859b0be942068428192926f420449b43c5911e0f12897c5eb075606942df8802a1cb4394425512d8f861f04316512b808a054c894c01b01a1449e29a87c10edd40162989004a24b03bc26251238a62175c2a951218a62154a88fc3f30a9d4476280845d093d17de2e485df111e237c49483c90bee1d143ea511b8c8a1bda88cc4570949445e298854ea22b23a4473506f8d56)) (q (ReplayFast.packedGroup 6 0x19ac99490fb0f5219c43498a9d00e6451c3e9534d8ef243c29a0c6710e9d48369069146a3af0ea4397880682932b1c5608b6f1f62238433f92bd156a23ac41e88e3108a471c46f8a7121ee2aec27785c512e225b44b9896f15724d24564934b263a2a1403783a302d2475c19a85410a7a05240a383e9000e4d029a5c97312de4b2455b839906e20b941b2832f06620994133820d0416059401290fb064a012c19153498f560e943d78803100e1e549a3c66322594d161008207065e0bbc012534384160092996c803100e1eac3d787c30f82198c323862c800f01bc33982cd265a10cc08b80070231475e3b891d6a1ef165487b51d38ae20e6486550f7958643dc5b78ac10b8a3ec4470867f23a615040a59181156943be0c390eea683080454e533f83020e5c3db90e0a67b011c0fa533b8402091299cc64d266f1aac31653358752200a87bcac121ee2b1a999c39907a54cc60b481ab055e0cd2997cff907d94cb6166806d022e046404780b6a5af035c96b84b4a657035c089532581ae064287bcac315723ec447090af0b9a1eac3b8932515920e9487b8802a64b1ecc9925329874a4c9e8968802a64b42bc2e687d2a593060496453238d862af2990c3a107a54c7e3829232a63b28a40d68a84a637088c7854b6f8b06161c5b7531991c22ad433f92bca48301b49205317914e217a98acf190a7636ba989c64f08094c4620e857aa61f24a43e7527981ae49e2986c7b50b454c2e3298400a61344542fa53078dce1b842025305812e0322981c41309854c0634d87aea5ff11642d152fd8dce14643b244038092100a97dc5bd09454be63298406a5ef035c0ca52f5881a48ca92fc5c50afe138c1f4925ea5e703ac01252f1835603de07980f700494bbe06a92ed89fe117493352ad881a4ab2975c7bf06f21fba974c6970f5d3f0627f8fc090cb184443252e78f6624aa972c72312194b8e178876ea5c31a4c31652df8cae40b296ec8c311c94b6e2689232a5b31c1425b84b50ace4b5e2cf8190a5ab104c29452d3a1aa22f43d987050fee159425b52d18e5a1c9c84452cf8d561be2966c05d048942a61f485cb215214fa965c7010fed4b261cb90e6a3af475c8a352c780921012962c72309854b0e47191c708694b0634b87a89183103406b92c1118149069208540a583471c21952bf8296490495e5147886a10cc29d9146a57b17340a587790a814aee3c79116a57310b48e388c0a56f05a41dd8330a56b16ec252466f841219ba959c04301054ac61dd8804a55f016404152ad81ae24b2955c083255300540a952a7877a4a963e28802a547200c400838f0e02065c25a92a1918621428cfc771233d48762a081730ee2159c90e529f8f661fda94ec049080d4a6e02280c8a13342640b8529988be18b294bc3b720214a56174876ea52716743fb52918b421fe2947c4630e2a130a946c6a10c6219e436688ef11ed4a2e0c381aaa513006c0a95287886a429e853853c828705940a148c1909e230449652858b1e154c3c78145222e05cc1f3856708594a0e01e80cd2503004c041527f8d6a12fc233527d8826131293dd18b23961faa93cc40d0965236633b88d911ed49de0218402a4eb193437b527388be1702938c09701a149be2ea926aa01f05ac807526d8b2644da935c5930bfd49a607884c6a4cf1c8c26352658f661f3a931c7df0b8147fe03f85950d3647fa930c3e90a7e11dc45b88d2a4bf14fc33f88e10be5205e2588749102e246292ec1630049496e3d987f8a4b31a5c3d6525781da04ba92ac6c30e99494e2c385f8a4a30fa46ba524f8b26181a0a1c2e7028549363298404a497117426152498b3e12ca7e9c5f31fa6150246dc85b1f4d204e40988daa48f192420252458b1a4482921c3410711490684c8172a47f1c0491ec201057540461008334840f081c808523b8136034291bd23702ed48e6027865703e948de42288e30bf148d63dc8800a4671164258523185ca0cba917d11722420544202522d88ee16743ea522b809a1012914c58f0f59489e0769172a44b117426252238d7e128a910d0990a7d487e100832ea43b4834219521b8902170290cc5d30bfd485e38284b0881f1a6c2274007811e103c00352018c9210028a5c38f22b9001e0038828a283217441580b8a147104c225501b8b1e406a84fc7710f9d422e043803f00861552842c03f00861542830c16b00be15ea82dc3fd222d409e0ae857aa04319343d3501b8ba217fa807c16500493fb60b489209faf134c3618477096222f445946d58d021b5249cc785211524b62f092008a9f14c42a749278c764082492c5c92145248e2ef90849097177c425477f8c7e1dfa405c2fd101524862f68fd6923b171484f48438bca210a48bc277204d24362f4914a9217177c8a041d98c860762045c5ed011524260e19060920318ec82d42dd861e3fb20e3c1c705b9115610f845491fb071480748e9838a406a0cac5e5032907e60e181f88bf3177c2fc42e1838e0b8216fc1c705bd0b8e0e382e284ab071412a4251838a094212bc1c504ad094e0e2825284b3071412c43ed87be0fb21f7c3df07dd0fc61ef83f083bb07040ee44b38bc212ca2a0c52f0a8114f6297853c8ff3178c3fc41998bca06620c8c5e50321065e2f281968ff7178c3fd47f78bc61fda3ffc5e30ffd12e62f084b8896f) (q (ReplayFast.packedGroup 6 0x17e29fcc5590ace17cc8728192a7ef05a41d181ad03514fd626e870527e21fdc2ad85650be64fce96e84b0a7e324f449f88c3222a12c42ac85f2a7df43742fa4e6f9a2239bc13f8f0ca7db010c324844508094fae3588651050a1be29f4c283008e03429f3c28527954f962ec85db20594f8e32786530fd14f867878e9504f234b2748c03f010d34a674882731a514f7e00f801101a14f760c685c0a7b719440f84fd38afe3f4a9ecc3431db54d462bf9350a7af13f42ff53d58caa07ba9e9ca2d015a2b8a9e8c04703d94f3e35b906ca79b3ea494d4ea79df63c2c17e82fb05f23cc46d793751ced399e7338ea704e239d267accf51d4e09f473a4f379cee33dc13e8ea89d030be46fc4e5f9df63a0c13d8f469b6336c472f8ef504da39fa72fc27104ea39aa6dcc01b02b136c67668ebd04f6397a6c2cdb11b723a041848d849b730c1c1828db89b633cdc6d8830b1cf14f2e32881eea79301140ac4799a6fa3e9a370c5d90dc21e643f353c7896a4f162cb85f2a787171c2f953c18b8e13a42f953bf80924ef604b80caa7771d9425e875c96f7012c2ab4b6b8096013c2a84b6996d61b143618b6896d72dec3638b6aa6d74dac47053b98b3a12c29d9d117276644829dbc187036d4ed68909117027a4ece026815286d716ac2d6836aa763119401253af8992131c2bc93ad8b7a06aa83bc58d20ed4eae3578466a753163422953a7808a01242a853a581ca03a4012407780f601dc0125363808e4d8a9d1c5870be94e8633c88dd10bd069e0c381a681d7106c07584c4a73f09ec731537980fe4de29cec77912394e6e98b83eca733096c14d53978bb61bcc3f6539584f209fc6d453938cf201d49c8c82111f54e3e25e8528a71b00f4065538b88b212d284dc14b21354e2612d8364a4bb1efc1b4416782ce497290bc4e508b2103490b538781da069a897d3870c0615c489753878b564e161d58802a707164428e8606a6bf0dcc9af53818d861ed43ea52ad8c461be20ccd2ad03314dfe1d48806a137173484d48178d86116440b50aba15615029bbd3771a3209cc764537d90b620a28b3c5830b9a1de48b392bca6f71b243ea53798d32147c227537784da09e4684537580964dce32a81f4a2db17148b653718b3217d29b6d36d09894dbe2e28540a1531394854536d8562130a9b5c8b508f94da60e2826d03b14d9e79d83011d294d9637386e901994d8e328829103e914fe1f4853ea3b7476c83f5361812609429afc39b26bb096c1b5535b84c618b29acc5910c0521be4378878a6af13d490950f7a1ee112a9aac8150d9929ee3668a7b04a93f063738fc0a6a70e641b882e522d54d46872823882b7176c373849c82af056c0068156a69f165434a844aa417200c9058806a47f035491f534ba15e21329a4c2f105ca1e7a95cc00b010549862c09260a43b03e426551d387460dc48b982e5065e0a841b2414787320dc40a350338d6240ca0a3d1d305ca1eb419783250646012c325823d03e1001e55c8007028e06cc0d88a29150a2b14560815f0b0648748e08abb00de4ae298ec50926331c8c3b152b9a3822aec2ea859324d645242668509157a2afc1f480d7081a4ae290ed21d14514ab695084b6a43b2b1c2e685830b26452455e90db0f561ebc55d87710ce201bc1f484e7250d177e2d485fe828f001c55c81470bbe2b125b7c3a32539177e5618ac10b8a2dbc86d8abb0bbe4c7454284f100de242c1d188e111c619fc8e38845253a2ad40a5921ca53b0dfc1e945dfa4222b245608ac302922adc3db90db1576177c2e2852f16de063c0c092c9036e2134538880f11be115c11c84cd09c62af42ed86e725fa1274251868b2539490627f8760a41b05cc0bb82fb068d43de021902ca1eb0f942e0414796de001c55c8ac515822b0c563814715922b0c7d888e10cfe4af455a88e3108a471c85788df14e2171486d8abb26964c7454284f100de0e8c0b4833107a60c44906907ea11b0e641b883d2828f2b141d288070e3e2afc4b9896f10061f048758ac71582051c8468abb0f52135c3ca93190471275e3908806873f0e7c4b8c7211f8901c6038811692db23ac41e8116828f0e9440187c10b2a436c4eb89d9028d08e62e285f2846b1c7c26140079572001c56082350baa160c0d88a8502be06cc514859324d613348c087ab0f5e2ad43b88671029608e455d806f215205cc55e884109fa29c445e92ad157d08e62c18fc30d362af454e85cb248108d655c8007158206c454281b314522b1c2e685930f561ebc3b88671047208d455d42398b06057c279806f250e0fa455e85d30bfe13f44608abe846b2b1c399869b1f862a7437d8abd00da13b43618f91088e32f2003cac31572001c87b8b6f15822aec2e284ef0be6237c471886b238e211455d8ac116de1ccc11a80fd00de06dc1d18169066a07dc100820d153a022433982cd047232ec8a3833d0d3a33043cd8ab4886b0e8c1ba83d2846b29c49088ac9263a4b2455b814986ea4cca003c0071585051e9a490f50f55001e87b81490ae22dbc55c896f15822b1c55d897312da25c42e28fb109de237c47088e311d629c433f90af10d6471c422883d257a2ad48e98ab70f6a4d3c56492c9263a2a1403783a3066a07dc1008a9d0ce60b3411a8435228e046401983e90a82051c003534f874a200c40383350f86) (ReplayFast.packedGroup 6 0x114496a844e88cb104c232552f87d23dfaa96c4c70996104c296552b841a44b2a94c4e314d9153e2c6854eaa4f527c3fc55258b8e4e8aa91c571294d54860af9178aa3f45ec1e4551d8b22140c858551b88b2035c0c892a10965546616582c51539545e16183ccaa2b0e5484085a12171544e36187d0aa230eb491848b991722462a87c20103be542c223933aaa1b0804807825d0565542e0ef8242aa1309a430a81f4aa0f0f8c299857aaa0b1b1c3a6550381d2134458155018176030401240e9899e138c58e406781d2082c03354ff9eaa3d8c23a8d269ccf399ca7ed4fd04f609b477454fd9e5609d47644d199a3214ec6654ec59d8a09f41378ee09d8b3c5c13b8ec4a9f74f2c0f786550fcd331e6698cc704f6332aa7cc1cf03960ccaa7bc53505ea0ccaa7ac53b1ee553ce7b28dc70a763d52033c41700cd53c6229844d0c9240b2a77c059007a021253cc4ed09d2134c53c54ed8a5e172c40754eb9322265401250a7a14e10aa360c4e50d820fac23b54e98e464c0a986c181261927064e089c30049069e1d981a6a4fb03c4283927ca9cf16442818600a9cb05a41db81a8a9c71c14269874ca9c3142c300856f0ae213142de81a28a7f172c29f54df8c42072c0e686270e620ad27f8c27f1fe1506e10d941aa7a74f4c55b509b8ef2426a9c0c5cf27014afe2c192bea153160485449258ef22492a6ec26f28292eae5d18baaa81b1374a0654db807e0202a6cc37d07a53f4e2e28fd2a857088ca1554a586fe28629f4c65329494f5e2e993d6a57b026c9f451b382d246ca877c3af21dd07662c192bc838307040ec4901806a240216ec1cf05b952a62c594a8a25f06c48975375863e4dd2a6bc7bf06f2456aa6ac2ed224d532e16d834b049a0a6c1868298a7731c149dc87faa1c31ecc1ca90e0a7630d1c445888910a624eca65441b8992131c20d93b0a08314c4820527f89ae103425840a18b82028493f4fd788b2173c7eb54d3830e17b43df85db0b81504e22c9412a9a31edc9fa4f4d9e9a348423a8f4a94331e443f449db8b0e160c50c49d993b2276c50a86c71441533e0e98f36a1571de485549d9a99e1b0c36489d8a99f284c36289d4a99b162c2e891169f170f941f1850b01e213127c4c5930ba6180a3e5c7cb0b8137167c48f1b0e723e2a6c7cd851b8a0be46c74ed78b7e1fb2694cd291dad532e0c094c9872e531e3fc94c58ad2064aa61c697049153060368faaa97f14640ad436186c21702a5ec2f9297752e4769827b1d7d52e613682751e0952de3df85c0a5ef0e5c97b4a1189fe056a503c4cd269e056c502ca0509a2138c5034a059422135c502415b87c20f940ad54b59a1e348c1388cfea69f0f841f1934ea967163c2a854b1829626529a8d351032552be0b48334943b285c50783e9143952b61bb81df064511960738465098949562769254a957141485154a98ba21542a53c201075a0cd2a52c54d080d4b8634492e08d67198c359862ca947164c99647d9858e52823e8c7d10b321f62a50c6c50e99527e2cc85a121791026024864f08111c7638e87170c5952761008332a937073c0e6836ca027015c809445583861152a4cc05d0101525e09480c8a92b073413486250049524e00780d0a7b7171c99f4be9808e4f6a5f3cbe517d209b45f34c138c96011c0f84bf3981e305c1368c24979b2f945f9827b17d12f1e6098bc704ea2f32609c27304fe304a5fdcbc517f609dc6045491888e021aa47cc1b04fa30b2a31d46310e152363528252a917207c4385489984a2f4c1378c16a90f060487354858c965212a1dd43b17f152161209483808207c2a1dc3bf28755206410885ca8ff20bc06f547d861e0cc2a13c26f284d51ee159866b0e6151e622c87b327e94df6223808483bb4df40ee547780ba016415b534384ba4d0aa3ac8572002418a48bc63b122d51ce3518254a8e31a84366546f80a601d2a36c059010151ae1008242a8d3172499f537da6fa02ba16fc85710320b7aa33c82b015d519643d94639022400aa30c055288d517e0dd8bf8a8bb21e416a545b81260952a2cd0232005515e3528254a8ab1cf4a29c65d0cf1514602b9446a89f015c0fc544d80ae07faa25c857204607e2a24c6630bd217ac35587530e61511e33081fea88b024ca1054438dbe18b2a20c057242950fe3d787ab0d0243eaa1ec15f032108e62bf8238a877179c2f681b8a87301d440f887aa86f07fc33c943591ba21a2a19c093283f507c16854318066075aa17c595010d50b601a83ed1ff202c2a15c26d285300b47d34ff18c7a50947f886cca74319749d05427812250829d0c637274250960198fa6a847110480454218d4a0b54a0fc86f04a9506e02b941aa83b0b5481280b2a837197c809c2d5202607faa0cc6090c1a1b32a0bc075114e208aa0ac09104a94e1e1d39386a827103426b84b2a70f06b49c353bd81f245ca5d8c03d02364ef25d5cbab174e135c5d85411860a0bec735540fa81e0c1417d8e7ea81f3a2c17f8f34974713a45d1540d89a613645d24ba389ba13bc5d14bab89a2138c5d5540b8d561bd2a04c1230a59501e6bf8df9060a38f2a02cdd51d460c147ab4e9180b63a4295dc58f0bb24aeaa01c71b0832130aa00c5d708ba13fc37183fd09394ffe22286490086101a9fec5950f594cae26a932aa043191481053fb8b0a)))) (q (q (ReplayFast.packedGroup 6 0x5a36326879e87fb4dcc1fe81f4ad171ecc3ea5157a2ae05dab44c77120fd5a1e397966ca7731ff42b293b8ad0b4454aef56818d2e40d2b1cc265014d2e4e420884514e2238cb404b8f971e58e45c94b8f89de2e3ab41d11510a65a069d1859b21cd59fe34b95230f5959f62c79122a49322f453880d7032e06542b39248acf7057c0cb56798b0e577aaf6c3b92c3657b28a8c3ad2cb24542232c50708c92e0634686830c592df65be84dd170159de23080a6a1eb14cc87a567589ea17e2b39d67314b613d45c9567389e213bc53156718b9241fab37c6e70a221272b36c0f10a0259ae22e84c6acd323143ea56678b8a14f2b32c7b52cc71b143ea566185860b2454e54018a6217a422e84ff280650028b8c5e922e10ffe1ff8550a46f13c40379236acbf035c96c5659841a0aea96bd65925ad597644f88f6a5af137c96b565b81ae596aa82c2c72a09596e96b96598ace12dab2bc2c70ea15956397915388ba13ec981472b88ba1cac8a9565380de045a9e2c85114e2230c46f93c5096556ce40088030e020e3c9e381950b36167c2f992dd09695006a0095b2a2a718b47ec9152aca3166c2f9564f81ae06449e3c85114e2230c46f93c6846b117427f8234ac9b1a647f9564b82561d9220cc419121945b60a5916ca5cb104c972515f8bb6457ab1cc4ef2c712e3e26e8b8eac9310642bd51e98f721b848f4912721d5591e3388748ac8b1c1457a56438f724342b20c3e1222d58fe007802102a558f607895c4ac7744842ab858d201158e626b8b9cac6f193c81656358f7246e2abdc2c12af558ce6fc82111bfd58c609e804b02b155360ef954cac5f198c15a53e9809a4fa2b16c2c5079158ae13f8e22a2ef0ec41729176ac5313bc2fc5627911a21a2b12c40d27f6237c45e92daaa8f0eb4aa35623a612225ab10c391072a2bbab0fc5db018a1bccafd561da52a1b6c3f750e587224394a4348cf919e3ec2b0dc1cf03960cdab0cc7210dce14643b050dda1ba17e29c4c2e52711585e0f38294a8c30864a30556d82d655b2033c07902d6019ab0acadd02962caab09c7b923194b9607892e4ac2322bc472560f881a133c216560d8c9e193488b560b918e21540c8517786ca45dc7e252258a024892a86cacd2b4e2a8a03dd5eb2a1601eca8656098c361bdab03c6b106cd581635f94b504ee09f475f50ab8b9a42aa85ec5c9217929f612682b694ef00b40ed4a6f96522c2c1f48b16923729f453783e914ed1846308891aac0716a47e3560185b60d1aaffc181276157f628c84a087fb0ff42ab55fb88ba140425155f9ab522382afbc2cf07914e261d69388a3fb0ddc8fe55f5858a0f32af9c6c50fa157c68988890a7130ddc9c455efa74e032a885c4772b3a1f3a1fdc3fb210a4e9c5b580508327442c0c952f5899e4bd2af6d0ff100157ae10083b90669488e22e850124461f42af4c5cd21e1547e3da951f0fa5579e86e95deabcb13f430055e38a3a1bfaaf0c62d0dae117c13386bcabbf17242fa53f3881a135c9f955dd911a217aaedc2c5294157663978800abaf0efc1c38e3ea45b173c91655d58e461d72ae9c51f0ec957467148c77044637e2ae7c395075a390aae6c2cb0799572e0ae8192ab931b0c5965569876255a2ae3c0d71a9957161d6923cab5b035c22c95acab870a0c97955c187623f12adfc64f08014dee2e7937aab7b1e6c3c5862cab77204441455b9858a541245dc4ed015a22ecad055b78b22140c2ff55ad832e4a84ad655b58d76119aad9cfd90b8124463a895a9122156c63808fc4ab5f24443a855ad89aa12ca93cc4e708b249e24b8c3b512e156ae2c884130a061132824c3e3209156a685787d09177045441e88baab4f0804a88551d8b164e9c82f50f78a06104c2c890f72a395696413881cab470ee44eb55a189da02b4363847c8abf17942af551b8d861f3a2afc45901ae1354a8d81910abe567e407884cab3b0f9c3b894cca157052c855559b8772201aaccc26d1d29565e22c94ecaa77173ca9d559588aa0154430550b8402542aac9c2bd079956462e786c92b1f0f1c84088910b4244c2ac6c5070885562e22d9420ab1301cc0bb4f339d0a3ccc17f8dbcaacf184cab347cb8c5218941f287caab0f01b46355585809e4b7aac1c06f18ed56060448c76aaff4f8c200557d809607caabdc6c70ea155e60259550aaef077c194524d827a0bd282fc58b20be4934a5455758d8e345e16380ad1a2d4ab630b92acaae73fbc2e055718d6209a223fc1c9039a0a5223dc47b0b2e11faab7c1df052955aeab5864f0b821f2437a5247887e491aab6c20b066d55ae32786af0de955a63978fc4aacf186c37a55658ae20cc2ab1c0d70965558614886faaabf08047afc32f066a059417a4f599e0a3d6439e8f5eaabb057c992555b85f236da987c7b5261a4c3aaacc56d0b81555e10082b2aaab19343278556a61b1794986555389a24f0aaa8c65103e9553e0788442a5e7026c06640e781ce4bcaaa6c7710645552e1048248aa9319540f9554784b60ae2aa2c3a11ecd550e286872324d141062f484132081550612d82b4a59b027c15d424ba59a092aa9fc8c521e154f61d283d2aa771ed49bd553983ce0a7236cc6d90c594b369668082aa6f0e841e8534385764d0c15c553583be4ceaa99c3a513ad54c636480ad08f953a628294e8a5ab) (ReplayFast.packedGroup 6 0x3fbc35880d304d15dbe3c892c0aedb0cf47a7576b86fe38fa04cc09901955da617c8f44aecf402c12a57658a6a0bd2bb1c4770e6a10aabb0c2c312bd2d7ebb08b5f058e2922bb0c2bf0582298abafcff9016d5d76bae8de683bb09fc31e81dc9cbb09dc72e56098c265822baece0104e6336a53bc64114ed12ee0e581cd056d119e35a84bb08cd5d6e3db8346880f199421c858f080d4196832869ca7ef03bc9fb50a589ce0fa485247158e2a4c0abacc5db0de64baababc02b0c66109c29d83ef2cba19eabaac35705e95d4e31e827f284948ce45e90d5246615943fb4b718d921b0c5b855e58ba65792ba8c79f0f595d3eb428932ae9b055c6e45689ad1244d2ba5c59323014f0e46293c2a7631edc0c0839727613f360c38fcc94331ba450c5623ac460f22984c55b2611184619d86110ef95d261c983c6a27b237c5388181072242b40ae913cae8f0cfc8be574583be4b84122574386764202ba0c3ad1ecd49ce939862c9f9b0ecc7e6573f89fa59aab9ec1571b8d5cee19c95cca6e30ea4a515291adb2237a425c88f26e2212c86a855b25213eee7dd9739a992237a86ec33b0b0e4372b9bc7bf06f61fb2b9ac3950ffa4422b99c2e506dd5cc6371862ca0bf1744842905eae5f19143d4572d83d21bc414c80bf018e0092b95c169034b069488281aaaaab0e6c1345037a06e24227f5d5550aae448424c858d258d29a631f8fea949b2934039806d14d15ca63248406a8b71a8ca2d572788da108c1f65725887e10027f5c53b208e3fac3c057238a76411c7f5877c89ef1cdc25584f684af02443518256ae431bac250571f8e723952b8ec6610422404ab8dc01300160212b8cc28529095c5e39c9470ae2b1cdca385713806e00ec6e95481805e520403a571181be20cc439570f801609740f841db8c6e076ab86c86910ea5c2e0ff800504a95c269df8bb108995c1e0b488052e0b16fc0d557038a3a16442ff558181fa01bcac057018f6e0e4c3fd56ff81f206fca725099a13214fab7ec14b213207623ffc50b0ffd1dfe29d87670efd5beeb7d830505fe3ce2b7dcdc705f236eab7cce951b920bfc79d56f7995e109c7b456f5803e00440664a6d8e8e10a453656f38e7a1d0c7cf413b82760632b29c39b2ca55bc638296d8addf17142e38b10a90352040e0536b88b21344361936b24253f960d78fe4addb518c12856eb9266445411c56e980825b9e32581f2adcb14dc2988158adc70e9c1ec52638fca498ab70d6e11e4e1cec79056e18e7e1cf47c6516f8bb21b848b787e6aafb0c7cabe56df80a600a407f8074adbb18c432f84290e8219e2b6dc63508aa0fb444f8862ad8f190c42c889f2d8e076a737c4df2d7533b67378ceca59b4b3413443fb8b1a0fea35cc6b904d144f646f8887227a0d1ab6cc8bd21aa12d2b6bc3950f661fec7dc90e6adab0cec84d56d3874a163c99656d1a9661e7ab67c30d05020d5cb6282f500365422b66c22528495b2e02e823b010d3a4e6c383031d1939be7498e6f04f234aa749c27f04f63442676ce9319da39ba336c66d26215b2638e875ca7330dec9cc565386e60f4250cc3831431428e27d90a2aca3243c48c88bd222a484c2fc85970ab212c2b05c5e10b8e4bfaad9c5d90f721f9a6f1cde31eca0c1475554e18276054a949c5310a6a1e7a8b0c4f12ca512d625b84b50aca4a4a3ffc0ef29c206bc2d485ad098a15e40d144b989be596c46f95b32c1506560cb81950ace15a42cf85a1097245843ff53c789be5a949e388df2ca15b1e0a583eead8b00340058357050209a431182f4ad87109c1f64b9f850a55425c8c0fd2ce62e442798b9ead83148492748e7859e239c9ab56bf872a5a8e19d83c6ac270e54b5155d98f725762876d0ed2c255af6348868722593eee0c087b71f7617e2b51d0d514e25a8ab28c197032a1574b28565b917a29c4b2d4071859201c29e3c851278e230c2ac84b6ac17484c2fc85972c155aee2e49212ad730e54950c4df2493492446f92a0ad6f1724b3256678c921ea282dc7930b1e416aa77c33b22f953860d794e0a0431654810536f8afe4dbaa60c57f2ccd14fe2c0853ea68b046ca775189a3164622942c5d925094a1e1d69344a28f16248a350e18b924382753c2f71d4d42962c09286924f133c85241c5838a249a9fcc33d29814bde1cb818101ae137c97b53c58d0e1e9a97bd2f727f24f12b5ac5650ffd5ace34b80888d7b117c35e553f8b9254fcaef56b18f1e447ab55c58f2d555abe18a96ad8ed61e7a965c40b0aca4b2c26556ab8f1e1eaab54c5c92cd153260c090d514e21edca64569f872a1c143fe472b8bd61caa950c0d709be5a7c2fc859b0b2e15640ca92a12ac5582e2ae92d6ab67166c90952d781ae582c25a52a381ae137cb4f9213071e237c4028a71117a1c0496b419990060e3c06b84df2b6615742ac92a30b3e0662b53c68b0f59425e1ca9096ad4b137c92456a3832a065c2d08562ad4313c49fd569f89be484c92488dead3b1a1c20a844aad370cf48b64fd382963f4aaedc4df01ae1614485840d11be4f1445e892ca98b1374aed47fd94e243543fd87fd0b425312b4cc7fb2d2f1c04b3656958caa1e7a9b8c395111e225c49190d5222a4dc42b14ced84fa33b25b1c7792be52936526806f16c55a4e02581f4ad231a1c3d75133a26605cab47c34f0669)) (q (ReplayFast.packedGroup 6 0x2ad2702c5d7280137f695d878f0bb24f8c93d4dfb86ea4362634c01f0046063487a4a698b96429248fc1ad2365228e85d91a92035220e0a58ac0910319143a986f68cfb014c2138075272219f2405c35306aa414a0fec05703fa03744198866846718d4210873b04660fb2018d07518d209c40188de68f031234923477d8092415a32bc649258d096604984ab2e220962018c03118d209c470e8a6918d209dc138826b0cae013c7f9849503ea5eec17b830d19b6385c7138d6d1c2a1e0470f880b1c4209043be480b826e1d9c31c820f0e8205bc635823b1bfa197c33b82e1110623da3c0c48d28461df60b78c6a8ef7197c33c943503f900c6634827120ea379c0188c6904e238843bd8a6918d209c4135864b092a385c0b78d6c8ef700c463482710ef631ac13594851c411dee83a8c6904e2379a307c8ed0e1900c6634827704e241d41358031083e109c210860f1bce012c66d8c6b1c3e04a494080c88c1f31a41388d6d18d209c483a8de7006210842138a690c7631a413b82710d7e183c7238e270a76336c6358e1f1c2e40a40948309041e08ecbdf8dfd08d2197c42488a3114a247c47d87810d8a19da307ca6918d209c418d8e2718d209c470b8a69061a14ec01c80310842109c31d8c6904ee09c435f8cdb18d6387c70a812910165efc23483f0806329a4634827704e241d413580311bce336c02390292f760bdc18c8e27110235b2119c8a50ef500c66349075006200bc107863b04ee09c46f38c6b047638146fe865f0efa07f2018ca6918d209dc138907504d600c4307865f1bce336c6fe804704765eec70b8c6b1c4e08cc17b830905fa35b470a813d02a500c61078a690c7631a413b827120ea09ac0188de719b638140238c6b2f76389cbab867b1ada23dc18c8dfa8063083c703863b18d207f470588f711f6227c41083ed08d2083c634827120ea379c6fe8031047603f4a378c6a9c17083c31d867a9c0f18ec4318e2510d138161358de719b635340208e0a94d331a41388e18910300e431d8e0314d25c8c45286c50c1e1dee47d8674846718ec01782331c0a0fb436486c70ef6220433e4e059146229448f88fb0ef61b1433e4e038072411a6fdc89f1c09352e2eb8b7a98d3352c63490751bca1afc13597b92f6e011c7038e0303da0c646fd4e0384d641d46f286bf2f725edc0238e011c0e5eec70886391a9631a41078e03092a0c6432586571c1a382421387432f8a3816017842707de5b0c29c846902b2006c8394e039a9631a46fdcd6b02de38126a5d0751bca1afc1358041290a383431897b91c025edc3a18e071c06083c11d8dfb0cbe19dc47a9023289a352c705c11b2609380e13580412f763844bdc97b7290a38347f981ed1c120bdc18683191c0635ac70287670072202cb918849084211a470581292f7d491610a865f00ae50da83ac27b04ea3802723c26b0caa4cf4bdc97b69c4b227c46e83ed0d8e19e266cc53b1c912de629d8e4691e3010c989483f86b241d23bed4350cf518ce3198cd904da335a319c27904de37920a6d7c119c600c41378e1280635f04bdf826b1c02336c1398e191bce194424a8d6d006249143f286fb0dfa1ccc3558e252f8e389c0a690091fe6013c96f841f0d32083caa885391c420bdc18686330cba385433c876711ee23c43be414d84d638641398de70ca212546b680310fca1bec37e97c71c4e387429d97c9146e02b442488a3107e05345bc83091c2d053617b830d029a04dc70a57c984e6379c70c826b0ca2125480257c78c461ccc18d93d52f761e7c107804f00821a5c29c8e1d18d6388431a842707de5f16b2e867ca48b336c1398de70ca2386413592450fc2150cbe1c6230df949161358651092a35b4be29551061a385470b97c3205a491480457c39c4e35b470e85572f855f167138b7b009e387429d8a37015a2c422a1c49506365eec3cf96d10a862daabe1c53b101628dc0568848af8309ac06757bf84d65ee406797b6af7b0d6c186876d05e95eee18d9372af735ee413e82771c015ee6707826f1c455ede66d8ce104e23362336c20b0cd95ed60d797a6af6703dc49057b18b5a4482bd7c1af21855eb61ca87fc896b21544a088511186035c38284b4af57164428185df260542b649d884d0f6e158c85653018b2a4c02bd4c64307de4c5e98b81c0878b0e543fe83c496f7013c5bd52b1a36616fc95857a781da5392bd2c06f09b6044abd1c1670af544261ca94c922115e860c0819288f702b4364847aaf3f1164a985291a52208e2bcec7bb25295e6e2ed86f32e6d5e662ec85310aa61e3c95d87e7009a1214989579783663f828eed1dd0fa95e560c385c0af270fcc2255191a32205c2b3ec7972cf95e460418cb8af1f00f4041801301955e362e984fd093d5e2e1648116a2eb45d489057498e021fea3f7c3830fdd4b469689234a1070f0c8419112919f233cba4578983020e4485e483b9076225abc3c18121795e162ca87aeaf0719243d357518c26198cba8578191c219fc0ec51e78b2a479abbfc5bd0b5a144c1fb80c3093d5df622e8fcf0826127c08d844caafb1954abe577b839e072c19756c38c6a5b0ab85c6610d4a5c2a484d023200207f43068908ab5b0e540af95acaef3191437a5777877a03e440285bb0b7e132c2bc81aaaeeb138c11c5773877e5dc6b55800681a7) (q (ReplayFast.packedGroup 6 0x45144b5905d1309340e0088023003e0064a7549db830255723ebc7d7135a281c6c289771a06056c4ed898d129a266463487cb074a48444d485f311c254cc85789a107a65adc1be89729a0700440118d0320fa054a6c2ca0706820044314802305ee0bd40a98d030c5218641d292112fca0cc2681c3e10b1e15442d5933498d3135c26e89852ff2268250fcd8f1b0a0bf41808e92940f32a44c147d79952260c3eb894d074242944b347d7a5560e840c7815b036e1f2c9648a7111be213c8e3884d215e22241cb81810f6e1fcc1f083e30c3e18641e98349068e093416d8331065e15c48c782010f5e1dc463482b902420494226869d0ec21afc3f087d7143e281c9094c698ce208044c686250c3e1cc486d899912d6261462bc07323a1286e6818e711cc609bc6774a098212509a4fdc3051c5527061f080110046007c00c89bd257627023e5c9990b925fea0adc15b2fda259a0adcca9131a056c3e58983212217543e6818f0bce0d040d98c690f621ee4bfe8459030217842e594ed0abe213496489628f9727ec50484590bce1f2c0af81810b264cd42d5937f0bfe1c0426692d712991f2e00f8023031e0d040c681810a6660043e585c30abe2532504d7f103665e5cb6093830b564cd4c0089ad08b206042f092c9109a2144a7688c31436485c50449fb940217840c084590f6a173c2af895718ae213496490e714060e3c401880713ae16ac38089ff2fe25c0c7eb89fa98af1ed4a7697f113f5157e0af855e82b7063c6548341131a004400f801902b65ad407e80d701f6262cc028fc30106315ac02d1490ba6164c2f386250c5214cc011801f0c3e18647e1818d2fe21f2c1d291350f5e1e7c34e94d9040209a415956b59316164c2e996b5300a255ab5ac5d31fc206cc4a6415b99524244937815b2d6a145c4a656b593f206cc4ad415b931a262c0ad89a124de13342ea85e72d69315e4fb806f18ad5ad60c0815f264a035c0c7834118d21ec43dc89ad10aa250442888c30e0a0e5cb5a84b6b00b145c2ff5803a01651cac00c7b70f6a288abffc3932fed44f61dc913cac171344b0588df2d755fee2e297fc940f263426b84cd140e4d3c50657f58a364d3a654cca92fea26328a4c59322915fe628f934e885b103426b91d102ee10b431a833f11b15fde3db87050ff55fd6bfc911310aa25041c889ad0f6e1fec38289a12fea45f4bfb833f2f7225aabfad4ef2fe95fe6bfc89670bda05a46de8994aff3259c4d697ed0726266486f833f252e25aa654cca912ce53bcbfc97f5aff65fd4bfec3e10022008c00f801929d64aec4d457f5a22629c446f97f4aff7164c4d4918112ed5fe6889884d215e5fdcbf891350ee257a44ca57f783020e4485e8998a00b1dc4802542f8a5632e2654d7e10b2a26140b485eb002214cc1f1861f0c3200648889297134225aca179065067e19cc0398ca8afeb3ec44cc57f380de12caae6c33f2b995fc61f08011004652a4a6697ef8f2e054abf6c5932fc15fae2c190aaafd31e5ca664e8d8e725a2a6dec58f2a0d233e19d88ce8a2b052c6de415b8a2a056a6c7cd851b1e0bec17f8e8cafcf179c2c99506a3c30e8c8f056e984825ba2bf2c79f231d5f8e0d697a698bf01cc62f57e18bda05a4a8357df8b6e16cc2bd51d18b0a474276bc0c300fa04d2681cd0304f209cc7614d039a2609b468147118b5a3b5a387c70f0c1a1c425c5c39117155f762ec91169183057c46057db86ea0dcc37d57d98ef23f4a36cc6e50db15f5e2ea85feafab223443a4a77860e29dabe9c5930f4d3f5e578840d07d23f5ab57c6552d5d5f46140830d06ae5422be7c2a507a55f3635194dcadd71c04a9651b18b925bac9a64cff9a1e33ac1368cfe896710341f484592c1e46c42594dfd9bfa0f8495d51a3abbe156c92d4dfd8b1e37f28ced1a323395f2ea078dc2af931c14919529189ba1c1494857c7908a4512bb9c78f0fd5220e56397731572220c19d974b15695e760448cacae7b418484280809107164c8c096ab11065cf2976c0f925d95dcebb990909c1701bc705478b8f165e72b99c7b7126d20268b981872b821f1440482a92e660e32bdfd3b5066d475683e8006a1d70e947238802a18f0bc41984e25af5a431a337c69723aa4b042b787870f2a3894875866eaf73164c97457b78f2e43a29dcd0d5117a1c1427093b8aeaf03548b956fd89a61b0c3d9968b0e0a477e9198928832b1c1425a80d7032924de49b87faa25301148948154a10f2aec8ef8abd0b22421c56391df234a1bec8fd8ac4a1b30dc486c56c38a12181a627cc4f24ee34d2ad6c1af2d814a5e0b49296a68f1ea496093469c170cec705546f8676052c8d051458b124512a1bc40d2b5950061dd8806a7232dac9b948c18b1201bc46050a78b020fa4267840d214d4d1e80d90e9299a19240269247087e145434e533981865ca296fc4470a593ede7db836e9f83176c7e052ad87360f62955c3a107b14a0634087aea4f70c6c9ea51a98eca4ce43b150c5a18a0ae287ac26706dd40e63dd9039255942960d683d8a13300fc955507580e6328a82bcabb07d22af2823c02f2d853ef62c787ae9c8f1654b5e87ae9c4f0cecb7e4e258f2a1e1c89690eb1001387e28984a29c3b201c9a388029c2b13040d54e1187d2249a706d2470f4d382e0a590989c0f3ef496448839106) (ReplayFast.packedGroup 6 0x48cc3fb88df0ab617ca4f7c9bf0032007c07d894d0bde056c4c683e107c627bc29285950d2a114403489f312cd044e475883d022527ce3e697fd1316137c11c88df11d6596c41e8701265602b47eb897293df0f8495d84df269e259c06b8d5d1a9e27cc4f689ef07d227aa4f9c5ef029206ea4dfc98d129a137c2f7815b07c20f8c2948a1913e61f3450980d7137626d44df89b7138246141678d85047227144dc88e50e0a165422589152681284e2f785290032007c07d898d142a25324f9ca190bde14a400c801f01f626344a684df02b6189430c86f513e628843e28d031abe34ec4df8a130b8e4a8a69dc4df1a76492425c838f2b6134ee4dd86c31385340e26f80d7137626fc4e189b72b820b3c380965124a9288630c86250dea17bc2948019003e03ec4c684df25ee4b9c9028d6101ae26fa4f9c6190c4a1bd44f689f3136a27c406b86c31abd28662f785290032007c07d898d129a137c0ad8a21143226d2510c5ef0a52006400f80fb131a253426f9093142a035c4df8d031389285626f8d60886b14444a6898d1a7635ec0c392a71ce64b6421a84df1446285451084590b8e1c149fa96512a0a1ec49af8ac6a5b335ec0a492d8834f06fc0d34e738a2239cc6bd48d991b218d43188476a5cf288c6818a20a54f4a9c6bdc94d02b627b44c684df1a7627cc1f092bb13de17bcbf0859513d61494a974d3b8bde056c1f0801107c6006497385291a7635ec4f58595089a112c34d80809a77430c2f792e70a5217244c6894d09be0044312801f0c3e4cc4849873101964d945098a1724261c1446f96d91a76040478f5365934231a44d653318bde06fa97bca131a06285a973c7cd02b625fc96cc98d129a137c2f780110c52186400c97e1219e163c2ca879f0a4a020cb3f8a0b197149b64b98fc586e60f4a739c5ef1c9706fc8614c698b8e51e2288c51118d22532722c1b72559144672283e50a6635dc28894d30b0e263426f85ef0c5218643e591e10be6238c8e390cf0f3e4a5c50587a90ce247444c24e459c8a14466bb85ef131a1f2c725851112ce161c26f85ef0f9617cc46f84b92d4a1c041c789a10e0a3f144d64e4b92ce057caed89849c8b1654bf04d7b8bde056c4c6841f0a56107c4aa84df0022006403797908a2314449a74c6998d235de0ad897e98d3489c84a85ef1aee06e493687cb131a31a490988df11c2239453888bd0cfe245400c801f0046478400894eb077e35ec4d094bf135242340ec89769af726b44c680110c4a187c30c87330e0a4b6439880d52a8e5714003896b03e20b04739874f04523c1a6bbc011212a008c8f081550bde49b43e5898d0c4a187c6bb84cd0a32484c39888df135a2684382969f1af6260ca5890d912ed35de84a898d0c4a187c6bb873118d226b44d087051c9535de008802323c205542f787cb07c2007c00c94bf18d226b4a7589a9242635dc72288e10a764b9a936d22712cd485e33991a6a3c30f8400880230b1e175c88b97ef2363175ca59514d80da5e2a873c1b32175401695882af03513f5e374875c9d270b3c731c7b707261c1449b4d8fa7824b7497a4d8589ba08e447191c711c222d42e28585081a11641f497632c4934a67548d4304e63baa654c3e120363dfc1f4899496df06bc9364a1981ae35824fecedb1e1e09c47b749df8a320314b90492ba9524dd4a6647d787765c1a1edc1692bd506661dd910f02d25c120adcca902b61f5c1ed89df1256066450085c913fa263426f921311be29c4af5929702ba26dc0c0932493fb263426f921311d620f407e8011003202044e4806d1972568c4ff852b059a165408b97e101ae26da495c92b0fae2dbc1ed89df02b657ac07e80110032020c4c684df141627f2495cb6f07b6187c30c85710f5e24ac6944a0b80de01b44e5492b82b61f5c0cc89df16de15c43d7918f0ee203f400880190106263426f86970a56282c65c8faf143223843da85c9125534a6a99869c941703f4295914d14152dbe1ed937f07b617ac2ca95070fae03f486d83e307c20064008930101021144338898d13be1c040ae84df2fc22dbc4df89af059a59443a74b6f8b0e137c0c0964e940f0eac9c288070b7e4cc24fed533285d26ce15781aa83330f6c0ad8ca9033248444fe419987b61f5c654898d246a1c043dc9211033246dc4db43db9b0a26cc5038d29131a1f5c4ef84df195226b407e83410b0e17e446f88e5299224545b789c31b1e52943c883db0d7e1ea44df86712cad2dbe5b789a89c570e8c1e94d8f938626ec4d886f3294936164ef89ad0b924cfc4b389df131a1f5c26f85c92426238c8e389b3140e5f841d181690b2a0cc44c2806f23a219c43d4831107a534a64ef898d135a171c22c94d113421f5c07e898d13be11a40ad80110032436c041852509be32e40378984943301bc50643db87c20044312801f0c324aeca52879106fe28649b292c10f520f6c13481f10eb234a40034d03931a189430f87330e0a1cc42948f9293bf056c4cc49b3931a32a40ad87d7135a361400880230f96054c4cc84df00460d0431482f524264cfc47090af1a06277c8f089b29a070f848d890f1200a340a6c2c15b133226b44d4898d0fae056c65487cb13060f8495d8d0300460d0431482f512ee137c2c392f729623f4c4b38d8502ba0e9c1984d858ee2484c471884527f2))))) (q (q (q (ReplayFast.packedGroup 6 0x100498597829a0701bc65b4cc380de32f263cc06b07c2165434d90a290970e5442541dd80660772536c10f14d9315601796da806f00dcb63477f86061dfa5f4c3911f7529de2c49236928700ec4a14435841e10d2510c5131dad28662e590a6942f00ecbd44a158b16417a509c9eb21d9284631d9726941709e4b6649cd8a6e27320e2c277038926ee32189ba940b09c4a2d4a03850a40ca500c22714ed27ee4fa97d091031aac440471588c61c524fcc63f1c0527de02096ca93eb0c34b6249f39f1601aa4f8c2892c0d27be1488be8814b0294ada49ed8bae416a4f5ca1100d51cae03591888e4b1c9439544bb897645424f4c5db2c39277e25d934293bb162494249d389c2597a45dc2c711750ff62eb83fc93a313b4a8249cf8bde540a4e6c57529ed272e2e59260838b1a8c0e249c98bb659ba4e3c5cd269927162c2962893871744a8e49c1863240524ddc03b07e126de309861d0d123ef43cf49b587225e824d8c20d066926be01e9304931b1f1c971495f84fe09cc7634951807a026ca4b4945850e033a4a1c64327360702496c049081212649d4931291b318f47d3414186220d640a08ff4907f20fc35a47f784f609f466b43ff8bae0ffa3fad3151e611fce745827d19d51c2631f97228e0f1ac4833467b83de07b430a8567801609a22a8c63d285114462ba85c0896b3c8469e827d1f210fde251852b07ee1292257c133292204ba256c81103f111de17f89fa88a33e9c304944c88231cbcbbb431f818a1bac28c89df0ebe4ffc09840db9f46036c7c2415ba22e0c7c2a840db8a763782035c0db12ce056c6bb806b08224254501441180d635dc84989ac87d706ccb60406b9aee01ac1f584110ba217543148619226a4d4c3cf4435941601cc4ac442d94162542215c1b327050fae1f5841182b6260a1f5c06b2fe2265403585930bfe1334bcb898d129a160c06b841113160fac38289a12fea5fcc4c243eb8b96263422c80d702be01ac6bb92d72cb64e2c0bd88b3118e0fac42a89a9032e54c41c7926c8823253400c80db003e03ec3f9806b131a0044312861f22923f0c39889a1130a020c382806f18a9056e0ad897f082242544d64411882201ac0ad898d0022006421589f122925fd4bdc89ed13d6271c0439437099e01cc4aa8521197110ae208806b08560e541d683e1002200644d097f52f7214847ba80871ef232cc2118984885710441ca806b01b6263400f801901f610ac06b83ad1ab510ae1ca80110032257cbfa97b9010625644a88073075a32ca208c98d02b60e544bf969f111e58b4b5f8973271225da1f5c5e707ca14cc2ea94b6832b13840ca43dd89c212d206dd7ed00d701ac4cc40d98b9e5bf2035c15b12fe10d491385111316056c4bf8511086a01ac4d080db131a259c84991852b821c041ee86c309a2171c07e83e107c6484cb12965111be238c3a68749117a211433892db0ace156406c89f70b2a1144034807f02ee08bc4e440d98d861344b28874908b2171c90988e1116a11dc31a936b006a237c45e92db08224e2c06c874d2c4a5314165867b11ee209c05743ddab821c041da909309a2171c50092132ca2237c47595b9117a2264563938b04b603549c4955713ce5cec4e740db9342189430f8731135a263438285ef131a13441f083e32ca239547c28f93025a04ac2918d450b2a11d4b23845080d710d4288815b131a5fe450287f713ba01ac4dd89b5137257042c289c52aa6237c47088bd215e504c06a83ad2b8a551c4d789b101b626dc0a483dc81b70af406d43dd93861ecc9bd40db87c23c5478c87f507d24dec4e0406b931a056c28884352ff228143fb89dd13de2514ae097f90e66161c0af89e900d60f742fc88df01b6584a1eeca17141e554c20688df14e222f449680db81aa5712035c15f00d6285c50789d10b8e01cc19f8faa80d7057c2c383dd0e121c1c1ca949f0bf2248cb418b9311be2384471893f2c26425c45a91c72a4e035406d80d9095e12b42cd817d0f42274c4e689cb12862364216806b10260fac21549d3867e05dc1e58073057a551c4e949e982be161c0088619003227dc4fc840d0b8e554c46f88e314e222f48e3892d01aa5714aa389c9010e07c403991a71f5608bc1148c78928b5fe44f689eb13d21614aa988df11c643548e388452b4627d43848707072a16144a2873307ba057ca9387a1085a01a40399681138d27bebfc898512fe16144c5955311be238c45e91c728260354312861907360ae412d933306ea1bf43ae86710d2e4744039896a93bb2774b12898a93bb5fe44c247f78fee262a4dfd3fb2f5a237a3fbd7f9140a263438097f92c4a261221ac51102b6263400f8019129a10d407d89bf13de27cc4ee87010fee12e44da47f78e02263426f87f7254a0e3c9e389bb13864e2c96e8e6e8fef1c044c684df097226ec4e189c50f661fda4eec9a9142628542e484df2d76238445a89dc942b27b484a8a1693bb5e7c4ee95a313e9277684a954713b9284e2e489f309be284c92496bb071e237c47088bd116a285493c8a190572096c86d89ea942b28544f64a19a4f25e7c86d89d2942b137c92483950bde39144fc4a138c4a18644dd89b52a8e5bd44d886fd0d9202b466149f389be035c4dd89b5138642542e389c50f661fdc380954713625e7c45b893126f51fde2e3845927e2) (ReplayFast.packedGroup 6 0xb525a2c59f0b42477423e4b41976232ba52cc50b24d126ce9d98156827f1f0409f49399ece4f6479d491f80124aa240bc0c509451f0e74782fb1d051ec627493c327011ace39c91308a5755f496d44b780164a2209fd0ff100d04e6b3485f2810f04fc09c84b70f721f141c3808715be14ac57c8587130626043e087c30f6216aca9f90ab0ee22bdc2c787ad222e4ed4970901f26cd14ae4c189810f821f0c2d58fe10b26391c2ff87af15e24b8455191ef067a41d209cc5bf0752201c3598139039e26ca09cc91f0752201c8eb84b7010e1f1409c852b15ce052c9ce452ba3ae0ea4403813902ae247c2c385bf0d664e1c897806b2a6612dc04387b1124a2c6c59384dd2a7e205c184852a902f01ac40b8dd4923f1acc89791d70752201c25b80870f62265c09c97eb16491ace8eb806b0752201c3e086b3123e24e487f8139269a2c9249cc3a90f821f140e58f5e923f021c25b87b12fd51ace1d4880723ae54cc25b80870f8a1acc4bd8aeb15ca04e426e97d915cd1ace1d4880723ae54cc25b80870f821f143598a97133a057c09c8b271ebe426c100890b867a2aba359c4b7010e161c2f791d700d60ea440387c10f721f143d890ab07b21acc0db41398b1e1cb403587c10b7e16ac2f590ff127204e489046b38b7616ac1e9838b2bbe54fc4708771215e41ec3d4938113221acc32286491622031425244b7810e04fc3e087c50b7e16ec2d58acb12ea25dc566890b15ae17242c38e47159e0ea4a9991d7265a201c56c8ad30ae21c0487f84ef081a363c2f88ad111be238445e90af096e599406a8ab503561bc41ec81b721e203143b89667094914ae723852b1ead242e09f8acd12ee25d49b8465382962bda043ca590f7226944d4813f15fa194c3e087c5100e5b4c87594a31ebe055c5948b0b165e19ac0a59329167a0cc47df8015001a242c3b887a90d262ac4043833d18bd242e2e2814b0f7216fc9b7867f11c22d0454c891f121628f25a0d16d067a57ac5584b3fa6861eaa59ec5712686463a52cc7b9027e0ea457e49e78c92191c88b49b382d226cc19b43f9860a39f209cc6130b6e16ac9d99117002a04e41fc93108ca71ee456d413f87721ee409f87c50ca60efc1c389e714b22cfc5a387b90f8a2cf45bb4b3f8b7e0ef494249e787721ee409f86530f8a2ddc1df838713ce2d1c59ec3911ecd279e3dc813f0ca61f141df83870f7210445bf89e513ce44445c284e1167a528c5c14b3d81fa17bc7b588179c8e14aa329c7c50f720efc1c38e1d2306194c1c788070f8a04fc70e872f2b461c043dc83bf070e16ac7f085930bfe06d426692a70a3a145c5ad88170722473c5ba4817968a2d0459e8b3f081a19cc40b4b5b96b60e4459c4e1d8ca60e3c2df81692c363874bf394a29c3b0e3c97346538f8a1ee41df8387220d04fe3dc87c5077e0e1c329932b0f821f0c2db85eb1c3a073c7df8023027e3d9c1dd81b925b24cdc2c986650c5938761df932b1c3a4adc99b4e1da69e1ee43e283bf070e4cc40ab963f0b1e1ebc1dc8e1ca69f1ee43e283bf070e008c008815326614d362c991352687191c3d7533783724b643239134a6633cec7a782fb1b914cae3dc87c52bad4c56316820d1ebd194e1df86530f721f141c39309867638d2329c653071e4a9e3e087c52abd194e3dc87c5077e0e1c32985392203055c0a58dc88ca70e3c3e283bf0f8216fc88081cf1f7e4934011813f0ca65cac880838f1f7e008c0e794a28ca70e3c1df87c10f861f140dc92f721d252a47f186530c5a19a44035101871e1ee43e283bf070e4a9c0dc910125ee52a480f96f8a5ef2b9c1c88a92a54f16fc0b492a7035544061df81b9071e055cb1f91352fe2440440352e7877e5caa971c2af1d654b76b8181b4a5b7407c32a96d0a5b31ebc2c981b8a54f0eec0b48337055e201a942c16901da06aa29bc5372ec949d63368334a4db0ecc97852618f6e0e4c1e390b92612225a92ac575066149263f09274a46f1924b925025a04a0b5290ac7390d4211d436651898b6a14c42d39585200e10fc2515165843651028a8c21b2b765102876c60d04a9429e42b900104a1425ebe680b3a01602ca82fc4ad10e1416e452890511f6506433c5033861a0cca80ac6550f59403602196369faf18dc10a865f0cf13ef629d884913f2138c5924fbb8e7e0b527d5c757271d3e8e32287590d3914d6331853498ab109c62a4f8b87660dba7c2c05503f114d629a85330c8a4cda7bac053020601d2786d4190ced3b5e02296e49bc31f846f04ec78ad65562760c66128a2589c386486790ce20cc06f4e7384d609c46808495199134467868d1104ee3b02732d605296a09bc7694d07ac0a3c12678ccf104f209f41378e6499e33394678826d1a0d3396138827b19c9301e13c827d180d39be804957d222d391618397689c0723d447b9023104e485400080b69bc319349494841908205c25d3c4f109ea2e9a6c2c58122c935eeb0988de974b2e9427684e914d52e9653284f5174934d62738d349aef35dc69c8f7f08e63e0a6bbcd771f2211bc6a14d7788da11d469e4d619b3a32240b78ed49abf07e480688e886c7174c2ea940a86c30d8c1b04d5d8052042c03a4d5b827a055268cc4211285345668c8d149a9f5aa42fc4cff99fe353c736826f1cc1353e13c82731d7d18ce319975c9a77)) (q (ReplayFast.packedGroup 6 0x26c839415998160dd41c0837f1cea3084926813d0c4630043f285d91cce159c0ac4c0198021f9a605c37506fe1eec855924d04f639d2600c37507021f7c069902f26ed14de63e92db06ea0dfc29b8c0f25e114de605853705fa3002978c7df18fa0fe41ba838101a640bc973ccf71cee09bc734502f8fbe0dd41c0902ea1570dd41bf87bb0fbe4934978502fa05e42ac99a9052a5b70dd41c08c2f1d1e3c2c618826d26563b546c5c7e50fbe034a63ec3f907020dfc54e8c7d1b163d947478f0b0602088c79c8cad24ab04f46dd4d8ba1d6362c73b8e83045a04f463f8dbb807e054a6c5c30704423cc263ec38118f90fe61c08de307f231f61df8dba87f30fe46f187e11b1631f49ca8d909ce314dc96d4c7d9bc60fe463e96ab02962aaa6c5ccc71e6e0c149958d0e98fb1f84a6743f99bc61f843ee87e30f6e0f3c1ba838106fe0efc92a8c7d07f2362c7fa801b001a03240d681271b7639c4aff8a829ce3074c738822d18f536ee3c7800698fb0dfc1c083751bc61f8c3ee87e124aa4cb46dd8a9d18fa08841168c0d181e05e463f4dbba65a0dfc1c083751bc61f8c3ee87e124aa4ca417c830525ce360404d80c9001a3fd46dd52e7849a09b4973532d872e0dfc1c083751bc61f8c3ee87e124aa06b419e8a82a6530dfc1c083751bc61f8c3ee87e124aa303463e8d911d52303c17d82711cbe39a40a09572a54f1a0484452559d1e490454e96fb185e3c2c61882231fea3ea4656800d024e0322920d32b1e153cf613e8e8a9bc7378c74cce99060e0c246c84e999b8e0c2c7474d87867a3a3a445c27904fa3a6224ac64b0929214e3c1878d0d2e5b221a5c3cf06ea0e041bf92a70fc20d2c429921f156e2b2c9ea932c90a70dd41a5837f15960f3c19e924086970f3c92a92a70fc21f743f1811306ea0e041bf87b7243e4f541a593311b6a214c79e8c1f1e2609d413f8ec31a260cc47f7809b02ca05a49ee4853a7aa49547388c051d3209c49948fef0b8205ec1a4888b10a60cc4ae58d86a66b4f340d6813a9e7b088413d8a9f05f23cf2998c3971b0f4f543c7833102d2055c5438a9315065bec0a5833d1b0d4cb6753932b9ec609ec747434ba54e0dfc1c08113156a0d2c3c78ac09dbb09b476e532984e24e7a988c655267936d677f8f5104f63a1a1fccd8b07f236d26c5c2f905f6362a953c3cf1b29490690f8aa0a0cb3a9c76a826d04e209bc7478f6326c6349a744c23d2285044e1e79241022636568c78330923b01040f64113a422044c48e96ab1655044e089837506fe14dc9209211135a2b744d583cf0aa62cac8c787a902961eac2b6856f0b2616545988b0d066a199c8e5925f16324634100906482270dfc90883750c2e493408985531655044e1bf83750c2e493430a8113248248444d68add07022b244d587a91f7e1914559814b067a3652089c38106fe4c44953837f07020dd49888fef248248441e781130036028cbaa876d1d121f9476387aa9d130dd41c0837f26220f3c90892410226006cbaa876d0c2e026c0058add15921f9c2ec93e51656056474481d315660804993d18f0669044e56e8ac90d7255c413487e7230e185431186b70baa176458c924d05ea2cc4595800d01a24f9474481d31566080412182bb00d203540908a3f09d602b40894e899b2233d4184853b1d114c46920837f24222b741ba83cf07024c9c98886b90fce17645959329123a287a994d21f0cf54c460059311243e07b2988d31115b94c9e1ba838124820dfc9088add2ae2002caa89311896e287a978ce451e6a0c047b052e79d7e0c146c992a984ea36a275fd4b91d7d4906908878f16561f743f1877106fe2b741ba838115920f3c48e924115664f540e992a91fde4b9c15f8a3f036606b4598969b15354b9e7368bfd1b062ffca0892db82821702954c37f24222b741c08ac906ea0f3c3f092411566074c9ea87830f1a4aa496cc33d1cd94aa64d689ab057e0b046788a3f166a04ac38e8760a4831e0caaf4d819b36364c13d8d809b2b36846e182711b293736024972898a31c8c920491d8a720dfc0ab434b87020efc29c800706fe055c3db83cf029637346e38daf072e0cf4628928d1f62247446f830705fa221c6c88dbb06960d146ce92a7ad9e27d430b81f4a51b2a5494b8aac98fb36bc7538305061239dc4838f3098a314e40ab81b3036231421a5c30705fa36441a5826f04e233549b18dde98a328940a58dc71b5e0cf41638a832f722a5a624cc5104f609f46244c5198fa09e46284e2f9a6209ec6774b679e6e09ec13c8d4292db13d44b68fae949f2d9c52784e914952d9e27a84eb16cd37be6f78e3905f238ba944c087100549a6172956ca3df144c37984a090cb18e443251dd810e4cd28e4c45d2391473e0d790908227044c11c516d8b264f5a898c7c506dd44be1e4888f112e448686a91152345441e68f8e8304e63b3a875c2f905fa3aaa855cfa920e539d685590eb1df20be473a50eb860e0bf473550ab9e1239b41808ef0a0eb05a41db92f09f7f4b843d44f3b8a12493a73ec73528e1391e31d803507d9387639a928c9b1f12f42934c5f8c6e08ac7d3476f8f061dba5c2c5db09452e0e014959496ff175c8b84b7798ee39246fc842312852dd603593270e61218602a8455085200ac4304b5b8ca20a3c24a4b4784e2040c502886f90de) (q (ReplayFast.packedGroup 6 0x1b0c22c9233116624a48854df7872e5fda6e5c58900e6485a052c0a50b8126ee5b58e6f2a9258ea38dd3171375106638d84189b73011cb73486f90de4d826dad6ef0be9368e1d98723275d36363df8f8a9b1707340e48385070e1ba414c4339867249826c3cc25279133d667a8ce904f6391267ac2f905fa33d26c2cd851e723a0c1838f4899d333a4735827d1cfd36168758e8f06023d926c1c6e7257601348fa93129a8355449b987e89a5324b42274d138012004c0684d1180aa197c9c94c0986da16f4604903a8cfb00bc33e4d0987ca3022683cf0f18f731ec76d4d0199620ad2113c2271d1e39dc1168c7e844f089c6568221192d089e113931a99ff3b6cacc8f0e89870f8c1f284c300d533ee1f183e500d614349624cf18d721fb2677cdfb04d1339e04d8c0499c31e243164c1f8fee307a665d16b0fd533262e58d848f1317643dd87890fd50966352825898130f8c604806a99631c8c035871c99270074a494c9195d22c9458e8a951662060496487b7109a2c4c643c5e12b2d078e8ce832503c608240aa81650665320e9558c7d81ea4c8263dc26f1a5930ee2dd9403239530b66888c2d187609bc6954c3b9db230b613e82711a01309600d800d01a10fee1fd8d8298430c246fb4c1f953a38a46ff8c1d0436450c7274c1dac6638a260dcecb04f63baa60cce69097e39da604c50d0989257e4af8c08982303d49554c0b9de239e413d8f3498133afc7364c0383a60b047364bcd979a1702600c031180630047114c05807a0342601c0311c1d30061368df28fef30043fb8df304f23382600cde72c56336a59dccf116752f2e020948526e61ea25e4c5d924724e44bee4bc5a6ea12543d44b438bb2155a4f0c27d1d7927266c9827d199114de7648d0904fa3ba21c0c38104de09dc6d44381999609c4669434b9cca341a07ac34b07020dfc07a8535a7aa450c3d4434b870203d41e783750402487c483932681eb0e041df80f52ee10566100853482274b043f0885281eb044c1e78381040214d407a8113079e0dd41c08b670fca1f843ef834b02b20c5a29ac2431392049c01e9070897f09b41388ea8862f09b413c8d0a84e709cc73b40f586ea0f3c18b853518461f7c3f2811324220e0429b824504860acc15a89c90c8a1d4c33186ab0df21cc425e80f9097e03d48b8849f0276154c9ff45378402044a29ac3170fbe1f941ba83810a6d0566ab8809f039a091415d853502b10c5e79689e1062e39da59dcd2916732ce413f8e5c9673339c13a8cfa93c3278452bce771d96278e13a8f2c9393090c4e482b293c327841ba93cf02260f3c08e923c93c30dd41c0906d0c46044c1e7837f03aa0bd490f49c9824e26ba4afd4bb1cc209c474543fb9b0209c46c643f987f20fec5e2488b84f6503caad97ca8f875bec3e18d908eff09ec68e82f91a450fee1fd827b18520be461643fb98360be460c43f9a91e0fe4604827d17fd0fe617c827f185105663f380d30d625124966411386ea044c550811306fe0dd40ac8aca86970dd41c092e716ce30346078d8a82b3044c1ba83811b0e074c55b411382b2044a17fd6ab02ad084e109834b1b420bfc778434b860a0be46cf42139cda50446c141d580360034064417983a64b620acc1791cee05641bf8a9f06fe0e041e7815902f2075416082bf04260e5c743822f042e08b474b8e5918f601741a58127007a295c04280cf0192027422289c886970f3c6028c0306ea0e046778a1b1b16222a109c37f07020f3c0ac817903aa0afc54381ad145507561df8a9d1d1e3a6c10b822d072e396c63f8b3b041606b400380890102536c2ec83fa82f30e041df977102b20dfc54f81d506ea0d2c83487df0fca0e04109822104da088c6088c1502f2321a109c1d50696056496d8213044e30943ef87e10fca0f3c1c0837f0efe0fe460e817919210fe61cb83f88eff1f941bf8ed7205d0fe67f584090fea3abc64b89e31686278402e8127007a26bc7f6434b83aa1f7c3f2837507020d2c1fc8cff044209ce76582731a350fe61fc85379846309406943f9844209e45e58bc901a50d2e0ac837f153d07560ac837f2482075454f822106873cb418bc27f1a3507560ac831724820dfc59c8a9f044e07541a18127192d0d0e1a5837507020dfc3e680cf08d2461c3dd87bd20da53f41fc80c900360bd46d883431d950fe60068045007a012417a8c8b18ba1dfc649434b879e0e041bf8db50696461c29b83f9019e049c895895f04f632c40b78dca92bf32440b78da28a6f222c13f8f1286970f3c1ba83810f7a0d2c13c85371c5e026c35c434b9e2609fc13a83f920da3b0a18bc31705b60d2a0bcc12702f10fe67178d12862f0dfc1c0837524821f743f18159079e0c5c72f83f9072e257c59cc221153d257e7fa800d00364904600895f167209d46d48d290192049c0b78c9498033fbc6128e70967333ec06481ad024e2ce41138c8287f30fe47388fef0a6e3c4c13a8ec28a6f09ec76e43f9987609ec60f431786ea0c5a0acc37507f2056418bc317069505660ac8e7707f20dfc29b85d902ad2f3e0058db88a6f05641fc8c7d25b60dd41bf85370fce1eec3de924d179e0bf473f8db104fa41b46744bcf9cce41b467a415987f231f496d837f060e3114605815904f609e46108c011dae2f3a610c3810bb61f947338d410acf) (ReplayFast.packedGroup 6 0x1bc2c989951636142498e96b3197108de6a7886b15ce0e6c0458fc5146e2ca45888ac1015a08da6a7c86b15ce353c0b6486b9526060459487b501162c442e7816d10d628dc2af8b1b1d362c9c2848ebd0d2a434c81090f69d7b05b42c98a3701162c44582806f09ce4ba40448cb89d3728dc0458b110d862a4c0c087b50b9e157c58d816d23ae2caca6491351252427a743c6e50d1a1d926e6d0210df936d61f5816c8c0f140c3034d4f83664ab25b8c1b12dc521ae0b683ab83664aaa1cfc0f11fde0ae211bcb110df6033c5b88d4282db05b40a48b250b0e022c6da88e1215e08dc5948b110b8e05b41cc839f16561ecc1e983730faa1b245604237964a022c5888587164e4f0459486c302da424c59587b32d5107de10286d883a316ec2de836882db05b45948ec902da2ca4592808b1622171c5738a93267e3af20b6cdcd164a161c573808b162205a41d1833503ee353c0ab8ad507562cac74390a521b628dc5828fad00de54fc47187711d3221ac42287a925820744b7491570ce22aac11b816d18c9353e5928587140e2cac6a78e87874605a4592808b16222c9c27486c3278231a44728b1b122a4fdc51b929701f22aac0d582cd0b7a5bac3a64dcd964a161c0458b110b8e2b9c5498db5267e238459590af07ee54ec5604d8b836e38fa1eac1ad07a90976aab921f2a16097417380769a9f1ed40458b111d7e2a4c1d190a529b228dc56084eb0d92353a61dc4ff1f824f8c61d4bf7a52e02224cad103118125b61b993208fdf198c3d746218eca12746e684a2887b164ca51934d002e18840e5800f03921ebc34e80830485078e16d93b082730e5caa2408b88d2022c0f181391649078e51b81e30ba6164c7e1916d24d63f843d784cd036219c45498b0511822c6a0f1c46901162c9209cc5d32f2d04562e487b50271022e58881e317ee2c9c4b68af701160d042c38115087a2a4c97b8d8b222653bc0af8b2914e2248c46f962d0bf21fbc560443d92da2bdc5fb8b2701160eec2c3915d1652577c4758899252e57345554437867e0f3208ac96d15ee2fdc593808b0bd617bc51b81bf09ea0b3c7d788df11d62394538883d122a444c54983bb02d24ac48d991ed03521c042dc85bd01aa1d3408a91610d7e02a458284a3094a10dc21e857a92db2fdc593808b24222ca42e493a311c242bcb328ac107ef0e9474d408b9d862cac3db8bf7164e26444ca85ef0b0e05a47438a3709ea3ebc46f88e311d623941db90d5238e20f448a929715560b34036896d0232035405481ab0b5a16e42de8ed916361c146e5874d160a1afc2ca808b07ee248276ccfcf259647945824ec9876e5b8c94b929d01ea2aacbb68ad49d0f161c59587b717ee2c9c7648af707263b643fd893f222a271474385f89db31c04382966d16353b26bf18ec39d862caa2aed4c911be59d42ae855b22f13b0e549839717ee2c9cb4194c9127e237c6fb8faf138a2c6c51b913f1609362e54987b5227a577a5fbcbf7132226546c583bb1c5d362e7618af717ee26441a08a9325ee060485e8ec897ef263c4c98ec315ee2cac76e8b291db22a4c0b483930bde3a5c6c58ad5146e06fc5fb90dd09e2137c58291e716353b761c986109b170d046c54ed99d862bdc0c090e129de2ca474b8ad49d93284c5944ec399062ca475f8a930746436c8528b05146e5a8403788e3238e4bb494b8b1b155602248e88c97045e32b275fd4692a662caa75ed21116552df62df880584162014af682a32e591fbe06284cd0bb61bccb0f8b8516fa16ec3c887ee9ccb059407280769b173a5c4f592fd1cca16ec22f90d1231a0e1495380c51b15399697e86951cc93a6ea6c92889d2f176c4f591810f161e442b894f90da93a1e26e8b05227e2c6a741c0f507b139fe05e846103160394b1c4e798dae5cc2063c0c72a7139be32590149cd71a543af4e658dce176c28c915f26721272730c1bb1c7d3146265806a86cb031cb0b41e396222b9c1b285ef1f662b9c1b28af703c62ca45498ae718a242545954c519326263c1ca861083c70d944c889950bde46140f18ad51f662cac57b85871526057c1ca892318a1078e3df85db05ca0de43c892eb2eb227a419186ed03c53146b518af686cb161c8498b2b02922ca41b290c322e6433c0d680d515aa28dcaef88df277a4a5c58d8aab09be0cf403692d3164e436cbce43658bde0524594836521262cac2f785872bbe238485787b30b925aa435f8c51164e598c560837304b6594c14d80c5036d31468498b2b0f66161c2f795df15aa5aa435f815711c242bc2e490db255a314458281b71636135c28c87d31baa0c247ab46d58daa1ea272fc33f2b25397636f825f0535396e28084c486cb0e64bbd82e5065e0dc41b290d92712099c10682a3036e051cb36806b21f5391605e91ae8f8315c492c472d900e200c39687270f82391272cc57925150eae1d592889c8b43ec7df4e2fa4164a223bbcc7d21211dd60af83950f665afc3ba87770676223c44888932172420453897ad215e21142ad87a302fa05fcb3d968b22ae468435080530056204a707c1812dad18463d985c90b0e4274aef90d711be238447587a10f46435485788990ff65a2c1e386390d4218424ddc2c9067e01b41e490b9112615a42ad91cc82b7056c4dd432d865a19b20add00902b537ee38287b30b9e)))) (q (q (ReplayFast.packedGroup 6 0x2cca5c4cb8911061b1c58b4b898d8a4c8a5abcbb50d7e2d5c5978b1315d22a549d68b3096af2eec5d98b8916ae2ee42e794c91b692ed66fb8f6e96db0604acf423796da2ee411b8bb49bef2cbcae48b129b031bec13593eb0ca23b6ca0580911ee202bc5b9d00b28ad2db69cf8b730d862db2643c6170c461bda1fdc3fb1b0209b4954493b8f6e321c49d8df6a75f134c91953ada702532449453a98b1e4ba29cfc6c50d922eca9cec3571d4d4e4e66a827d1b5d4e46096901a9e7b09e479e538b84d6320c1c553878c2e5f0a9c2c2f91a194dde737933ca6e31b246a1532581ea424294fc357243d4a1e9da93b302ca0cc2923c1b72ca53d7e37d8f8296bb557c7af89d38cce40fa1eec3dd0e0a4c944e98569118624f494f4a5b8f1e491a524cb5d149201cc52d4b5d80de01b45ae510b8f1e055a784d6ab2e990396aab80e5250d0e761b9839d07a537ee2698dfa87fb27041fe418382c6060c0d24f0185ca442a6d1cf010a763c22286c50d1b454c1636c86e5040a3402942d5a72712598284cc0f104b60eb4aab4a15a13228528f7c58b0ba24e9c06584b713851c36330870c8e1300e438444678b6a119a20dc4c30835368e07c8da29cfb18c473e51b3818a47ba59ccb3919cb09f46724e47823a4c1210fc21f2db9159e1f191b2850f0a1c2b34c5f805a317a57bc4751c8d26be08d89ae94230edc942470785121c1a505c02f14211e0631b8a0a8e3f022c57b471980921e0238ac5050e291c4e38c87130e3e01ac316407b877201ea404c3af1011101e3098406a6df107cac044678b52119a82cced720b1150e32a854283fb024c0fe52458c6e491281cd0390fd142b61cb90aca6d7141cbbe4e1d8cba3872460c4db118129f61a4820114f91a161db8684a0ef41dc18e911ea6cf32c4b2c90c48e3b3f6438e95e0a6cb12ac760534f9e1e3dbc3a18f6c925748e449543ff82a20ffa943c201269e4a1a7dccfb91bed4d7e1db8f66a6bb4e9c5b58298a367186431491b2a6b30b3c8844c5187c60f94628413f827e200a6c1c78f0aa617643df8d830fcd4d4eace9512a69f42145b58242a48f43a4a66804d248d49a61d6977b24d14d367ec8fb70c5949a64c683ad2a2249a4106903b02d94d0e0ae8172a67301fc20752478ba2164c7f097d3203606d476e92468d671ecc35996d6a66f0cec6e35335854e0a6a998c2fb1c654cb62cc919282db0b94a8883ad039605b2995c7012f594ca6035850d098536f603585e91b794c762c787932d4d431665890c4a637057cba1508b8a62418484546bd8bae1af43cd9390a62f0ee4400977b1e914bfe3c2879325e14bdea6a92f19e925702975c5312e794b760b483b72c361e5c905815121d1177e28480f90bbe499a93ac169075e49d28ccc5d124d614248b18681083a3f8a038d19900e14b6e44c95cc9cb30ecc07c8e59098947368e68ff4a2eb163c3cb9174a5b301b419f8176a59b223cb9d52c58a6227b42eb92739fb249ca953c2af1f154a767ee86690af54a668b896491fb14a2e19d9193a1720f1c2b4855b232548964449224a45f1e5c4f3d22f13ce1eb292cc5312c1a4062925c5530f1e176429885ed030e1efc90c87eb0fce0dec80b8d830a9d490610c8eb2a44b22441e3521d898a01aa90cc5ed030e1efcbcc521783960734159520b82d246326e5c5132d39160626c8893238e372a259c581099e12ca8f6c7b32fd5479e03593a4a3cb09c4b4545e18bc24bfa190c3210645476e1a883570661442e1bb910aa39b19b407c86eea36732c41f2921d00d5462e035918b0f4e1a2c3ac87e70b6e472c00b872aa35f1a542ca94aa8907120c06751a186760f328cfc3bf1f65467638296d91069466e0df8e28a31b0edc198833505ce082cbd9515f8ce655ea89ec24d057144762ed911c8863102c21844a38f36128425183f52531443eb0195b6a217077ca568321a33e0c8287fc4fd249543e64489158a1ef466c41d50f5a3224562875c0f92cd5434e0c383b326b942f62789146a1570c3c85950a98ce242a2852c3b72e5540fe3d5903f0f5d15068ed8540a0e703c4aab5071875a487c17894a702ca5dec10382012b4e174c28b8e7f1c8a4a1c03b824904864b840f0923908be127a7d7c1b9075a3ebc71e506d830e0ecc0d2502f810e43e2810c087221d405634c95d28f371bc4a2146ed8f361bb48c34fed9ece0f047a74d4f8776353a7e3c64f089d3ebe71483c11c853e2e1dd94ae9ecb00f4b8d80ca9aeb0a5c6dc829a846719741194cc59ad6331448b8d749e931cbc03590fe9a6306fc6984f398de6461a789c0ef24493bc626c8dca9dbb145c90c4ed9876257041729231054644c2764c3b9100e1cbc035977b29453b0e0779172907701bc26d811682230cfc03683cd10760442342c2012a6a487c342868f05d218b412f8d009d7f16f4a964ebda5ba4d6274dc0f9275a3f1a70ac169250a03b4033977f124127464498569239922e64e888b92b4136d6494968a9a9f4e244044d3daefe40ea4cac9951a6346cc2df910e932b0eec0b4850f0bfa443ca0085bf1c2a5f7a435c0ad1a6108de3638ac682db3f6487a862c811705b45b88c83152621ac57382371b6a28dc0b6808b162226548b1851b0b5216ac2d694e926be2c6c56080cf09aa02b469e499582da36d451b808b16222c142738a37160a) (q (ReplayFast.packedGroup 6 0x18d4281806b083e09ac04c8341186a30e4054810108fe38fc6ac85fb00b2096c76d829b052a02441288651008221c481d8f4f11f2406411794550f7e02847b845278f8e2ea429384a91e1e0cb47b5826b0f8e026405481011ab201646c78f7104b63b6c14a809128ae010443a8085111a09047b6873d1f691f1e7878caf0f8e033c6968109146628a468393e104fa3dbc32893eb0d621bf48e08a31027240249a547c7995e3c3c04c93cd1a5a1f1c4e191630a363dac1968a33275a2ebe130828b01963dbc0248bae938732bc9e68d2d0f8e107c1358f0f01320d044e18a331476096c76d936d05223a54111802d27b235649df8f690382520442b80052002410a9eccf7529164d829b6cf6f0d8628f42ea9736a60b16447b585ff09a616a41b58a3508264db24e1c7c7083e09ac7878099186a30e419681031ed638fc6ac85030bf6025c9df80cb1ed2096c0048045008e03ec6e48e95052e061c7e68223202e1bd450b864d29e91f1e1358f0f01320d044e187330f8e35640818053212a096c51f8edb26c2024c4399001106621dc06e82d7072a5d023e3c9c31e1e4f64284806b0132025c0658009001e011c07d8e9504b6434c1d98223052e1f1c982939e938709ac04c83410a4e12a49ee8a331462096c76d93e51ab2025c9df80cb1ed201141f489c3146d4f96029936101265c429eecf0f27b209ac04c83410206356404b93bf1b1e032c7b48f71008e3a5411181c110ae400412d948d1db54f6680d8f6b08060cb47b48a3314624f3e1f48a36a79b32bc787809902124f2601493c784d60d0412d8edb0122094480580aea78702a47b7829d08ea2e829e0c47308ea3dac9d9c4411ed14eb61d6836aa73f289c0378aa4a71b096c04c4139a03604e47b54ec188e63b029afc2a91ab149ae51d806f161146d604780ff015d3b060858a32975f11b47b44ba1a0123da25c3cd5912123aca5abcf711d661a847604a79a00223f23bac77520fe45ecb5f413988e611bc5d040f3878e5eb44474099827229e404c926b1c7e06c47878baf16ae06847b395a301e628fc5168393145d03ce71f81b11e1e2ebc5ab81a11ece568c079832d1ed617ec2fe9297011232bc0848d2d277e032caf78f69008e293474a921104462a8c1c98aa096af35645c38a2d145e44445ab8a3e975f3c3c71f81b122c6146c2d58f6b236a0cb451f8a2d16ae28ba5c3c10302022eba04cc09915d229e409c8e3f035a2be48888b86813304e478780991c7e06841e98fed15f102667878a39132e266409c8d59020604046578d2d007a032c04c801b20e94d2e3ac8db49e13506c7594a79827229e4784926b835e38fa784ce3f03620edc7b38ec91e122bac57d839316693c267878ec9076e3d9c71f926b059e3c22935cec9076e05a40d88c3518722bcc51784ed1ed617f42fd926b033603e42939183240e3f747b8526b9ab206ac0818101030a32bc9c68d2ca307591457f4f09947e0e4c5164db5adee3db25dcc4ed09ca28c2303c5910c0d2ebe6578ba9af1e34b253cc139031e2cb453c8e3f035a2be478782cb251929e65748b2d027229e47158af908222e1e5988b5787264d7a5a0d40d175213945d74a7389ca29ca53cc5291ed629e46da4139986630dc09c932116ae2ee45c3852124d649bcbdc85c32b463af47878b4115462a9c5508aa915622acc0c084590f66203c8564ebdaa8603c4391890d0b5215bc8d54bb9a642460a5abc139152a5ee45418f0f16833d3c86d822d042e08845dc480d925254ea196c10d020e043c5a041619eda089474a4139986a30e45ab81392306175475e8f092376164c848926f2e96296c0da850b024a04b409581572afe3c3c6ac8caf1a5a37247b48053006a023c1ef933526463d9c1968eb3038608640fc8863101a05f40b0816f21014cd65478a8d07d22a4a784d74b14b62b340ab86531b9104e65ab81390baa164c93797972e965aac89a808b0ee23d3c3d78f090ce2052c0b78ad1145632bc5348447159d484658c83e9161904e69088ae902722a52991d62115be0e5c57f52a995862c4c51c80cf015a34b209cc139166148469088b56971756147b4803508ea36047b74b57971654f45ab4e0f8df608dc7b74db594e614a45d784e11ed52eee37d8bb51edd2e2e71f8b571d9206e2533d3812696444a293ca670a4e3daa5acd2af056d2d5e5ab932117162d6471f4ba19ede56fc7b44b5997422d64b108a9b07262a225accba116b22a5c54d8a8f15322a249c087b301b224a449a8a9121aa226428587fb07921cfc7b54b5996b22bac58a8b33166a53242e789292d112d665dd8b19166e2d645774bbb97423d9c9548f6f0df63c3c16595672646383c5dd933515da2b8406c84e51b6a2b9299ac18129921edc856892911124e041a48b0b049a53bc2728adb1ed604acab74e0f9d7a14742d48f6b11aa134c39f8b211c1e2b92991cae3162e2a9c9d894c929de0b6c4948ad12a9a1f42954c6bf176a3c3c3a287391ed63dc4095933497432a2c5798afd15f62b7c9d68afe97174c845c3c1b51c7d2d669c0934b290d2d2e2e7968a96932d245c38b8b17412d265a58b5907262d225c3c395072e2e1a5ddcbbb1ee240f43558f6d0e621d1c6dac50b1ed52eee39f873d1ed63e8c7b64bb9995e3a544fb8eb2968335645a08d2c976b2e245628b150d92) (ReplayFast.packedGroup 6 0x139407dc2611ed5028601b8b130012026469680a101f601fc9e08aad1ede3c3c09c8b2d0a3e3dac2378f6927da3db43b1822504363a547598ff3203e0ab414290f282732ab4165933315f103ee0508d2d006e2c4c00480fd013203ec28f8f6b026211bc7b481a71586341c9f081392b0a48e43df915a834f4f2465740fb9a5a32bc01480371626002407e8099165a4f1c07d40a19a5a00dc5898099160e028478781a71586341c9f0827d008240247b78b9f1ed21ac432883e90dfa535c59241a7801200dc58981611ed603f4128809882c311cc2378f6f11e23da207dcac30d8e341c9f093eb1edd028601b8b071a5a32bc05080fb15863c3c9f0827d20123dbc7b496f708463db43ac8f6a814300dc5838d2d1626002404c8b2d01422b0c70786c71ede05849f186451b690286657802901fa4f1a01bc00901fa02641a081a70e66148480d8f6b01425c0c9c184f9024e04747878caf1ab2014c10291291b9200dc76d836b04b23dc41568eb3043221845a38f6d0ea63dba01bc00901424e0c27c8127195e069c290901b040a44a46e4802b023a3564787841f01364af40688e950092088c7b48f75006e2072102c0a100124e0c27c811d034e34240938caf1e1e0264b8185ab0b5a526c2c8852120363a1c06080bb205a53c47b49379089e1054824938d040a3f6c1758d7489f3002405093830366107c0d385211ed6406c39980fd1a5a147403f812110de3c3c6ac84f915e62a9c04788c9057a209c05a451d9a5a002405081a72382148407e8099068232bc01480fb1e1e04c409c8edb18f602440578a79104904e615487610ec6099c32286fc81f74f3469640a18012028465782630012069c290901b014232bc93b8f691ed634b409c8b0108423db407d8abd290a4f8207dc009034e148480d80a1195e49dc7b48d2d006a03ea050cf0f0012069c2908f6b203602640508d2d08063da42118b0108da3dbc1029129080337240b78f4e840b14847b58423005e1ccc07e834104d60a2c1488edb1d2a088c9ec94811ab2001402a811d28423acc3028f71055a0daa050c009034e14847b5901b014204e4580842908463db47b4868f0801069e0048f0f034e149c10297032706147403f85d10366049c7b58d2d10de2c5457985fb85962a9a293c1a71e1e026461a8c3917761f342ea87bf0fd6220c3f6864d0df2405c358818b180a31ea102c1a7001208146968263824e38fa102c1a71e1e002407e809904a23dac09c8247162a3dbc3a3873f1eda08147b841a79e1e002407e8099068232bc0d3841f0b225c0c9c1851d2fae16ac2d685d11ed62eec1358263023a03046ac805304b63b6c1b5836d26c209646ad88711ee2372440f82ad005649047ba42639ed632bc787800901fa02646968029048e3dbc2938d8104c60a52293c6f52ef23f1a123c4730e8a2c520d3ccaf034e091c69645058df21ac467f424780123c3c1238261825638fa123d01b1ed6100c7b4842316121d1c39f87451eda3dc47b782058c8a1aac93786f4834f026405493cd17761f342ea87bf0fd61fb4441864d02c33ffc68340fb81fa4f1c04c40a182722c040398aa68013026478780a114720cb47b5816104c234b40048bb11ab25e3c2828b1d01ae2a5471581a68013098469681611e1e028451c832d1ed64aa44cb8999013232bc0818d59012e032c00480471d2a088c556806f160e141434c825b01f6091c14b90d3040a1b947ec426182c21ccc78780a114720cb47b592a904d62c4c04c8109015632bc130841f278211042238f6f04b63da47b687551db618d47b894570cba21c47a788f9045e19e2130cf0f014228e458980ab02c21ccc1968f6b255209ac04c93c30a4a1d643aa84a91eda3dc412d8edb28ae5f547da4161814228e47878b2d059e4c8457c40a19e1e02643e380a1019e34b40b08a331452341c9f0827d00823dbc5cf93eb0d62194437e91c1260e535c51893cf1ed1058605080cf1a5a1f1c787832d02023dac71f8d590bfa17ec02c81610a36033c04192b3008242147b493e120ae2b020b0cbbb0f9a220c16380ad162902863e38f0f01320d0413580a11466149c399826122c6146c2e88f6b1d0e21bc6968bb1007a2ebc6ac910f205a3b6c51a8f6926c212ac23690011ee23dbc43b87530522058416a486fa78211bc7b7900d1ed109862938733014209ac3e38f0f01320d044e18d2d176200f47b28d590196083c130886f1db5270e0508a330f8e026412881388a4f0284519826b0f8e3c3c04c834114764db4293938d1db6270c6968bb10522356474a936110e2216c9828441088e3da46c78f6c93874e343e380a1013228cc51d936d0a4e1644054829504a2406cbeb8b8a8a4f28ec519826b01320d045dc8f6b04b63b6c1288d2d176200f47b282911ab24c4c1078e9526c23da482a81c084a3096c05493c7052a00d4a118f6881431f1c787832d1ed6028428d8ba91e1e0cb47b580a10a3609ac3e38099015204046ac805904b63b6c14d829501221d540208f71010a515c107823b10e23acc40881fa81433c3c1968f6b04d61f1c04c83410a4e11042238f691eda02846968bb1007a3564065808d04c23b6c128887110b620448b28eb313860a4474a8d8f844a07024e1cf6d1e1e0a5c9a7823b1e9e08bc55740a18f8e3c3c1968f6b0a4e11047b484471eda))) (q (ReplayFast.packedGroup 6 0x356420f8441012611f67b49369142e250c42b85c5047240044708255116a1aa423e4d8f9b023db431b82251b1e107c22094551ed223dc42c93689b1f36047b6873d044a149447884a91ed23ed4aee93689b031d6496f4c338eaa4b3a5b2c2232902014c0d34b619d2a18dc65780531e1e088c0168f692dee3dd4a40881b104633fc81188dd22ca51545abceb305463dc2527ce951e1e19143ac87190df24b3c7b486b11ee2190c76d8cff28ea50aa525c41f044600b439987530d323dc454e828b1db6508416a80052871219e42b800505164004433477b8c6e088c016885d10be208446e8f7528aa35645cf8f708c1f3a5431b8caf1e1e088c016852d0eaa3dc412c8f692dee515447a88f711f6408c42c882103823dd467f8c331ab1141674a8f0f0c8a1d64307826b0a09183e38c8f690c8617bc3ac852d083e1334111802d0d7e02a4a148a171286215c42e85c50472408c800882111c23dd445a8d5908fa2e7c22d8f7128ae51846048eda8837083c01e81292b863b6c20d8f6d08db08bc7a7441b8d4604a42238d750a5a14949a2805d0e661d5c2548d591d663dc450297d50e1908167b78f0f0bde106c7b58745007a570c76d89fd0d46081420f846d1eda1d943188d09149e08ec759446d9ed63dbc9f682411ed2293c23687611496137c3918b64840b17bc20d8f6b006e1d94102824116c213c4525441b9e1e00f47b7812928463da431d95c31db627f420d841f088e183c7b68d590e8628143bd887120023acc47c887728aa0b4c7b882ad1fd9106e0948f6f0a5a1494254841b1ab2575439982411aea1d5c02e8b569aeb00f4094937c806f00dc5d3c4eb174d356e80482511ed200bca0b8a0a8c1f3dbc7b686311e1e1d0c0238097023e03341418edb0d46342475982af1ee21d74a2a865d0a5223d4254860e9a13197c33c88dd2e1930dea3096270e1930cea308c0985423aca536d4611d66028408182d48caf3c3c7b78f6b04a2282c7ba8f691ab2195c71f8f6d0eca047453646a78e6a514a33ac2d510f621dc47c900104aa182c3068678845b00a44158821045a02ba2d1c029236a56947ba446b904202bc0028074868b3b6c04883451ab2048c5cf8f710e7a1974a2b887111f219d21a2c635012229e423585c7006a30cc61b9045105220944088ff7200245941f7825528ae4d8475982390d4e3dc446f82ad0b460d147b34c059e1e34b47b5810d177209ac683948527d63db43b180790552023c6ac4bb988de043401a8b8b0172182c31a88251eda4004b8c8af7a82a3b6a53ac41f278218ec57b827d119222945c58a79020224147b580911ab229d476d4baf9ee24d7c76d4ba98f02089442e885f1056237482294551ab23dc40918b9f8eaa4e3a5c5c035021a11bc99780b894f300d4baf83ec94eb111c1548f6d1cfa3dc2532c23111f2207ca2a80751eea3dc44eac05513874b8c6ac490d883e32bc08488c91ede19440e4803507ce3dac227846f017220a44128ff720020fb4305863f1ee6505476d86b127d60a1437e86830d322754ade93e6919300d413e847515ee3fe405c486f9a5a3c3c08480351d2a4f8411181c129022174002946690cf515c76d410b821611bca16486182464aba02bc08f22ca015c43347c782460212293c03502c2149c41488251fee40043e38f6d0c6a10841f647c78ea65c647b887999db60244a2b46c79d2a0704346c2211e9d193e20b852c8bfb024401a810d0a4e01e44128f6d20020db42c8d4571ee1147669680351e1e00242f78e9527c2147442e882b208a356429394091ed5149e0868161017114760e08781041e08447b68eb30c8a453a27ccf6f0c763c3c13e8035001217bc292841b1ab241144168815242a1c8c7b8441b808201649dd82410109105e0968e3e86db198c12091d886d734b40148f0f02123a549f082230c861e6405c42f39ed600a408480090bde09f431d8475017220a4412882d1fee20bc40a9047242a3db47b887570a4612a425e8d5900a6023c06f422d800a357209cc3951ecd03a61188109284e3b6c01484270c6a515468888fb1d662084b6f80a18542356201bc03709d254a203cc42100f1026605c8ffb2e2901e62378635285900de53a84ef14c9002604c8009006e2664589899701423c3c09c80e9045a01fc03c807d02362ab481d82f313de3a541128f6d0d1a1d4c25d42f38a3e3dac7b795d308da4fb47b4422d82720024074851f1e1e028401b899713320264657822d06d61a649bc87630812193c024892d0d56105420b862d1fb240ec3c486fd05165404179836c86d72ab44f782231d2908b66578139001203a47878037202a2ab407dc22d1e9d03a609c80a1006e265c58989990012026458380fb0252046c01e8f6b01d2106410293131ed210847b686450ea63f64486841b00be309414586d905e63022102cf6b1ede1d94236820484b3193c96340fb995e00240508037160e03ec128c42908463db4102c6571ed104e678780a1006e265c589899900120264596813904c23dac3a2874709a61cfc1028f6f1eda2c747b8807900fa19143318465281600949678fd90dba0bcc3b74205995e04e420f8037165a3c3c050800901320d043a287470e7e3dbc7b68f710c8a4b3c135828b05223b6c74a8223005a4f640d3cd59023a38fa09cc037165a02845898009160e) (q (ReplayFast.packedGroup 6 0x289c2028a29186631ec7b886b101d23da4ac2954b04c110160848029040a00242f7826b050a091c2d18edb104a35640489001173e16421f7c41f099a34b4102865103921afc00486710eb210fc9f58f691db6341c04880af105220947fb9001282a515c34f860b1ee20fbc331823911ca24543a48a3b0a0e2dd41dc873085e732bc78781a71a5a04240148205009219448048f6903ae3db4b7b863514ca20a41238c331ee203a639e80e8848f09ac14280af01223b6a0ebcd2d040a00242f7875927d6148c76d8d07012202bc412900128ae3dc481e84bd041e08f45c341a780923c3c6578205257a0a44023936313de3b6c9ef92711ab2069c0eb8f6b048e113c4969585082a098435586ad0ec6456cab042618ca2072467086fc84a32af42688abe848f41bc11e8f711d661cfc35284ab186d075e02482050522098406741a780920814148804701a202740678caf001209847b58251160213a44e79543161101267878caf1d2a088c12380fd05e6107c20d8f6b009234b49f0886f045a3da442e9425080a50c2024ccaf048e0bcc20d841f1d2a3c3c0eb8f6d089e01240d3826b247633fa0d3c223005a069c62f41d788363dac7878e9504460814004864503ae09ac67f8c93184a344c9ef809b0d62009437c804926f24b94235caa709a22aa20ebc41f1d2a088c016846b1ed2069ca1481d7080b19047b98fd50809069e42e8821034d11ae07e8b648837107c07e8f0f1d2a088c0168205083634b49f0886f1ed210fc7b686370f02299442e882908d5106e7878e95044600b408f8d591eea206c40e88232046216446e841b1eda18dc62f916528aa2d5c67f441b9e1e3a541118719149e3da413581c085e7091c07e8caf1e1e3a5411182f31ed6106c69693e10a0a3db42148781045a2172282d3e11a5a03f47878e95044600242828b01045a13a4294c87d05a91416111800909c613bc55386971629106e1798f6b195e00241288b0109d2273c584931905e63dac657825100122c042748b09139e3c3c74a8223154a091c07e82050ea63dc420d8cff2c7a41a220dc20504b23da41118abb0382219ca4042f3848e32bc7878e95005a081400485ef05e634b49f0841b1eda14a43c0441b801217bc102824705e64f846968caf1e1e3a54111802d0c8a14a40e081d71ed248ac202cdc9060a3d3a179c0fd195e096408f8d5905e62d847b642f380a609647b48f0f1d2a088c3ac8a4f0a4609ac14584a903823b6c42b809328fd091e6578f0f1d2a088c10280090bde091c69693e1021228a45198a27080a107c4378f6905e63dac11684e910ba28ec3c086991ed90bce20f843f05e510160048a330b8e081435f85ef1462138c2c28f6b0be614b447087590dd222d48578f6d147a109c91642479d2a3c3c65782050012033c1358247083e10147b5832d146613442748a351476104c5258d28880b3a5478785ef0a0a0bce7b6877b18bd091e7878caf040a00241238f6b065a09445184247995e17bc282860f1ed908161028d2d1ede0024787827d05e63dac23982470ec21d9420293ed1ed218ec5c584d70e462c3a202c2051a5a3dbc787827d05e63dac2398abd053a091c3b2864b0ec2106c07e8caf026200a415780b91d6620a410c8ff7154e282c0f08699080a3da2179c41b05e6105c657436d8eae0db2179c4cd083603f41028d2d1ede3c3c13e855105e6107c4648f69087e3db411884f989f2168c6ac42f3840a34b47b782f31741154669680291ede3c3c13e8e9504465d4c294c85d105646d46ac84f9824a38fa20dcf0f040a34b47b7841b1ed60cb42398a328837106c6578f0f040a34b47b780090bde14a414e94231ed229d427c852c8a53106c65782051a5a3dbc787827d001217bc5148abd020211d49e08d591ed214b429293ed2775106e1028d2d1ede3c3c13e802902123b045198a291ed611d49e1829b1ed2107c21f8f6d0e8618c41188d1114763acc151875c840b14a41318529176200f47878f6f001217bc06780cb0136027414b820508363dac1968745146628ec2689267146914a67878caf01f63dbc7878caf0aa24af476d89fd008e14a41308f6b0e8a03f45a38d590cae0abc75980551ab60b5420f887b10ee207c8008075000651ca32bcf6f1e1e3dac3a280090ec22c5426880f1163d14a600485ef0196023404b8d590206014c5028a3310e64004419887701be037425484d1031e3dac294873305ae0efc7304551995e3c3c7b78e95005a088c13d855110ba22944108a6d04c23c3c32b841f034f3dd40d34a6d995e3dbc7878e9504f6088c2a8885f11ba217441088a5005a00242f780cf052e026c06580491ed2282c7b58a6d1ee236d47b687432dee3f5c7ba89c29b6b1d5c7d5852d1ab2107c7ba4a6d995e09ec111855110b221e442b90230e7229b2050c0a11d651aa67878edb19fe511223ec28b1db609ac9f68f6908fa3dc43a9868d006e107c9f68f69128613a4354447d8e7e11f420f868d0d534da44a1885909d6517223ec03d0882083c108808500ba3aca220d36910ae408c800970b20c63acc6ac823f2689033674a8f0f007a1afc05485ef099a04a46c08f6d044a110497980cd1db633fc0468d8f1ee21d54967852d0df64f8c20f847c888317bc0948d811eda089426686bf015209ac1458edb1b1e3dc43aa938f0a5a) (ReplayFast.packedGroup 6 0x3db47b48f73047a013c21f95490f2e4be2024cf6f005a32bc787804904d627f404d80d11ed6028435b82a304d20a9c75980cd1eda1154a1a821e814332bc0688f6b021e1d1400484691ee21a8405f8ff3041e040c7b6863108521a9c47a88fb2046232ca3084f70141040e107810f047a3acca308c37204612ac43b8d5905b203761528fec81a3026c657800908d212347b480bf1ee21adc1518269054e3acc62a8f6d019b192c918933c817f3da431d8caf001211a405f8f6d04625bdc823965d0d4d02fe3508739005e18ec1ef800908d2304c11e8f4f1d66070ca30866110c621a447988ef113e223436583ed07e21c2c3b984250b9a05bc2a040499ede3c3c0248f6b0e8a02fc56287610eca00b46578f0f0c96304c99e820f01f6034476d8b470562356205fcf0f195e01247b5810f1ede1d140168009018a0a0c51d8edb0ec202fc6ac8053140a024c5a388732002086441988770e423acc06e82d7147e0ab409c40bf85620332024cf6f005a32bc787800908d212347b4863b017e01247b6874304625bdc82d904680933c3c7b780491ee2192c609933d041e08f4759805501a23b6c07d82b11ab2417c50240fb9e1e3fb41e98ab881a3026c35b8269054e42347f68ab8817f00242468f690c7600b46578f0f08d20a0c76d86a3017e3db43a188a1208d02fe01682831db61a8c00480c51e1e32bc0248f71092202fc07d802d1e1e289c0ef8f4f145603341588d59067650ca066cf0f1fda0f4c51740bf8cc61d5c016864b195e07247878009186a30e40818e3f1ab212f405f8fc3036e06840cd86b516e902fe7878caf020635643ab806f16120b3c15883d315e101262468f69005e18ec02381c908d25c5c47f8903204640047fb946107da411c759841f1eda199c11e864b1b72304c34e80bf050613fc76d806b140a35644748061055600941738938805b32bc787800908d23a5401682230092033469693e106d604247b480b9091620a4412882b1ed6216c408900110fa50a4304860b01a23dc457b82a905463564a268eb281a304247dd40cd9e1e3a54111802d08d2124c24c8f6b1ed2043c321842312860fb467f88a710463dd403a8d5900aa3022024c00908d23c3c7b78e950c7a09ec657802d0446236442f88152e2e3dc442b9001204603346ac8053140a012476d40cd9d2a3c3c13d8caf044600b446c885720460abc7c28eb280930a8c0fc8eb28013012410280091e1e0334328804101a23db40eb8f6b065a1d1c0b0822d03e201fc5198a3b09a21d8c3918a34845b033411681d7040a058420f8d2d1e1e03447b68f6b0e8e0cb413582851db60244236867482c308b469681d71ed603447b680cd009240240b08f6908422c02116c1d701a203340248205052227bc116807f019d075e0688f6d0092033402082050ca23c3ca118f690c6a091c20f81d7186607c47b8820f04761cf432e86791d6623d4130d02303f5075e123841f00920334a118f69040a075c69680d11eda18d42668f0f001217bc13582850689091e0248417040a0334328824718663dc47878049008207c411d8eb301a23db439e820f03ae34b400485ef0a4a12a4130942700ae3b6c6ac97cf054a3fb4517426180920334020820503ae34b47878101255e3562123c049001217bc3278205009203340eb8d2d050a3b6c048826b28463da401a80d11eda00242f787330eaa3dc4a2b887310ea20ac44682471f6a03f4254852483af0a4409480ce81a303347878049040a5c64a4293ed1db609ac1488f691a5a03447b58c05083e149c2fe40d1840a03340249485052234b49f68f69006a00242f78d81088e03f40eb40cd9e1e01241028e95019a3dac0688d2d27c200cc1308f6927da23c47b6841f0e8e1e0411293a110ba217c7b8882b11ba41147eb89c284c33a54019832d08de02e40d3c82910b61b1a068cf0f019a3dac1968e95009208140048bb1007a35640d38f6d0c6e1d1c112822d083e098406780d100fe1194235426184d60a2c76d809305aa21ec43b88f9200243b433c422d9e1e3dac7b687470092081400488f11ed210845808b092632273a0d3c049019a3dac74a8f0f040a0024131847d019d033674a8f0f0092081400485ef019a34b49f08033034e107c2238f6d0c6e2ea20d3ce950012012410280cd1a5a00cc9f08f0f0bde23c47b486c70a3a217442c87330eb21d5441588791eda3dc482282251ab2048c6c78edb054a3fb41694049995e08140048f0f0092069c69682f31ed60fbc2028f6d089e08c43a383e12b0a16348588453082a08b413082510d6231ea116c3ef083e0424135822d0a5110166578049034e34b41798f6b07de081432881c91e1e1014098841b20de130c27c8c7b0d624fac04f86fd0d321a0c5c0957123964f2c15282ed2b7a332a27cc2f31ed63c3c102841b20de3dc439f8caf0092069c69683ef121a2b14b268f68883732bc02481a71a5a0bcc7b583ef1e1e042401482050ca207241358285048e243476d88251ed2024480083e12b0a515c7b887530cc6502c3c486dc880b3dac1f78f0f0212002451984e914761a6407d8a2687df40247b4846f08462c02179ccaf1e1e069c69681090052012410282f3083e0fbc7b68231080a147c9f58d0709f110166578f0f0092069c696802902120bcc1f78f6d0462107c1028651129a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124759821b0cbe03744fe82a91ab20a9c0839165204621dc7f682d881bb037407440cd85523b6a024cf6f1e1e0abc6ac82a31db627f4066402f827204a43b28f6b1e1e3dbc7b68743005a3dc4350802f04d627f40248eb3043601d69b289af1ab101267b88f6b00120a84024402f9ede3dc4350812902721d947b58f0f1eda1d0c016802f001211a403a8e7d023623fc40a88ed10fe0584759821b0e1a387426d82d482c301647b8804108d208ec042841f02c104a67b781391eda18c47878743005e00b40048469025234b413e820503ae3dc44fb8eb30436197c0688edb055235640fdc1012835075e7b78009005a00bc09c81291a5a0814787827d1eda11a473e88ff120a408c41581d71d66086c0fd41d780820024234805d0476075c0428d5901fa023c05a4205805a3c3c53a93b282533dbc7b68469042e081409486311e1e1d0c234821f1d66086c32f80d11db60a0c15380fa843f010402e823b0101085e7b78f6d1e1e3dc410b8eb3040a086c73e826111fd085e09480411ede3c3c02e823b010a107c0b0820584d625444fe416188da387209cc02f039200b4004864b290a04e414d81610cc6066c35b84a107c24ffc31681d18f0a41ea0b0c139005e00b4b7482410c9601040048c3518723dc40b0876109424ffc222869d080e3a44b3e41619ede3c3c39c81391a5a00b4017948504d6090432580410012111c0e88eb30cc2075c6ac810102c2404a0ebc0590f8d0746223805d0cce021428c869c827300b40179485048201047878009018a526475981610271070e7fb8fbc82733dbc787802d005e04e40cd8f6b290a01041208009018a5264759826b08d20374a368d588337111c1b641399e1e00bc0169485050601041208009018a52647598f6f1ee21ce409c8761155e058610b8f4e827300b4a3b8d74821f043401991410f0103a66ac82a91db6034635180a1a6aa5c32017cf6f1e1e00bc7b5874500123a5413d863d08d20284759821101a23dc406e8d5905523b6c35186cd11fe240c800885b28e6000c46c40dd8e8a041c80982d5113a5062068c21104f618f4b8a88ff1206408c42d944700022362050cf6f1e1e00bc7b587451d2a09ec31e800908d2028415782a31ab23b6c066c6a31fd22812050cf6f1e1e00bc7b587451d2a09ec3b0807505420a5c56240759ee23dac00480499ab259ac2558b1e805f3dbc7878e95001211a40178d2d053a012475980751eda1d0c1128ff10d421a8c7b882a31db501260198f0f04f618f400484690422236442b885d10be400441588152f9a012203ac02d1d2a3c3c13d823f0d1a2a72024d0452e2e2eba017cf6f1e1e3a5413d863d005a0024234848d1ed200ec0178f6d0e86089446c885f102a2374786402f9d2a00ec7b78f0f04f618f40178eb30422236442b885f2046400440a97171ee2012476d9473000a512a024c2a9289e3562017c05d047e35d2016cf0f001211a4657802d009202840178f6b021e01d46968c7b019a3db4118842901a235641508b831d650346014808f2dbe569405840cd995e0024787802d00920284135802f1ed601d4696802918f6043c23480cd1d66015410c80d11ee20aa46ac808f016212b441440d18432002403a8d2d0052043c234873f28c2218c811882710ee02c416c808f01ba3562066c6b10ca20724333823d02723a24b878ff3098655c414f862d05da07448b5849e80eb043c234849913de3da4107842300ea3db43a380bfaf8a411a017c26b0ca2072400484690916124c7b48d2d18f600bc08486b1017e3dc43aa82a91ab2014c04780b1105220947fb882f208e3db433180df09520a9c5ba40bf8d6200242498d2d0212122c7b4802f091e11a40748f6d0eb2446c05f8eb328c2218c41380b1011a55c43df87eb26ea100205fc6b12236194411e8e892e1e465cab840a1809200b46578f0f001211a40508f6b021e02fc6968029017220a44128811103e400406680d11eda08c42148d5d0b462752068c009005a01247878caf014202fc696802908d23dac08780b9105220444129001019a034476d94150c1a04e47598055043207fa09cc7530cc61aac32881c9055e08f481e81039f9e0ab45ba40d1809200240168f0f195e028405f8d2d005211a47b5810f017220a44088825200203343a9882f050a0aa45018d5902620a8c3e68053011e3acc441821914aa168c26b80de819b34b46578f0f1ee2518475987991ee23c3c6578f6b021e0a141508d59026259ac2558a52817f32bc0508f6b021e00242348499052227bc7b4842300ea113c55d4075805e083c11e8eb300aa01d440d881d2046227c1f6860903fd028600484690916124c7b48d2d005e042405c8829104a20447fb9001208e3db40508eb300aa0864a308f71017e3b6ca0a860d03fd02862498d2d09163da40e484690cce08f47d1841f09f60fb4035860b0c7e50547b98edb0d6243ec9f34049805a32bc787800908d23dbc0248d2d005209f408480b910522094416881120022054be68edb01420334696827d005200242348109017220b440a88251052204480097cd1db602847b5874528320a8c7598219289a4d7a066cf6b1ede3c3c7b8971528c239f431c8eb31eda3dcc11e957d08010286234827d01423dc405fc2a91ab2014c1518eb3043207e2050d71728c239f431d86391d66) (ReplayFast.packedGroup 6 0x5cfc4098b0b0d822c5a131c2cf04810986577931f15c9091e1ed8ab08483057c4da423f98923252116c5cb1c21087e16189b4842f47941a44211872a0cec0a5931b0b42464a102c5cf162107fe0378b0a83af569c55941a7867e057c1ca959083473b7c13a8f7c834313a452e419b8c26186c37e418997562eb45d984cf176d056e0ad80d282c32e8c5a0415ba76e170209cc3e307ca4872009c013257104a62118a1682371e0c81c410f8c9a5cba083c12b03450416367860b0da502fe21380be82070104aa4405f80be023a07dc58f0b2a401a074c5ab256903862d692fa81bf165404440dd89e62e92066c06d123502e605c8e7b05f6362205cc2f9060a36ca05bc58b02b502d632f8676813f01bc58640998c3a5d4204bc9b70f51023e2f697a2811b059c0d540859fee27e203ad0ff0ade4f5a02ec047009e1292001c0b5000602e202cd76113fd015e06b84b28067057c0379156805f06840de402d8d4609dc81b400980a6041406f4005801211a4787802d005e00147b580570066010432880591eda1d1c03a826b03e2083c11d8eb300ba3da424c8d2d18f604341548d5922ca408c43b82d9054e3fb202ec65f0e8e18d4210805c80eb3c3c0028f6b00b23db43a3803300ae00bc016800908d201d4696810d010a3b6c04880b5105621f423682d4810b19440208285055207c46ac823b1e1101d6787874708d212644f78f69041e08ec31a84211d66197c02ec67911ea23dc811889f03fe00041f640598066015c0028f6b005e00b47879485048209ac148903d1a5a107c2228bb91ed100ce02b80051ed600bc78780091d2a00cc7b6874700b24f8467f82a3055212647598d591ed2108492240599d2a3c3c0198f6d044a00147b5802f001211a404740339d2a00bc02b86ab000a002461a8c390c8a198c3a9803304d64f8467f88810552122424d9069039a0d843df8b750fd613141f1908880673c3c004802d005e015c02e8eb3042200147b5846900b23b6c03a8d2d0066043405c8829104a216c8008fa70c16537203acf0f00ba3acc1088469093200f47b481c11286215c20f89091ab2046c957405d8ea6198c32286ab039608fc81e82af0205016602b80051ed600bc787800908d201646968033021a02e4414885b10220aa46ac82a31d6608442284059986a30e4244849b20d20a2c1b080fa80af00147b5802f005a3c3c0048f7109861cfc042826b00ba0104328948503e21d8c107823b1d66015c76d8d070d4a01d202bc651008207c411d8eb3290a3db4aa881c914060234696810d00b23564255805680b3016404f80252ae2062417587bf054a0da2046d51120d101761358f711e1e11a461a8c391d2a4f8467f84991ed200ec321805d1eda089421083ed2cba515202ec49b091241a41b0805d135e0aea02ec645039a0174150808c810b00147b58f0f1ee21cfc017802d001211a404280991eda02dc76d86a5012e12644f78f69041e08ec21086351a123aca05bc0051ee2021404c8763005e3dac787873f050a2b1204cc0051ed600bc0168f0f001211a4b8c94851db60a4404bc6a51a5a5054086809101ba21ca042c0051ed600bc787800908d23a540428f6d044a023e0878d2d093234647b440859d2a00147b58f0f1ee21cfc0428d59020e023cb8e8eb2811f00147b58f0f1d2a02146ac8107005e19147b8873f011e1a34354408f805a01740e58f711e1e35640028f6b0956041c39f84c3005e0024234829f1ece0234696808f016a2094415882f11da21f4070870f072a0b5a046c03d20d240ec25d4085800a3dac7878f710e7e00bc016800908d202147598211012e34b424c808d1ed23b6c4a1841f0881025e019810d204a02e2046c28b054a03ea042c00509863dc4016800908d230d461c82a11db6021469680330091021611f81cb007a025c9a2900f087611242bd4005805e00b4787800908d2122c2498f691a5a00d400280410ca202141358c7b290a07c47b6823b1d6602347b882a91ab2023c080809922c902360168005005e1944020808504d607c411d8eb3041e00242498d2d09163da401a8f0f08d202346ac808f0202514404cd5bb016102360168005005e1944020808504d607c4aa8800909263c3c63d809f2b4e55c2042c02f000a19440168009092634b42458f69006a3c3c234808d1ee21d54355819b1eda18d404c8edb012202dc53c8829104a107c408900104aa18340428eb30436400a042c0410392017411d866b010a0ab42808b74813300b4002808d1ee2066c7b6802f0ca2010400484931a5a122c7b480351e1e0a1415481f11ab208ec82291511d65023601780050ca200b40208009092634b42458f69006a123c2408f0f08d230d461c80491db61ac4b8c82851eda07c439e820f01f60d8413482a5011a3564080941c809302445b980b6800b00bc004849309163da478793e1034e00147b8802f0012124c9f08d2d09163da401a8f0f08d2411405b8d5901220332002c02f0012124c9f08e951a5a122c7b480351e1e11a4363885710ba408c4159045016e356400280911db60a847598211288d00be787800908d23dbc09c8f6d0e8618c40948f6b005e34b413e810d01323dc40248eb30436197ca0d80e8813318c473e8099120a000c06ec82b016900be0948f6b1ede04e47b686311e1e1d0c0048469005e)) (q (ReplayFast.packedGroup 6 0x45247e185e700b60da457f918315fa2bc44c08a2f159a01bc8f6871f0a62004c0b4929d197d0da61c385d30b2617fc26693d722e603541b48a35147e28acb78833b111e4a5c15283cc86d30e1c8b980d50ba6164c2ff84cd27ae3f0c167851d15ba0da459b451d859e147494b852700de045c41a883925a62254ae68aa88a4f2c0c5678aa52de24b3228ecb0b1642467441d405b8ba6164c30181b527ae01ac8a48fc315f62ccc9358ad90676389c593805b1959143e2c985d30c0606d4282c59302d211043d544f982be01bc95f44f78ce6318226dc37115c90666a0092a7033113268c18afa80b7061c2c585d3210a016a102c5cd040912ee22c8705117111560a58454895b179c298892b014a2cea0eeccdb03ba379a251c7b706911286a3d82b8812b0254a10449f8df655d2246c33b05d511160a5919085d7470c175443b867e0b6202dc083002a005c02d926c85d70f1c4e890b881b3036402f8bf681b305a4a7c85932fc228b4175848d15c5017e0b494f90b265f842f380d905d6017c2468b1081b305a4a7c85932fc212341db8a331d36036451a405f8b0617341c9841f0f660bdc03482cf2bee547c49b888f1122224c3b8877321aa42bc42287ad24b65a2c2228447087615a439b857b02e61c2461f40138ba2164c84285311f86004c02f808288032a2c5b78400891b05a42e983b7231a4a5c1988335007a0224174820d0a1e128a072c15f031e01a489b82ab0d86173c2468add06764afc12d958f16560e3c37f95e30246555c072448d8b9e1b0c0af839501b2563c19f833b153e4264569402b95b62cdc19d802a86db057c034932308de1ecc1b68121091a2b8c36185cf0506563c4948933126a0cfc86a97ad1162226455087f9079201fc2ad85650e7e1cf42198ae0891b1ecc8be8181215a299c19f96d711122a9c3808a7c88df2bbc5338b1886db4c8c237850b0c0a16a42e1836d15c60a0c52c932b12510db60c7836d03021acc856447d867e3bfa237c7b308de2b94382969f2dae5cd43fd89290b36167c165893d2d162a84461874500fe12c42068ae088df01a48be818122125484a64833f2dae156c2b288a90e0a1cfc39e8aa9086601fc581446ba64611acafb82cf112209048578aef08db0a0c571446b945a299c51940e596322acc58686c30596139433980e52b5d119627680e486db44241e4917b06d9116e0c0893a88ab173c29f89cb11a2167449787d488a706042af44518f661c148ef8282889f165c83f42c1875a2bfc57d82f706ee0b94a88950d157241ac16094e315ea142c07884c9098a0a8c2dd85bd06dd10161c3840507111126a95832e85bf38c46f98c751ca21d9c16f8a0088830c44859419595fe2b7c99194c9032a24a457a82832bca2bca214c2cd0ce622b4778422b98d638841158de6884b0244c01441bacaa2bd220bd07715e110561c782a6880f3ee4964440586ee4c8ca438ade87e30a0c38283f088032a2c5798aff0ffe1b0c5a587b315ea460c1f8d3af12510fbe83b8a8c87bf0cc40bd9600876b0eec0b482af0dde20121b6ca8f27022a221b5c99f133605fc56c4369830e26b44d585d30b26179c0b4917301aa0cec1e68891112a19fc41c81d9165614c44f68fc325322c3441d8b2282ff05fc54b4361858a0b3c51442a585960b3c51340e5a15e0a7415240bb82be5b54595825b0ba21b0c4d58593075a02ec59184d3053a2244ae680e5156502ee4d5850b01e204c4aab829301760304559900f0596410464a807316190d161418929126a226453880d9075a096cae68345072a5afc0af97ad032e48fc54f4345952241cc541432d865a5ed41a28a9b16321b0c3e68a6715de0ddc56486fb058a2bbcad38ab3067e3c121a2c345151e0e543e6836906ee0eb4ad38bb50df60d847a843698f9a0efc1c48ae32a1645f41b0c33f154d0d16141893511320d841bb95a72a320d121b0c7cd077e0e24a8595cd1506299c5504345879257341ca8a82865b2cd458a80fd2f6a2a5c0af839505e60ddc5629591067e569c55742f3872a173c3d985e30f9a0efc1c48aeb04d6090485681812a4245f444496d70692158419f942108b6203a176d0cf05d62b8c1c983b7252e2a9c19f806d19490bae16786c3050613b44988935122a22643a883c92b9a19c41c9953515410b6694b8aae85a70ddc9428bb50df6388a148c29114550aee58c8ad114660cec8ac888f22e64ef406a8053161d0a96141951315ba1de4595429d8d8642bc9a9829c83270efc0da82ab0b9e1b0c175815f05760cec1698193054a426c59542a58d860aec19d85cf05a6456444788bd03260b3c0af85d10dfe133416c94e716460a9422c85592ac50bae54d8a87144a0a0c19d917b22b10b6636185cf02be0aec19d82d3059e064c152858916190b4e51f894b128e1dd215dcadd032628aa152d1ad079a051444882a529510aae58c8989130e2a3c0bf8ad0854f0c3c90f41938f660b3c1ca815f032657dc2cd95f0854b0f9c14ec8b5215e48b2052c35f01490a460ec8a3682ff0e540bf428b81aa014a142c70509c21f62141c6c3169505fe3ba859b263505de1da913080a71384b78402b872a057c4d389a32a2a42041e3855b0f421e8c2cd859f0b4205f40bf888f1122224c8c98a712d3e5eb445a88452cf62c84380870302ee0354029802b1f96) (q (ReplayFast.packedGroup 6 0x48043d441c78b1215620c9d0db013e064a0cac7711991064e59592110b265ee469d8ab301120cfc65341378b261e5c9409346822f08b4493871f07ce5fa2088ccb718a611d465e40cdacc210dc54e40ab815a0b0c68d4071815a4dc202bc05f015628fc57f8b37019a2b7419d8111166a01c40da80571535044623290f880e302ac57f80cd15ba0cec1c6838700be061c4d68a3f02d245cc1d7929701aa071c5598b0d0592139c03840cd81562bfc51f8b3700be004c28281b51536015c59a91fd08dd015e85d8b2b234a3cec04f8b0d00ae2c8a055c05f0b26004c2f380ab145e2bf40668387159a47b438f901b217617440da818702222bec92c86c31bf62bd42818af1142a330a088cafd159a47b438f90bb036a406c28d85090a620e1c2c985e724e903360558afd145e017c2c980130a0a06d454584b106ee06542358afa8157004c09b80ab036a0334088802b966600ac54c411183260daa066d0bb0b264694bdc80891a7602dc63b8e49019a293403691ed145502ae09b805f01560e1c8b980d5252e04445158a3d1476289c141917b2e7504460888a9f155e2ac405b833b09da0a72088c2c9067e01b408883cd112222548578839022e13b423884732d162cca05bca9f156247b455540ab826e0e1c0c3838d015628ac4a6833b02d20ebcbdc81c7144e02245188073195902ae09b838d070e017c0c3826b0682164c00985e72fc205a48b983af2f72071c04482e1178215ec03182d3203617448f780b70a1202946298c7f0cda107464480ab2332320432d8cbb042a5bb2169cbc1075e45cc0b485930bce177c16942e180da4e7a169c57b0cda018c19b872b083a184c9a441c7ac36164c2f391630a361a542d385ab0f4e481c12d836f05e246a209bc05f0b26004c17b8505036a493c85d82d3071209ac3d587af1c7a0c74188831b067e48dc6bf8e331bf239240b78137038231dc42b844710324cd417081c70f425482235d1a50b265ee43d5808926de2a9418d822685a706d40098377019e338c260846b1e760b4a260c013145228940a6839506a2390a235c0ad210e2a14a1b8abe85db1ecc3db8aec82f31edc8c9405f80be17542c9801315e628cc58c8179160201bcba58ad105da4aec3c78a15276a40246608ca1060231fa176c33b1622055c15dc14b1b8d05e684881b5002628cc579926f0baa47042818b15161e0b3c7318ae3219e4c043df837b15a22a9ca7d81791579017e009805f1622174485d907d203614c42c985e715e60e1c1c681b505762c540b49173075e458c2848fe30cda1304aa0405f8026017c58b80d9963247b4568405f8a72004c2a8805f08d616045798a3316322c541c48ae326b22a3c06c82ec88d7004c5798a3316322c043d9846b15c60e4c03782eb067e5ee4553446b80262c0451997b9219e06d49b7405f8026154486d858107122bcc5198b19162a2b8c2358a8f00be0bb22c0c01306ee2af437d8af314662ed41618f2c8ab74804adf875a88f3133c2f088b308f115662e5814b07d24884a3740f386760e54079455180262c5a2a0c55f164514a66bf8cd91cad149e5858a6f00de139c1168c4f0a122c8228ec6fb176a350a287c37115c5113e28d85030991100e1f4806f01fa2ae4056844f2506100c65b44b181fa2ae406780ad19c5113e03783e918a649dc69c443d95f612ec57a405ba99a43a41f3814500b6583a14ec29d21f1004e00985931db904fe1dc813e88530244bb3440da20623021b4c06f091904366998f79021a3c52009c5d30b26180c00983cf22923f0c9eb806b087a0da42e985930c060f3c07a81b127ae01ac8a48fc30bce289451f89490f562cfc3d783c305b61dac188814127621e7c51692c506ae0834b1743c38f5e0cbc90f89d286d3174c2c9860300260f3c8a48fc327ae01ac21e80f5036217fc266836900de1eac3b887af0ce20f0c2148373081a2c8c5728a9127620e5c16d8cb3243e0222206c06f0b12103446091a715362a6445488ab0e0a22f4857844f096110a62148b21157e1b141638910885301bc2c488c1234e2a6c54c8a85238e1c1448987d887872c7c4608a9686d32c2c5818b0d151a2c24382965b07ba24a42cd90308027174c2c986030bfe06d44ca801280b7211c0b840138ba6164c30181b5002628bc7e18af10b264f5c57a914915f6460c2e985ff099a4a5c2148aa28027143c009805b0ba6164c30181b50bfe13349eb8fc30bce05a41b483850a3a2c8c56e8b0d147e027c19d82cf0a4e224c41b83c310760e3c06a81ab0b7216fc3368f3902820cda293d1c7108a2774b0a81708a3b147451a8a2b145a0cecbff8393216d147628e8ad316062b9419d806f07261edc175451d859e1c142228acb15c20cec94b91590b022a82222c3932e650da63e685d30b2617fc26693d71f865e6c90c917311060d8406a836916462b745868a3f013e585419d90f686d30da451a8a2b2de20cec44795f486d30da45698b0316360ceca8b806f08890da6b78888f106a456441d833b159d016e8a48b3522922b6419d8fc324d6164c9eb8a3b0ba6180c0da85e702d2016c5758393076e2b641b48b270a621e3c33697be86d314e40a581571b7d016e19d8fc322922c242c993d7163e1f34bcd921922e6220c59380d50586052c87b40138ba6164c30181b50a1e0e1c0c393d700d6) (ReplayFast.packedGroup 6 0x2ee01580f51666017c54c83cf00260dc41be8aed0df62e241cb8f76816f13b407a845901ae1c1496b859b0157060445d8aed06e62b1a053d0db005610ac0098a33162a02ac8488607014e2c3a055c02b21b6004c58a805f085628cc547859301ea0f3c58b80a7161e56dc88784130a061744b84808b021a03641cb850e814f004c0158b1700be2a3c27080d7080e0f749698ae30b3624a41b98b892d150296599909b15b1017e5b8802a80af1e5c02b805e80fb4804adf876480bf1e5c2c980130ba2279a02bd01b299a10fc3d4402b8026015c01585d5239e5c0c03e8aff16322a6c586805f15ba071c52d8b2a80fb015c015926f0a16164c8e785d523565c0c009807d15e62a2c57884c915ea4bd445f88c70cfe21549648adf06f22b340bc853f2d561c7a03ec02b00ae49bc28591cf0baa5c0c02f85930baa46ac0098a5b1a76004c03e81570f9a004c05280ab0422029c56c8ad31106116c1bd8aca81572c9c56a8b1b0e0a03ca053c211159e2b641f482c51e3102965438a93266a052c6e9407d951e2b441088b1080bf5d2c015c59300ae00ac59b805f166a26b40098b1915fe5ed454d846f02be01f41c68add2daa02ec595939101c901f659b801316322cd436183772b4e1bec559833f1ec5017e2c98057002600ac58c8b370b9e2bfcad688a315362cac0af97b915660cfc2c190db0f562c34908877100e6029429e402b80ae004c0158af315fa1ecc02f8afb00fa2b34bf5871f203637ec2858af480fb00ac02b8afd00be2bec200801315e60a0c4948931122a29c436182c10809017e0098af32b5a14844518a8b0e3e057c2c997b91546017c566833d2135017e2c189811306436ca1f87ab0f5e2bc43b8867107d233240398a1911a62bd44578431251d016e5da8e528057164c02b802b070e1eac3b8907d015627cc1c4801300b6017c07e81110b9e0cb483f8933113601f49c180b706da0bca03ec0130b261ebc9f687ab063a1e542f3812d024e04842ff8d770b4e16a42d6956705121bd48308143014e189c03b802500fa40fa088c2ed0bc62ccc5768a991652444c0c0845b0b96160c42694ed164219fc22b88d514de14f2055c5930056004c02d805f0b2646ac2e188a32f72436c3d58771015641fc4948933126a226c44c80b7072a53241e3833f154102de5468cc9152502ae0558b288057004c2c9805700b6017c088838d016e00ac1a2836a816f164c02b8111071a004c02d805f23565ee445185ab0b5a170c0d381930f6602dc13091ed131e264c3ba8a9284c30cfc5438acf072a081603982ea834f14842c986951d0e574c3d3934905120eb41b7419396522a6456d83951086071c3b891f3161504462c9801306ee016c02f8111176a1bec729859300ae004c1bb805b00be04445da86fb20fa064c69d81a7065a04b40938d76834f29bc7c1419393e6164c3d587870f2a1ebcb8186870b5a05b2088c5930f561dc483e91ab2f72436c2e1811116522a4c55581a715810446055907f1266226c6648aa5151a069c55d40ab8b062c2c54c8ab11992057c19f8073014b1fc446b405f962e2a3c1ca82ab20fa08143d5877120fe24a449a8a712f5a532444c967b0e022b8c1e380d5067e5714553405baf6a015e02f8aff00ae016c59a8a3f0b26460456e833b014a43d404fc09f00da4c0455940a5828a154cb0a405f80b6029457d8a2f00ae4244937805f0b2606d40888adf0f6e02ac566817903262bc403796ab0f5e42a438f4193899a140c227930115ea2a8c919806d067a21020bcc1450aa6194a088d26f0f9a0dec201924b1106140c38f85cb0879029602d8057014a28ec84885930bce06d40888a2d07261edc8c08169252e0edc5158a27054a30f42468e630af601cc51a8413146104461bc924b145628dc0ab833b057502960528057212206d4937805f0b26004c055829d022205e495d878f0aa60134706417996362b54573850307261edc1b48b048223044428181930676382c0a58ae1072605e20c9cacf159601bc1c987b705d604de19f9297153d04465728ad307261edc19d814b232502aeba58056814b015cb55805f00ae016c0529091036a055c0558b2715aa0b3c731833b079a2b9c447828b22e502ae02f805700b6004c93784a9014a42440da84cd0f9a164c2f380ab06f6044419d814b17be04dc1e39193111e1edc9dc8aea826f0e4c575816922b215ec447840b117a0982088cad91d262b2a055c5cb019e220c05684bb19aa052c56c40a58f9a004c1c180aa80b7015c9378509014a2c8c8e08b0d15fe28fc02f801300b62b7409b819280b701bc2c4833b1c162cac3c7805a814b015c84881b52382017c0528a2f15e210dc037811108072bc4009837b2496100c38f40a580ae42440da91c100be164c2238a31014a28b41c987b723025ee45158a2700e61232052d26f0a1228d422c84cd0baa1f3400985e706f20dec92581871456033c4418a3702ae0fa40a58bdf1ba6272c05295851671111e02b90912382017c0da829d086e111c0378111870a1ba49378509238217542c980130bce05a4bdc918b01121e343c1878f26162f0465b81110cda0fa44a28991076e3402223cae1159e0e4c3db848d2f720b8221bd1c10f9a004c1c1976f019e220c04482e105a702b4629429d8f9a004c1bd80ab819e02ac4414215a616)))) (q (q (ReplayFast.packedGroup 6 0x60436480a5161a085490880a72d823d7a053cb3716322b2436485cf147e033c05684791a6e2c8cb6186fa814b00ac02f805b15360dc4577818100fa2cdc3da805700262c642e7842b0c0e150451f405780b600ac009807d166e017c54d859303660f3c51f815f00ae2b7404f808b203602948f78b0d081a2c8c28480a706e61eac3c28b5d0f5d029e59a8b19093e2b22052c02b00b601f459b81b3147e017c54d815f00ae2b7404f808b2036004c58c85cf21b62cd42818b2308b2035c45d8ac906e62bbc3da8452813f027c95f405780b600ac0d98a3f00262c6403e8b370b9e017c54d837106fa015c5778ac9019e022c3da8181015a157c59180a521b614245868215242234d2052c05b005601f459b801316320df456486c9036628fc05b8b3480fb4c94015405b80564aac053807d00b6017c0158593002603d40d98a3d146228cc5128a3b014a139414186c3145624a449884552992245404587af145a47bc33883732fb61d44514892b16cd029e015807d00be0fac51280131466164c0af80ab21763f848488f3b0116170c51e8a350176029c51540bb88b214bc1b8837d145a28a4986880c815700ac03e805f07d628940af805b146216242c9801301ea28f43d980a51456029c0458a1501560dcc516839703024b24426884f25d222244228a2700e64832055d01b07d628ac51e8a330b2628a436492e90f5e289c3ac8073067a32aa053d09b067a4ba451340a580560f3c03e805f144a004c519805b14620dc41be8057145a033c514808b042a0e5c0c092c907d221347888d2f111209bc251407d80564aac052802b079e03d407e805b0b26004c2f3807d014e02ac14186c3125224cc44d80b70176532406c85d1142a47bc079826b01ca01bc1e187ab197a050492c40f38df6147479681091979036604591ed0f56065456740bb80fa029c05580a50d8602dc01580f501fa016c02f859300262a340378a8723da022c80d8a15197a1ebc37d9567051e51ac7d140b7805603d407e83bf00260df402b80cf0df6345c00340ab814a029c03e802b079e03f402d805f00262c04547806f015603640458a151966325c1cb82c715c60dcc55e40ab8056004c02f8a8f079e03d41b8837d15c61bec5da83971ef5029e03e80a500560f3c07a80fd00b6017c0098b09152e49ac0af80a715b24afc0458a1523de02ac1b9810115d502ae37d8bb5158a24ac11f40a78056004c58a80fd06fa015c06780f280fb029401583cf01fa016c2c98013014e01f40af80bb015602dc80d8a1523de14245818ad300de0b4c55f837315ca04061cb94872762329442782fb2f8d02de07e859301160854080806f09ce0fa495f8ad30a124ba405b410181fa164c56792bf25d20b82055c5cf0f66157c0558181081a03965708373157502ee03e80a7014a00ac1e780fd00b60efc2c9801306e20df402b80cf000e022c10a80ad015602ec28480e500de139c1f48c4e81cb03f457092e9072e02241708c4c81772c0c57283e9072e34ba055c0ad0d92173c3d984d5168a157a03ec0a701fa016c02f859300262a3403784e701562a44284901b00fa4ba499a80b7811232d2055c02b00be016c05380a50b9e2a34037858901562a1c07e8593002602dc50a8cad067a4ba454140b7950e2a342c4806f01164cd410a8157029612cc11681011b4902ae015805f151a139c07e83bf00260df402b80cf000e4cd40568117189e142454840a7814a016c02f802b0b26004c5808a8f00de057c0538ad1257e022c80d8509081a2c3a053c0130056017c54783cf01fa164c1b8837d15c6033c55e83970302521c42688890946093450d831b0f55029601583cf01ea03f402d805f0b26004c58b8a99014e2ccc052837315da4ec416d83c2814f00ac07a8013162e2c2c273805f1532164c0538adb081a2c84284901b00fa022c53781570296373a053c02b161616240098b1701fa0df402b80cf1106022c0568526814b033c37d95751105016e05390db005610ac052924f2122181c266805b146a28f42288a3a80b700ac0528fe10b8642ec045924f099a181c84880a721b6017c05587b300b60a0c8f6892914e25f245488ad32592136a02dc02b00be436c05380a52122181c92784cd1fc2170c05587b3002603941b997db00b502ae54c8b331642057c22c80d70e0a02ac96b40a5814e436c015842b00be0f3c05b80bb2b6e5eac2e8808b021a02945128a3b0d8647b47bd8a2b072e0dc451640a5a1b602ecadb97ab021a140c05b80a7014a13b4901410d821e0d8a052c02b017656dc2e8808b0b26104c215910f0026140cb8480f5014e436c02f8a9702be03cc56c80a52602242a079c02b00be2a5c1e780f5077e004c1b8837d15d61bec5da8007072e21aa05dc0b70f66029c86d802b085602ec51a83f1147502ee05b87b3014e173c01590db0856017c00980bb01e60a0c6fd89291522532457283732fb6033caba8abe81e7015c2e890db005610ac02f8013152e2c7c072855f06e65f6c0bd80cf095a2b1205dc0b70f66029c2e7802b01ea436c215805f077e004c04580bb06e60df4072828323da24a454394c91595039654b8b1f08a62baa05dc0cf0df601c400340b7805603d405390db0856017c54c8b33147a057c27680b7164256dc28185d1011602ec0ab8adb0296370419e93011561) (ReplayFast.packedGroup 6 0x16545789297021a2a8a0eec067166a172403381dd04222bbc1bb8ac90d8a0b1483e8b2b0afe3ec4b1188e1071e42bc86587d10ee2463a108d07d04172cac7d888df11d629c444c91132b9a2a6c94b8ab283bb019c10581dd06e22bba105c06703ba0df403e8ac883bb019c57f41a78b92161caef96230bee238486a90af1d1a1fea0cac1931571062e1bb8ade81e74cfc54b40b78372390a03dc6c52e9e5a2a033c0b700ce004c5974067816e01ec033801312e22ba2033c18b00ce02dc03d814304d60efc0098b2d15d206e454a82c507625704918872f055e03ccae38b1c8317019c05b807b028609ac1df801310122ba20a1c01315d20ddc561407b80f602dc0338013132e26640a18a950cde5d1c5564143a22201ee0a18341016e019c1df8013132e26641c48b2d152a090416782cb147201ec5564143868202dc03383bf0712004c5968143155a0b2c19f95cd112242bc9c08b1303160eec77f418b802626644cb83bf071e3e2c0b492b7214a060c1748b7c8287004c0c7820f2519043e1c882bd067e420a071c77123e903363618ae2816f568c05b8067077e038c1c4810f019a26945638b3305860b941d89565028503363e285c9076257049188701019a2a5c951872f163d03362e480fd06c213d49ab88eb11ca226448a94a104020332087c067077e038c1c48013016e06e4079c3b12ef60b94ab29169246257043e2834105ee569c76c810f055e0a8c0d1818b0c321e547378d4d1c2e380480787ad064e024c4408045007e077416f40e380ce02dc1bb819501c62a645768a3d04c62cca071c377034e17241bb83b92ef6082c4bf8a2d01c6239c19f80f31541082e1dc977b0b0e577ca9f88df11d61dc453888992226573454180f3aa6a4174349868901e506561bb8067016e065454c89a513522bb48be833f00f62ac20cac377034e0ee4bbd8194834f2a5cbc48aea832b17240ca897f274601ec47592db154106562c395df11be23ac5388899222657344b38a8300f701eca858e652bd502de03383bf032a02da0d1d519158a0af455741958026019c1df8d3106ee019c8888411032a2bac5768ae509ba5aec47588992b9a0f6c550419580ce4444208819516662c8426e85870bf223ac44c95cd048d06563da85c901da0ef490b841100d61bbc0718a111f161f5c2df820d04161c9c151810f032a540414c86bf0c8a1f543d689330afa5a120cccda91e2e14ec7954143ab82050c380872f0f2a2c843d684dd2ca24d020cac1e9061a449c3164143a5e21e1c97b406780ce54cc0a141938b8a1b14b348fb08287019c1be814326fe22041d2977b0332064c83e808b0026475c088806b167e1e5459e86490c965594993947d05ce082c15183d9036e001c59d8e6707f6391429d82371dc23a7c1368f168327019c1be814326fe066444083a52ef64dfc0a1907d01160df400991d7022201ac59f8795167a1a44324864b2aca4c9ca3e82e704160a8c1ec81b7000e0fec59d8e670256391429d8bab03463a7209fd0a12d6d019e009806715f104be2e4908e81c70ee4bbd879506221124087406780ce04fa06cd0cf15bd019ead18afd01b2038c1a08389025e064c03385870b9217d446f8afb151628bc53887b113b6106c5794067802606e403385950b0e17242fa88df11c22bec5458a71215e1ec40af8181032243c457980d50ee2031451084af0f59064e2c385c90bea2a8c47088e30e3e2bec57890af238e211408690f0825f0ee4bbd85870b92004c0dc85eb0f2e163c08b85f511c6211409781930d22043c2d596412d79064e2c787970b0e004c8458a492ce631c4296967d028a4d0ca3e412f8b0e17242fa88df14e20ee4545815f0302064406a81932cfa41dc062947d1d2204ba086c07309de19cc8a340e3802605a41dd8f8b200a06fcb0d83410712104485280ed0306082c03585bf0fae540407192b7021a1c9c15181e706220ed414c86bf2ef21eb42be8595171e045457e419395f61ec4579410180e62bc206cc101074a5dec06c4143874a1ea43d783112ac9040608095eb0772487c2b883110f5904fe84a8ade822f1e5c91440e39242009407181bf20f1044609f802b805601aa087d317021b1e1c94a410182020ee4bbd4101ab4e1a4c34d8689071203ce100950b07720cbc17493171e9244b491e801110c2130a072c3cf180103668eb83a900d61cb206bc013152902ee1359242816f353c1c440ab89e213ac5c640a787de2a3a052c013165e54944e28fb1162e2c2c83b808a80fb5adc2e488c52745017e0188e5280b709bc77540579a4e3c2c13e8f6280273b24009402b8e5e566a009c05b00fa00ac0098b19166e173c02b924f2176133404580a515ba1de40538b0d2422332446988b700be28fcb60850b166a47e4591405f8056015c85d808b00b601f459b80a515ba1de40098b19014e2c3466488d1125e234c45b88cd117a484492784cd0b9e017c54d859308f649e45648b2306e65b0c5778b350f6a546a053c05b005601f459b80572176022c0528add0ef214bc0098b190b9e017c54d90db0c0e2cd459186c308b2029c1b9930f15dd029e015805f00b62a6c2158a3f00ae181c59180d700262c6422c807d166e436c59a85cf11762b22052c02b00ae42ec045852f00be016c54d807d166e004c58c859306e20df45778ac90f6a)) (q (ReplayFast.packedGroup 6 0x35cc44288a502da2124720416d892e1df20b5c5872bbe23acad388991cbe2a0a06bc061018204cc54483950b92212c1e3833f216a1dc406b8aa082671ecc06085c900260bdc099816b06ee0dc40db8ab91302260c5458a2f02be4e8c2c388e111c604bc17290af108a1dc4b45898d2a1a0eb4018806d06ba09940b98145219648c4193900f041a07ac0b6416b80c2062c060813304d60e2400980ba826703042e48043002608b41bb8371157206e44c0898327462384857968b0d9200c4579835123b61464918816b02ca0a847228132845b0184116818b847e062c55c423f86fa2ada116c061008609ac1c487b30b9225fc4bd93a30b0e238409790af0ee25a2c3648ae30a320292060d0cf01820366030806715dd030686780d901820efc030804300260e244bf897b145a06fc2c395df2dfe1a1447594e515ca2a8441e828281b303041df80610026036429c858f0f2e25e44be8611071e05a4a3e97b1214903662e480610f6603041df804300262b9c1c4897f12f614bc7d888e1215e05a4b4586bf214a03b41db918d02f616f419a823f2a860a8c572831f2c162b8a060d07d0182018402180d90f660dc4045857f145a3ec409788e30ee2471c42292c10f522a84338869500da42f457040c180c25f8c06c40618b92019c0608061045a2a6c87293a2845b019c13180618182172499f80610726498484e833f0ee2035c54140618b920184060933f1515030611680610086019c0098247018206fc13989ab135a28fc2c395df11d620f4b7f868529ca2c8c559828381aa137c8a640c1848e08b403087b50b92161caef88df11c2221c85787d50d7e019c4d680c084e7019c123826380c22bfa123c0610f6a091c1c985872bbe237c4438261802605a41db83df2149091e2e4801300c208b412380430b0e577c47090af2d161afc475883d11be221c0df87b502d2436c5178af1076e4294b7f94e5066205ec57a80d5299602a4bd240c1802605a4a7c83b701824292123c5c90086018411685872bbe2384857968b0d7e237c44387b5002605a4a7c83b7214a159c060d18d066205ec06094ca847f079c0608298845b490c030d2ab00c20df41df91d4842309ac31995710fed07765b383431e6d06b6139831725cd06a628c87610ec61a0473c41a789ae4744b08921281af035c021406184d60d040308388814b0e843d48d950d021a2c1748cb11cf21d82030c0a500ce018402185872bbe237c4708a71215e54ec0d481a7147d06a654d8b190302057c4ed819125de2c8a0d3c3a10086029403385872bbe238c8e387b5025e1dc4135834100a6436c3d492c10ce22c345918c57156502ee0db92aa80c3018405d40a584d60d040528388832b24a48908932821b1f04a4e40d784021a5c99d87c1206502963da85c90086004c95583cf267e5dec03081b70b0e577c09788e10ee242bcb45953b0d7e2a3c28c87610eca365434582e91961018602192ab079e1ed40d6816921b641f4198929701160c4418680890afe3ec43d48227025e238c3388aa5144e4e7c8e388452179014e391839f2a85010e0098053165e014c00980671662014c0098b2d00a601840218013028609ac0868af88087014c021806101ae06040098af9080e4d6453396d7163a28e4b4b8b1280c301840298013165901861b8805300262ba41be804300a6004c56186c500c224a414196650fa22c4c2e687710116163c89189ed20ee0c3c1d08117054e453c19740618026532454a404380a6004c02180611f662ba2030c04300a6004c57c8393031e4a341db833f1ea5010e0098053165a0df402980131586063c02980132fc6265c4cc8a39058e0e9c946816920fa01b4198918d164a51f464b831100861fd2029c06700a6018459b407d879201ee447884b14e243542cd8599298d01860298b3300f6004c030805315322bf41ca949f016e5a0c44b893f07921fec1d6873f17d22bb203dc06700a62cdc03d801300c2014c7d98aec80f7014c0308afd07260edc94b8f53067e2ac2030c0531666014c0338061166e0dc45768a992e720292030c3a302d20cc41868311066a51f4029837d158e41f43d587a90116165433383d9035a4a5c34e80890c92089c3fa82c714a1014e029807b00c20ddc575406180c207741c482e50b0e1ecc0978771231e44e203dc05300c207741a0838904d617242c395df11c242bcb4588e3238e237c86a87b3025e1dc483e87ab0f5216543388afb1336267c5938b09072649843b990d70ff615943d186a110ca497c27183e902de10ba030c05306e22bac1be805303ba172499f87b320fa022c2bf812f0ee21eac3d485950ce22a5c0458fb111c621148e387b30afe04bc1d18061035a2c2493590bd147501862e4816921c606a483c833505420184108808b1f622384857968b00622b12029c05303ba1ecc03d907d00fa04341bb8ae70b0e069c7d8812f071e23ac3b8932711320804ae68aa0821b004c1c482e523c63eba03ec18b032a1c7a03dc5c906e20df455b858700f5014e0ee87b300a60e4c0d3405383ba172499f805315160df403e8a8480a707743d98169021a0df41d18335045a438c0d4907901aa0184108808b027e3ec446f97e301f228a40298abe845b0df483e80070326022a108d4f91b7a45d2086d07d0e3e161c7d8953f11c61dc48e388450f56) (q (ReplayFast.packedGroup 6 0x68218ec4df17390c6e7408e3286331cd478f43178ee20c4683d808a861f14c45bf430d8b1e074494092c485e71dc409742eb82d20e8c29885ed0b1e0cc486d8335239a41ea173c0ed07660ae2171c6952ba50b862ed8f130ae645c216fc2db06990b4e174833083cf5dec123825903ce0b9c03d810e858303f4170410b8846042a04bc689012d0126137804881ef03dc86840a784fa029a15dc043107d0abe02190508557004c7b74189808641620b0c1610311037607e80dc854f010c9c542a5808655da14ec5951b950a560218364851716c4233428380860f4a139c04322ed099602190f284c7010cbaa42618086456a12cc0430649091e0218328847f010c191422d80860e2a10ac0430719082e0218384840b010c1c341eb893209620f1c62b0acd075e0218de08353010c76b41a3808640a20c5c61b0d7905f690b936682db485c862416b84d641920a1d4f9231904ce02189e8821f31444ef410d80860c8207bc9eb187503861db8e1481b30c4473840c18f923eda053ce7319c902961d0955e80fb163c917407b81f201ac07b40678086079c1948045052901861e8804380fa01840218013014a2a54033837915d20e0c561837f15f2043c03d40a58026010c033837f214a16b4021878b002601844cb89990f221b5203dd76f1559019e03080131662004c021837f00c22cb457c837915d20e4c1c18ac3058a090454a928d076e11f2030c07b008646f403d80432ede01841c1837920fa460474b857d2dde17d4475889900ce2adc72f8aa080cf010c03d91810afa41f474b96ef0bea23ac44c88df110e436c10a8791231e5dbc030838306fe019c05283c7067e2acc99f87b704c22a0a052c38f07260f04a3e94f3165501ee03d807da376010a03dc06100860e0c1bc807b156e2bbc57582c5014e2b9c2a980a515120e5403e40a78b0e17147d8962311d60e5444c8a892b9a4a5c550407b80861e44030838306f20dfc009807b0aa605141878319014a038405381a328d652742c3806902ba05cc4228b9311260362053c06101c2030444b91150b0e0904b1185f9152e171c27780a681c30e4c1c88a9a8183018402183830792105403340a582d242aa03dc07b014a03041e481a320ba161c06c911314e2237c7d885f9164e13bc58240d9950a58b454b40c1911e225c53891151f62444c54940a596920e4c105407b82d20edc8529297066205ec0d182db00ce223c44b8887222a3ec459583932eb5019e1e483931592397c559406180c2010c1bf80c11d2e2bca030c04306fe2bec0308aff00f62a2c0af804306f20dfc56f81810f720e0c55c8067145e0b1c27a879122ba48d41c78701290e4d44428871f122a17642c7874a80f7010c1bf806100f62bfa030c04306fe2bec0098067037e28bc1bc8adf0aba01845454067814a010c1bf806715e60306021837f2ede2a8c3c8858721b641f457887a90e3e138c03986712eea0fa496140a580860dfc0338af30b8e161c1bc8adf07062bec27485f311be29c40528aff00f62a2c8a59486814b171c2c384e90be6239448a88df14e22b7c55c80130f6e5f249648af5151642942de912515e24a5c8af8aa280cf010c033961900860dfc0528a8b15f6019c3dc837915be26048ae92350dda0e3ca438a7111be5a1c7a48af50ede137418782390aa61c7a052c06700f746dc021406780860dfc57f807b00ce2bea03dc04306fe0de456f807b15164cfca6485c511be1c7c4e2841680f7010c1bf8981130601ec38f855302a2482a03dc0430bb60dfc4c0898300263ec447191c70f1605a48c69297214a0edc0618aa32efe26c457886db1de257ec57a40679d2e010a030c04306fe0e0c55c929716be38a2021c01300860184597404380ce010c0308b3680a70e5403d404380a601840218587014a2a641ca815f12460f1c19f8ab10d2e045c59485c5267e569c57640a580c2014c4d489a5077e010c009816920da0e241768aed0d0a0e4c5588261067e4892029c06115fa01841b88aed00860dc41d0837d00264aac05281b700a641f404590db00c22c2c5908a9909ae06041cb815f26a10296021907d07425dec030837d21b65f8c0b492970ace42fca3e8089231a0c4418680a5042a033c02840a58f5219c41d0977b0ace4a5c83e808b0b8a15fc86d92ed014a13342f988e3238e2c2c51e8b2105c2469a030c0c100ce004c0308b3081af1bac062851901c1030606080610026035c54a81b9021a2ba406c94c90ee21e5c49495e9164904360098af9072a0d040a183ad2b4e386c15e8aac81b3004c54a8af900862ba48be93b1067e0b6c0868aac81af030403087b302d211040098af9219e2ba41c9818f008647d4583928d067e0812060c0610086030400980bb0026436c0b483a306620c4418692c1155a022411340c180c2004cbf18a95008626644cb837106fa019c83e80c10f0e1e541d08cb100a606a464840c180260dc4574918f03c642fa030c0610b92019c060837701ae2b249d188eb1132397c0eb40d780ce03041b8806115fd030606c8061818201842e4813301ae0ddc0b58a8527460e5442588df078e584cbd6833f01aa1c04ae28a9c82d7004c1df81b906ee50ec3d985c905ee05ac1ca90e1216a44bc0ca817b02fa5a2c9bd827b04fa00c41a8835f06ae2fc466e8ded1c5a0c6495e876705c6) (ReplayFast.packedGroup 6 0xdcc0f485c90086089406380f3019a0db405286170c4618a406e8587267e175c1c240cd8066019c021837303d20894063836d074217242c3933f0f62259c54780c50bae27b41a180dd0f0a097c36f852b0531031e1b680cd0bae031a112caef06da03343d985870742175c0978771068507a6033804323b906463b887790621019e01983d500cd045655384e9155d043e57584e915c5019e03380332a6e06cc0878b13165a2cbc54a85cf02be54f459887b312da2ba41cb8181080e45e49648b1d0ac2213442a82311112250422b87fb0e0203c41d082b90996093416f906a821f019c4b6953d021e2bb454c8b3727b62c5a087c587022a161caef88e1215e237c08794c908da2baa087c5872bbe23848578b19166a4e0457740cd8b0e043c17680cd022b2a241c28a96819b161caef88df29925aa40668aea821f089458c8b3515de13a408a406786d600cca9b81b300ce2cb45978a95071a2ba43da953d16624b241cb840710aa2c744a0969880cf0dac01980c508fe54dca9e839d1cba019c4d483770b1e59f41ff83a1021d019e01980672a160e84096812102720912033c0330742019c2c7967d23c20ffc087c10f029e4e92033c5c90b0e577c4718845238e238433f88df21aa00cc045819115122a6c54b896715061edc0338a8d00e63bc42778673070e0e0a033c3a1006644fc0338325070506461d085872bbe238c42291c711c219fc46f90d50b9200cc0c882ed048e4cfc57581e915c201cc77884ef0ce62b941c3c43308ba03c496541e992fe0e84019913f00ce0c94572419182be14bc53885870b9200cc4d68ab3166a2bbc986818108ae064406a8067161a01cc77884ef0ce62c8c1c3843280cf161c01980c50a2607a4098806900ce1dc487d94c107ce0a721cec36b071b00cc062847f028d0dae01980c52a6e06cca9e896d071a0dac56b8b2f15d22cc45968a9501164ec420394c90bae3d3c58e892905fa488a1c6d53d006625b40628e5d06da47842eb89ed01b90db61b6808a83ff0fcc289933881bb0e840ff87850685031e06380dd0ee20e3c1a1436d86da0dda1c5c1d915b90e2607891e6870f102c72d43858f622a3a1c1d33f15210db62e2836c86ef022c2e28aed15324cfc59b436d84325e049d1436b965e2ba48b38ad685d32bbc8b38adc81bb2bbcbc38a9a806f037401b8a6b14e629fa169c6892a9500ce6418032849716dc2d986652395091e55094c9150503765d380dc80cf1654bbd87ad0d0e18b403382d3028a4d0a06ec0dd175a139c5d941e98f2a07a41fa86f10d221962122d77b0402487c174974483ff5dec98a4067848e09640f4920880670c8c18b8033165e0fdc1b5803300ce28f459b8adb15da0bb40ff9297153107fe2c3839703024b240af855d109a213c5998889108a436c0ff920c80670c5c01942318bca2db4a4341f79886310429d8bde813f0f8c1f0844a80c34a5c0db403380ce00cc030809f0086077c34b94d9258209143cb878701160ab496087710d2e0914118875d0ec61afc37584cd2602092c4cc81f68497173411c88e10cfe42bca6092652421027e0198067013e1a5c1ce92c102d20e8c86d82eb06623fd4b57800d0495031e57785872a7d027e0198067013e2a5451c8ad725d2436c2c78b0709f2022a04fc06700664b043b8806125d2163c0db808b07b20e3c84e8a3f15362b740af809e80c354cc019c067252e0dac03383f704020e8490f833505b605740b281b700c20db47fa905d00660ddc54a40338b9259e404488e111c613d4857884500662a6c5438a8d2ce229dc1849144806759e4471884511c242bc2e48033267e031a019caef15962b84b38858700650dde59893b115d10dae0339297248d031e2c38add22ce54fc08a808b0ee2031c1124089966a2a5c99f8aea80cf022455883a100ce004c1e940678742019c0448aad06d6161caef88e1215e0e74a6c8aa1153e0bac4e3808a86d70224033953307423f141b5406780ce0c5e009932080cf02245138aaf155a13d4b5d88e1215e02ec1d18a0715661ecc0338a9f2ce25fac18b40c78bae0d0a033c16913621ecc19a8aaf155a17244b5896905a646340638aa718d21b0c55487cf01f21dc40d5806705463afa044d32100264aac0db83cf06e6010c1bb806d02d20cc40448ff5002a0034aa48081044d02263d5907b0b2a022c0ab8089044e03ec1b4437195d22bbc5768acb0b0e0bb48f6837086ef28ac5168a3d06ee28e2063c79b018d0dfe2ca920686fb1654b48437980da328a1bbc7b52fd6161c1b8c317025d086610c8aca86db28b45128a3d147251a451f436b955a2ac45508ab328d22a0a194d3c50db90a5e275832884332b7499f8a868207083c7148dff183a08640818c768463007400781c9039a11fc06586eb052d08ae27584f51629088e115822318ce08c46f84369998232dc29d8c64844b2c6459a86c3166d088e1158225044631ca1b2c4dd09ea28d21b1c58702be47dc9d143458b0e057c89993a284bb37a417d8dea821f27b42c787972cfa0ffc08b825d223e053c815810e8687163c943432d8f66161c097432989ea2d4a193c48924c50c9606a9290807f010401f8246841b06dc86c4147873648c49c48265041a0a8c0a382a104ce314487d432380864c82190c3071acd0c7e0039536818f010c06341a189ea))))) (q (q (q (ReplayFast.packedGroup 6 0xcc416d913d0699037609f82f70bde2ae40c78be9156e06e406e83ad153a0cfc71b413f957204be86e8ab480eb01d4561813f02862adc0a38075077e06ec0978ac92b9e2a120a1c12f1592051c5428075158628a40c0933f17d243842e385c509e2050a097c147150a01d4561812f23ae1cbcab48ab9246a2adcbc48ac6828f01d4561813f00ea0efcb7f812e80eb01d418b8ab880eb28a409781470e46142403a97ab20362af455d8ac109ce0fa42ad8f7e828f28a45628361028e13b42798159957a3f0c55d4147825e051c27e8f20828f220c3e686fb176a3cb2097c147145205645428abf025e164c0da840d210d05660978013028e2ae494b8a9d067e3d3a0a3c317025f2b0c097813f800e2ae2097ca2915862afc26f814711d6226409f8ac9025e2a140ac8ab707264a5cb3083c882b32afc5148ac3025e467c54241498f6624920a3c2392d765a847d6814395822b1c55d96b1157904fe1df8abf14522b0c0978a85027e06fc958413f877e04fc1058721158a0d840df8e18827f0efc8c28808825f12e4b5c92a10e022b241c895c1156d0376ad38ab480e701cc04b40b5843a02d2066c1cd26b5031e05e8461170902ee30e833506660d3c92640a5814a3c6c79187371e49029605287410e763ca2052c3191e39025e6e2873f0e8a3e5a039c73d0e8e3e3a033cbc717f501961908d7080c32a5ca908aea800f320c032929700ca0184019822d00ce54f400380611532161c5768b3706ee4cfca64858f0b8e237c9748b170bf22ccc0ff84ef1615019e0308033045a17bc6c5406580ca00cc03080ba80cb0194030800706ee0e8c019822d1562022c1418adb02ae0cf428a406580c2001c83e8ab115da00cc1168ac715b6074c19e8e851fe619ec48e81ed03de4f2c7a58ed11946011c317824f00da01cc6908f4d2859018664180652b4e01941cc806700c24ba4960858f2d5e5592030c06100ca0e641ec83d300ce5dec0198007158e17bc9808bcb012e081c4d494a70402487ca9190350aee05948c782f106b20d5c9bb92e12d5e037415a86fb2aae1ca409281610969019e032800700662b1c1cc83d302b20f62032c03307320f4c021853500ca001c0308ab121b60e641e9804307b200cc5638227024e06b41ab91db1d221f0c56d40658066423429a908d000e00cc5638adb1562019c599406180c2474c2f7820c80c305242f7806500c24ab2032c033000e2b1c51e8ab1057e001c56d8a3d00662b1c55881d300da0cf4736891d191900fe1838e56800f001c3e6806500660efc01f822d063d00fe003806500660efc01f8043063d00fe849803300ca001c56487b30116249455a4007800e5f8c01f80a50f9a00cc05dc22d2a790296849803f807e0c8c03287cd06d900fe1cc83d3007e0e64021800700ca022c2e480331f62238433f90af07165a2cb3886bf0ee21de496087a9153e450c066403f87325dec0a381d8800f00fc3e68065006602ec003822d077e0c7a003c033077e001c861403f8176281c3e68033007e08b4990403f807e02ec032808b23a63ec4470867f05220e2c3d98065011615fc05282f32581029686d91d300ca022c2bf85c9277a04bc17987790f522b3c56986710582069a01fc0bb02d20e8c80887cd00ca022c05281e50176064c019822d0afe031c4d08aeb155e54fc15f806d0ee205a40a1803f191d031e7d888e5122a23ac41e86c5027e13d416394a10ea22bbc55087010e0a19cc03680c683270ba47d888c50325029605d80650116474c7d888e111ca19fc857891505220e2c0528ad9050a4ef456940c795ca04640638ae083cb28ec09f8a2c817717bc05d41d980ca022c7d888e1215e19fc0c9838a814b1de45b180a483271eccb3881930ef22b620c8d2390a3257f43b2868f267905660ac929f035905f613b8eca81bb14c42eb8e4524e606b40f283fc819b0f640ee8127044d031e8a993d280cb14c42c780cd20fa436c94080c70bda0e8c0b482eb0af60cd403293bd0839031e066907d23ba163c97490db0066037455a8a8515922aec54e87b300e6031a06ec0cd20f641f4019858f25d24f540e89281263a1f342f780330742037411683d281bb0e64bbd92ab196206dc994862d02fa099c08e81ac819b41f48ee907b0ee217249d188e1215e03342e493a311c242bc3b880332ce22b22066d5f3014b59c459a4067867a300a019c323062e033456b80cd00660c5c6418b2e806700cc06680a500ce25b406e92e90b1e022c0ec88cd14e20c5c54a92c915d103761fb80cd062e2cc2066c067014a4ba42c7803307ee320c4b6836c818f161c2e4834506c60c2409740a5862e029456b80a5062e2ab401980a5062e2a5403390db12da4774052831715d22cc4583833d02be16240398e06814b019c64191dd12da00cc0528ab115b62cdc54c8aed02be161c19e92c9109e436c422958916150296019896d23ba172410c8587190625b48ee8317032254fc1b840679906019c00980c7165e031c033804300262b5c063803303d2019c1b9804300262a545988ae9133206041cb87b322ce022c06683a1243e029416d86170c460d1c06e88870b86175c4948df72d1503360098aad067a0e847a940c7806607a403383730086031c59b8a9915da2b6c1cb93b107420b6c7a9921f067a2ac2063c0c700675f8c01940c780ce) (ReplayFast.packedGroup 6 0x44011862b07c657947ef807b0369020606e894d00d226840a2806d296225dc3c889a900460064008801f29d617343b8858301ee016403583e11332027c27a88e111d6239433f90af107a2454af4897f01020324380874f0ce2428c4c286731e0225aa064c06b18a2454c06a91611309020606e81bf134226a4312861913161bd48fd406d929a0f8429c858f2fe247842aa97fd013e262c3b888e10d8656a2034c0dd00d60f8400880230c3e186400c80690102260c4d0896b067e01b40b8884511c6027cbf895ab02aa261434e84f6813f26643e5935680d301ac2f480110a660f8c00c80c900d2020c2ca869b013e133428189990f96161c2f988e3108a409c0b940c981ba03240df97ed0369032603583e10022008c00f801901925fc42c995e52b560554a75898b24a22612064c9a100d60f841f189990f964d5c4718845019226142ca80e108990326008802300de451462c815d1b7a055202cc0dd0022008c03a8059025e055406481bf028604646b64143929a01d402c801100320204ac3896a8233008c00c8011003e04bca75814b12ee010c4a680dd01921f2c4d0899926ae23ac41e84f5037e01d402c8143023202b44c58c79010631b20a1c94d13420374064899909ea06fc03583e100d205bc0378e39130a1654070c4fb01c10326008801f019201d4312861902861be40a6412f8c4a18641f092bb0dee037403a80592fe247840df89d91c45037601980110032008c00f80dd292a04bc9de806a829b25344d095751315037606e86250c3200cc0ac86f718fa037431286190066056437b8011003e03240a641598066004400f80c902c904be0198011003e03240978165025e03740198011003e032431286190dee1be40a181b7029b00cc03a80110c325dac0fa8632825f03740198011003e032403a806b0bd20f9431285330046186400c9555292a053409786f70df20dd43df85db07ae050c0ad414d8032008c019801f0022525430c908d03e904be008801f0192056400981b70fed03760198011003e032403a806b07ca18941f18619003204bca74872303c6020c2618509036e0534aaa8cef01ba0a0c37e94c303ea307a0b2c03300ea004430c81471676010c0fa415999da01d20a3cc2d053601d20a1c06b07c20f94bc6405980b20b1c1628956827f256c51b895d24be2562097c06b09fe1c8c26140f79306253416789a081d7117c80b849c81c31a6c96a40958f660e542e6852f030242b488482312dae222404a84a281bb0a84265407581ba038455c8075150a0e545648391156e57041c7915d1d9208540dc814326122ad203ac075244e01d407581af1586161c0708ab901ba0e3c55b8393159203b450887d7030a1c843938ac504d204bcaab85f9153a4b6c47540ebaf4e01d2070c075000e0eac56140dd81ba03ac07b80e101ba01d4873908721223e249278ac108562af437d8bb507d23e0c98592372fa503de06e8075036603aa070c0dd01c203ae0038ac281c70e6c11640e187d601d206ec0dd1586220c3e6801300ea038429085171775038606e8ac301c2004c7b540e181ba2b0c03a80e1156e038c0758abf01ee3af456240f781d62afc06e8ac301c22adc84a8ac91572038c54284cd01ee139455e807501ba2b0c0758abf01c22adc84a8ac91572038c542920f2cda15e438087fd111e5afc89d8ab481ef01d455d91ff153a546419f83c50e02553a075c0dd158603ac56284d309b20562075c883099a1f3403a9149157a133c55d86950ec60b8c38b8dcc81c75ebc03a40e181ba2b0c03a80e1150a06bc3ff9087157e1364b608ac481c32ae40708ac522fa0cfcbdc8a9c81c3220c0708a67157903862c98edd00e9037655c807501ba038410580e3034e2adc0758a8501c603dcbc38ac681ef2adc4b781471bfa2b2407b96ef267d03ae0718ab7099a01d44b9896f025e03bc562841901d62b1c07b8abd09c62aec2ca86950e2a4712075c5870b921ed4aef88df11c223ac53890d5215e22643ea83c70d7e0cec19f8ab5153a04fc34b8ac92e921d7a071cab7157e09442c384d709ba2aec562869501d6038ca9f40eb80ea4bf456340e181ba2ae40758ac703262b240b28abf04a2161c26b8abb0f6601d44b9896f2bbe237c86a87fb09560384b098a8482cb064c5648ab901ba01d40ec81651d862a120b2c0eb158e1ecc2c395df11be43543fd870111d6226453890d70ad213344b9896f21c2065c0b296bf02f603545608ab51c0a45fc26385a900f9076603a81a7958a13a42778abd227e2aea0c9c0dd032655a455f419389ae137455d90db158903ae4b780eb158a064cb1a8a1304a1064e0758ac51b062b0403a8193157e094426b86e705c62aea0c9cfb111be2b2403a81650a1a2a120b2c4cd00ea3894b09870101aa5634b358abb09c62af2075c4cd00ea25cc4b784dd09d213bc0978abf157a2aec54285db08ba165498196b101d64dac3808ac11a7a0fd471287251591051eb1a964304a104be03a84dd09d213bc55f8abd22aa2aea06ecab90b0e17e446f8a7101ba2b24097813f827e09cc55b414384ca0a8c918413f8b0e25cc4b79113150a46dc1dd8ac71c5e1724562962307b6546206ec13f01ba2a142c385f911be221c86a81430ff61ecc3db8ac721de2ada0a1c07501da1c040b483b7244e284455b817b0f6e)) (q (ReplayFast.packedGroup 6 0xae0a18537005614ec4e4414384e209dc68a40a78286053417d80a71b2505364f08cfc82870e04138827705f6343209dc05b00d60164019804326224dd4bdd8041027504fe6d0827d199904ee01980751c7a4e4c0b78c5304fa325a09cc34b02720bec07b40e381c604ec79a83031ec104ee071830905f63d1209ccef51a3a09bc766405980b6016472940e19bbe0bec7a3405b81c201ac02c803301ea04e47968f63045a016c5e28dde80b7010c019807506120bec7d08f4726220d5c02d8d42827303d4019801300f504be019807504ee09f49ce8eca82330bec68e40f78702366a071cddd1b6e0bf46e140e181c200cc021807518222b645b4806b00b203dc93d97bb008204646a18f6304de3bac0718f9904920a8cb7941198066010c6088b691e5903de02c806b00862b64019804318222da47b187a901c7010cb748495197a05bc6ef40e1802201ac0d1803300864c4499e86150c2e003c7df406b80b201ac03440c999d23bd413c8d1c80d70164035804315b20324019804318222da406ec03300ea3aa4796826d1dd60a1c6ef8ce702de32f2064c06b00b2010c56c8033008630445b48f6280f7001c11b406b80d6016403d8043006601d40ee912b0f860d5c05ccc19060a0fea03dc06b00b200cc03a895f1d1e0d5c03d409f8a961772035c09f00d601640218033045a309417a8ff50eda1f9c2ec8d871bc502b69ca8cc6813f0164034408380662cec03a406b80b201ac0198075010336c4a5e8c1880d701ac036c0331d0608b2035c06b00663fbc02c8075079e08b43f187dd00f6020c0368081184a026c1d3818d17c62f32040c03300ea01be674806f1b2101b6019807500f63fbc14383f900da0202041c0331fde2ff45ff82130103170405183a7027501ee03d82870102020c13f93851a1d020e77a82f91e09020613c877e80f7222c109406f85f61fca036cbfd180e2f0a035ca1f050e016401980751cea33d46058f3d1a4a0c0467540598066304437d402f80264432015cec51a0900763748074801f00ac4c0963f00d6003c02c802b003a17bc1028fb312c900862c3833b27dd00760e781c900b225d4010802f003a26aa017d0b50ee2287a00ed02f12ea008402c85c9003a26744bd8587067617d447388df11d625245388899078e0e3c90b802f01aa03b4036896502f650f2036c1cd039e05da00ec00f134a007402c89750b920cec930806d13550076007801d12c9008600789a4803b0e4402c94ef2f0e279200bcdf91c660c0472b400f801e46ec4ba80591356259402996be801f07340e7800f12f6061c6c6400f92ea46ec4d580590042003c00e801702a6154c46794ea80db072c0e783bb02d20cda035c1c90042003c0e7897502a60cec79940598392073c4cb801300b225d4b1f8f3280b325d44cb80132c7e07240e780b8805f07340e5802e805700ac02c80f506ea00cc03a8021003a072c1ec83a3139a06340e681c9003a08445f38c01064e324a02cc02b2ef600cc071402fa9be03c4159402b806601d40e681c919fd008e7858ed504e23d8a00fc0331a0e01d200cc469015a1b2437d80cf1a55004602c86250c3200ac019802f0df24f7c034802b0066007c02c86250c3200bc37c93df02ca00440118019292a07c4ad381f480d300cc0ee8074805f00bc034806a805700bc035802b00d314043158011004601b2015c06b00d2266401589831316576402c89a109d21f34bfe823911ca245446f90d5005e26b4274806b00220f94011862b07c649f41c4898509961c044df95b912ce01d47e6970112fd01b61c48138805701a402c802b0c32189437a89990f9600bc03583e10022008c00f80191342262c4d689a90d8648143d98f830a0e26142f883e911c253ac857909f20f501a64f9802e80b333ec017c02f1332253402c808100d6452428489851316139c654402f80b20374017806912ae01b40f1894e80d303744c1802f01ba17bc008801900b20204041806d03c606f4ac189b8805f0374017896300b2020450785ef0022006404180c92b0500be03785ef0022006402c80810106037403586290c5618648dc87130f8a3144403838f005e01a44aa97872802253a037c05900d601bc03d89632c6a258203dc06f0bde016403d801100320204041806b07c2027c95d9635143a340c507409f8022006402c808101060374314862b0c32288c50687132b063144017880680f701ac1f083e31f8208d4511406f80b201ac1f0806f1f8226a2037c06f0a725ff2037c5ef0022006402c808101060f84037895912c2256c51b813f07d2052c65b8953086a5dbc216406f931601ec02c806f03c626f2037c5ef0022006402c8081010603741f0809f00de0fa463780c983c606f204fc059130a020603583e1235d01ee06e898300db161c1ca9683293e24fc3fd87010986314426680d51af617e202cc0dd002200644a680590b2616540df808300d3560c4c2405981ba25340348145134201b4a58897700460064008801f29d6160c4c18059010201ec04f88e3108a5f844b3815f25b20a944b5407b810203744a68069028a268403680230032004400f94eb00f60324bf081b48193262c4d083e10c4a186484889a90dea1b0c5bc8e50810325340348145134201b4a5889770c4a18643c889a9010201ec4c586f50d860aaa03dc0dd00d6) (q (ReplayFast.packedGroup 6 0xada030c1b116662bac1c987b30bc6173c0e380711fca2a5c0308181048242b48be85612dae2224857880f067e0d249bd958a80e306c40388b32838f06c459981c700e31744593809500e1071e0d88b3308d201c404a807d164d06c62c980130baa473cb818edd152e2c2458a81b12e962b620d8d4ef038e2bac59387bf2ee5033e00c8afa812b17343db83930302444c8be8241109a0cfc44490af042e0252062c0c500e901c6bda8a9680332cb41d58777003206c45998a3b006601d47c4807080330eac59a877700322a5c5998a3b006601d42c9907d226a1ebc04587710ce207747e18071962a1bec067807083bb164c51d926b161210345348b1f22da2c5200cca9716661ecc51d803300ea004c56c8019162a5fac593858b0f5e45b47e18671163e230458441dba53606a45e785d71f5107669c4807483a73ec47d696a1164e2c540e7d6b11611072e0a58ad6837b55c4678407b9fe64f2c9e8807a81cb129401840dd837a00cc03a80e5037a072c0a2803300ea257c59d83d91832037409382751ac102b601980ad00e9072e01980750086072c0dec1cf000e06f20e7c03106a20f640e78068815b02b46c841cf824e04ac12182a30ec1072e59d912b07f506f61ba81bd07562ab20dec043075600cc03a8b13165e2b5c364833d03a63a2a008c0110495033600880cc8367004419441af80220c32046c0110119069e0089268833f0044939416d802205b20cbc0112699064e008871c831b0044838418b80224b720bdc01110a505de0088fbe82e7004483a41138022044a0b8c0110db101de008807681cf004407341678022059a0b2c01122dd057600891e882670044099415b80224b820aac01125a1054e0089088824b00447ec411580222482077c0110db5023e008862c804b0044012407b81d253ea031c5790ae247aa028c25b00e901160a9858f008a00ec10a828f040a05540a98531008a00ec10a828f040a1f0c1ac835b00a246c42428c31181e0c145f040518076054c0ad87850c9a14c40228215051e0a2414982050086559c37a86af00f65b442d280510026392c0ae4051840a004c3e1835902ba45cc86181210086003c0098051044e023c2bc81ab01de018c092841d081e501408a8aac811f00442bd808f033e3f420aec1b9280d01ee01d8205008a085414787c306b2056c0a985310a8e55ac2f6807a82b7011401d8215051e378a032c06502b60c14610415b9c760c2c6f5415982b211dc12e41599ade35c417c8d6680cb01946be4155869e1f0a0a9c0450076085414780431bc61f0c0a6c64d2d59011602181570b1e01143d741439eba3a3c76a8d270f02024485340db81b630c2094d0950409042eb398b9114c10116021804503a2055a081ce771e160be477d409f83760c6a03dc03b002606e403d4045807608541478205008601141aa8353069e0ebc6c2968d0f4a152c04f9259017730c460782f91855027e0088043042a0a3c6c2968d0a9615340eb826b001e004c234879b0cce26dc1be80bb1d2215dc11385c1037212045bb8dee808b004401d82150086003c0098045013e1e6c33380bb02d206e204fc0110076081402280130c8a08541478043001e559c37a8fd90d5e027c2ee968d1b0a0d640818c2f18624062081c0db0b82310c1838c0c81b7303c1838c44813f004432286f50d5e00ec1028043001e559c7ec8013042a0a3c14482930a62027c6c282ef1b76089c06d81b881d73a8c1838f9481b7010c1028d8505de36ec1ac85310a72085413585ed22e617042a480c1024a03ac06d8f551eae04a465640eb9cd23aac67b8ea11d4631fc048863f0215036e1838f871a8e33047ca8eef0c86024408540c1802606fa04fc0110c8a1bd4357803b040a010c00795671fb2004c04f80c10bda5e52060c013007606e2022c03b042a0a3c1028043008a00fc060968c807f38f401f8df88183004c3d2809f00f700ec10a828f040a2fe471e8df924b20be41ac8e32808b0044147826b0086003c234879b0cce02ec19784a70aea15dc1ac835b090a055c29c85d7276a39246fc81030e3500ee0088033190e00c403a8043001e00ec0eb864d24925a342c786ab0d5a1ac42eb818b035a12649d396d117e61264249804329c203aa01dc0310066010c03d80450182050c24980db15b200ec440911b0d623b2c772873f1dd9036e6c28de306b20d6c1ab81a9182e414a01dc0310286126424980c1008a01ec23480332c12010c56c96e100761ac406d86f680773b547348ee31dca00ec77340db80621264244849b13e20d7c763960d011605340fb80db0b8245c42f58730828701ec0198075035a1ac488d87a8818300cc1164045806201ec0198075049a06b424c84890926126c021822d028601140d4814d222e53840a9856d0ade04f440580c121260f6472384c5094105360218156828700cc03a824d035a3fac04587f504da3aac750853b1b2101ee019803100ea010c91c8a0326c62d6c8d8808b0fea01ec137813b9a8e34e429d8cd480f73bbc6ce853b1dc501ae60a8c2304de2f4201dc643007608a4210939b03b5016e83d815680b3004494086d880630164019801300f60164019807500b6010c035813b096e012c1ba9509006104ee019804300d648e409d81430116016c294414382760164019804300d648e40098b4300f5) (ReplayFast.packedGroup 6 0x115c95d809480f7006cbf1804f00c601ec140823504b6031403885db03c21e3c0528095200e446203dc0c500e207243dd87bd01d2407c0a387dd02b603ec3d340638086018c03bc071018a09fc08387e880c7010c2ed97e3003607243c8811b0fd61fa407787bd0ca205dc1038aa3051e0a740808cae809f5f8c2ed80ed01ce034c021807b021a004c0c383b3034a15d4a6984571cfe0724046857116d6060c4e080b7099a08fc03b8063003600643df82e101e6013c06b8daf03962c92069c0d30b7e2842083c5bb0bb61f6c3ce84a51c3e401a069c5db01da039c08385ed0fda1fac18a8115186a034a08ac18707664972083c273001645cc0de40e780e2077c3888a1081af494c475889901ce035c8d08ace81af237c47588bd113249fc38280d681e71c7c57c8af515e213249f9823881cf468456940d7a3422b72027c2c50596013c0f08aac809f013c023911d01ae176c16282cb00e207842528aab156608b422b85c529a22a8206bcaf5058a0b2c0f08aa8819f031c48790d5019e2be45988b1d2ffe5bc4bab8ae8819f246488a890f117a08e45958b1b160a1c142f8859724fd031e0638b1d09b22c1a063c4ef09ba2c0a052c5130bb6006c0e485ed00e2096412d8291018e00642da845f02ce0dfc21c873100e5025e2de8a10812b006438f8adf15f22bfc57a85c529a100ae015819881130064086818700e6047c0834073814a01cc3a180968037006c06b8a108037006c04a851901da02dc0e482a3019e059c156808d022a16b42de8203040e022424e40cf817a0614b3b401b8a32072407680b7019e006c0c28172819f025438b80cf01da06c41db82b2819f146407680b70392061c1d98e7f0119025628c80ed016e4a5c04a40b7808e0104098409581120774325875e811319440ee81d880fb347c66a83031a8d01866d78efb06063cc2026cfb10ef257e200cc02f000e0062017cafb00232cd44ce802f1476018403e804d01122bac3db8587012a00442fa88df11c623ac86a88451132158c3fd80b7166610ecaf340b78e02161c03e879105b20cfc1e58175057a05141db81e6802350ec2e285c90b8e2c9c5998b1513da1e5c2c7853102d2045c0088665026502563db807d152e03cc5f496832f0e17142e384cd127e2ccc5938b150ff6163c2a983ff2d621c040a78b0909ae2c7c073966a81132cd40178a3b00fa013403085ef219e0eb405b407d87260e545759227152d0136017806115b2267c4cd8b35009a2ccc0a48610809b2cd4017806100fa2b6486f8b270aa605149968020805f025403e8b35019e2cd4017804d012a10ec0449285079102265758a9701122fa42e285c909e208ac59381cf1665033e1c78393072a2bac8668a96812b00bc59a85ef01fa02541c9839515d6392c54b4095878e0136447889721aa44540e991a3166500be0268b2d0bce004c2c585d1005e03f471a81b5252e03f455792eb06f100be017807d86762b62017cb2d019e2cb4026802f0676062c56c402f966a2cb4026802f16662bac1c987b30ba2162c07e8a97221242b40c082c9058622241a48aaf049a08040da833b2dae180456c8701042e01f410f826716b100be4ce802e809b2cb404a8b332e96013459341db84d6076a0dec26b037901ee135807a80eb09ac9c3405980b201d2149c26b27a10a4640b8074819b033403a419184d60642019c03300e9066e135819a83cf079c03a40d781ae01d208dc26b02350a3e1359482851b09ac241423784d608da144c26b190d0a1e1359692850b09ac94d4283a6ba01d2140cf3900e909fe9cb807484eb09ac938427384d63502134c26b1b0d099e14a807484cb09ac24a425f84d64c4212ec26b1795096eb0f807484b346cc03a425184d62f220eac26b03a9034e13580d2849f09ac924417182e201d2125c26b2f75091e1358542848b09ac93d424384d60aba120c26b20cd08fe1359238846b5e6c03a423184d64cf2116d39900e908a613586b8844f09ac9b94225aa8e01d210fd50b00e908761359550843309acabc4217aa1e01d210ac26b1d4d084613593ca841b09ac9ba420b84d644aa103c26b1fe507fe1358fee83ef09ac48341f5851e01d20f0c1e100e907c613581f483df0a4c03a41ed851a01d20f4c37b00e90796135836683c70a2403a41df850201d20eec26b03e107663758074838f09ac37d41b384d61bf20d8c26b04d1069e14c8074831b1bc403a417f8dca01d20afc26b045905461358214821b09ac1054095964e2cd43d997eb15b2025457580cf80264a14ad38aaf067e3bf204acb270f665fac56c85cd072626ec5578095252e2a5a04ac58302be42b49d8821f0cfe0b6c03a81df021901c63798074809b004c8808ad8805f406c2e8858b0026154c3c792bb0f1200bc3f4804d0f7a122c98981b30a9d01865968a3b019e266c4cf8b3503622ccc0308ad92f6a05fa030cb351476018403880952f5e2a5a04acb152b4e057c1ca81b116662abc19f959103b101c659a8b6f152e0e540d88b33012a166c0a88935113201c41e341518f660b942c987d30ee208fc12c8e6f0096069a04acb6f152e057c1ca908100e30cfc0c68aae80c306c459987b3133a2bac1c98061162a2dbc54b8095030242b48be93b1164e5b5c444833f05b6045cbdb879702a21c041a48aaf029e08fc126823d0712)))) (q (q (ReplayFast.packedGroup 6 0x3a8c7ca830b1ba900de00980ab006e2c4c05e80370132018c04b8049099a004c01981d9165a13cc27080c50162454c5a640c5802643ac58e40bd806e025c04a4037815600dc05e84f509be03140ec8b1e818b137c58740bd8156025c5198037012e0d9404b81d9147500de04b8049099a078c0098033017a3f2407c82b92cd60ecc01b801d040902f6055809900c6025c02480bd01de454c14b8a42817b0354055c09900c6025c02484cd015602f427580c51f922892062c0bd09a213ac04b8a34817b025c04a80ab0132018c00984ed09aa2cb458e91bf152902ae04b8013015602f42738b06817b025c0098a39015713ac2718a30813302640198097018a00cc2758a2e813300cc0098049012e02640ec8b9714ba02ac26f8b95237e035204cc0b70132042a05bc0b714c213b459640b789d613a45314099813202dc8a981a1173102de05e831d14c502665968b9722a602f204bc0130066025c57c8097016e026402481e30066018c06b40b7812e0124009803308d2034c03180e7165a134c27280b701da2c74ac68b06816f133400980b72a9e2d32073c0d300c6025c02481e30066007406bc013040a0b9c54a40d3812e00cc062c01315f1025e0248033012e081406b80c501a5035e0f180490066025c10282e701aa13441d68033040a078c17382b901e22bd40318a9081ab07640198a8f00c62bca069d5c1005d03160198097040a01240f7822501da004c26680d30242395439f8e28812f01242668071246a039c27484ef01ae03c42218b00809313340f780330e0203140248723012e035407981e900e2039c27a8a3301e204c4277810f16022bcc58c844500fe17ea079c0490e46033a077c0ef09ea13c45a740ef948213bc52340d5812e00cc02484cd0132004c1028b1315f211740318e591529026600980711625025e02487230026026459684ed09ca004c019809515f22c1c031927d012e2a5204cc0490e46031427480188093031404c80d501ce1c0435f8013006603bc5898b3115f22cbc58e8b4b0f66018c26a8929152a28e486a80ed00921fea077c03301de134426f8af3040a018c5199227151d03be0198205161e13ac0778063146a489c54840ef80662bd2073c01d0031035606a80d789d2137458740d580262c4c2698b1c818f018c57c4099818a076400c80c50026031c35581d90e6219a43318071099a010c2ca97930131034e0dc8134817b02f45cd84e114c102f627a84dd14bd02c605e84e10161033e022804e816f02dc26980bc818b1c843978013018a0634326864527fa0582062c043001e044205ec01316aa018c5cd40b780262d440318b968163004c522806314c1029600981b8812b004c51c408dad1e0cca03bc1130031018e0c783bf009e004c19d81b91c79013e027804300262b5a027c0070086013c566405380f60812027c053009e0efc031820480a7013c0c7805300ee17642a9878f0086013c0c780770b1e0efc00989b302c641b2029c04f031e010c565805315ba1edc1c980770aa6051409b919280a746dc027c043077e013c0298acb040a023456c809523762b7204acbe9267e13a427785c515a22b3cb588ad4811b0efc029820500862b2c027902f15ba4cfc2e296ab15a9014e021808d15b2425456e804f00a60e541e4800f012a2b6c0f48113057a2a7a04ac043077e023456c909515ba013c1ca87cd0b921ecc0ca81510faa1afc04a8701014a237cb0980d504490296aef96bb0b0a13347358ace812b010c84a8add009e42d43b8808d15b25eb446f95df0b0a47d4567408d8086425456e804f00a60e541e482c503d22b6c2e487b3032a1f542fb87392f5901de027807700862b2c56a807b040a2b348db8add072604dc86f407b854e00ca03bc04300ee001c5664077877e013c031c18700264292027c043150d01261c9917315d1006ebf1801b01da00148b9820480372dbc00d8019009e176c3e680fd0bda11a4031807b00e2031412d8077011a407c2528049012a0b2c0018ecb1e5a3c6441688150111023603d804f00ee096c0628071003600642ed87cd01fa11a410781e1009202940468d1b1e5a1094001408d841e03f40588d4300060244412900104aa515c34f8f9f011a1cc2058c0fd0e721a8c3a180b11a8a10a400140b181fa03b40588d3f1ac6000c8058a04816303b42f69189047a5ba433182b324ae06747ee40a59d963bac3a287431dca3b9c28996ab2e51012606285ed08d212942da85bd012a01247658eeb0e861ce477391951dd9012607e8003104a4004048804928e63e0a04ac5bd0b6a346c6a187430e7234fc8ca8d44809316f42da80fd0bda000c01a8825105a20540448f2d00923e7c7ee808d8cd603b475d89091ac9022631d904a80f7018c00d8019009e176cbf180fd08d20b14044823f011a04343df807b1d96346c6118f1904ee00d404894d31e5a02c422f84810432087412788291e4236bc7988b7b03850236044804f04e6011c68340898036006403182c500863c3a03bc04300ed018ebf1806315f101ee12f9363230d018e031804f0bb65f8c00d81c900f608fc04680bd018608c49b1816704e6184c30a864b23921cc4044408d959a006488e84c915ea137495d817902ae33546ea8d9d04ee144c13780cf0e9901ee03197e30036176c03880c504b608d403d901f094a) (q (ReplayFast.packedGroup 6 0x9c6cb407380ee002c02180a72d2a1da400686552526097c106807317b2009e0af835d004d01de02b804f05f605bc00580a72d5e092c02080771915029e0058043047e08348d881510062163c974824480ef0034021865500164a4c017824b0082097cb579695193a2efc625876904de32144f8802780ee1702006c00b00ae09141258041004e010c11f825f009e083432a85a9006e091c00680b100ea1a5c23484810492029c17d816f1972322c64d8c99189608cc1378c9f05463212053c245049601041068043047e003405886970492002c2d4824700ea12042348733041e097c3b182a3002201cc04680bf1b2e09bc667408d98b609bc62340739b3209bc66840119b4e317405f8da4801b002c2d48655041a010c11f8037005e015c070804e801700bc12580410086097c122804f041a07243f080a7001604e435d80ec8017029c2de85b10b6a03941ba87830f1e1f8c3f0802f04960034005804304be09140278013041a19540e48263011a425498080f7047a0824047819f0ca60aec23180e70022148c03940a781ca1f8c3ee87e1005e015c021825f048a08340538141011a3b1c11e87ae814f013c09c80a706ba170461482fb17b903963f187e1005e010c11f825f048a013c10681c903ee043409c817b03fe0392053cc2705f62f6a052c11919a500be07886550d7e015c106804f0086097c07780a70ed6072405282450412023c11e824b001a5ef4195814103ee004c0a887e322ba5e143d7856b0ada3b1c15d819f08c61d742918073005d03c607780a50caa1afc02b820d009e010c12f80a7065608fc12280131d06001cb5691b1275208da077c24b001627ec122921f06a20e8408640d586a2487a052c6bf00ae010c12f804f041a1954053808d8086083432a824b03ee0d3c25382450082092411f87710d2e02340b480a52d5a46c40188150814b010c1ba8251014a035202ecd0b04e2350a02bc04304be017402b40ed85a6054a075c13f1b85039e3b2828b0eb901de073807680bb09141258041041a010c11f80b10fc2017403b80e7048e1da40eb80750caa00dc34b8043009e530c3d7856d007e1d8c151816a81cf0834021823f01621f84122801302a2057c1e780e727521772073c20d008608fc05885ab0fc2092c02082450bae123cb57836f0d2e530c151876281631f8402181c7051246c4b4640778fc2090c956815e80bb050402e89f1009e010c0b5405d849616b42de805d008608fc12f8245041a52cc073814104960104021825f048a013c10681c9069609240f282a30c4602c414f969522ba01da073c697069600c41ae810c819f076cbe040c586be08a204bc7e7230e176413440558ee2010c007803300aa033c3c7820525fe034a02ac033018a2bec02a8097003a393c72987431c51035e0098af915fe0cb457e40d38026018c54a8a9b065a2a62062c0c503da077c019873300aa025c3b8801d009e010c3b284cd25d2163c07d815701a6194c6628d7881a7004c0278063152a3f4c54940c5a67601563d2809700660314012805501a60bbc10240d38ee2013cb5580d280ab1dac107801d009e010c7fa82630682501c7098e532dd208f463b80551bfd009600e8043001e055c25b891f05ba04f42a582830049033618d8e3c818b031434b869b0d121e943498097003a010c007803301ae055c9f492bb0f0a152c102815b024a033414194e101ce00647148bf91ca61ad4b8f40e78bd61ad440040d78066025c1078771003a010c027815903be5ba411e80d50aa608141a080d7266238f206bcd7918b235a402a8d6a81ab013c069c0cf0ca635fa067c04f0026018c54a90c9152503163498097009e010c2d385310b5e16d42db929303d203640ab8bed17d60bec5ea40bd817a1cfc3a28f9e817b3e4439c8f92816302c405e8f051dea0bec6d440bd817a031417d8dab0e6a369a062cf030e6a3c1a05ecef70e6a3bca058c0b10e721d0c6ec8f4105f63d6a058cf5901620bec6eb873d1bb502c679f873d1e85015602a8d5e8157013c3f08a1e813f39a46ce830b1ddd026673b8daf06163cc2038c065009d01665418063154501166158c0f0602311200ec01d00e20764067403f891e486a01bc76b2da10076022803f006e07d4027804301321d6400e80eb1ead00760bf801d001e5ab43b5858f00b10266022803f008605fc00e87af0f52163cb564045808a07d402dc7c3009d01160fa804f020600fc00e8033040a01140f1801300b602641a0875903ea07bc027809f0285026601f817f008a147c91580fd01320074019820506821d64399805b03c607d40f78013015606e411182d510f621dc42d90010382382447e8cde815700fc3aa801d006608140918224813300fc019805b03ea004c04c80ab025a07d46fc40ab837637e204cc7590eaa05fc39981e303ea07bc00980330156147c9158098815706ec6338df51bca335c1118a0881330074019820506821d643aa873303c607d40f780fd0a3e39a404c900110ee0b5c0318a8d1d423a942138c7e813323f412986a519e5011602d8013006606e40fa80371bde013a01fc099008a07d40278033040a1f8401f409980b6025e00980330371011602781e90089016e02d8043001e013c1db81691362025c86381710089025e02d80330409016e0fa8043009e1f8402d8de28093) (ReplayFast.packedGroup 6 0xdd41ab835106ba019c02d83d902ae00ac29881d10a96163c3c99281032d001e00680430026014c08296ab015a022c00381ca80f702cc03d406d80da0f3c955406d80da02cc036835d06ea010c0078013001a0f6401580c50c8e1a0434a809b0b4a17b42d881b701ba04ac31081d10325026e036837507b200ac1ae80c50c8e0034021800f013603740d7815700b1026e036800d06ae026c06b40c581360314009964b0eba1d94be081b705520a3424885ed0a2206aa06bc04f050a1f0a069c033008603ca059c35106ae3652037c35100c9006e0dc801b037d019602192890095016602780430f865ab46f14055ade63cb439a87431e5d012e02580552d56014a02ac0250026015488290c3004901568b9802480970154025804302ae4cdc02740558096010c0ab804f0e3e0154551833d1b8d01560128013009e2be48648d7f037e4c0474c8af10036497c579404b809e194c021802500260cec0a5961502d241b41db8ae707263d4a012c04f0086004c0dc802502ae03a46bf40258096016400981b9009e041c0a88053068201546fc80251afe0c2c06980d680ab00747298043203e068c0ef8e4919c6384c71480f9059a02ca025c0130372013c032804b0aa635fc0a880551cae0c2471e4065802606e4027806f0aa603dc032406f802606e46fc820f0b1e14e402780430206392495d8151003a015438d8e53002e11d48278ce28097004c0dc80431382012c09e8e3300de089c02a406f809e395c17e8e3c804b004c0dc810702a20074029858f009e01bc01280e480df004c0dc804f002e0bc403741078b1e013c021878f0bb24aec9da901f002d02f60219363017a592a082c0432216014a081c54d0a924ed400b41019a861d0c69f40fb9f061d0c7c040d181a2013a059c0350122095c23a80b281f339240e28e5281ef054402a4011802219e2063c3132c6101460288052812b236c48140758026031c54a404d809e025403a804d15010326064810481e30d3caab40e981d2194a077c359021903b602194e081d7010c82740e980c6052c5494067809e0fe41ab806681cb06e406640e3869e200a064cffb000502f6023864b03e1028e7d480a2817317b405c40a38146069a05cc04f002606ec5fa8be5060e2fba040c0350c7611d47fe405b80b6084a037c04300de493203bc04f002606e4032406f86ae413c03b405d96ce020402e8d2d0086013c0068d4700de07c430b96cf01dd020613e826f1ede3bac027800d1f42020402589f501a1020613e8f6f008600347d0804f04de3bac0f886172d9e3d1c17e8f6280df013c02589f500f901a60e68154805700ac0a8405b819201ba015c0b9005603b4027805b010203b401580a501ca02e4034809b00a60d7c1ae8031009e010c0d482850256055c05d85d7061e15148498019017a1fbc7ee40c984f209ec69182f9019102e601580ed01c6257c03b804f0086413c05c40e581ca00ac076805306ae295a072c215009d038e1ab8052814b00ac0278053014a00ac076804f1cce257c1838c18805703b40278043001a08fc0a880f701e203a4029808b01d600ac072827d06ae038a075c00d04ca1ea2015c04f00560d5c07c8da301d503e607c830905f63be207ccdad05fa367a074c0f701e2010c11f80ed02a200c407483cf001a013c2eb84a50aae117422f828704ca200c30980530e6200640978f2d2de63e6207bc043001a03ce00782930462185430b817681e303b4078805d1a3503c6006804f00a60d5c6a380ef9a4e0bf468f40e5809e09bc13e80e481db00ec0a840e78b8202c41858bde81cb3ba40728d9b06960bf4766813d138103961848ed281c3179ca2f40a381463f9a06acff71201023e940808e81a33d1c1818dde817f3b3c6ce83031ddd029e51f8075812a01d40038013037e430c5128063145d01d651680a7145e029c10287b7072602fc51b8553028a01d205fc063144a013c04a85c5252e0ce451340a7800e025203ad28b009d01ce0398210803f02fc019801f01a201d4039c00d2581007e03980a7003d034605f80330646084203ac075006502fe0538073035a00ca053c6b1255601cc019932101ea1c1c0d98651014d02c66068c0f0b81029e9f0804f02be02961ab8d8480e701cc99040759906071a039c04326c6320c00e804f02be082c03983570e0e287a039c043003a082c9b1804f1bc600c400e8c8300ea057cbe0804304164d8c02780730c9a1ab435580a503d65b442d680a706de0f3c0ac40a7803a320c03a97c10c9a00c40af819b069e0f6408e816c806f193424c8036814b147c860408d8486007203bcb3b034d01ce120801c80af1ee4130800f02ba1b843b58712805f09c4068402784363422008d45911e9003610686550086092c122825f047e0104017800b2526003405396950ed201dc008805718c62ef4013808c8023083c6d480b100ea1ccc34b84690021015e1068245008600bc00580a72d5e5a54311825f009e015c127813901aa057a02bc0770016010c05396952d5e00bc02b8245041e092c020823f04be013c10687330d2e0924039846900ea029409c8dd11bae0424150867d1a9101ce12286970e6601dc017820f008608fc10680731ba202fc6eb4073848a1a5c39980770016010c05396950ed2003432a9293041e08fc12f820d00e602fc5eb8ccf04de))) (q (ReplayFast.packedGroup 6 0x1f8410c8e171cae0c246bf400380a6003c671800118ee04340018d5101fe010c053808721f9000e0008c77001e338c02180031c52042405380871002000463b8e29021200747298029000e384c009801908d211d42398e491c9a56149c780572b65006604890968007003c00140178002013c63f8c6506163302007c043001e00cc0ea904d0022010c007803303aa4134be080f5002a097c0694015809e010c02c8de30f86126c01b40118066001c027804300be4d8ca03400f800e010c00981bf001e00bc0f6936300bd003e00981bf0002013c02184b702ae413c1428fa50a7207b423495d11bf2005c38d854d1c9100060278043002200040078015006a413c0664015801e00040278015024e501a00ac0150022010200ac04f001e1f0c6f18019003a0004003804300723b546178e8f1ec61a8c0348ff500a600543ee8023041e47c201cc019003a003c02780391d520c146ef4039809e003c3e1801100da00e402a82048073003c6c88001003239dc60680071cd2013c6f187c3003a00f43e681e90fc61f7406c80a3019611a42438ea1007218ec04488ff120640047fb8a0507da354c20f92ae80db003c0278de3000e0c146d78d9d17be0884351806d00a61f74011406d809e003c3e18069802201561a78064804718f4027800f0f86378c00c801d000200f43e681e90fc6036405180cb08d2121c3689713012900660078059001e000400c812700a9006600780010022008c0a880190fc202e2011c00f0022008c02740418bda0382011c08d1bc5006602181510fbe033a007c001000e010c0f69363004600040f6804326c6097c01396e9000e013c18480410032003c1388ee68033010c000936303da097c008804f1b5e006410a4041809e00040f6804326c6097c013830905fa00446ef8f470033054409e97bd012d003e027800103da010c9b1825f004e0c2417e82310c2a184c0088007001e09c43a18d9d1d9e054409e97bd018e56cc0b280188003000400380431a16349c03480412dd2346c0168d3f003a350c080806d19f208ecaa487a880db18c4351822f0cbe5c3446e80b480d30004693804f008633dc18282f919aa495468f40118002001c021800f009e00cc0088bd31a4e01a467b8083060e0c1417c801f1a8e335488387e1027a05047fa814d035e00ea034c0110066010401640118066010c12e8010804f001c7778fa104e23cc2008c01100b200ca008c011009e378c0758d848023007c0198043001e013c32681d70fc200ec02986d70022009c05d880b00d2033c14285bf035e2f3a034c12707b101660038c1900d2306a02ac0071c2637e41368e288007001c0014035824e0302001c1ad000500bea03804e804f010c01596ac802300ac02c4001800202a400381ad000202a40038003803a069a000c0a900860104b74802d003a00040f99549203e18bc0088091004e03f402a86a3006a000c0178d7680ab03f40488f991f0601e47c8802f825a00ba01ac04f1e623c6404087790069009e021800100825524b7480df0f4d000e351801d000620a44168ff7102a1b3401380fa805f38a47298e4f1c921a8c3a1886c804f013c3518743203a3e72008c0410086000480f9549015200b400e96e9000e013c7738eeb1d9600447778ee30e86009c0038041015200b401980fd0182384a013c003019220a43bc80d4800302a4020802d003a010cb748007047600047738eeb1d963ab43a181fb1aaa384c09080330181004600380a9008200b400e8eeb08d211cc23a8ee528463b8a000c0a9005e08ec1078041005a007402196e9000200447938eaf1e5a197c351806d0c62009c050402d8086087402e40118476000475780432dd23c9c32f820f002600cc00e8f2d005a1d046ab8f210246466a000c0a9005e083c02196e904de0074037801100aa000403b87430cbe01eca3282d080f70074019801301fa06fc729407784de007401980911f321a8ca0f80fd0182393a000c26f003a024403183c1059e01dc7cc97cd10e221cc408882b03f2000405740778e86197c7bd81fd05623592008c06f04de007404880a9005e083c02196e9002601dc7cc81fb0cbe3594a31825528ae182c7cf807d08d201ec6bb8123097a149420f801080fb380c05a407b803a00cc02196e9009e004c2349009284601fc3b28f91067602da03bc06f04de02a4017823b041e010cb74806d2f9a21c443a8811102a400c3048027283101be137801d012202a4017823b00865ba475c8ebb0e8618c4351806d14f6009e351827708d211cc8049423083e3e3475b80271e4101b602196e90476245c78c8f811d6a18c4be6887111f202d2017c00700863c2c76a826f003a069c7b196e91eba1d0c017901f122e3d52017cf630c621d0c351820f04763ac432f8027005e107c234900929fd01a60038c19097e278a02ec00700ba3cb40be8d1a80cf02fc03e826f00c101463fa8369021204ea003c05100864084003803300950146028804305fe001c019805103be012c034807680a3001c028405580aa3e6c7cc87391e4d00d601a89011ff202ba02dc04f188a02c41858be0800f001c037810c800f304402d8053000e00ec1ab8043009e01cc3e1402b8086003c015405b800e007c3588043001e304401d86e302ae00ae0e8858f011d001e03d800d00da010c007804f000e) (q (ReplayFast.packedGroup 4 0x40068151009e010c9b187e10006036c0c44003801a05443f087e500864d8c000810d0f7e000c003804f0156005c04f8feb01de1024005809d275612a40088015023a04ac024809904da354c7508d9101260024211808510610056006815100864d8c3f08070802300340a8804326c61f84003804f013e3aac13680988017013c02d80150b8100060068151021a1efc02780430bb60004005936309121f8400880ab01de016c829801581ce310a008c001001600340a887e100864d8c00180c3021a1efc02781a901d603b40229052801700040068151021a1efc021918704be0162000c00d02a204343df8007009e000459d87e11b0a038c0254001800600340a88043021a1efc0008007002601740359489001608640078359069e00fc952801b0269003e0038067009d003664180030086014c0068031003e037402e820b017a0042006c043001a003c9b180190dc61b5c02180150056055a00cc03b001f0164001800d000e010c12f81a30322029402f400d80ba001c02181ad00e600ea001c001000e010c0078003003200cc1e780f5035a00b402e800d007608fc10c86bf003e275c6a5808b00a2013200cc0c10007003c0008ce318ee000c00c81091c51006684a80a68007001c709800f19c6013c0218053000600cc02f863304de) (ReplayFast.packedGroup 3 0xa000c0008033008640840254003800200cc012800300c604a40008033002606e4012801d009e010c0f481791afe0414ad9815680070004019807500ca0e3c012801d009e2a2c19d802121be17245498a990f1e56ca000c04f008600340868151000600043f0821900aa3612000c00100b9000e006810d00aa0004006815100ba1f8400740018086000c004800b04be0044000804f00c2009c13880d0800300340058001008e09d40d1810d000e03c2008c009001a010c005825f021a001c0278055017d002e001805880130004021820a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37767 : (runProg 6 (evenMask 217) (s37767,get4 s37767 0) p37767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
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
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h30 h64 h76 h78 h87 h88 h91 h92 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3258 u123 123) u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4584,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1778,Z6306,Z1778,Z1778⟩,⟨Z2483,(R (R Z7320 u16 16) u88 88),Z2483,Z2483⟩⟩,⟨⟨(R Z188 u76 76),Z3553,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1126,Z4903,Z1126,Z1126⟩,⟨Z1972,(R (R Z6805 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u124 Z2659 124),Z7442,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z356,Z3811,Z356,Z356⟩,⟨Z1316,(R (R Z5157 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2079,(R Z6962 u30 30),Z2079,Z2079⟩,⟨Z2787,(R (R Z7645 u88 88) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4150 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1560,Z5639,Z1560,Z1560⟩,⟨(R u43 Z2244 43),Z7189,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2972 u60 60),(R (R Z7826 u64 64) u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z4716,Z1000,Z1000⟩,⟨Z1849,(R Z6486 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2514 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1186 87),(R (R Z5077 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1992,(R (R Z6838 u64 64) u128 128),Z1992,Z1992⟩,⟨(R u49 Z2682 49),(R (R Z7473 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z384,Z3854,Z384,Z384⟩,⟨(R Z1354 u92 92),(R (R Z5176 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2095,(R (R Z6992 u30 30) u92 92),Z2095,Z2095⟩,⟨(R u87 Z2822 87),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z758,(R (R Z4176 u14 14) u78 78),Z758,Z758⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5785,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2311 45),(R (R Z7228 u88 88) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3011 43),(R (R Z7851 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z4775,Z1031,Z1031⟩,⟨Z1876,(R (R Z6650 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u49 Z2531 49),(R Z7370 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3683,Z285,Z285⟩,⟨Z1214,(R (R Z5096 u14 14) u78 78),Z1214,Z1214⟩,⟨Z2041,(R (R Z6883 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2746,(R (R Z7569 u30 30) u88 88),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z449 65),Z3886,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1466,Z5240,Z1466,Z1466⟩,⟨Z2178,Z7032,Z2178,Z2178⟩,⟨Z2852,Z7724,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1630,(R (R Z6026 u64 64) u128 128),Z1630,Z1630⟩,⟨(R u109 Z2328 109),(R Z7251 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,Z4863,Z1076,Z1076⟩,⟨(R u109 Z1925 109),Z6759,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),(R Z7413 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3759,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1278 u27 27),(R (R Z5139 u14 14) u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2059,(R Z6928 u16 16),Z2059,Z2059⟩,⟨Z2771,Z7614,Z2771,Z2771⟩⟩,⟨⟨(R u43 Z525 43),Z4044,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1506,Z5382,Z1506,Z1506⟩,⟨(R u43 Z2217 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7764 u92 92),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z921,Z4446,Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6232 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7291 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3263 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z4600,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1782,Z6336,Z1782,Z1782⟩,⟨(R u49 Z2490 49),(R Z7325 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3591,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1130,(R (R Z5062 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1979,(R (R Z6817 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u124 Z2663 124),(R Z7446 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z365,Z3818,Z365,Z365⟩,⟨Z1323,(R (R Z5161 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2083,Z6969,Z2083,Z2083⟩,⟨Z2804,(R (R Z7650 u88 88) u92 92),Z2804,Z2804⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4159 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1569 u78 78),Z5743,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7193 u30 30),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2978,Z7833,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3375,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R Z4753 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1856,Z6520,Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨(R u87 Z1190 87),(R (R Z5081 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1996,(R Z6843 u92 92),Z1996,Z1996⟩,⟨(R u49 Z2700 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨(R Z1359 u92 92),(R (R Z5181 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2099,(R Z7003 u30 30),Z2099,Z2099⟩,⟨(R u87 Z2829 87),(R Z7682 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z775,(R (R Z4184 u14 14) u78 78),Z775,Z775⟩,⟨(R u87 Z1607 87),Z5797,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2315 109),(R Z7234 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4789,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1883,Z6716,Z1883,Z1883⟩,⟨(R u113 Z2551 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3690,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1218,(R (R Z5101 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2047,Z6904,Z2047,Z2047⟩,⟨Z2754,(R Z7576 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z3978 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R Z1490 u30 30),Z5264,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2199,Z7049,Z2199,Z2199⟩,⟨(R Z2861 u64 64),(R (R Z7732 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4276,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6062 u92 92),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2332 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,⟨Z1093,Z4870,Z1093,Z1093⟩,⟨Z1943,(R Z6766 u16 16),Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3763,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1284 91),(R (R Z5143 u14 14) u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2063,Z6935,Z2063,Z2063⟩,⟨Z2775,Z7628,Z2775,Z2775⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4126 u14 14) u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1515,Z5435,Z1515,Z1515⟩,⟨(R u43 Z2224 43),(R Z7174 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2924 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z927,Z4516,Z927,Z927⟩,⟨Z1742,(R (R Z6248 u16 16) u88 88),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7296 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z4624,Z990,Z990⟩,⟨(R u43 Z1801 43),(R Z6412 u92 92),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2505 49),(R Z7330 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,(R (R Z5066 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1984,(R Z6821 u88 88),Z1984,Z1984⟩,⟨(R u124 Z2668 124),(R Z7455 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z374 u16 16),Z3827,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1340,(R (R Z5166 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2087,(R (R Z6973 u30 30) u88 88),Z2087,Z2087⟩,⟨(R Z2812 u23 23),(R Z7660 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4166 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1575,Z5756,Z1575,Z1575⟩,⟨(R u107 Z2273 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2985 124),(R (R Z7839 u64 64) u128 128),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,(R (R Z4759 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1861,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1861,Z1861⟩,⟨(R u49 Z2523 49),(R Z7349 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3658,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1194 87),(R (R Z5086 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2017,Z6859,Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3877,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R Z5186 u14 14) u78 78),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7012,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z813,Z4196,Z813,Z813⟩,⟨(R u91 Z1611 91),Z5819,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2319 109),(R Z7238 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3105⟩⟩,⟨⟨⟨Z87,Z3464,Z87,Z87⟩,⟨(R Z1063 u23 23),Z4797,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1887,Z6727,Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R Z7393 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3710,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1222 u23 23),(R (R Z5119 u14 14) u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2051,Z6912,Z2051,Z2051⟩,⟨Z2759,(R (R Z7588 u30 30) u92 92),Z2759,Z2759⟩⟩,⟨⟨Z505,Z3988,Z505,Z505⟩,⟨Z1494,Z5287,Z1494,Z1494⟩,⟨Z2203,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R Z7744 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z883,Z4312,Z883,Z883⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z6098 u64 64) u128 128),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u109 Z2356 109),Z7274,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨Z160,Z3521,Z160,Z160⟩,⟨Z1099,Z4876,Z1099,Z1099⟩,⟨Z1958,(R Z6773 u16 16),Z1958,Z1958⟩,⟨Z2628,(R Z7426 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z336 87),Z3773,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1293 91),(R (R Z5148 u14 14) u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2067,Z6942,Z2067,Z2067⟩,⟨Z2779,(R (R Z7633 u88 88) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4131 u14 14) u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1546,Z5495,Z1546,Z1546⟩,⟨(R u107 Z2230 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z932,Z4540,Z932,Z932⟩,⟨Z1756,(R Z6262 u16 16),Z1756,Z1756⟩,⟨(R Z2456 u64 64),(R Z7302 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z4676,Z995,Z995⟩,⟨(R u107 Z1827 107),(R Z6452 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1144 u88 88),(R (R Z5071 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1988,Z6832,Z1988,Z1988⟩,⟨Z2673,Z7464,Z2673,Z2673⟩⟩,⟨⟨(R Z379 u16 16),Z3831,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1350,(R (R Z5171 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2091,(R Z6980 u88 88),Z2091,Z2091⟩,⟨Z2818,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z750,(R (R Z4172 u14 14) u78 78),Z750,Z750⟩,⟨(R u91 Z1599 91),Z5764,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 Z2300 45),Z7222,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2989,(R (R Z7845 u64 64) u128 128),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1014,(R (R Z4763 u14 14) u78 78),Z1014,Z1014⟩,⟨Z1866,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3677,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5092 u14 14) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2022,(R (R Z6873 u64 64) u128 128),Z2022,Z2022⟩,⟨(R u113 Z2725 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,Z5195,Z1424,Z1424⟩,⟨Z2155,(R (R Z7021 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2844,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4220,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5864,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2324 109),Z7246,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),Z4836,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u45 Z1892 45),(R Z6748 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2574,Z7403,Z2574,Z2574⟩⟩,⟨⟨Z315,Z3733,Z315,Z315⟩,⟨(R Z1226 u23 23),(R (R Z5123 u14 14) u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2055,(R Z6919 u16 16),Z2055,Z2055⟩,⟨Z2764,(R Z7601 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R Z510 u78 78),Z4016,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1498,Z5309,Z1498,Z1498⟩,⟨(R u43 Z2212 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R Z7759 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z906,Z4356,Z906,Z906⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6216,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u109 Z2361 109),Z7284,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨Z174,Z3546,Z174,Z174⟩,⟨Z1107,Z4884,Z1107,Z1107⟩,⟨Z1965,(R Z6781 u88 88),Z1965,Z1965⟩,⟨Z2651,(R Z7434 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z346 87),Z3795,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1309,(R (R Z5152 u14 14) u78 78),Z1309,Z1309⟩,⟨Z2075,(R (R Z6958 u64 64) u128 128),Z2075,Z2075⟩,⟨Z2783,(R Z7641 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4145 u14 14) u78 78),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1552,Z5626,Z1552,Z1552⟩,⟨(R u107 Z2239 107),(R Z7184 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2965,(R (R Z7807 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4560,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1771,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1771,Z1771⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3260 u123 123) u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z968 87),Z4588,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1779,Z6318,Z1779,Z1779⟩,⟨(R Z2484 u128 128),(R Z7321 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R Z189 u76 76),Z3555,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1127,(R (R Z5057 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1973,(R Z6806 u88 88),Z1973,Z1973⟩,⟨Z2660,(R (R Z7443 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z359,Z3813,Z359,Z359⟩,⟨Z1317,(R (R Z5158 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2080,Z6963,Z2080,Z2080⟩,⟨Z2789,(R (R Z7647 u88 88) u92 92),Z2789,Z2789⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4152 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1563,Z5645,Z1563,Z1563⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7190 u88 88),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u124 Z2973 124),(R (R Z7829 u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,Z4732,Z1001,Z1001⟩,⟨Z1850,(R (R (R Z6490 u64 64) u88 88) u128 128),Z1850,Z1850⟩,⟨(R u113 Z2515 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1187 87),(R (R Z5078 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1993,(R (R Z6839 u30 30) u92 92),Z1993,Z1993⟩,⟨(R u49 Z2688 49),(R (R Z7478 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨(R Z1355 u92 92),(R (R Z5177 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2096,(R Z6997 u92 92),Z2096,Z2096⟩,⟨(R u87 Z2823 87),(R Z7678 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z772,(R (R Z4181 u14 14) u78 78),Z772,Z772⟩,⟨(R u91 Z1604 91),Z5789,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2312 45),(R Z7230 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),(R (R Z7852 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3433,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4776,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1877,(R (R Z6710 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z286,Z3684,Z286,Z286⟩,⟨Z1215,(R (R Z5097 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2043,Z6897,Z2043,Z2043⟩,⟨Z2748,(R Z7570 u88 88),Z2748,Z2748⟩⟩,⟨⟨Z455,Z3910,Z455,Z455⟩,⟨Z1477,Z5241,Z1477,Z1477⟩,⟨Z2195,(R (R Z7033 u64 64) u128 128),Z2195,Z2195⟩,⟨Z2853,Z7727,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4248,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6042,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2329,(R Z7253 u92 92),Z2329,Z2329⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1077,Z4864,Z1077,Z1077⟩,⟨(R u109 Z1930 109),Z6760,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),Z7415,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3760,Z328,Z328⟩,⟨Z1279,(R (R Z5140 u14 14) u78 78),Z1279,Z1279⟩,⟨Z2060,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2060,Z2060⟩,⟨Z2772,(R (R Z7617 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z551 107),Z4048,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1507,Z5384,Z1507,Z1507⟩,⟨(R u43 Z2221 43),(R (R Z7166 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z923,Z4448,Z923,Z923⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6234 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7292 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4608,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1784,Z6342,Z1784,Z1784⟩,⟨(R u49 Z2491 49),(R Z7326 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3595,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1131,(R (R Z5063 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1981,(R Z6818 u88 88),Z1981,Z1981⟩,⟨(R u124 Z2665 124),(R Z7449 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z366,Z3823,Z366,Z366⟩,⟨Z1327,(R (R Z5163 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2084,(R (R Z6970 u64 64) u128 128),Z2084,Z2084⟩,⟨(R Z2809 u23 23),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4160 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1570 u78 78),Z5749,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u107 Z2269 107),Z7194,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2979,Z7834,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R (R Z4755 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1858,(R (R Z6532 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z251,Z3653,Z251,Z251⟩,⟨(R u87 Z1191 87),(R (R Z5082 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2006,(R Z6844 u92 92),Z2006,Z2006⟩,⟨(R u113 Z2708 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z394,Z3874,Z394,Z394⟩,⟨(R u91 Z1397 91),(R (R Z5182 u14 14) u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2100,(R Z7005 u30 30),Z2100,Z2100⟩,⟨Z2830,(R Z7683 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z776,(R (R Z4186 u14 14) u78 78),Z776,Z776⟩,⟨Z1608,Z5798,Z1608,Z1608⟩,⟨(R u109 Z2316 109),(R Z7235 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4791,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1884,Z6720,Z1884,Z1884⟩,⟨(R u113 Z2552 113),(R Z7385 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3694,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1219,(R (R Z5116 u14 14) u78 78),Z1219,Z1219⟩,⟨Z2048,(R Z6905 u88 88),Z2048,Z2048⟩,⟨Z2755,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z3979 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1491 u30 30),Z5273,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2200,(R Z7055 u16 16),Z2200,Z2200⟩,⟨Z2863,(R (R Z7734 u30 30) u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4280,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6064 u92 92),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z7268,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3153⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3510,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1095,Z4871,Z1095,Z1095⟩,⟨Z1950,(R (R Z6767 u16 16) u88 88),Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R Z7423 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z333,Z3764,Z333,Z333⟩,⟨Z1286,(R (R Z5144 u14 14) u78 78),Z1286,Z1286⟩,⟨Z2064,(R Z6936 u92 92),Z2064,Z2064⟩,⟨Z2776,(R (R Z7629 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4128 u14 14) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1516,Z5441,Z1516,Z1516⟩,⟨(R u107 Z2226 107),(R Z7175 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z929,Z4520,Z929,Z929⟩,⟨Z1743,(R Z6250 u16 16),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7297 u16 16) u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z4636,Z991,Z991⟩,⟨(R u107 Z1815 107),Z6436,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1141,(R (R Z5067 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1985,(R Z6822 u88 88),Z1985,Z1985⟩,⟨(R u124 Z2669 124),(R Z7457 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3828,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1341,(R (R Z5167 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2088,(R Z6974 u88 88),Z2088,Z2088⟩,⟨Z2815,(R Z7663 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4167 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,Z5757,Z1576,Z1576⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7215 u88 88),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2986 124),(R (R Z7841 u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3388,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,(R (R Z4760 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1862,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1862,Z1862⟩,⟨(R u49 Z2524 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3671,Z270,Z270⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5087 u14 14) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2018,(R (R Z6862 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3878,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R Z5188 u14 14) u78 78),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7015 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2840,(R (R Z7688 u30 30) u92 92),Z2840,Z2840⟩⟩,⟨⟨Z823,Z4204,Z823,Z823⟩,⟨(R u87 Z1612 87),Z5828,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2320 109),(R Z7239 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1064 u23 23),Z4806,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1888,(R (R Z6730 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u113 Z2556 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3712,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1223 u23 23),(R (R Z5120 u14 14) u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2052,Z6913,Z2052,Z2052⟩,⟨Z2760,(R Z7593 u92 92),Z2760,Z2760⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4000,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1495,Z5288,Z1495,Z1495⟩,⟨Z2204,(R (R Z7081 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2867,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z894,Z4336,Z894,Z894⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z6100 u64 64) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u109 Z2357 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3524,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1101,Z4878,Z1101,Z1101⟩,⟨Z1959,(R Z6774 u16 16),Z1959,Z1959⟩,⟨Z2647,(R Z7431 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z340 87),Z3774,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1299,(R (R Z5149 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2068,Z6943,Z2068,Z2068⟩,⟨Z2780,(R Z7638 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4132 u14 14) u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1547,Z5499,Z1547,Z1547⟩,⟨(R u107 Z2232 107),(R Z7180 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2952,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z933,Z4548,Z933,Z933⟩,⟨Z1768,(R Z6280 u16 16),Z1768,Z1768⟩,⟨(R Z2457 u16 16),(R Z7303 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,Z4680,Z996,Z996⟩,⟨(R u107 Z1828 107),(R (R Z6456 u88 88) u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),(R (R Z5072 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1989,Z6834,Z1989,Z1989⟩,⟨(R u124 Z2674 124),(R (R Z7467 u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z380,Z3842,Z380,Z380⟩,⟨Z1351,(R (R Z5172 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2092,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2092,Z2092⟩,⟨Z2819,(R Z7673 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z752,(R (R Z4173 u14 14) u78 78),Z752,Z752⟩,⟨(R u87 Z1600 87),Z5769,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2301 45),Z7223,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2990,(R (R Z7847 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3397,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,(R (R Z4764 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1873,Z6616,Z1873,Z1873⟩,⟨(R u49 Z2528 49),(R (R Z7360 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z276,Z3679,Z276,Z276⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5093 u14 14) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2025,(R (R Z6877 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u113 Z2726 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u12 Z1425 12),Z5209,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2175,Z7024,Z2175,Z2175⟩,⟨Z2846,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R Z827 u78 78),Z4224,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u91 Z1617 91),Z5865,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2325 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),Z4859,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 Z1899 45),Z6751,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2575,(R (R Z7410 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z318,Z3735,Z318,Z318⟩,⟨Z1254,(R (R Z5125 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2056,(R (R Z6920 u16 16) u88 88),Z2056,Z2056⟩,⟨Z2768,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4020,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1499,Z5341,Z1499,Z1499⟩,⟨(R u43 Z2213 43),(R (R Z7151 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2887 u128 128),(R Z7760 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z907,Z4364,Z907,Z907⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6218,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u109 Z2363 109),Z7287,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3189⟩⟩,⟨⟨⟨Z179,Z3547,Z179,Z179⟩,⟨Z1108,Z4885,Z1108,Z1108⟩,⟨Z1966,Z6785,Z1966,Z1966⟩,⟨(R Z2652 u60 60),(R Z7435 u30 30),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z348,Z3799,Z348,Z348⟩,⟨Z1310,(R (R Z5153 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2076,(R Z6959 u88 88),Z2076,Z2076⟩,⟨Z2784,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z618,(R (R Z4146 u14 14) u78 78),Z618,Z618⟩,⟨Z1554,Z5630,Z1554,Z1554⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7185 u16 16),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R Z2968 u60 60),(R (R Z7814 u64 64) u128 128),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4568,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1772,Z6300,Z1772,Z1772⟩,⟨Z2476,(R Z7307 u16 16),Z2476,Z2476⟩,(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z969 87),Z4592,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1780,Z6320,Z1780,Z1780⟩,⟨(R Z2485 u128 128),(R (R Z7322 u16 16) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z190,Z3560,Z190,Z190⟩,⟨Z1128,(R (R Z5058 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1975,Z6807,Z1975,Z1975⟩,⟨Z2661,(R (R Z7444 u30 30) u92 92),Z2661,Z2661⟩⟩,⟨⟨Z360,Z3816,Z360,Z360⟩,⟨Z1321,(R (R Z5159 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2081,Z6964,Z2081,Z2081⟩,⟨Z2795,(R (R Z7648 u88 88) u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4156 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1566 u78 78),Z5648,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u43 Z2247 43),Z7191,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2975 124),(R (R Z7831 u64 64) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3372,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1002,(R (R Z4751 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1852,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1852,Z1852⟩,⟨(R u113 Z2516 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1188 87),(R (R Z5079 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1994,(R Z6840 u92 92),Z1994,Z1994⟩,⟨(R u49 Z2694 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z388,Z3866,Z388,Z388⟩,⟨(R Z1356 u92 92),(R (R Z5178 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2097,(R Z6999 u92 92),Z2097,Z2097⟩,⟨Z2827,(R Z7679 u88 88),Z2827,Z2827⟩⟩,⟨⟨Z773,(R (R Z4182 u14 14) u78 78),Z773,Z773⟩,⟨(R u91 Z1605 91),Z5791,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2313 109),(R Z7231 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4779,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1879,(R (R Z6712 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u113 Z2549 113),(R Z7377 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z289,Z3686,Z289,Z289⟩,⟨Z1216,(R (R Z5098 u14 14) u78 78),Z1216,Z1216⟩,⟨Z2044,(R Z6901 u16 16),Z2044,Z2044⟩,⟨Z2749,(R Z7571 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z459,Z3930,Z459,Z459⟩,⟨Z1480,Z5243,Z1480,Z1480⟩,⟨Z2197,(R (R Z7035 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2856,Z7728,Z2856,Z2856⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4252,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6044,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2330 45),(R Z7255 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1082 87),Z4868,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1931 109),(R (R Z6763 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),Z7419,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3761,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1281 91),(R (R Z5141 u14 14) u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2061,Z6933,Z2061,Z2061⟩,⟨Z2773,(R (R Z7622 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4122 u14 14) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1513,Z5390,Z1513,Z1513⟩,⟨(R u43 Z2222 43),(R (R Z7169 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z925,Z4462,Z925,Z925⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4616,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u43 Z1789 43),(R (R Z6346 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2495 49),(R Z7327 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨Z1138,(R (R Z5064 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1982,(R (R Z6819 u88 88) u92 92),Z1982,Z1982⟩,⟨Z2666,(R Z7451 u92 92),Z2666,Z2666⟩⟩,⟨⟨Z369,Z3825,Z369,Z369⟩,⟨Z1338,(R (R Z5164 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2085,(R Z6971 u88 88),Z2085,Z2085⟩,⟨(R Z2810 u23 23),(R (R Z7656 u30 30) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4164 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1571 u78 78),Z5753,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u107 Z2270 107),Z7198,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2983 124),(R (R Z7836 u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,(R (R Z4757 u14 14) u78 78),Z1006,Z1006⟩,⟨Z1859,(R Z6556 u92 92),Z1859,Z1859⟩,⟨(R u113 Z2521 113),(R Z7345 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3654,Z263,Z263⟩,⟨(R u87 Z1192 87),(R (R Z5083 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2012,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2012,Z2012⟩,⟨(R u113 Z2712 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z397,Z3875,Z397,Z397⟩,⟨(R u91 Z1403 91),(R (R Z5183 u14 14) u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2101,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2101,Z2101⟩,⟨(R u87 Z2831 87),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z811,(R (R Z4188 u14 14) u78 78),Z811,Z811⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5807,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2317 109),(R Z7236 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1042,Z4793,Z1042,Z1042⟩,⟨Z1885,Z6723,Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z296,Z3707,Z296,Z296⟩,⟨Z1220,(R (R Z5117 u14 14) u78 78),Z1220,Z1220⟩,⟨Z2049,(R Z6907 u92 92),Z2049,Z2049⟩,⟨Z2757,Z7584,Z2757,Z2757⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z3980 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1492,Z5280,Z1492,Z1492⟩,⟨Z2201,(R (R Z7056 u16 16) u88 88),Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R (R Z7737 u30 30) u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4284,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6088,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3517,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1096,Z4872,Z1096,Z1096⟩,⟨Z1955,(R (R Z6770 u16 16) u30 30),Z1955,Z1955⟩,⟨(R u113 Z2617 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3765,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1287,(R (R Z5146 u14 14) u78 78),Z1287,Z1287⟩,⟨Z2065,(R Z6937 u30 30),Z2065,Z2065⟩,⟨Z2777,(R (R Z7631 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4129 u14 14) u78 78),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1517,Z5483,Z1517,Z1517⟩,⟨(R u107 Z2227 107),(R (R Z7176 u16 16) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z930,Z4524,Z930,Z930⟩,⟨Z1754,(R (R Z6254 u16 16) u92 92),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7299 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z4644,Z993,Z993⟩,⟨(R u107 Z1818 107),(R (R Z6446 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3617,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1142 u88 88),(R (R Z5068 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1986,(R Z6825 u88 88),Z1986,Z1986⟩,⟨(R u124 Z2671 124),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3829,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1342,(R (R Z5168 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2089,(R Z6975 u88 88),Z2089,Z2089⟩,⟨Z2816,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4168 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1582,Z5761,Z1582,Z1582⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7217 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2987 124),(R (R Z7842 u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3392,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1012,(R (R Z4761 u14 14) u78 78),Z1012,Z1012⟩,⟨Z1863,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1863,Z1863⟩,⟨(R u49 Z2525 49),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3672,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5089 u14 14) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2020,Z6863,Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3879,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R Z5189 u14 14) u78 78),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7016,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2841,(R Z7693 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4212,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u87 Z1613 87),Z5830,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2322 109),Z7240,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),Z4808,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1889,Z6745,Z1889,Z1889⟩,⟨(R u113 Z2557 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3713,Z300,Z300⟩,⟨(R Z1224 u23 23),(R (R Z5121 u14 14) u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2053,(R (R Z6916 u64 64) u128 128),Z2053,Z2053⟩,⟨Z2762,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4008,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1496,Z5293,Z1496,Z1496⟩,⟨Z2205,(R (R Z7106 u64 64) u128 128),Z2205,Z2205⟩,⟨Z2869,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z895,Z4340,Z895,Z895⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6170 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 Z2358 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z164,Z3525,Z164,Z164⟩,⟨Z1102,Z4879,Z1102,Z1102⟩,⟨Z1962,(R Z6775 u16 16),Z1962,Z1962⟩,⟨(R Z2649 u60 60),(R Z7432 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u87 Z342 87),Z3793,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1305,(R (R Z5150 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2069,Z6944,Z2069,Z2069⟩,⟨Z2781,(R Z7639 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4138 u14 14) u78 78),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1549,Z5604,Z1549,Z1549⟩,⟨(R u107 Z2234 107),(R Z7181 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2953,(R (R Z7802 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z934,Z4552,Z934,Z934⟩,⟨Z1769,(R Z6288 u16 16),Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7304 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,Z4692,Z998,Z998⟩,⟨Z1833,(R Z6462 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2512 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R (R Z5073 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1990,Z6835,Z1990,Z1990⟩,⟨Z2677,Z7468,Z2677,Z2677⟩⟩,⟨⟨Z381,Z3843,Z381,Z381⟩,⟨Z1352,(R (R Z5173 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2093,Z6988,Z2093,Z2093⟩,⟨(R u87 Z2820 87),(R Z7674 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z753,(R (R Z4174 u14 14) u78 78),Z753,Z753⟩,⟨Z1601,Z5770,Z1601,Z1601⟩,⟨(R u45 Z2309 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2991,(R (R Z7848 u64 64) u128 128),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3399,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,(R (R Z4766 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1874,(R (R Z6626 u64 64) u128 128),Z1874,Z1874⟩,⟨(R u49 Z2529 49),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z277,Z3680,Z277,Z277⟩,⟨Z1212,(R (R Z5094 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2032,(R (R Z6880 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2731,(R Z7567 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1427 12),Z5238,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2176,(R (R Z7026 u64 64) u128 128),Z2176,Z2176⟩,⟨Z2847,Z7708,Z2847,Z2847⟩⟩,⟨⟨(R Z828 u76 76),Z4232,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u87 Z1618 87),Z5964,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2326 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),Z4860,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 Z1918 109),(R Z6752 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),(R Z7411 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3756,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1275 u27 27),(R (R Z5126 u14 14) u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2057,(R Z6924 u16 16),Z2057,Z2057⟩,⟨Z2769,Z7608,Z2769,Z2769⟩⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,⟨Z1500,Z5373,Z1500,Z1500⟩,⟨(R u43 Z2214 43),Z7152,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z908,Z4368,Z908,Z908⟩,⟨Z1678,Z6220,Z1678,Z1678⟩,⟨(R Z2381 u78 78),Z7288,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3191⟩⟩,⟨⟨⟨Z180,Z3550,Z180,Z180⟩,⟨Z1111,Z4892,Z1111,Z1111⟩,⟨Z1967,Z6789,Z1967,Z1967⟩,⟨(R Z2653 u60 60),Z7436,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨Z1311,(R (R Z5155 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2077,Z6960,Z2077,Z2077⟩,⟨Z2785,(R (R (R Z7643 u30 30) u88 88) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4147 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1556,Z5632,Z1556,Z1556⟩,⟨Z2242,(R Z7186 u16 16),Z2242,Z2242⟩,⟨(R Z2970 u60 60),Z7819,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z959 u23 23),Z4572,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1774,(R Z6302 u88 88),Z1774,Z1774⟩,⟨Z2479,(R (R Z7308 u16 16) u88 88),Z2479,Z2479⟩,(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3262 u123 123) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z970 91),Z4596,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1781,Z6334,Z1781,Z1781⟩,⟨(R Z2486 u128 128),(R (R Z7323 u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z191 u76 76),Z3589,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1129,(R (R Z5060 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1976,(R Z6808 u92 92),Z1976,Z1976⟩,⟨(R u124 Z2662 124),(R Z7445 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z363,Z3817,Z363,Z363⟩,⟨Z1322,(R (R Z5160 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2082,Z6967,Z2082,Z2082⟩,⟨Z2801,(R (R Z7649 u88 88) u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4157 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1568 u78 78),Z5713,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7192 u92 92),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u124 Z2976 124),(R (R Z7832 u64 64) u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨Z35,Z3373,Z35,Z35⟩,⟨Z1003,(R (R Z4752 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1853,Z6518,Z1853,Z1853⟩,⟨(R u113 Z2517 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R u87 Z1189 87),(R (R Z5080 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1995,(R Z6841 u92 92),Z1995,Z1995⟩,⟨(R u49 Z2699 49),Z7484,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z390,Z3868,Z390,Z390⟩,⟨(R Z1357 u92 92),(R (R Z5179 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2098,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2098,Z2098⟩,⟨(R u87 Z2828 87),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z774,(R (R Z4183 u14 14) u78 78),Z774,Z774⟩,⟨(R u87 Z1606 87),Z5792,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2314 109),(R Z7233 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3436,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1038 u88 88),Z4780,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1882,Z6714,Z1882,Z1882⟩,⟨(R u113 Z2550 113),(R Z7379 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3688,Z292,Z292⟩,⟨Z1217,(R (R Z5100 u14 14) u78 78),Z1217,Z1217⟩,⟨Z2046,Z6902,Z2046,Z2046⟩,⟨Z2750,(R Z7574 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z3977 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1489 u30 30),Z5245,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2198,(R (R Z7036 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2859,(R (R Z7729 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4272,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6052,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2331 45),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z139,Z3505,Z139,Z139⟩,⟨(R u87 Z1083 87),Z4869,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1939,(R Z6764 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2605 113),Z7421,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,Z3762,Z330,Z330⟩,⟨(R u91 Z1283 91),(R (R Z5142 u14 14) u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2062,(R Z6934 u88 88),Z2062,Z2062⟩,⟨Z2774,(R (R Z7626 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4124 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1514,Z5393,Z1514,Z1514⟩,⟨(R u43 Z2223 43),(R Z7173 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2902 49),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z926,Z4464,Z926,Z926⟩,⟨Z1731,(R Z6244 u16 16),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7295 u16 16) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z4620,Z989,Z989⟩,⟨(R u43 Z1793 43),(R (R Z6348 u64 64) u128 128),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2496 49),(R Z7328 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,(R (R Z5065 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1983,(R (R Z6820 u30 30) u88 88),Z1983,Z1983⟩,⟨Z2667,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z372,Z3826,Z372,Z372⟩,⟨Z1339,(R (R Z5165 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2086,(R (R Z6972 u88 88) u92 92),Z2086,Z2086⟩,⟨(R Z2811 u23 23),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z724,(R (R Z4165 u14 14) u78 78),Z724,Z724⟩,⟨Z1572,Z5754,Z1572,Z1572⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7200,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2984 124),Z7837,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1007,(R (R Z4758 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1860,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1860,Z1860⟩,⟨Z2522,(R Z7347 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R Z268 u14 14),Z3656,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1193 87),(R (R Z5084 u14 14) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2015,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2015,Z2015⟩,⟨(R u113 Z2713 113),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3876,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R Z5185 u14 14) u78 78),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7009,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2833 87),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z812,Z4192,Z812,Z812⟩,⟨(R u91 Z1610 91),Z5818,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2318 109),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1050,Z4795,Z1050,Z1050⟩,⟨Z1886,Z6725,Z1886,Z1886⟩,⟨(R u113 Z2554 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3708,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1221,(R (R Z5118 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2050,Z6910,Z2050,Z2050⟩,⟨Z2758,(R (R Z7587 u64 64) u128 128),Z2758,Z2758⟩⟩,⟨⟨Z495,Z3984,Z495,Z495⟩,⟨Z1493,Z5281,Z1493,Z1493⟩,⟨Z2202,(R Z7062 u16 16),Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4308,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1654,Z6094,Z1654,Z1654⟩,⟨(R u45 Z2337 45),Z7272,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3519,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1098,Z4874,Z1098,Z1098⟩,⟨Z1956,(R Z6772 u16 16),Z1956,Z1956⟩,⟨(R Z2626 u123 123),(R (R Z7425 u30 30) u88 88),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z335,Z3767,Z335,Z335⟩,⟨(R u91 Z1292 91),(R (R Z5147 u14 14) u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2066,Z6938,Z2066,Z2066⟩,⟨Z2778,(R (R Z7632 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4130 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1518,Z5494,Z1518,Z1518⟩,⟨(R u107 Z2228 107),(R Z7177 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2942 u123 123),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨Z931,Z4532,Z931,Z931⟩,⟨Z1755,(R (R Z6256 u16 16) u92 92),Z1755,Z1755⟩,⟨Z2435,(R Z7301 u16 16),Z2435,Z2435⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z994,Z4648,Z994,Z994⟩,⟨(R u107 Z1819 107),(R (R Z6448 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),(R (R Z5069 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1987,Z1987⟩,⟨(R u124 Z2672 124),Z7463,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3830,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1343,(R (R Z5170 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2090,(R Z6978 u88 88),Z2090,Z2090⟩,⟨(R u87 Z2817 87),(R Z7669 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4170 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,Z5763,Z1588,Z1588⟩,⟨(R u45 Z2299 45),Z7220,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2988 124),Z7843,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3394,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1013,(R (R Z4762 u14 14) u78 78),Z1013,Z1013⟩,⟨Z1864,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1864,Z1864⟩,⟨(R u49 Z2526 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3675,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5091 u14 14) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2021,(R (R Z6868 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u91 Z1412 91) u123 123),(R (R Z5192 u14 14) u78 78),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7018,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2843,(R Z7695 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4216,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5843,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2323 109),Z7244,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1067,Z4834,Z1067,Z1067⟩,⟨Z1890,(R (R Z6747 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2558 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3715,Z309,Z309⟩,⟨(R Z1225 u23 23),(R (R Z5122 u14 14) u78 78),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2054,(R Z6917 u16 16),Z2054,Z2054⟩,⟨Z2763,(R Z7599 u30 30),Z2763,Z2763⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4012,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1497,Z5303,Z1497,Z1497⟩,⟨Z2206,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2206,Z2206⟩,⟨Z2872,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z904,Z4354,Z904,Z904⟩,⟨(R (R Z1675 u88 88) u128 128),Z6208,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u109 Z2360 109),Z7283,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨Z173,Z3545,Z173,Z173⟩,⟨Z1105,Z4881,Z1105,Z1105⟩,⟨Z1964,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1964,Z1964⟩,⟨(R Z2650 u60 60),(R (R (R Z7433 u64 64) u88 88) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z3794,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1307,(R (R Z5151 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2072,(R (R Z6945 u64 64) u128 128),Z2072,Z2072⟩,⟨Z2782,(R Z7640 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4140 u14 14) u78 78),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1550,Z5606,Z1550,Z1550⟩,⟨(R u107 Z2237 107),(R Z7182 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2964,Z7804,Z2964,Z2964⟩⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨Z1770,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7305 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,Z4704,Z999,Z999⟩,⟨Z1837,(R Z6464 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2513 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1185 87),(R (R Z5075 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1991,Z6836,Z1991,Z1991⟩,⟨Z2681,Z7470,Z2681,Z2681⟩⟩,⟨⟨Z383,Z3847,Z383,Z383⟩,⟨Z1353,(R (R Z5174 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2094,(R (R Z6991 u64 64) u128 128),Z2094,Z2094⟩,⟨Z2821,(R Z7675 u88 88),Z2821,Z2821⟩⟩,⟨⟨Z755,(R (R Z4175 u14 14) u78 78),Z755,Z755⟩,⟨Z1602,Z5779,Z1602,Z1602⟩,⟨(R u45 Z2310 45),(R Z7227 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2997,(R (R Z7850 u64 64) u128 128),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z4767 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1875,Z6630,Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3682,Z283,Z283⟩,⟨Z1213,(R (R Z5095 u14 14) u78 78),Z1213,Z1213⟩,⟨Z2038,(R (R Z6882 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2734,(R (R Z7568 u88 88) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1430 12),Z5239,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2177,(R (R Z7030 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2850,Z7723,Z2850,Z2850⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4240,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1625,Z5988,Z1625,Z1625⟩,⟨(R u109 Z2327 109),(R Z7249 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),Z4861,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1924 109),(R Z6754 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),Z7412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3758,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1276 u27 27),(R (R Z5138 u14 14) u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2058,(R Z6925 u16 16),Z2058,Z2058⟩,⟨Z2770,Z7612,Z2770,Z2770⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4036,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1501,Z5378,Z1501,Z1501⟩,⟨(R u43 Z2216 43),Z7159,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2889 u88 88),(R Z7763 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z920,Z4432,Z920,Z920⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6230 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7289 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3193⟩⟩,⟨⟨⟨Z186,Z3551,Z186,Z186⟩,⟨Z1114,Z4894,Z1114,Z1114⟩,⟨Z1969,(R (R Z6792 u64 64) u128 128),Z1969,Z1969⟩,⟨(R Z2654 u60 60),Z7440,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z354,Z3810,Z354,Z354⟩,⟨Z1315,(R (R Z5156 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2078,(R Z6961 u92 92),Z2078,Z2078⟩,⟨Z2786,(R (R Z7644 u88 88) u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4148 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1558,Z5636,Z1558,Z1558⟩,⟨(R u43 Z2243 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2971,(R (R Z7822 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R Z960 u27 27),Z4576,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1775,(R Z6304 u88 88),Z1775,Z1775⟩,⟨(R Z2482 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3237⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37767 ok37767)
