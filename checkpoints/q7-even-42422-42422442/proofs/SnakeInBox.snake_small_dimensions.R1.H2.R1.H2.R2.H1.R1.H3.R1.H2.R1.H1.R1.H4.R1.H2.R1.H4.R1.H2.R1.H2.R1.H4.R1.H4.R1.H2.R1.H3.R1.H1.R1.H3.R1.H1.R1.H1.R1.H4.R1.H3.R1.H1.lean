import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s18386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349643374616) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 828753601639153702) (lf 57728185999369) (lf 57728185999369)) (lf 102762974726248130400632900) (lf 8523817079)) (node (node (lf 9597722763) (lf 1572928) (lf 9597722763) (lf 9597722763)) (node (lf 3288670225) (lf 8707655929791062081578) (lf 3288670225) (lf 3288670225)) (lf 1728715) (lf 3326211)) (node (node (lf 6493974569610265067656) (lf 1004393985495842824) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 17114325151) (lf 15369543845) (lf 3342661)) (node (node (lf 10671579275) (lf 103364831576076) (lf 10671579275) (lf 10671579275)) (lf 15906611409) (lf 13503521126143666995278) (lf 3383707))) (node (node (node (lf 4630814725) (lf 92369580261406) (lf 4630814725) (lf 4630814725)) (node (lf 128105521225897) (lf 1098975076840013872) (lf 128105521225897) (lf 128105521225897)) (lf 103367511432038938879508502) (lf 1121531563521933528)) (node (node (lf 17043571204103) (lf 136352864600136) (lf 17043571204103) (lf 17043571204103)) (node (lf 132504104607889) (lf 1044938479454978096) (lf 132504104607889) (lf 132504104607889)) (lf 16980353237) (lf 3490065)) (node (node (lf 5704458261) (lf 116011094638640) (lf 5704458261) (lf 5704458261)) (lf 869299194305118384) (lf 108807751488355205487820840) (lf 3318163)) (node (node (lf 8191210140627843104910) (lf 8707655913298387664908) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 100948774286038799349235726) (lf 62129722695761) (lf 92368640737296))) (node (node (node (lf 11208302727) (lf 139648580960286) (lf 11208302727) (lf 11208302727)) (node (lf 3288637453) (lf 16375873652) (lf 3288637453) (lf 3288637453)) (lf 6510288969) (lf 2089211)) (node (node (lf 13892837519) (lf 138554572243056) (lf 13892837519) (lf 13892837519)) (node (lf 12819341491) (lf 8781713125362212110384) (lf 12819341491) (lf 12819341491)) (lf 123709622460577) (lf 3440927)) (node (node (lf 10671562903) (lf 792721504474628104) (lf 10671562903) (lf 10671562903)) (lf 1630279) (lf 9150634525732254580904) (lf 3309929)) (node (node (lf 1008911880453079184) (lf 12617629710) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 62127843434513) (lf 1085498367919587504) (lf 113259361976336))) (node (node (node (lf 110511187370119) (lf 136350717116456) (lf 110511187370119) (lf 110511187370119)) (node (lf 11476983951) (lf 1044938478649671716) (lf 11476983951) (lf 11476983951)) (lf 761931) (lf 9335178535360133824700)) (node (node (lf 79724190736521) (lf 138553498501216) (lf 79724190736521) (lf 79724190736521)) (node (lf 1126004372394033306) (lf 9003056050843736145988) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 7047258181) (lf 3309873)) (node (node (lf 101715094446217) (lf 846773496096096264) (lf 101715094446217) (lf 101715094446217)) (lf 8560262142083443769540) (lf 8389501029) (lf 3375481)) (node (node (lf 57727112241189) (lf 1062952876085444628) (lf 57727112241189) (lf 57727112241189)) (lf 16174948553) (lf 13724936101522781798484) (lf 86871619387416)))) (node (node (node (node (lf 1204357) (lf 113259898847256) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 792727003643379754) (lf 128104447402149) (lf 128104447402149)) (lf 9003002018649834406084) (lf 16712130791)) (node (node (lf 7453250302387237781643) (lf 1835104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 1062952877561839658) (lf 7583703057) (lf 7583703057)) (lf 2056347) (lf 3178761)) (node (node (lf 7674638256168252833928) (lf 14966423564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 175926223028272) (lf 7449927719) (lf 3359055)) (node (node (lf 156132396138508) (lf 1098966279404814348) (lf 156132396138508) (lf 156132396138508)) (lf 14832672909) (lf 16175194319) (lf 3506559))) (node (node (node (lf 13221568645) (lf 109961766567966) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 1044936279357980728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 2023641) (lf 1121531562716496056)) (node (node (lf 9961593089371192508422) (lf 136353267253326) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1515577) (lf 8707746005082144538672) (lf 1515577) (lf 1515577)) (lf 1040479) (lf 3424537)) (node (node (lf 83572884127876) (lf 1728700) (lf 83572884127876) (lf 83572884127876)) (lf 869298094524989600) (lf 108807751488355205353373736) (lf 3473761)) (node (node (lf 106113677910169) (lf 936852085981970444) (lf 106113677910169) (lf 106113677910169)) (lf 131405666967695) (lf 13577312605488510992464) (lf 9297915697060171284496))) (node (node (node (lf 1122313) (lf 9298167906335885885470) (lf 1122313) (lf 1122313)) (node (lf 1351139265060618252) (lf 91270471270436) (lf 1351139265060618252) (lf 1351139265060618252)) (lf 5973286937) (lf 14020088513050675347548)) (node (node (lf 44531361898509) (lf 139654889193596) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685041835) (lf 12617924658) (lf 12685041835) (lf 12685041835)) (lf 1013431976714698912) (lf 3178789)) (node (node (lf 1253401) (lf 1062937482117349384) (lf 1253401) (lf 1253401)) (lf 13893165191) (lf 7315742795) (lf 3244399)) (node (node (lf 15302197413) (lf 792721505279934484) (lf 15302197413) (lf 15302197413)) (lf 62128917192721) (lf 7852679219) (lf 138548129792016))) (node (node (node (lf 110511187435657) (lf 8265006128515753967656) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040419471) (lf 114360215797796) (lf 16040419471) (lf 16040419471)) (lf 1007699) (lf 14093884496544902398014)) (node (node (lf 97316511015049) (lf 8855337980866691924032) (lf 97316511015049) (lf 97316511015049)) (node (lf 69823350956063) (lf 8781695128555888640080) (lf 69823350956063) (lf 69823350956063)) (lf 7315693605) (lf 3326271)) (node (node (lf 119309428072601) (lf 1062952875280138248) (lf 119309428072601) (lf 119309428072601)) (lf 8560262142083443769480) (lf 16980484331) (lf 3506553)) (node (node (lf 31338833174537) (lf 130851816718356) (lf 31338833174537) (lf 31338833174537)) (lf 16174948497) (lf 139104664576213) (lf 9297870665461944008728)))) (node (node (node (node (lf 80273610948740) (lf 139648178307096) (lf 80273610948740) (lf 80273610948740)) (node (lf 128104447402121) (lf 1044928582776586282) (lf 128104447402121) (lf 128104447402121)) (lf 9003002017000365523092) (lf 66528306077753)) (node (node (lf 1140957189) (lf 2080894) (lf 1140957189) (lf 1140957189)) (node (lf 12953460905) (lf 114360618450986) (lf 12953460905) (lf 12953460905)) (lf 794717) (lf 3326217)) (node (node (lf 10403094675) (lf 1004399484933111844) (lf 10403094675) (lf 10403094675)) (lf 106115691421857) (lf 15638257831) (lf 3342673)) (node (node (lf 156136825323532) (lf 846766899294666764) (lf 156136825323532) (lf 156136825323532)) (lf 990906280788394124) (lf 9372026984762366017742) (lf 83572547584016))) (node (node (node (lf 11074183301) (lf 138549069316126) (lf 11074183301) (lf 11074183301)) (node (lf 1400971) (lf 1540256) (lf 1400971) (lf 1400971)) (lf 2023647) (lf 8389615723)) (node (node (lf 87420906365063) (lf 131955623329876) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524279021593) (lf 8707800048277673082928) (lf 66524279021593) (lf 66524279021593)) (lf 2089183) (lf 3375389)) (node (node (lf 116558434312324) (lf 16376291444) (lf 116558434312324) (lf 116558434312324)) (lf 11953940565910847266820) (lf 136905372803301) (lf 3162467)) (node (node (lf 123708011454623) (lf 107761535320076) (lf 123708011454623) (lf 123708011454623)) (lf 8781650092566125265038) (lf 13577312604388730732592) (lf 113259361976336))) (node (node (node (lf 40134926016521) (lf 113260972589096) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879669903) (lf 93469494558756) (lf 11879669903) (lf 11879669903)) (lf 16711885013) (lf 1711436585663037532)) (node (node (lf 26939175837705) (lf 116561655005256) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819259563) (lf 13154877508) (lf 12819259563) (lf 12819259563)) (lf 1594336947366314084) (lf 3211559)) (node (node (lf 10330573028832560988180) (lf 6493992579054663139336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 57729796874309) (lf 16846266603) (lf 3408241)) (node (node (lf 1324114368224616454) (lf 1098966279941685268) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 16174948559) (lf 2007157) (lf 8265006115321614434320))) (node (node (node (lf 7379382255801213173892) (lf 8855337967672552390696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583311) (lf 6789194543922755797030) (lf 16040583311) (lf 16040583311)) (lf 1007643) (lf 1148555360443678942)) (node (node (lf 97316510998665) (lf 9150512912042392404040) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953575583) (lf 9003074071839315427408) (lf 12953575583) (lf 12953575583)) (lf 16443580645) (lf 3440961)) (node (node (lf 7969822186296669536392) (lf 134149546344456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1925323) (lf 1135039063399416036) (lf 3375485)) (node (node (lf 26940786647049) (lf 103365100175396) (lf 26940786647049) (lf 26940786647049)) (lf 132506252353681) (lf 139104664461525) (lf 8855193843688383250456)))) (node (node (node (node (lf 2483101701) (lf 9150593950447406153752) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 828759099197292592) (lf 101716168319113) (lf 101716168319113)) (lf 778263) (lf 13872496543862660726840)) (node (node (lf 9731940485) (lf 113263120072776) (lf 9731940485) (lf 9731940485)) (node (lf 16174817457) (lf 8560118009296671146032) (lf 16174817457) (lf 16174817457)) (lf 15101305045) (lf 3326223)) (node (node (lf 1220629) (lf 14966620196) (lf 1220629) (lf 1220629)) (lf 106115557171377) (lf 66528037642313) (lf 3539285)) (node (node (lf 10551960982613777399822) (lf 846770197829599244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1062970472298741900) (lf 62129856946225) (lf 9150269686876188377104))) (node (node (node (lf 1006706695) (lf 116558836432926) (lf 1006706695) (lf 1006706695)) (node (lf 7315267627) (lf 1062977066146562152) (lf 7315267627) (lf 7315267627)) (lf 9076798002143725928598) (lf 16980599019)) (node (node (lf 13892722831) (lf 136354475212896) (lf 13892722831) (lf 13892722831)) (node (lf 136901614182553) (lf 8707908134668730171440) (lf 136901614182553) (lf 136901614182553)) (lf 12986944728738600517712) (lf 3490077)) (node (node (lf 1677910023) (lf 720657313366704136) (lf 1677910023) (lf 1677910023)) (lf 15369674949) (lf 136904835670185) (lf 3342691)) (node (node (lf 123708011454609) (lf 134149814779916) (lf 123708011454609) (lf 123708011454609)) (lf 62127843434569) (lf 132507057856721) (lf 138548129792016))) (node (node (node (lf 79791760605869319544422404) (lf 136350717116456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819243151) (lf 8707655926492527198244) (lf 12819243151) (lf 12819243151)) (lf 15101272217) (lf 1139548161054703836)) (node (node (lf 10035244958226898321416) (lf 138552290541646) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1126004373065187498) (lf 15839232108) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 1925351) (lf 3195179)) (node (node (lf 88520954929289) (lf 6494001586253917896712) (lf 88520954929289) (lf 88520954929289)) (lf 99135754527527676485877828) (lf 15772246187) (lf 3178869)) (node (node (lf 1384489) (lf 93468420816916) (lf 1384489) (lf 1384489)) (lf 132506252353743) (lf 68727597867093) (lf 9371810759746200797200))) (node (node (node (lf 1138699) (lf 8855364989270316662824) (lf 1138699) (lf 1138699)) (node (lf 1071961176731336846) (lf 101166210285606) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1810587) (lf 9408965512754617893054)) (node (node (lf 114910844559501) (lf 9150593983432754987092) (lf 114910844559501) (lf 114910844559501)) (node (lf 140200686117023) (lf 134156391448686) (lf 140200686117023) (lf 140200686117023)) (lf 15906676933) (lf 3178821)) (node (node (lf 253979) (lf 747685508469276684) (lf 253979) (lf 253979)) (lf 15906463941) (lf 69826572574799) (lf 3473789)) (node (node (lf 57727112224777) (lf 1098968479770247204) (lf 57727112224777) (lf 57727112224777)) (lf 1990867) (lf 1117027414004498644) (lf 113259898847256))))) (node (node (node (node (node (lf 1161938600137375748) (lf 138548666662936) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318121824421) (lf 1044926383753330726) (lf 97318121824421) (lf 97318121824421)) (lf 102762089264516544363790356) (lf 13798732086666477846630)) (node (node (lf 10403029131) (lf 1638472) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 96768432144426) (lf 7583703081) (lf 7583703081)) (lf 1728667) (lf 3350935)) (node (node (lf 7674638247921714299016) (lf 1004399483054063624) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1581121) (lf 7449944167) (lf 3424585)) (node (node (lf 1302683) (lf 882793497290637324) (lf 1302683) (lf 1302683)) (lf 14832771213) (lf 16175194347) (lf 3408255))) (node (node (node (lf 9463472261) (lf 7379454321087469649950) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 11812470832) (lf 128104984289417) (lf 128104984289417)) (lf 1777875) (lf 1121531563521933496)) (node (node (lf 43432789811215) (lf 138551887888456) (lf 43432789811215) (lf 43432789811215)) (node (lf 1080969475564830864) (lf 1062952877964492848) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 2072797) (lf 3522833)) (node (node (lf 5704425477) (lf 1044957720908464176) (lf 5704425477) (lf 5704425477)) (lf 869299194305118368) (lf 108807456308923179341512744) (lf 3375457)) (node (node (lf 8191210140627843072142) (lf 96766418878476) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 100949364644900102929465358) (lf 62129722695729) (lf 7084306408210998558736))) (node (node (node (lf 11208351879) (lf 9298023791147809767454) (lf 11208351879) (lf 11208351879)) (node (lf 7315267621) (lf 6494001601647080685604) (lf 7315267621) (lf 7315267621)) (lf 8120967257) (lf 2056435)) (node (node (lf 1187857) (lf 139654083887216) (lf 1187857) (lf 1187857)) (node (lf 12819341483) (lf 9003074054247129382960) (lf 12819341483) (lf 12819341483)) (lf 1013431976714764496) (lf 3473695)) (node (node (lf 10268893319) (lf 828750301493657608) (lf 10268893319) (lf 10268893319)) (lf 5302198343) (lf 9150666052579047833768) (lf 3342697)) (node (node (lf 1008911880453030032) (lf 738678309751390228) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 62128917192777) (lf 1085498367919390896) (lf 116557896908816))) (node (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040419495) (lf 1062952877159186468) (lf 16040419495) (lf 16040419495)) (lf 1007709) (lf 1139544861982818492)) (node (node (lf 88520417992845) (lf 139653010145376) (lf 88520417992845) (lf 88520417992845)) (node (lf 16980123837) (lf 9003074065242245660740) (lf 16980123837) (lf 16980123837)) (lf 7047258149) (lf 3162419)) (node (node (lf 119307280490633) (lf 8560081958509419560968) (lf 119307280490633) (lf 119307280490633)) (lf 7969930299079227113608) (lf 13429788193594314408036) (lf 3408249)) (node (node (lf 31339370061863) (lf 12617678868) (lf 31339370061863) (lf 31339370061863)) (lf 14027399313) (lf 13724936103172250566740) (lf 86871619387416)))) (node (node (node (node (lf 1138823) (lf 116558433779736) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 828755800662409258) (lf 97318121824393) (lf 97318121824393)) (lf 8117540287063797563540) (lf 17114783987)) (node (node (lf 1155085) (lf 1966192) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 1098981674580869162) (lf 62126769446953) (lf 62126769446953)) (lf 9224371956932425629850) (lf 3211529)) (node (node (lf 1204243) (lf 14161182740) (lf 1204243) (lf 1204243)) (lf 175926222979120) (lf 16040927463) (lf 3440975)) (node (node (lf 1279072873453092876) (lf 10738565132) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 15906414733) (lf 17114718443) (lf 3539327))) (node (node (node (lf 10000375941) (lf 113260301500446) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 1062950677867495480) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1777815) (lf 1121530463204868280)) (node (node (lf 9961593097067841052678) (lf 138552290541646) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 35737953443865) (lf 9002893910262034235440) (lf 35737953443865) (lf 35737953443865)) (lf 778271) (lf 3473689)) (node (node (lf 954846693886673028) (lf 1827004) (lf 954846693886673028) (lf 954846693886673028)) (lf 1613893) (lf 136905372803303) (lf 3490145)) (node (node (lf 123705863954585) (lf 1044938477039058956) (lf 123705863954585) (lf 123705863954585)) (lf 8781650092566125297862) (lf 13577312605488510992432) (lf 1179664))) (node (node (node (lf 13745036271623) (lf 9298275992726942973982) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351139265060569100) (lf 6494019616045590200356) (lf 1351139265060569100) (lf 1351139265060569100)) (lf 8120901657) (lf 1711436586065756268)) (node (node (lf 26939175854089) (lf 113262583201856) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845873331) (lf 12617973816) (lf 16845873331) (lf 16845873331)) (lf 843877) (lf 3227941)) (node (node (lf 31337759285257) (lf 1098966279136378888) (lf 31337759285257) (lf 31337759285257)) (lf 1646665) (lf 7315742763) (lf 3285391)) (node (node (lf 125355601207428) (lf 828750302298963988) (lf 125355601207428) (lf 125355601207428)) (lf 12396716465226540187664) (lf 16577896691) (lf 139647641436176))) (node (node (node (lf 110512261177481) (lf 8855301938875533361192) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819161231) (lf 127554355527716) (lf 12819161231) (lf 12819161231)) (lf 679963) (lf 14093884496544365527102)) (node (node (lf 97317584773263) (lf 8855365002464456196160) (lf 97317584773263) (lf 97317584773263)) (node (lf 174826644299806) (lf 9003056057440805912656) (lf 174826644299806) (lf 174826644299806)) (lf 7852564549) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 12617580552) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8560262142083443753096) (lf 16175177957) (lf 3539321)) (node (node (lf 57728185999399) (lf 747687708834709540) (lf 57728185999399) (lf 57728185999399)) (lf 132506252353737) (lf 139104933028069) (lf 92369177608216)))) (node (node (node (node (lf 1089541) (lf 9150485864056349065240) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 1062942981286101034) (lf 101716705222821) (lf 101716705222821)) (lf 729159) (lf 13872496543863466164312)) (node (node (lf 139277) (lf 116561118134336) (lf 139277) (lf 139277)) (node (lf 11879653521) (lf 127554758180906) (lf 11879653521) (lf 11879653521)) (lf 8389369941) (lf 3162383)) (node (node (lf 12013707411) (lf 116011094540324) (lf 12013707411) (lf 12013707411)) (lf 106115691389105) (lf 16040911015) (lf 3391829)) (node (node (lf 1302559) (lf 8707601870102859120652) (lf 1302559) (lf 1302559)) (lf 1062963874826322060) (lf 1974385) (lf 7379382255796850196496))) (node (node (node (lf 13221666949) (lf 139648580960286) (lf 13221666949) (lf 13221666949)) (node (lf 1925291) (lf 1062957274937262148) (lf 1925291) (lf 1925291)) (lf 2023623) (lf 8523833459)) (node (node (lf 9731956871) (lf 136353669906516) (lf 9731956871) (lf 9731956871)) (node (lf 106115288604825) (lf 8781587024572645507120) (lf 106115288604825) (lf 106115288604825)) (lf 1826975) (lf 3391773)) (node (node (lf 1237015) (lf 720652915320127496) (lf 1237015) (lf 1237015)) (lf 1459221260487139332) (lf 136904835899561) (lf 3195235)) (node (node (lf 106113677861009) (lf 114358605185036) (lf 106113677861009) (lf 106113677861009)) (lf 8781650092016033906830) (lf 132507192107241) (lf 123154966773776))) (node (node (node (lf 40134926082057) (lf 116559507521576) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468651) (lf 6789194542823244169252) (lf 16040468651) (lf 16040468651)) (lf 14564368537) (lf 139105067245805)) (node (node (lf 44531361882121) (lf 138551887888456) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819194011) (lf 13960183888) (lf 12819194011) (lf 12819194011)) (lf 1892581) (lf 3309863)) (node (node (lf 10330573028832560988168) (lf 846766899026231304) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 44535120437257) (lf 15906726091) (lf 3457393)) (node (node (lf 1324114368224616454) (lf 10738630676) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 14027448465) (lf 68727597867123) (lf 8855301925681393827856))) (node (node (node (lf 7379454313395251101828) (lf 9150485872852442087464) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 855780697633505422) (lf 8560081975002093977638) (lf 855780697633505422) (lf 855780697633505422)) (lf 104576584825608356753915930) (lf 1148555360443547838)) (node (node (lf 114908697043081) (lf 9298239987019668127816) (lf 114908697043081) (lf 114908697043081)) (node (lf 17114341567) (lf 8781713156148537688168) (lf 17114341567) (lf 17114341567)) (lf 15638241477) (lf 3506497)) (node (node (lf 7969822190145161576584) (lf 720657313635139596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1663115) (lf 1957999) (lf 3391869)) (node (node (lf 57727649128485) (lf 1044925284241702948) (lf 57727649128485) (lf 57727649128485)) (lf 8855446076609906933904) (lf 9298276040563618513108) (lf 9150341748868272947224)))) (node (node (node (node (lf 4630585349) (lf 9298167903037351002136) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 936845490254381104) (lf 128105521160357) (lf 128105521160357)) (lf 974919) (lf 13872496542763149099064)) (node (node (lf 79174300680324) (lf 116561655005256) (lf 79174300680324) (lf 79174300680324)) (node (lf 16174686353) (lf 101166881374256) (lf 16174686353) (lf 16174686353)) (lf 1843421) (lf 3375377)) (node (node (lf 1677893651) (lf 1004399485067329574) (lf 1677893651) (lf 1677893651)) (lf 106115557171361) (lf 66528037642281) (lf 3359063)) (node (node (lf 10551960982613777367054) (lf 8707628891700623392780) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1695823) (lf 62129856913489) (lf 9371630615761105649680))) (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (node (lf 2885984269) (lf 1099005863165591656) (lf 2885984269) (lf 2885984269)) (lf 6510288981) (lf 2072827)) (node (node (lf 10671480971) (lf 138553498501216) (lf 10671480971) (lf 10671480971)) (node (lf 136352328261800) (lf 8781695110963702595632) (lf 136352328261800) (lf 136352328261800)) (lf 1585320401457348696) (lf 3522845)) (node (node (lf 2080563219) (lf 738678308946083848) (lf 2080563219) (lf 2080563219)) (lf 14295801989) (lf 9150666052579048063176) (lf 3178857)) (node (node (lf 864779649745617040) (lf 738678309348737038) (lf 864779649745617040) (lf 864779649745617040)) (lf 44535523123217) (lf 132507057856689) (lf 139647641436176))) (node (node (node (lf 79791760605869320014209030) (lf 116559507521576) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040583345) (lf 96768029491236) (lf 16040583345) (lf 16040583345)) (lf 16711885001) (lf 1139548161054703804)) (node (node (lf 10035389090457605750796) (lf 139651802185806) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1126004373065187482) (lf 15973449838) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 1990891) (lf 3457325)) (node (node (lf 101715631349911) (lf 8560036922513145774088) (lf 101715631349911) (lf 101715631349911)) (lf 99135164195684672269221896) (lf 9224444023324234301610) (lf 3277173)) (node (node (lf 26940786663461) (lf 846773496901402644) (lf 26940786663461) (lf 26940786663461)) (lf 123709085573265) (lf 66528306045013) (lf 9150485859658302554128))) (node (node (node (lf 1006739467) (lf 8855446054063609479208) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176328683662) (lf 12617826342) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1827019) (lf 3162371)) (node (node (lf 97317584773257) (lf 9298276029010826690656) (lf 97317584773257) (lf 97317584773257)) (lf 1564831) (lf 15906676901) (lf 3195205)) (node (node (lf 221203) (lf 765699906978791436) (lf 221203) (lf 221203)) (lf 15906463885) (lf 69826438324303) (lf 3506557)) (node (node (lf 31339370061833) (lf 11007164452) (lf 31339370061833) (lf 31339370061833)) (lf 1728659) (lf 1135041812513980628) (lf 116558433779736))))) (node (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 1062940782262845478) (lf 101716168335525) (lf 101716168335525)) (lf 102762974726248130400632852) (lf 16712130803)) (node (node (lf 11476770955) (lf 1687630) (lf 11476770955) (lf 11476770955)) (node (lf 4362477585) (lf 101166478721066) (lf 4362477585) (lf 4362477585)) (lf 2056395) (lf 3514795)) (node (node (lf 7674638256168252850316) (lf 116011094343692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738356228145) (lf 7047274535) (lf 3457353)) (node (node (lf 1269907) (lf 1044923083876270092) (lf 1269907) (lf 1269907)) (lf 15906513037) (lf 16175194343) (lf 3441023))) (node (node (node (lf 10000343173) (lf 8855193846986918133790) (lf 10000343173) (lf 10000343173)) (node (lf 6789194545579406164104) (lf 1044932980823097394) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1827033) (lf 1121531563521802424)) (node (node (lf 43432789794827) (lf 139651399532616) (lf 43432789794827) (lf 43432789794827)) (node (lf 168232929878034) (lf 1098981674983522352) (lf 168232929878034) (lf 168232929878034)) (lf 794719) (lf 3375385)) (node (node (lf 117108257235091) (lf 14161412144) (lf 117108257235091) (lf 117108257235091)) (lf 869299194305052832) (lf 108807751456828358694338600) (lf 3408225)) (node (node (lf 8191210140077751713934) (lf 101164465455116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 100949364644900102929432590) (lf 62129722499121) (lf 8855193839290336739344))) (node (node (node (lf 11208417415) (lf 7600959365160463040542) (lf 11208417415) (lf 11208417415)) (node (lf 7315267597) (lf 6789149506826970382372) (lf 7315267597) (lf 7315267597)) (lf 6510288921) (lf 2056427)) (node (node (lf 9346855575561) (lf 138555109113976) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819341467) (lf 129754184122416) (lf 12819341467) (lf 12819341467)) (lf 8302034753247350751392) (lf 3490079)) (node (node (lf 10671546515) (lf 936836692550746120) (lf 10671546515) (lf 10671546515)) (lf 13893181639) (lf 9150666052578913616040) (lf 3195245)) (node (node (lf 1315106069458231300) (lf 747685509006147604) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 53331750363153) (lf 1085498367650955440) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819193999) (lf 12617809956) (lf 12819193999) (lf 12819193999)) (lf 761883) (lf 2089087)) (node (node (lf 97316511015053) (lf 139654889193596) (lf 97316511015053) (lf 97316511015053)) (node (lf 16913006781) (lf 130855037943876) (lf 16913006781) (lf 16913006781)) (lf 7852630117) (lf 3244351)) (node (node (lf 101715631349897) (lf 96766150443016) (lf 101715631349897) (lf 101715631349897)) (lf 8560226109437932765320) (lf 139104396091627) (lf 3424633)) (node (node (lf 26940786663433) (lf 8707908119275567382548) (lf 26940786663433) (lf 26940786663433)) (lf 16175079633) (lf 139104933028083) (lf 7600770210677578252312)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 103365502828586) (lf 128104984289447) (lf 128104984289447)) (lf 9003002018649834406036) (lf 17114783975)) (node (node (lf 1140957195) (lf 2031736) (lf 1140957195) (lf 1140957195)) (node (lf 62126769446929) (lf 12617859114) (lf 62126769446929) (lf 62126769446929)) (lf 6510321749) (lf 3227913)) (node (node (lf 3422724115) (lf 1826976) (lf 3422724115) (lf 3422724115)) (lf 106115691421881) (lf 16577798375) (lf 3457359)) (node (node (lf 156136825372692) (lf 6272631652368769122316) (lf 156136825372692) (lf 156136825372692)) (lf 15906611341) (lf 17114718439) (lf 5829855753602429288464))) (node (node (node (lf 11074117765) (lf 131951999451166) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1098979474886524984) (lf 1400875) (lf 1400875)) (lf 2023635) (lf 2056315)) (node (node (lf 87420906365067) (lf 139651802185806) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524816023593) (lf 107763951239216) (lf 66524816023593) (lf 66524816023593)) (lf 1843423) (lf 3490073)) (node (node (lf 116558434312338) (lf 14161576004) (lf 116558434312338) (lf 116558434312338)) (lf 1459221260487163973) (lf 136904835915977) (lf 3514795)) (node (node (lf 106113677910161) (lf 1062952875548573708) (lf 106113677910161) (lf 106113677910161)) (lf 8191291231262545068174) (lf 13577312605488510795824) (lf 105562780467216))) (node (node (node (lf 22541666230281) (lf 1376296) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879669927) (lf 846770199440212004) (lf 11879669927) (lf 11879669927)) (lf 15101272277) (lf 1711436586065756252)) (node (node (lf 44531361898505) (lf 139650862661696) (lf 44531361898505) (lf 44531361898505)) (node (lf 12684976283) (lf 127555697705016) (lf 12684976283) (lf 12684976283)) (lf 876645) (lf 3326245)) (node (node (lf 10330428896601853558792) (lf 10738532360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 40136939708425) (lf 7449960491) (lf 3342703)) (node (node (lf 15302172804) (lf 1044923084413141012) (lf 15302172804) (lf 15302172804)) (lf 14027448521) (lf 16443662515) (lf 7379562399781945344016))) (node (node (node (lf 110512261243017) (lf 9298023796645367906344) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040583335) (lf 129753378816036) (lf 16040583335) (lf 16040583335)) (lf 1007691) (lf 14093884494345342271550)) (node (node (lf 114909770817679) (lf 8855446067257749012544) (lf 114909770817679) (lf 114909770817679)) (node (lf 174830805049374) (lf 127557308317776) (lf 174830805049374) (lf 174830805049374)) (lf 6778560549) (lf 3375425)) (node (node (lf 7969714099905612644488) (lf 114358336749576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1663051) (lf 16980517101) (lf 3187075)) (node (node (lf 57727112241161) (lf 765702107344224292) (lf 57727112241161) (lf 57727112241161)) (lf 123709085524113) (lf 139104933028053) (lf 92369177608216)))) (node (node (node (node (lf 872488965) (lf 8265096191712208519192) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 1098971778305130538) (lf 97318121808009) (lf 97318121808009)) (lf 974937) (lf 13872496543863466164280)) (node (node (lf 106501) (lf 123158187999296) (lf 106501) (lf 106501)) (node (lf 16174686377) (lf 130853293113386) (lf 16174686377) (lf 16174686377)) (lf 761941) (lf 3211535)) (node (node (lf 12013756563) (lf 1044957720103157796) (lf 12013756563) (lf 12013756563)) (lf 106115691389089) (lf 15503777959) (lf 3424597)) (node (node (lf 10551960965571011592206) (lf 90169349013516) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1062970472298791052) (lf 62129856946281) (lf 7600743184681767469072))) (node (node (node (lf 13221798021) (lf 109961766567966) (lf 13221798021) (lf 13221798021)) (node (lf 3288686629) (lf 13154648132) (lf 3288686629) (lf 3288686629)) (lf 1630359) (lf 17114833147)) (node (node (lf 113809185431687) (lf 139652204838996) (lf 113809185431687) (lf 113809185431687)) (node (lf 136902151184553) (lf 9002947953457562779696) (lf 136902151184553) (lf 136902151184553)) (lf 1843297) (lf 3440925)) (node (node (lf 1677910035) (lf 846753704886501384) (lf 1677910035) (lf 1677910035)) (lf 14295834821) (lf 136905372803241) (lf 3260771)) (node (node (lf 123705863905425) (lf 127552744914956) (lf 123705863905425) (lf 123705863905425)) (lf 1712209) (lf 132507192107217) (lf 131951059927056))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879637135) (lf 846773497975144484) (lf 11879637135) (lf 11879637135)) (lf 15101272265) (lf 139105067180221)) (node (node (lf 44533509398541) (lf 139651399532616) (lf 44533509398541) (lf 44533509398541)) (node (lf 16845889707) (lf 1062977068025610344) (lf 16845889707) (lf 16845889707)) (lf 1925349) (lf 3326247)) (node (node (lf 10330573028832560971784) (lf 8560027915313891016712) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 57729259970569) (lf 15906726059) (lf 3482023)) (node (node (lf 15503532199) (lf 90169885884436) (lf 15503532199) (lf 15503532199)) (lf 123709085573321) (lf 68727329415253) (lf 9150449830861283524624))) (node (node (node (lf 7379454317793767399558) (lf 9298059825442386935848) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1071953479747289230) (lf 96768163708966) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1810635) (lf 1148555359906676926)) (node (node (lf 97317584773261) (lf 9298276015816687157320) (lf 97317584773261) (lf 97317584773261)) (node (lf 12953575583) (lf 9003074085033454960744) (lf 12953575583) (lf 12953575583)) (lf 15638241445) (lf 3522881)) (node (node (lf 7969822190145161560200) (lf 81373255860236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 15906513099) (lf 69826572574827) (lf 3416479)) (node (node (lf 31338833158153) (lf 1062939682751217700) (lf 31338833158153) (lf 31338833158153)) (lf 696403) (lf 1135043461982863588) (lf 1245208)))) (node (node (node (node (lf 1409392645) (lf 9371954879332323426328) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 1044931881311469616) (lf 128104447385737) (lf 128104447385737)) (lf 581655) (lf 136905775456441)) (node (node (lf 1171471) (lf 123158724870216) (lf 1171471) (lf 1171471)) (node (lf 106114751733905) (lf 882808892869345328) (lf 106114751733905) (lf 106114751733905)) (lf 16980386013) (lf 3408145)) (node (node (lf 5704425491) (lf 1044957720237375526) (lf 5704425491) (lf 5704425491)) (lf 106115557105825) (lf 62129453998121) (lf 3424599)) (node (node (lf 88521357582479) (lf 93467883945996) (lf 88521357582479) (lf 88521357582479)) (lf 61028331806735) (lf 62129856913457) (lf 86871082516496))) (node (node (node (lf 2617368583) (lf 136350046027806) (lf 2617368583) (lf 2617368583)) (node (lf 7315218469) (lf 15570567272) (lf 7315218469) (lf 7315218469)) (lf 8120901717) (lf 17114816755)) (node (node (lf 10671480967) (lf 139653010145376) (lf 10671480967) (lf 10671480967)) (node (lf 136352328261784) (lf 9003056039848619868208) (lf 136352328261784) (lf 136352328261784)) (lf 1585320401457348688) (lf 3359007)) (node (node (lf 2080563207) (lf 747685508200841224) (lf 2080563207) (lf 2080563207)) (lf 15369543813) (lf 9150666052579048063144) (lf 3211625)) (node (node (lf 1008894837821472912) (lf 765699907113009166) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 62128917192783) (lf 132506789224625) (lf 105562780467216))) (node (node (node (lf 79791760605869320014209028) (lf 123156577386536) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16040468623) (lf 8560118002699601379364) (lf 16040468623) (lf 16040468623)) (lf 14564270233) (lf 1139548161054572732)) (node (node (lf 10035389090457605750792) (lf 138552693194836) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1126004373065121946) (lf 16376103028) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 133056612319460) (lf 3178801)) (node (node (lf 88520954912905) (lf 91268592222216) (lf 88520954912905) (lf 88520954912905)) (lf 99135754527527676485877768) (lf 1941613) (lf 3252619)) (node (node (lf 31338833174565) (lf 8707655917696434176020) (lf 31338833174565) (lf 31338833174565)) (lf 132505178595473) (lf 68727329300565) (lf 9150593946049359642640))) (node (node (node (lf 2885787659) (lf 9298239969427482083368) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 134151559610406) (lf 1450033) (lf 1450033)) (lf 2056415) (lf 3195139)) (node (node (lf 114909770817673) (lf 9298276037806919712880) (lf 114909770817673) (lf 114909770817673)) (lf 2089151) (lf 16443547845) (lf 3260741)) (node (node (lf 221195) (lf 792721504743063564) (lf 221195) (lf 221195)) (lf 15906513093) (lf 69826438291535) (lf 3539325)) (node (node (lf 57728186064937) (lf 765703206855852070) (lf 57728186064937) (lf 57728186064937)) (lf 1744981) (lf 1135043461982748884) (lf 123155503644696))))) (node (node (node (node (node (lf 1138821) (lf 109961363914776) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 1098969579281874982) (lf 92919941079177) (lf 92919941079177)) (lf 134704738771093) (lf 17114800375)) (node (node (lf 13624254603) (lf 1736788) (lf 13624254603) (lf 13624254603)) (node (lf 7583834161) (lf 882808892466692138) (lf 7583834161) (lf 7583834161)) (lf 1663131) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 14161117196) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 175926223028280) (lf 7986864231) (lf 3490121)) (node (node (lf 1269899) (lf 1062937482385784844) (lf 1269899) (lf 1269899)) (lf 15906611397) (lf 17114734831) (lf 3473791))) (node (node (node (lf 11074084997) (lf 1294366) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 1062947379332612146) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1777863) (lf 9187586568371679461560)) (node (node (lf 43432789794823) (lf 123159127523406) (lf 43432789794823) (lf 43432789794823)) (node (lf 16241811602) (lf 12617908272) (lf 16241811602) (lf 16241811602)) (lf 778319) (lf 3408153)) (node (node (lf 117108257235077) (lf 14966718512) (lf 117108257235077) (lf 117108257235077)) (lf 869299194036617376) (lf 108807751488355205487591464) (lf 3440993)) (node (node (lf 88521357598865) (lf 882808890453426188) (lf 88521357598865) (lf 88521357598865)) (lf 100949364644899552838074382) (lf 62129454063665) (lf 9150341744470226436112))) (node (node (node (lf 13356032135) (lf 9150512888952648220702) (lf 13356032135) (lf 13356032135)) (node (lf 7315169293) (lf 8560036937906308562980) (lf 7315169293) (lf 7315169293)) (lf 8120901705) (lf 2072701)) (node (node (lf 26939175854093) (lf 139654620758136) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845889725) (lf 134152230699056) (lf 16845889725) (lf 16845889725)) (lf 1013431976714764448) (lf 3522847)) (node (node (lf 10671546503) (lf 1044923083607834632) (lf 10671546503) (lf 10671546503)) (lf 13490512007) (lf 7449976939) (lf 3162479)) (node (node (lf 11275640964) (lf 765699907515662356) (lf 11275640964) (lf 11275640964)) (lf 62127843385361) (lf 1085497268139327664) (lf 136349106503696))) (node (node (node (lf 92919001391241) (lf 7600923341861002149928) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040583339) (lf 107763145932836) (lf 16040583339) (lf 16040583339)) (lf 680011) (lf 14093884496544902529118)) (node (node (lf 114908697059469) (lf 8265042170506912530496) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564735) (lf 8707908152260916215888) (lf 1564735) (lf 1564735)) (lf 7315693637) (lf 3309887)) (node (node (lf 119307817394313) (lf 101164197019656) (lf 119307817394313) (lf 119307817394313)) (lf 8560262138234951729288) (lf 16175177963) (lf 3449251)) (node (node (lf 57727649128487) (lf 127553281785876) (lf 57727649128487) (lf 57727649128487)) (lf 15101206673) (lf 136905641320661) (lf 8855148807692109463576)))) (node (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 882798996190953514) (lf 128105521160359) (lf 128105521160359)) (lf 9002984002601856041108) (lf 2039929)) (node (node (lf 106507) (lf 2064508) (lf 106507) (lf 106507)) (node (lf 11216124835161333628944) (lf 107763548586026) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 8389402717) (lf 3293449)) (node (node (lf 10134659219) (lf 1004393987374891044) (lf 10134659219) (lf 10134659219)) (lf 106115691421873) (lf 15638257863) (lf 3490127)) (node (node (lf 156136825372684) (lf 6493992581253686394892) (lf 156136825372684) (lf 156136825372684)) (lf 1062970472298791108) (lf 17114718415) (lf 83572547584016))) (node (node (node (lf 13221601413) (lf 136350046027806) (lf 13221601413) (lf 13221601413)) (node (lf 163834346430474) (lf 12349341752) (lf 163834346430474) (lf 163834346430474)) (lf 1728663) (lf 8523849851)) (node (node (lf 9731956875) (lf 123159530176596) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023577) (lf 8560226095687728234544) (lf 66524816023577) (lf 66524816023577)) (lf 1827023) (lf 3522841)) (node (node (lf 116558232961156) (lf 14161674320) (lf 116558232961156) (lf 116558232961156)) (lf 1459221259681832964) (lf 136904835915945) (lf 3539297)) (node (node (lf 123705863954577) (lf 12617613324) (lf 123705863954577) (lf 123705863954577)) (lf 8781650092566125297806) (lf 13577312605488242360368) (lf 109960827043856))) (node (node (node (lf 40133852274697) (lf 109962437656616) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819243179) (lf 8707628904894762926116) (lf 12819243179) (lf 12819243179)) (lf 14564368585) (lf 1711436586065690716)) (node (node (lf 44533509398543) (lf 113263120072776) (lf 44533509398543) (lf 44533509398543)) (node (lf 16845873323) (lf 1062957276816310340) (lf 16845873323) (lf 16845873323)) (lf 942183) (lf 3162407)) (node (node (lf 10330573011789929414664) (lf 6125057697579801018376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 57729259986953) (lf 16040960235) (lf 3375473)) (node (node (lf 161630893957126) (lf 1062937482922655764) (lf 161630893957126) (lf 161630893957126)) (lf 15101206735) (lf 9224480056519836713138) (lf 7600923328666862616592))) (node (node (node (lf 6198790635083801870468) (lf 8265042157312772997160) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040386703) (lf 134151425392676) (lf 16040386703) (lf 16040386703)) (lf 614427) (lf 115457101795695841518534718)) (node (node (lf 88520417976457) (lf 9298239982621621616704) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581247) (lf 8781713142954398154832) (lf 1581247) (lf 1581247)) (lf 15906709733) (lf 3408193)) (node (node (lf 7969822190145161576596) (lf 127552476479496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1695947) (lf 16980484325) (lf 3219847)) (node (node (lf 31339370061861) (lf 792723705108496420) (lf 31339370061861) (lf 31339370061861)) (lf 132505178546321) (lf 136905641205973) (lf 7379454317788934766616)))) (node (node (node (node (lf 1409359877) (lf 9150539907251877609496) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 11409817642) (lf 128104984289445) (lf 128104984289445)) (lf 729111) (lf 13872496543863466033208)) (node (node (lf 9731940491) (lf 139650862661696) (lf 9731940491) (lf 9731940491)) (node (lf 12953460881) (lf 134151828045866) (lf 12953460881) (lf 12953460881)) (lf 1024093) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 14161313828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115691323553) (lf 1908841) (lf 3490133)) (node (node (lf 10551960982613777399830) (lf 6494019602851450667020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1062970471896088716) (lf 62129856946257) (lf 8855121781696298680336))) (node (node (node (lf 7231862348606289805445) (lf 113260301500446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288686605) (lf 1044949473497514064) (lf 3288686605) (lf 3288686605)) (lf 2023575) (lf 16980599027)) (node (node (lf 10671497359) (lf 131956428636256) (lf 10671497359) (lf 10671497359)) (node (lf 136902151184537) (lf 114361021104176) (lf 136902151184537) (lf 136902151184537)) (lf 12986944728738600517712) (lf 3473693)) (node (node (lf 2080579607) (lf 720654014831771656) (lf 2080579607) (lf 2080579607)) (lf 117111478853765) (lf 132506789159081) (lf 3309923)) (node (node (lf 123708011454617) (lf 129751768203276) (lf 123708011454617) (lf 123708011454617)) (lf 53331750412361) (lf 132507192074417) (lf 136349106503696))) (node (node (node (lf 79791760605864921497911300) (lf 131952670539816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468647) (lf 8560081973902582349860) (lf 16040468647) (lf 16040468647)) (lf 16711950553) (lf 139104664527037)) (node (node (lf 44533509398537) (lf 116562057658446) (lf 44533509398537) (lf 44533509398537)) (node (lf 855787295240175770) (lf 15570796648) (lf 855787295240175770) (lf 855787295240175770)) (lf 1990885) (lf 3162411)) (node (node (lf 88520954929301) (lf 90169080578056) (lf 88520954929301) (lf 88520954929301)) (lf 57729796874249) (lf 16040943787) (lf 3506545)) (node (node (lf 126455112851590) (lf 846770198366470164) (lf 126455112851590) (lf 126455112851590)) (lf 114912858284177) (lf 68727597867109) (lf 9298023783451228373008))) (node (node (node (lf 7379454317793767399556) (lf 8265069178910537269288) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1071961176731369614) (lf 8560118003799113007142) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 2056413) (lf 1148553160883421374)) (node (node (lf 114909770817677) (lf 9298276019115222040654) (lf 114909770817677) (lf 114909770817677)) (node (lf 17114341567) (lf 134155988795496) (lf 17114341567) (lf 17114341567)) (lf 16443613413) (lf 3547567)) (node (node (lf 1269787) (lf 738678309214519308) (lf 1269787) (lf 1269787)) (lf 14027415693) (lf 69826572574823) (lf 3441021)) (node (node (lf 57728185999397) (lf 1071946882005975076) (lf 57728185999397) (lf 57728185999397)) (lf 1745107) (lf 1135043461982863572) (lf 109961363914776)))) (node (node (node (node (lf 4630683653) (lf 92369580261406) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222793) (lf 1062946279820984368) (lf 101716705222793) (lf 101716705222793)) (lf 974871) (lf 136904835801273)) (node (node (lf 17043571204107) (lf 131954818023496) (lf 17043571204107) (lf 17043571204107)) (node (lf 132503030800529) (lf 936852088397889584) (lf 132503030800529) (lf 132503030800529)) (lf 1810645) (lf 3457297)) (node (node (lf 1677893637) (lf 14966669354) (lf 1677893637) (lf 1677893637)) (lf 106115288670369) (lf 66527500509225) (lf 3359067)) (node (node (lf 8191210140627843104918) (lf 846773496364531724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100949364644900102929465414) (lf 62129856716849) (lf 86871082516496))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (node (lf 7315218445) (lf 15839002732) (lf 7315218445) (lf 7315218445)) (lf 5973385241) (lf 17114816747)) (node (node (lf 13892706439) (lf 136355548954736) (lf 13892706439) (lf 13892706439)) (node (lf 136351858360472) (lf 127555160834096) (lf 136351858360472) (lf 136351858360472)) (lf 1585320401457315920) (lf 3408159)) (node (node (lf 10268893331) (lf 765699906710355976) (lf 10268893331) (lf 10268893331)) (lf 1026937276696404100) (lf 8855486620552901755048) (lf 3228009)) (node (node (lf 1008911880453079192) (lf 792721504877281294) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 53331750412305) (lf 1085498367919587536) (lf 109960827043856))) (node (node (node (lf 84122371432583) (lf 131952670539816) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819194023) (lf 101166076067876) (lf 12819194023) (lf 12819194023)) (lf 16711884953) (lf 1139548160517701820)) (node (node (lf 10035389090457605734408) (lf 139652204838996) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1126003272882405530) (lf 8707908145663846449220) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 7315726437) (lf 3244337)) (node (node (lf 101715631349909) (lf 846770197561163784) (lf 101715631349909) (lf 101715631349909)) (lf 99135754527527676485861384) (lf 8389533805) (lf 3277175)) (node (node (lf 22542605918217) (lf 96766955749396) (lf 22542605918217) (lf 22542605918217)) (lf 15101206729) (lf 13724936103172250681444) (lf 9372026932528314974224))) (node (node (node (lf 2885804043) (lf 9298275998224501112872) (lf 2885804043) (lf 2885804043)) (node (lf 4362477609) (lf 846773498377797674) (lf 4362477609) (lf 4362477609)) (lf 1826971) (lf 3293443)) (node (node (lf 114910844690577) (lf 1004392885984198664) (lf 114910844690577) (lf 114910844690577)) (lf 17114325151) (lf 16443547813) (lf 3293509)) (node (node (lf 10671579283) (lf 828750301762093068) (lf 10671579283) (lf 10671579283)) (lf 14027366541) (lf 13503584177088541573222) (lf 3359103)) (node (node (lf 57727649128457) (lf 792724804620124198) (lf 57727649128457) (lf 57727649128457)) (lf 64327135043605) (lf 2023543) (lf 131951596797976))))))
set_option maxRecDepth 524288 in
private def p18386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30c63b48618985f1ad4354814c985b0aa43124b999732105c20a855897b712b40d78bda985712cc23c8301033d30a604c801088070fd42014c278966127422c81ab098d303e607830a984b014406f4c23883e1862610c6b30ddd1036228840c983f181c312467f80061c8433f4c178c76305a60ec49102f22f362558bcc983704dc0a84c1986e6122a60bc2fd1815305610089568e0b0b9c60546ab8e0a1aaa601c7650ece300a38bc72d0e2d304e2a18a3c8d471bdc35147098f021c220aac023013505360aa841702992d7625681ab16b9302e2588c0a982311c4231818c981f0544606c6a90de110361fb840c88130fdc2044b5b87ee2d6a605c5870ce91d4e3aa8752981310ac21b8624980f128c2b68658980b128c32c4c038de20c2a600c4b10c0e19ca206c5ed08192f8621f8be097ff128c32f472b8e561cb4379830a96cf12ac5b34bfd97061bba2acc4a90ab12fee225849707ea04842ec840517df2fbc30b4b8789522e1a5fcc51906b92fde1b7848a97bb1294247862f17b92fd635c872d0ef515662ac819697cb12c45f24bf388ee11e416d4bf1895a2f6a5f7c5290ec5018e031805f00212dfe3008b7e97db1294221848f16d92fae3b186168b17162c5f4471b8f021c6c2104be98c16183426e43eb895a0fac22a84c28deb1bdc37a4be78f0e1c363aa870c97cb18d43394be3851a0c2a5f0c12102a12f7e221849109752f763348b9509752f6e1f884c897b3111c5ebc5190c312f56288853e97a7126c1f284c2977f0b8c5df4bd1809e053a5bdc4f503912d7e0c68b5f16f52bf62598afc979f11041e284b895fb0bc457e440d894210325c5c49117152e8e05b81c28d7b1bb437987810e5a1af43958ba3032d2d461fb8b50979b2e2c09b872f032e1b1e37b86c69797126c1f384c4979312442228b8b02a22f1e39386a98ece1aa25e2c6090c0a13725e1c78116f52f063ba87730c9d2efe31d865c977b1bb437987810e5a1af4395819708ca12ea5b3cb67032d2d7617d8b5c891312c417c819f091219ca5cdcb9b0d792eee31f863d09b9103e1fb840e977312c432082ff0cf12ede1fb849f08192ed61fb840c88130cd42044bb389de15c25d8c08b031d2ebe0c7808b02012eb61fb840897571cb43954b63831a1acc35346c582f204dc5b1819680ef1b140a8407580ea001403b4ba9893a19725d3c6bd0f022e9637683088c57142c277862a9747105c25d45e78bce17bc5d0c58b0b1a13725cfc5870ce12dc609083f516e12e7622f816e973312a45cc4b9b8f021c8a5bdc4a916f52e6625d87230f022dee35e877f16f52df624b8b7c971312b45c44713887e0fd43894b97896e0c1c395872d0de52e563918b938f021dfa5c8c63b171f128c2b6865e971b1c8c25b4b7d85d22df25c5c44509752e262288499098d2e1e334877f0f021bb41834b73895a2dca5c2c34506d12e0e3ba87728e2b1d9c38a4b81892a0fd421d840516272c4c25b4b7f895218bc5b286690ee61dd43c14713880a054438987750d4d2df6254862f16ca1dcc3ba86bf0f062dee0cb841f0cd12de617e867296ef19043038b7589620bcc3394b7388ae2da25b8c4050e2a1d9c35a818c96df142c3384b6d8c9a12ec387c70f0ee52dae2f285eb09b91ace3ba86b296d3127426347698e561cb43b44b67860e1af43c086ec96cb18bc3264b63831a2d8635e8b5f8f021ac25aec14115f92cbe2568b2e96b7127c19a840a8d9f0abc22581528a2b015c367876d0d11011e28a80468d5b1cb43564b5989de14f25abc0e501352d562dd84ef0a22083429e4b5389fa17d25a8c49908190e661cc86c8969f173415346ff8e421bfa5a6c7390d912d2e1bd838d09152d261a3801086630ffc1984b4789e214fa315c5b30a7d011e02381d68c47188c214862a8e7f1d7439f4b458a9e15c25a1c187030a00425a0c4a30cb919ee33d80028cfb19f40014b3f89f615c2371cb39051d1abe27583ff06650e1e01881cc86f30e1c1bc848a8d0f1db437146638d0e1aba32dc65b08ee198a59ec50b0a79178619985e10dfa1d6e3a5875a967700b40e347398eda1b3a341c4d10d061ce22a9c5510aa6122a59cc6cf0eda1b7259bc5cd09fe073400482a6966b1b4436cc76f0db12cce01a86d78a020cfa207c451081d0e663b686d687270e6423a8392966300d428081ca8d971d743654b2f8932113426246558caa15c20e8c03d03a12cb63c086bc965713e432c4b298b9a17e2593c2ad055e1fb2592c7b71002013c4504b2380760daa590c229044a13d429d47058eaa1c122a2c829105e146441645438a8a134c2a1495583ce076c4aa4b1f895a115c2634b1d895a0f3c1b783ac961712bc5854b1b810a026a321c6450c86137258cc18100210dae28281d286cb0dac2138364962f11740b84b1588ba05ca589c7250a531dd438945278a52132c2934b118e2a1d9c35a4b0f8d661c3e3ba87248d0b1a143874419883e10643344b0d895e0d141b783cd07592c2e1a283b09613190433a4b07895a0f7c24d84c2960b0dbc1c746c58d7a1e0435245598cd20b66362872d0f1105d62ac848a82d705d4215816a85af0b6424482d69607140c2a68580960305140bf81a495ff13c429d45698ad215bc26e4afd8306067a25bc4a50876123425d4087888a12da041c083010e122a57dc113054d) (ReplayFast.packedGroup 6 0x33ce1f384c899e30acc09644a78686129a677c9b9158e090453748af8bb222ba676c23504862a22675c23d154533a60188ce789fe073240ac443102901de09b80771879129e02784a691f3118c25d4815887a112c40a4817902e111447c4cd589e23352672c4fb039931166228b6499c7112c39986a90c32107c0a84ce1826e20f266fc3e50991334644685d9111d31b61e484bc988712446214b9b892233443a14b8f986e12741f2856d18da2e3a2a4c56d0a9104c65cd8cc4825b04c4004812c99bb04842524cdb81822c3266cc3e90205023600380708007023419787010005335e016809a99ab13bc32d4b3f8aaa2cfa669c121092a02c4668c7250d66310a667c5870ced33361798ccb8b0e2c22664c299198f0bbc1904cc5891a12e2661c5d1177d330617b858f0ced32fe2858bba997b19cc33b8c1f0c5218fc31e850b09e2137265dc52d16d532e627d8cb7805a073265ac54f09b9323e0518c8f074532ce11982dc9963028c0ca4caf8396144400281d6995b07c454d46cd8e021b32655caad07fe277a654c5350c45329e2bc862f1726322c335809d05ce068a652c179032d05ce39986f7084218641ae8133055205ca651c4210f09324e6498194817f0d2405f8b1c961f2c3c25d4ca1975612ea64fc14300e50eae040809a82e701240b94345868a0eaa64ec6390cb125563598b8312a92f26214843702d92c162b683e90b8d1d5e3ab8404867f0cfc27c8394817b069405dc0bb017a00421e8c3d106de2f222a4c3d1160911ce2a484729937019c0b54c998c6a181c33843b386de0eca64bc43702e532563868728992710741d04c918af20e941d1841d191f11bc0ca4c8d85ce19ca645cb930e1218bc2bc866708360e925fccbf9162d322619a836097df2fbc2024649988a1922643c39f17ce199a253c1370146053c35484a6990b107c0434c83886e067a640c6f706b52fe622d8435086e0d9c5fc862698ff12141cb4c7d8c5e31be3008c6e98f701c463cc00d025131de1808c758c8219ca639c62f0ccd31c620f861698df15e43334c6d890a0e54635c38f005e0cfa634c02b0135319e1b884dc98cb11b43334c6388e219a23aac44d0ea931863178c5f8c02199a62ec1830349316e0078128894f1b0438584a698b310741ad4c57801601c262ac55d0b59314e30086689873174461c4c51868a0eb25fcc5d117f1313e1b9839097bb18045ee4c4989ee15c25fcc32b08012fae1b8848a97bf115c2614bcf826e05e40ca4bc98b120eba5e3c491097605e43918b2d03291d5e294872509751a161cf85a90d0a1d5a5dec34317f12dc63008b238c5e19a24aacc110c99180e22d85390c060d9a3c0c7770c9917f628b86268bef17f426b85f68edf10fc2ec8493080a1c4c294841f17d51db617381a48e3b19fc38e47658d521ccc2258c2317c10d6639983590eca0cac2e884108ed300d428081cc8ecf1da425f47658a32186a1acc6f70e6614641ac841b0c31180e219862689a3180c2684361868a0d823afc119176d00a6012802908151d7619c8bac8eab126426144a7894e2f1a3a6c453189112962528bc88e9712945de46c589561b123a3c49516e11af625286bc8bc313ac2f04745894a2f3a3a1c4a517bd19562a886548e6f07944aa472d83da2c8a0ccc4ab033112fe25284be8743129c1d0440587ea1012200c3f5080112f625284bc8cd312a43344195895606520cdc4ab033519ae254866a8ccf12a4333466f895219ba1d3c4a7074d0e9625383a4873f129c1cf43a3894e0e8a350c72d0d411ae639686b88e0f1cb4383468d8eba1a32340c76f0d0119f63b7867c8df71dbc37d47358ede1d1236dc7550db51a7e3aa869e88431d9c21047338ece1d92239c78108e51bae375874c8e431bac3a147118dd61c42380c6eb0e011a5e39086968d1f1c8434746038e96180a38fc76d0e3d19ee3b6867a8e631db43a346938eda1a4a301c75f0c05134639a84d08e3f1cc4268471d8e6e1342340c73309a111ce38f847288431c7421040038d02000a0cbc4ab032d12e625284b88813113c24f84088cdb12a43364b6f89622dba5e5c4ad17952da62588b688d5f007c3574b2989fe2ca2584c4b11611173e1fc85ce822f0fec08b44c9895a1322263c4ad098d131625684c4898712b4261441187ee1042205c3f708150eb625783ac875f12bc1d743ab895e0eaa1d8c4af07610ece25783b28cf312c433c4671896219c233ac4b10ce9068e25981a2833f12cc0cf41a189660682339c4b10ce519de2588676988f11546234c018c6a3002583c455160d2c062598b00834b12cc0d24bc7832a11bc1d04087888a12940a98bc7010d31361b783948ec7123c31786010ec52dbe3068b6e989712bc1a28438989305bc0b9812500c5311e256849b07be1312622c7170ef52f4e2568bd2985b17446164c4382f20632620c60716f12e2e31784970c992db62528b6c96f312c43208b78816312945c540ad815a02c400844bb894a12ea3b1c4430ec51dd6300862f092e10f42ec87638c2e1d8c3b9c7750ee6193261fc7630c2530f62558137032d30ee1e185ae987304645da46398c7218dc26e470387a60e3a37bc7670e051aee37b86ba97b712745ed4c37893a0faa382c6350e092e7e31a8b9e8eff1e04254877f0cd130d62568b68973f12c45cf4c338c02)) (q (ReplayFast.packedGroup 6 0xfc011807280b7016c000805c8c2b185420a861a80c3050c030816c8be30bec68243d787ae31420d1c6350ce6342421485f08343068c0d0842b08f213123f7c51b0a321fba675c23519d5205e40a881696fb05e45be4d1d8a16347266ac49b19a934360a08d0c8d57009c3554c1f88ae307a0d4c14103511d1e226874698b3116462c4489836212226a0c49d17bd34fe31782e9173134f65d381989a7706dc68b41a983522bf269cc183096618ec251848a9a6f0bdc2c54ae9852e0422194c29706512b9e22684991759258e22b849b098d256e5738aaf0b322ba24a7c21503951cde4a789630e6e291c0f8895a962b33c458a4d35883e065a169c2d3091534ce31d865e92c7253c4b18a5703be29ca698c217160532f6228840a973b0adc5ce41318262065a324c4930c9210123a3c4990815194621f87468c97115c3038cbc8b5b0a242d644638c96118c32845ad8abe16b25e6c45916d1161623184711799160e2c2858309b9246e136822888ff00840e2447d88fe11f448d82da9a5f03cc04d4d1b805a346a581c4f5124f00b40e5491f9232247c11a89269213247c11d8908924724644848241124d240e27a821d004e072a108c2111205246e12782de8b7716ec151427384e6144c2c849118a26075a487c51103ad240e28889018082075a47fc8ff1236240c0ef891091ff24040ed81e511fd240648081f1121d24761ce8b02922b248c48a890f03e6247248ac1e703b62452491c9111246078448d4b4d969a3492696c03b198934ae01d81d29a531674693c5030a45349601e8cc49a471ce40e74d218a1612bc258854f0b661642662c50903a50dae01e836a992b05e4248818a991310ec66247218e421b525e5c459098d2a8e22f862892b3015c4a8c7010d211e2622c81b517951e1e22884a10bda2eb2209c441076e12e21cfc3bd0af2104c3338415083612e464a839e88271e1c3c4870d17560e7c20984b890af267c52a82471545162e17186351762162a427c8570a32213a4a7c95103e6079c0ff894e92a325440fc81e112b12d6e6448aa692a32d6c4a84c8994ca09044d74bb1894615bc32f4a89991229922c5cbe50c6a162a4ccca891762266411e8990976308fc5d84a89935a298c11d8a889a3b16cc5ac4d1b89f6072a68cc6a30e5d34360d4819e826310ec0984d07911a213428d888a99ab0f3c2614c89935e321611d8a8c98b306dc61a4c3189fe07225ddccd50a792ec61238a4c857f019415f4b2b810631a22f8c4a10be22cac5d64a6d94b626541228a6c96b707b4521475f986212ea355c215038d14de041817f0135129627d81c8832300ac0974189831211940c84065856601943fa40878cea19dc3068bba80cb01943d586ab11120d2415a82a9111a021c1da83c9078a0efc44588830a6e2212043c0b10e4e1aa437b87330922111424f8087094a046468d814d083e013c30b88830ba21022043c44506560cd4441804f18b2021a252c4450816104422785d11106185c0278c8486b300c42084153806200d4205406586b2054c1a4882705f201921acc6ab111211140a98349056a0aa44468827112202c430087270e66185c2e88d07085604cc3af84a482a7064c355888906920acc15487f519fa054c5ad888282a70d24355888905661fd40c98cfd1a1a110c154849102f2129405881190e461c943938b2d0d661aa40ca8153013a012402787ab053a0d645d8810286b3127c22183b507d20d644454b5b889e2d6c5ebc11909491d9e22183c30ece2f5a29bc537089e3222355c2b5111a0d2424c844d1a3a0464205832b1a3206e40d882b3055211343fa87ab19fa1aac68fcbd311151aae3aa83b50d562c1c44146ab8896146402781530d560d7a68ec3491a321d540dc81b105660aa43fa88270f5633f468d81790d4a2cb40ca80a3079e221268dc44b02a134661a48d17889a12642634d1588da0e7a689c5cd1a2313dc2fa4369975a0da45da4d0f8636131a641c49f08210fbe0c181bc86d300cc0944065835a0192056c3ef0a6e0da2032c06501590ec61d883af086a121c0d24b19889e2d6a032c29d05ea02dc64181a100ca10ac23c817f805600bc20540ad82fe02b20c0c4ef044d02b6056817f034606840a38b1880cb05fc64180b7028e0684080818100ca00421a4c3491a1b0ad44464d0b97763426339858b8b1619d21a4cd090692223a684c8871a120aa43b7c1210edd2dd63208b749a130acc3fa434985660d243fa4d07835a320a353c485071d0d263538349111134160c181a099e310ac21a836686930ad44468887088a33c4154848d0eae17440908349104e02c439287270a521aa43b28403029a145c1aa832b0092220c1b289d3063e0c6c0d689df0cb61eac068838512e90d2609b8cdc816b0d2405a83ac8eaf048424684450ead05fe0bf8145033d1b36366832e800702440014d038a46015c680c68f0e8133de31d82da8d4f0acc3fa8cf7036233f4353888699ff06141534cfd826e209a353c121092a0aa415a8cf7111a112c0d881510d4a1a9c59686b3104e33c467b831f037205e40ca818b0f56031c4ef4cf3893633ca67dc2ef0649320e17a80b70345122664184c7085210ac2444c8388f211dc17c8c8305f219ca66fc49b19bd33de4438cf1056633da67cc8c30a32229267bc7f50242274a67ac7330c31) (q (ReplayFast.packedGroup 6 0x5ca29bc3f70a6d161e2478d3e8ad70bdc60585870532333c31f85c30ad62fa26ccc5c506fa17026cbc5ed08110e5606d808b0729361e17488de9b0b365c3974bc385d22f0a20cc199033611c420c48f985fa19da2fec2a90bf91dce23887730ddd1dfe3bf86ec8cdb2cb45c9866b0cda11c469a474b85d21bb4379874b17262eac47c8418932309144c84d7d8c1218a2296c52d0c5135a62aa85709acf13dc2fd4d4790e62a9a0e6cce71b32073267ac62f0c9d21ce1218a648f4f1e9c027887299e30fec1fc82a6853f0a7c2ef4089846202221a2cb0d04ba0d12665c451176d13f627e838e994714c43114c978de20cda64ac06d19291c761578804814b02942be871c992b1174678817099270ab46b44c9199221f341e488e899230f141e187d2991f123c5b24c5587f217e2629c0b907a60ebe1b783ae8e1f1c3c3274c239a8e223a246c48d080130762af864e9827157c56c4bf7895e2fda5f8c33b08152f360518c90975f01d42a1873696730ddc2454b0f92b20cba582c32f154b1bec39e485f8146217a1cac36f079a0d141ca857318a9217e647841d07491d9e2af8761851216c21a2c36f079a0d123afc2fd1a111c160518c928acf04fc0314413876e159c20946a589222c3c64a455989221d7a1a7c429192d0b9e0908404820b041444041958242310a0b6c3c306bd0416082885f05ce05b41a7885f020a361c31a8bcd0ab206521a7c10510be0d3c173c7890ab20b9c18386f317561d0c4444679970e36b4183434f90be0a4c445885f020a361c5e685590e0a0d3a2acc2a919363614444434f82f205b42238d8719ea145c58241059ad6361c2ac810502f205b422382e7069e146467a434f97e21ffc1a788c28ab335ac082816d05ce15646d4880c8ab330741a788e285cf0ba4448410582da0d2c6c3860f0c6a04142c9851905ce127451e846b96de358457f865885cf35ac0b68d870c6a04140cac8890ece17fc28c8179088e12443a183c30ece1c8c39287270e52308c20f841b165a1acc37b875305ce06541ae8679013a01242b98baf0b5d04166c38be5020a35f4157880c820b222c3a18723165a1c94359849102f2217c6c3846b055e04140c7446b8e861cbc37a8705060d0d3e09b8447095618041748aa50ab21d84352846b08e20d3c30c46cf99c61bc225fc3c3097d0d3e3678c53069e328a0e7cb39039d1b5637586d490bf359c665816d1826146442f4c1382da0d2c3078d67182536462b98c3b8a3230ea6b3cd671b0e2fc4665885c9acf05e46658d8709221d0c39187250e5e1acc37a8c1710ca0ba454e809d07d2063c184808b1b21308e3918727165a1ccc611819699eb33d41834ca199421bca67acb6719ea1bc2665c2ad0c1e0aec51746c18062071a2acc2af026e111c2558601154a0ba42ac87610d4a30f423486190d9e359c36046618ad219820b6cda30f1205b44444b2f88862cba0b6cda3110605b40348da082db1d0c39786f50e4a1acc3918b2d092236140bc845d00d205b40998cca806f117409380369b5f36ac3974b2f8dda1bcc5c98bab165d36b637786b3182136861548da1173536a60bc84911b5136ae37a83369b531af41834bf1893a2fc25f2c2fd16d210a45f24da78ba223026d2c1e51a59368e3fa82af1af92ebe13e8bae9b4304640b540b5816a2d0a6cfc04303ad367627c84f71759136626c85709b37341c30a4c718e66184a1c8c33b072130861848c21031d2cd659a822e965f23e4629433f867e0e423acc461031d1c7e1f38b2e853f1c7c3ac41098e6617446384105811605e4049879107d20a7c084810500d602744038199060a286c05c83b71011366619c84109b2f1bd41844d9589360f942624d93850a0c226c8c27d0209363e3598d8d8126063a5d3c55f08c50cde143830a806f0cdc014817f02a600da2c2cba7032d119622182e90c0204dc55285850e4611942ac4d8b888635fa665c18f032a0c2c0458cca9b130c0c6c3c2e51461361608c8b9a9b070a340518d3c98332d0c60c4d81879e1312640c33915cd159e64087268ab713742b383710466156a232c465097535fe24784ba9afb183c6b24d7b8de21ccc30a4d7989362f2a638c41718e135de1578c1a99eb107c67a4b5388162d4c5da4d758ea61de26b9c28b061535be3078cd11add35c609087f49adf183c6b6c5f7148135ae15787f4915f22bc45d4ccb813a332a6b4c51b0c29332e13e810096a30bf466548c1889a2d42458c8b11181359e1a784209acb0af45174d59855e112c30082e91ab10f6e1ed80b49ac708d45324d6189de14ea6afc2e911c51456396803b0a2922d62ec88b497df10f45f74d5d842a249a6adc283157d2eee5b78bba9ab3185c3b08b2d1726318c61e4d57806233926aac63b05de0b6a6a2c2f31a8a131a6a9c5930a36213a515c11305b517ce6a98a2a89ab135426d85f2924f13fc4934d53939e052c4a44d51884a122a6a7c4f709f210426a6c2bf1991352e31a865e9a930bcc58448d391a6013c3e44d478bb2221a6a2c42918e9350e27f85f490e31e940278870916317644584b858aba174433043d588aa0f545c24aa5965a2e4c5524c5185d22d9c2388b86954b0ba4629847118792a765968b93033211c462949db88960abc30c4117827e045a30dc4a5039213fc32c405d953a2a941ff89da807f) (ReplayFast.packedGroup 6 0x1da44f640179b7a27b400b8769141d005e00b8dbd13da0d6410b8a11040627f4282897f09be084c0ec855d127e0d54505810d142a1a4630884e58a4a0e2639e86fb00b50d6600b8dbd13da0d646e18a1086b336f44f686c112fe24fc6de89ed1662283c1aa89c7038e30c450a83ff1136127c1ac40179b7a27b42ae86ed0d8e00b40e38dbd13da157437686c7005a28246738a1509ca25fc49f81d9002e0e1c27a85011422283c1aa85a300b61bfc3a089bd12f6149a02dc01b19d5005e6de89ed0aba1bb4363802d12fe24fc4e38017141e1b5c1c481cc802f005c0ec8dbd13da157437686c7005a28246738a1509ca269437f87010e821a444de8a0b0296016c1aa8a11139f13d465b49bd83b2081410d89fd142214141aa85a30a4526966de89ed0aba1bb4363802d19ce1abc50a497f9b7a27b42ae80271206284426f897f0dda282436385a319ce28544c181d9040e08644fe8a0b0a0a1844290873b0e7207444de898781c20eaa4c1c027038d25fe6de86ab13d92546627809a929308345ea45f381022d5a02dc05900b600e406183ab137904366188ce909fe339c65b81d9002600d401389510dda25246e18203042625fc50989cf134a17cc502807d00760164344867b021a2cdc513497f847e271c5078a11141627f41aa8dad029600ec380869100b125460ec89730d8e261c4c189331b86080c10984e7130a25e44bf83550076052c4a88058941b14145bf4949929208fc49f494f804e253a4f8ca0d047627c2644c213094928f6390852494731a24519c7390e5928be5828524934b28e41aa8a3292f71844505478b94821d6651e8611145d1c36386897b046a25da386c241046e27b2376c6ed048a08fc50446ed942608dc50f46c792fa261c11c897a81b7028c0bc8093050a036c34d869d079a1acc3ac46c38126269235ec1b5020919b6174866c87471b1c3c586c30e1a028c2bc83a286b300d41ac43a586860eec1d246698d7a32222c2c1790b0a0c2420f86ed0dde2e4c3598c110cd1373624880931b9937b6090840286f312841fb85ed0f0e0de432c4deb837233ca676c1af19d937a60d68cec9bcf181c63a4de587ce1d52173c49505cd1e0638a84710f0130361858c0d0299378e0bc8d8c9bc31254090818a9bbf06c461a4ddd8c0e31da2c3c1790b0d376e5fa8b8a9bb3024c0c44c9d88b2127426185ed0f0e057c2fd86230c1213cc1be8c9c9baf06d45b94dd58126036a6e9c14105f631726e6c2851b99069e0d38cec9ba30a146104dcf82f20ba40c786b1165a2e4c652841f164530961408c249b1f363c392472b8e860ab43954dcd8d0e12f26e5c49b098535e60db8d789b93019c0b84da9813a0362676c0b70be133ae2708da896ff074c39085208927124c2ec8b7e82bf345c0af88c0970f33c42454b67818a053a597c119118129fe53f89ee949708fc52544d989a6136253fca09047625f226ac4d5189122c645888be94c70ba40bc862f170e107c5b34a55965e0c22526ca4d19da33ac53f4a4d94aa298c11c8a4c9b8f2b2c53281dd14f5371656e861115ad2eee31a8bba9b87085c5bd4169841e243a0adc16902b610e26d3c299154d360624d8d80983b125c60e4bdd88862f72650cca10611318e2e88b8a985706ac0a08c2b17951d2e5f584dc875f0f3c1d746bd9b4e1c8a20ac6ed0e961af45c9841518c518e632e86230c4a143431c4dc195b22e965328b8f847a2a3227ec3e50ada127432f865b171e121427e4ba385d219b45d2441388820d0c20941a589de188a0cfc19f174606926dfc6070ced285e1c58410931710ac022404793f6285c11d898a808b011c0eb804508712d365a681c49b7b08f450b4c9f942e08f44fd47059446262c1208704989f002c003807280df002c003806e89c7138c0e246c581820ec222ac2e90d890fb61f68455098511760da8bca85f30be42c5403780d2117424f833516320f8c01b8363024a2d2404b8c4e8bc305bc64f816a8b9317242f04dbb83be07c453a4d2b92d60d545684061800a003409780609a331acc39284bc8d0f346406d42a58e721a1c69584cf054936e6270835500b625464a8832e9b6f18044484d5389ea072a44fc3fb07ee04ba427cd53109e147c44f4aed95da2afc2cd8ab695db167c2ce8aec9b6b00e400a80c500ad36ce26f850506ae16842914ccf89c236c43964991877e333a42bc85713211dfe31782e902f21614184841f0efd369e3848b930745328e174862f0cd60b6461e4c6588960abc30b4a5d8232369a529c6090c0a13745b58ca28bf7117c31245f58bf632f42fa470593de1c144fa49ad94a629740f38a4490af319442b8241135931961238243133d2646531899110ad1c161228976879b1c24596870486c30f341b04395961a027414683948cdf128431a865882230444094441b87ee0fe42fd43d58a7201b41ea42bf857e0af21d1c3a50746106c63243a78b12314a0cdc19b0332107420f846f08e20e9c5f3866e9b631b4437d832e9b5b005426f8da986aa0cba473c0c31922239c1e388ec9b4712842f68bbe9b43048403b4d3f892212ea5fcc1210d891066174841882af056c0ac815717f110665c98b2d0831217e3848b2d10bd333e24784bc8ebb17bc228875c97230b8c5c84c0b85ee302a246c43b091900fe070803e80c311740304173888e)))) (q (q (ReplayFast.packedGroup 6 0xb9e21f82e6927f191c6c4475d893e1d72052c57b014912fe1e08bcc88830b8c6aa41cd893e0732056c441097d01ae03580ac874b199c5f383a4927b18242888aa29273008c1d5493782422012499c023010a34ba3a6c49f17e113966558ac6854b091c4d141fd83fa13944d681e303d6295a0fec1fd054a07bc0fb8a7283fb291452181fd148d13960ed81e109c906be4b381df14bd06860d783e70341050e097801102861d320c5c4950122048c0c5427f84fe1caa194c1b3065122ce2148b74894f0eec253489b893a13242f184590375214e1e080da8f0b2be44298ae48e171c2c3c2852090c30ffc4ba485387fe27a23fdc2ff03062de421b819e8f170efc6e6419982f206623b7c49b035e2c7a3adc069162d1c8603483668e3f0a6419847018e4a2e0c60e46fd83660adc19346eb87fe278236cc1b91a2d1b5e5468aa704722b62360c1af0e3d1abe3a38ce915cd1a463268b83187d102e228849f08151a1e22b8bd28cd30aac6b9461188a6102a25cc6870971178e24e84c2802f151c00b45e18aa62eca132c2650641162e0f78a748a930ef42bc86688a57377c2158afc8a4b04cc62e41a385fa068a235c63508d514861a183b90af2345462f43d181820f42272c1dd15310a7e275829e899f121c1c743a38cda2e320cdc3c105d215e41d180a30335103e157876e871311245e8415382a6339a109c2af04250e1e0bc8650870705e46218b61032d05d60ba82e08667128c2a4433185de0c9a196c5cd15f50b1e304852b0c510b1631b8b40804b009463d42a594ee07cc538421f8c0e36fc65f8672842705e421f8da084170c542c54163894a30c432d410d87ca1d52085c49517f103e627785b30ae101e616282c71695004e6de89fb00261da451a407180e236ca00fc505003d01c6519873a803f148c39081d0802f165c284839d0152160437586988027005c11f82391b7a004c00f89fb00e225f44e78a1c80e3084c6e18b3b1309007e6de801f13f5010603f80390cf5007e00f801b0026139c00b823f0472010450e8985005a339c038838709ae2cec0ec820314062bec5128079025a04a41fe810b06660a9437c407980920cac58a888306a628dc07c809b0706003c036812e80e300b46738a3b1452012419589cd02d6052c1ff878b0659010600b823f0aba273c6e186c6803f004c00b823f0472327c00f8941126634c44a3401f92061aac50e40138656005c11f854b047236f4009834b06aa0d440388041003e01e459d81c7004e24ca03cc2130432250200fc9ef12ee24ec00f821f00462542038c07113de25dc49d801f0056026c1d58079189e26ec0ec820b007a141459a81d281e71b641174071806233a4086897d1282286c079809b0706002c0078071025e058c5d6410d99d200c43558933128a007c04d8383001e04bc094806d88a62eb2020c01306aa0d2c00b823f047236f403689c31272272c4b989c9042a009c6ae80f100ea01cc2f089d10082117c30889c503d62182036cdbd13f6004c1aa84e70656005c11f82390aba043403683ff066225f44a08a19167618440ec820713fe141435786fd0dfe1d6c3a085e30abe1482198c06d0a2e1aac4a186111906188c459432d9002103c3fd406d94421aac4a5401f81e203e44a24013802e08fc11c8dbd0026007c4f78b3b12f9007e0098c9f1676005c0098c9f09ce08fc2ae810d038e1aac0e48989000a00c449984d312e60cc437c87390e5a075c4bc401389ce005c11f8dbd03b201b4009801b003e133c1058505071225dc49d89c301e2026c1d5800f1376074436886fb065a0ff40974389899e082c28281d909ce08fc11c8213042a339c4a18389129607443088a3c899f0764273823f047227bc4a08ce7040e139410c8a2113fe28643088505147a0742036c017047e08e46de8525099e141434889ef12fa27fc0168205040e339c50c894100da2882348c5250a0a133c00b823f1b7a082c3488213040628044bc802d19ce01b450346919b7a1494282850310a514960ec84e7002e08fc11c8dbd0a4a1b0436b89ef12fa13944ff802d071208146738a190d22288236bc5250d8207642738017047e1b5c3808a2e8daf36f429286c1137609544f5452583b21b5c2738017047e08e46de81d1160a076427385250a46165444d89ef12fa27fc016820519ce28643088a2091371c04429c9eb04ae27da380c213040628044bc8611005a339c503420b841624f4101893a8417082c10a89ea8daf139c6d846c186b2005c11f82391b7a0e24272821512ee26ec2efc02301e20eaa272c9ef12fa26fc0138986871324ec4a08933126e00b42f9435986aa006c667406d8c22139c00d8201065e1bf437f875b0e82177c2af8526802f01b45058359141e139c00b8dbd13da157408684e50432084c10d893f141228441c489bc89cb28540e381c9000a00c401384d309ea271c49f8a1107fe13940f681d713f91396204885280db0d6400b8dbd13da0aa403681c7039200c401384f5138e24fc58a8a110402052c3f5406d83b20d6450784e7002e0d2c6de89ed0aba01b40868dc30d56080c50a8a11127e27f4308850509c901b66de89ed06b2283c2738017069607642ae86ed14121b1c0168ce7142a32dc27a8a110b461844293873d0df60cc44e3805b127e01b4204812c8663007c19843599b7a) (ReplayFast.packedGroup 6 0xb9a025c04b0d92204408588408097064c14686c9092a20441768121087e1b9437386cb00960c04155804d1819012e33186bb031a06240be817b012219fc09c804b029d0c0614684950e321df44a182e709d6157c04983010d6e1b6c23f824a8083024c2d889730082037a14fc4b70e4a14a421d829e88070d3436484710a0e223a14fcb81053e100a2eec0c11ba5141e283888b0f560a342ee877f104d177644484b707921c8c6e9809d0182322c44245d584a22a32283c88b11c612dc39283990f9511c6364847109a31c0441344ab8de621020a8c1210c5e12543358c73083e2f841828150890f2e4c3be898d0cd511ce3128b470c5110166228404869b19343c486c90c9a0d34472880f024212546768455107d0d36326834d08e626b43bf447399da209a1c3c48718390d36326878919da1b24420888b0d922044085c17909561b2424a83f5024210fc1c3810b026e06342e885d50bba1ac435a86b70d761aa438a87530efa306c0a7894308e60aa418282ab00920cac432860311aa0d341a983550e3616bc28384d08c9b1b243268701912222242c3888e8de71bcc66988108de7357c085881c8c9b1934445883b107e210425b862f0e0111c6181819f085604cc21b88890fea11c46168cdc8c9b069c44586f308e312544f087570ef611c432646f38ba20c0c379819e8eaf125432889e1101e20443bd8b64833f060c17d819e8c9b19344708757101d27865d58717096e2782379c13318120aa4143830b0de21bcc3548bab17c212dc40646c9988222321afc51d06bd010624a847102f6193c3bd87790d721b6c0c482490496048c02086c909c529161df817694870a3444543998d662e0c180422f845e0e640e242ff85fe09743244a3f96020a9a2fec5fd17710bfe17f8b088c9331dc2fec2ff086e31722d5cbf508c5054621f864f0c921dec3bc85d10d5a1d4c0a885fd0b5528f61f38dca90fb15b443e4a378c76301a1d7c8d702f22e8c69e8573013a0eba3afc4971bc5196631d849d0ebe15bc32c4301892e1db20d0c301034128d61e3870b0dee270a519c193037624fa4e1c44b009e2ef2243cbfd066d0bd617a89c2890b121424382da945f142c3144a298af216b2513c459036e365444541a1816e06822d6cc1d1aea16b21d2c5790749289624b8c1d17ea36321b9c49118d9078e0498dd0830f0a346c28c6c815f078c0fe4089812e0dcc0c380af0111288e0e08a3094431acc6f14a1f8e4a34fa50dc55f1289286605b8cd9142b025c614406f80de05524cdc43518b91db66c6847118391c7e15b871e88d31cbc351876c88cf11a4233487f86061fea16cc2d9133521d643a887e93572b5453082471355119e2338c86942731c43854a1189362fda507c74706fe1d5212fc25f1405282e11f8a8c94130bec2c483b092e32b1c53781f112e1281e0d982b3193528166728ce70cb527fe01d85051a050dae371836a85bf18ec16f458b954e08464ff8a8c83df14446cf41e383c607bc108858b1536076c53c458b83ba162a0f1ca5f14b607ec0f18957042229222c0c1ef14be296c0fd895683df16044b381ef12c916060fa8cac899b13342c04a03951a358c5534a0184362c0a31bc2e31a6517a625086370bd219724ffc237135d27f659d81c7004e04024fdc45f058e2dac52985fa93eb15cc2bc8c53114d25f65e286248027004c4fa897d143d27d60098a1292fb08d44fa472192fa1c824fbc0271206339c31149ed894210424cec6871115265e11a82411339263e4f68a5a8e431c844c782471495263e4c7823d132d045608a8b4a801f003c004809a93db2a0c11d89a2854b0a9456249eb932a296c11b8a5093d313fc65b49e185ce20324dbc27d14da090c12089b68f730a243dc49d1947e0c7456248f989ea14f22c6c58d0c1a23e243ec5d1180921d643e851910e9273e0048b4e939b1dec35c818890e321c43f849c39a1a11e44e149cb893e11445d6499b892e1dfc4cd8dcf0d7e2e0c1228944933705e44cd476d81263092381c29d0a8518c61b7870282ef12446c68d931b9a05dc3b644738c6211cc327476d813a1db24d0c45719a90b8632082e08e4325f452c8a8104762682376c43308521c82363c6ed0d8d255624b895493930c6c51149c783da14522e7c5e50b9d145600a8514938b13d410b853c9377342c2c84817892234640c44815902e205421d843f103118f631e863f17d226ea2f7c00518f1001e0038c5a89e7114427885ef0c4113c627984f1175901ce0048072938706ac5e549bf84a62a324dec44d16a518b624b862d08ee1acc5c1818d187219324ddcba10ced060627d8180935b0a1c44549a5879e0dbc6358c4c93370ba469a8b22932706d464d498d8b32251205ec2fb0179262e32b8c489313079c1b54987954a148a1fcc50b07f213bc65a489f8072032c02b44238056227a20dc657083503262118d50802f032400b49858a1234944bfc6d50b0125f64be8241048a08dc527497d92fa264c11a899a92fb08e4121898c92f70ab4410441b89ee106a16aca7d15ee07b44b842d385aa0b4a4bcc01501a6015a00bc03d00f6005a095c11302551c363868a7e92ef2e5463049738512375220ac2e90829254621b898a8ebf19043af494b803636e24a2c49719e9129e22484a6928710fc6f6452b836214aa07cc54f01f1)) (q (ReplayFast.packedGroup 6 0x335446c410b993a239205fc49908ba32743e440ad8c0e190405685e70ce102ee24c845718821d5422e83b50f560a343bf8cd501b6236a05bcb43028d02d605f8b43142102b60af8c1e80970104019802908ae0c0c2018d16808300cc0258029008202b441c888b1882375c3e18d87051a05e46c183af11bd02b601480330096115c181840316e5012e0198029008202b441c8c411b0e05e446e888b11be125c531877f0216012c0c682a905161f0c08c899310b502b602080ad1882361c0bc88dd1116202c46f8c3d0efe328c35f859917062512056c029008220e2019c0bb00660b640208886806700a405d8041110e0544019840d023202b417480b6815b054c448403382f6222c31d8491081a1e1c01981191b2e20d41e180ad102e1c9404986b30f3e063460880b508de0e7c41b417b82a621020a8c15102a717b425084510c0e300464c86350cde13cc310865d0a9e2dbc16085cf09b9054641d8d5f081a046444588e3050e161205dc0291112209c62080bb111d049e093874c828b0b5c67f82dc816b0fdc24f83d306de02d45fb40dd893e054a05ec5a90d0a1d442368bc08177161c44840b798860e0c3598417143d00a602080b70052221a05bc041016e02ec5ae888f0d0e1fd40d380bd0f56222c146814502321d1c460817b06560cd42e888831716013c224877b0e0e1a841ad80dd06820d0c04e8b1d110905160d387ab0c5e054444540bd8d0e23743e181a7017a222c66d862f11ae0f0451440bd817a043e1e7836f05f603044cd83ac817b222c3e1862f11a2235c1e38a288177010405d82ab0282221c2068125024e02f205dc0b70082069c4438301111202ec3e48dd3013a17741c340bb821e17746e9849108a202ec5db8b190ba22e2c3bd8bab0e8a2644467410f893e1d746e9809d0bba050422883f7030612cc05d81450f822c6421c87bf06820edc0874301816e222418181c30f5617c4060809d0f16221216cc5ed146d02f60c180bc834f3774448414787ee1d7424f86430e9502ee09281270175043e24884bd0e46043c39241458c122f143218bea821f1c241d083f708de0db4316848a816f1dbc05b81a70fe902de0208145111205244438451060602dc25085ed021e103205bc88701621c945c1814908a202dc17d8b01111e323c2e8849f06d105163b78144805312cc0c1863b06f1004624f80b701120bec14d8c5d1602051c0088029143105160d381448557128c18188870bda1034228810f86d2043c0cf4145808205120ccc5530ae105164488303033e05140a38089016e17f400888870676179c4e5416f8ada2f4c2138b0707ca126c1998b1d189a0e6419e83aa82170ba46e7877f018e0b640cc40fd892a0c02020c88d00821a1c364834d104e1344444810b05d212dc3918419074615cc02082ab096e1c8c5968ca502661c9435981790876117c24a8b971942310c0c782a904fa046406389fb02e205bc3d5856501fa170a22ac1211bb110560d387aa869b0aac5ae834d055622243d584b70e4a1cbc37a86b3028217745228884870f1e2c46c434d834e0aae02086870fea0104238863b0242222443e8b80853f15ec2be8682830f1e2c4044131813a0f244b94041911604c402086c9053e061c1558c27092a0c0441342ab9a82309c1da884101b60f3c46d4187853e04c436488910556222424a818705d2209a155c2ab1ba50a7e09880c300820c0c14f8b731a8206ec1fe812d093a12b431d8183012635c44ba890b16710a7e09886c9069a0a7c3fe843b051a125465084ab05d21f8214fc131024222241e4829e869b04c40618303038617c4155c09d11120f246e6429f8126205a098c041055604c46eb87aa82631b2402082ab069a1eac22f86470d921254448882702f20ba4444843b074632845cb8b990aea15dc2cf828b055218cc14f8131109a04640998dc8869b069c6e9809d01820e1c3e542ab80821b2418182ab08ae2dcc1a68403947a06ea1a6c2ab19da1eaa155c891050e0aac1a6830303860bec682809d01820e1e3e285490f810aae1558387092a1f8c174880d082a0c221eac2e90b090e1e24a812108aa209a155c7f50606067c09983fd024210fc60782ab025a213414989de869b1e4424a812108aa1e7a025c62f0d621aec24340418d920d34201804b008223943e48b5d070d0e6624d89a4870f125441f830182f20ba40f140419116012c201834d02160c045ae828d0efe18bc1ea8821051a157c0498399183a0e1c020869d0ef20f1c1e086db106a20dc1258b0d03ea36a21eac041078e0f0441a83d5106d0c065ae82870efe1e7a085c6c91121024624a80908097222c025880f069a012c36488e50f92048424a8455107e0bec21f8121051a12546ec80930d6a1adc35986a90e2a1a7c377894305ce2f8c19585d105520aac431810b01b2053c04e85248217012430188d28097222c201834d0096042c146877f0c5e0c043f1847f00830a342af8093073230741c38a250d3a1d443bc86db04961d9c0fb804088ff0f1c1e0880719b62022180c62f024205420bdc3c70782220c66d888482a3024c4e68c1c821712543c8812108aa1e7c17d8121092a11543cf862f08ae157c60e87710ef62e4c356810b0cce17fc0a8410b8ae615e43e083cf0d89012e1a686c90f960a34025830907321bba048c6510f02) (q (ReplayFast.packedGroup 6 0xc31d82fd0cea163c4298884812b1eac0018193014e0c0c445889b076a0f6406d80be800702ec41380a7184e01dc44380410fea042c2ed82af0242043c001843d034e0a1c19b8c0f0dde1bc409c86b30a521aa46ec81890676053404a8b0e82470ee405a410f821e222a001cced000502d628c80b4800701dc443810f0fea0104157860100060e0c3da410f814e2f6c08780a7186e01dc44387f70f5e000e1428002821f029c03b8bdb02de0f9444380410c76301c2e8810b0f1e1fe414283bb156e049c0538077110e18ec60385d102160a543f540bb8176043c053849d08b9043e0878123026a029c24e80bb07da00a42358077110e1f840908545025a279a09ac841024733b405d410f8176029c1f885e308522e7c05d80a717b62102085c495026a010205dc0bb02132d7441340bb814e18ec24e8077095a00a418180bb05fa16345f28b790cea06ec214842d0c1619640c182ff0c92178c245826905c215a41bb8b290e4102ee05d810902160a1414387de821702ec3e58003102104260538b51186e010440287bb126e1c744528dd9009e30ba053c10902160ba4053804100ee0c0c09186bd021d048e084810b05d205e4053807711ba12540f187c8821f221c087880e8217042c41f8b5d021620fc6768077110e042c3e482850345042e085810916ba116431784970082180403b8147055225ec41c843d0bb2048c5c5869102321dec28b871708020cac64a88350a32347a0a3c34f1071048e21e85d90809042e08480770082221c1a781b519da010408486010c5e01dc443843d092e17643488b8b0ef61c5c20084e10ee22e4c63087790db61ae428b840502460d3c2498305055a0cf43c88b27028e042c44541478212010403b88870bb22e2c3b88b9318c21de43a9877b0d421804317843d092e1a4419e8c7d0a32166c404880709360e52085c573028e0a5440485c10af6157424b80931b1a092c124817d045d0426020830302120a2c0854109821202ec24a810b02f20712087c2130081042e084883f021e0684085428b8d7a043a0e2c80f033704845b18041087a04846bb410f8212043c3e4410b91ca0426020810f0216042418186bd0f550426085817901760c0c519810916a2010421e85d9067a125403b80291116066c3f682930abe118c3bd86b90e2e063c200808b06560f9c1c984d5050e2b1a0cdc28b0335042e087810b038a1e24615879e838b042c05d833d021e1e440d087e2821f223c08780bb0082176418180c3146611645e9888b0357157c2d5875e824f0ab428f8d7b0615043e05d8127021e20fc1428c2b034504d609082af0269068e001880e821f02ec0938b5114862d4402085d9092a10f4445819b0abe024c231810f0ef61de417686b90e2e1b6c37281890802092c365812309da07120cdc2ad1806324a09ac713083e2fba093c8e50217042c05d8077008200a42ec8841035635b2087cc210ee60c22001c041055e048424a843d181e0c2c20f813502721bbc3788bef0d6614a435487650bb6062419d814d06aa000a085c0bb11ca042619e8810817701dc44340b58af216bc3a787091726148203bc04100ee0c0c05d86bd0f5602ec1bc810900ee042c0cd88850c760fdc09380b48213042c0d18890817702ec41340bf982e236a05dcb5d00ef2c1c0208d6b06061134085810f01760db40868041005204241b7838705b201dc2a2882d0c760b0405f870b10550b660208cf905b2230a1c3c79d00ee1eea084c303089a042c08780bb0fc20424402438397b236ac3b5410f86da0104360810f055e1e3a087c6c106da04340858499008200a4181810f08d60af43da87af0a322b32087c02900821264085810d06da1b0408783f70f6a1ebc3dd851905821c2c0c1863b17ee1ec21bcc10d1115043e18187970f261464087879b08d60af4566410f8c022f64399870b021e1e521b7c82900ee22921b6c0c306060db40dd810b089a30d21b6c02906060af40208d6b089a1264261810b07ee34e41bb86c286d303045044363863227221adc0e307550d3e3ba8040869b166c48e43478e5601021a0c42f12a103860708938867b103c020433b892a250a093c453024d0cce3a180408053183c01440a78c5e125c02082e916e21e0c5c1864f066609143bf40a5814e0292199c4971b9d0c065cd8040851b146c43a410b8216345a0dac2af0fc5057624b8a2082130ba4020860118a219e418381190de2042446041518c86160c2ad40778082112c0bc8d5905d217445978076828f0bec0a84125873a2612085c10d11160a340d581b5089a049408587c9107e23940cd81468217049414681ab104e042c44841258c820a3424c844d095a0fdc093830116320cd41ef812502ba0d8c1a38c1916910c06226828d024e0c0432081ab07ee220c41383c7016a036c4424301851a06d43d542d9992e0b063998ce314ba1852155c7690d5d0a36020860f060635ac15e817a834f0abc28d86cf0cd105ee1728aca82bf13c429d415382fe283c007812882a303042c483d90761042e24b817905d22df431785d1118204645af40bf87ce12641fb836f14220f6c0c28a1507222d0a05dc40316d102b61be8ad8809718f4684404180522232019c34f0c4d00a6019868700660104014804b104e222c05d80ad017e0a34085819b08ae0f5408c840d028f) (ReplayFast.packedGroup 6 0x142c4fa8ada809f02b403b80110292013c08c812d000e31a44d7809302161ecc3dd8d570ada1d545838a650f6a0df41e780670f5e09043c387b102462c92027c105017a1ecc04989af1632013a09dc0f5146100a64d7810b1aae00a2085cad90cb6091c08541278006225425088b90c0222dc58c889d0a32049c3b489ed0c62174450988a6826b04a40888a2a816b0bbc24240ad816a004403b8105015a1b6444440ad829202b43d98093135e013c09a8b18809f1ecc0a4889d009e25ac099c02318ae026a056c7550556299405e800718d226bc123823b015a2b645468ae707ca155462440bd855629943aa8747015a283c4d740ad848e02b205ac077002205240018895017a379409680b5112502f60a480030f5a02f404989e3135e0484449849b026502f609682ab14ca1d541da844d000e000c63489af0126091c3ec87d7160e2f4c66a8ad9092e00943e687d30f9e0df46958579068602f203bc07705c601aa03bc0770022222417288870242125421f8149025a04ec67e89d303720c7441389df02f2063435886b5165a1aa45e7814f01961eaa09dc1b113a501de008888905ca345c36c81b1063a33f403b882702761eac44781790c5e28944ce413b82f21b6446487bb0ebe1ac45968cb1134222b203bcd1703620aac36c814900ee22443d58093028204640038c6913462654447862f0275050646085d1021e223a03bc83100ee20ca09ecd9d033104ee24b824304822734327413983ca292209ac00718d1004600888888083260c0e3803102d500ce618898316f600ca014c29716b50046008806b008200a41718c59093a05e46f58b070f1e1fdc04989af0266221c27e84950ffe063c1e386b115a62cb438483cf097e1fe2099c44d02a500a602087f5036e258c0db845909361e246238d81098a0ed45138133114622ac01488c4826718bc60e87710ef62e4c35c875f0f6e31bc3d840418082316429587e0808301040db84590936258c3c48c471b0213141da8139026a18bc60e8771026606dc0a08ca7110904e622c8bd305ea20b209ac7b9118a228c09188aa82671e743178c1d0ef21d4c2d687670af2211c28c88448083010409a813312c504d64438133092a04d4623880310021ffc3fb862f0c02176421e85190d2104d666f813383621f82020c4990db201045c48bdf03620ed41e786870fd21e343f387e50c5e28a2020c6d9089a2f4c40188010fc21e3c3ff862f0362311c6c087f700821fe2051c88b0f7a000c05188ca821f376c3af4011821e0044471412790ae1c0c4d54011802220140db896318b2116469d88c9118e1e2445a87bb03562f4c46140a382f2028c4b9869b0d3a0f3435984611b19043e4028833000606a444b410b99d22992082c149018d03f66408c6681b704640908ccb110d036618f8a30818f221c09680b58242278a03bc82f0c0218bc24b844b0932113403b83eb105a102419a8b190ba204644aa86910f06145c63e8361105501de36c879d089a20bc414810d105a28d466a882a80d7000c440406793c600944b540418a32111c1e38601074a1c2c1a180b50dee032c1ae40298c0215e4014834308cd00a630084a90a321c2c1a1817280232334001c01100d6000a008c0db00ce000e001801102920c0c0df8041005201da033c3330e4e1ccc0208011055e052400180290606067c0998db7057a337463288870ba2019c250817a80d700440a4800310fd019e0208011055e10ac0998bd7176900762e0888a802301ac0ec80db06661cbc37a87270dee1c943598723165a01042488443002203f40bc8301031e0464045801d01b20ba45e1866d153a295418381970c660274063807b04fa0aa4099841d027604f43d5875b0cfa019c441868b0d2a040c02a80a9076a0d7420984e10149036606d83330e4a1acc24880fd02f2063c0458301023201ac39487530082110c00880d91116224417e81050552363414387ab00ce0a4c0858133086e2f1c33b809d0ae6040c61d83e31105042e4458171162e10a44418d910ced04166d7833281b3036460b889081b3036c19980fd060204643918b2d00d61c9c399804108860364008800306062244447864116f224fc21485ff0382019c08282a90c2e17445db8c2281fb0364413406b80d6036c02080d902160ba413f882080d7036c03580fd135a010460b827f10c903f606d830300d6042c182802901f9042e199872f0dea010418382ad109904160b88133086e323465240fd857605ea06cc01101b610546e9809d0bba0ccc39786a30dea1c943598141050a024c0bb830b031203641df83c5055204640248b171131036e0018888818314240e986d50afd029e070808119ae089204ac49f0a6d01ae1a3884c802303040208303000600440df80da8023010404a8601095203040018303033e10ac0998435014e110c199827f0e4e1cbc37a87ed0022222c6b58336802301ac40380fd10120d0c21083f50022221a07ec3dd06d1025600183030129030605383330e4a1acc24880c10f2236340bc87e281831e4400183030386029c2f8809d0182061a06dc1050fc5029e001880c812b1fec4084077860635ac6b2400380ee01041818003012a1af43fa407780ee000c443849502f2066a04ac7ab012a000c03b80fd110d02563d580a7012902fe04980bb870a26ba053c891014e))))) (q (q (q (ReplayFast.packedGroup 6 0x7c4d78a7b007a2b5c56c8001002e282c56b8ad90b2a094c56d401792d60764049807115a60a540a68016803f00f456c8001003e03c410a802316362e9200fcad709be29ec0ec8117005a17cc4e0814f003e16540d18ada829f25ac695835706fe2b4a08bcad714f6299408b859503a62b6a08bc4df03b208f40d18a8d15b6151c0d0403d95b20594553818715b20594553803d0b4a2b4c2cc8adb0002045c299852f0a6a05cc36b81470aae0f4c10f8590807b05945538001022e14d456c81b1030e14e4001853511d22a9c53d8ad903b200f40b989c1043a25ac36b814704d2039c56d8ad30a8e0edc112411795b20594553818702ca2a9c53d8ad9000207640a785930b32169456d8ad30a160dfc56884e702e6087410d896b164200ec00d834b022d053e5538a7b15b200f44e081730dae053c0a3403d8006076401e824314ca08744b580cb039e0a3a0ccc3c30fa1059653d800102ca17540008ad9042e0a120b2c21714ca088c4b5801915b213a40ec89c1047a2a341298b4d15b5058e3718da482b700b400781290399051e0428cd681f71a4c344401780061f4a000c01714f603ec56b8147154e079c56c8173048a2cc44d78ad103320004569414792d605cc092cb31042503ee00b80fa822f0cbc69186f881f72a9c56c80eb848a090c4d78b0314c903a608b8062806b11e42674017824a26bc00b803501d20a5c56c824714ca000c43581630abe21b2074c035002e04944d78ad901d603a201ac017024a26bc56c824714ca260c01a40eb9662024c3d2855f02762ffc3d440e9824a05ea01ac593135e29ec56c896b002a00d456b84df1662024c69589fe806b16f46a980350725005e09289af14f62b640ad80e9002e25ac07580fb03562b644d78017028e25aa075cad914f604944d780e9002e25ac6e380fb02c9005e0f48acb146206ac07f80eb15a6270400b81e315b506ae518831f054503a609289af14f62b6407481ab12d6260c07441ab83da2b5c2de87690725056e09289af14f62b640d5815b14f603a40f0896b01f603a40e58a7a83c307b456b85bd0b6e13d45698adb010e005c12c89c0835704944d78a7b15b206ac0adc15b03c203ec4b541e183be07b45328ad704fe2b6c51880ff01d62b4c00b89c082b729ec0ad896b054607841438ad703d60a2e06c8aca850f13d44a741e1850e0a8a0adc92b1252077c0f681e914ca2b5c56589c50a1e1434518831f02b6070a0d5c125135e2b6414d80e914f606ac4b581cb92062b5c0f58165159506ae00181ed03d22b5c56585bd15a6034c518831f0faa1f643e8844318661d0a074ca7b14ca371c0ef81e112d62b5c2de85b715a62b6c00b89c101d20596518831f02c9051e4a7890309fe188a09dc47718fd04960a381ab02760a5c56c825315b629ec0428b1b19ae008c1288a6512d627040ef8124827704ec15141b1800623b20d5c1471b8229ec56c8d31005a249c5988ad703962b4426f83590346134c4b581ab036207ac565425b9932096c6004147851629ec14d825315b62b640428cd701362994017802309d22b444b581df028e2b5c2de81b715a50a2e6e08a7b05362cc45688d3115ae2b6466b81a306b216fc4b583e1189d0a1e06c8dc6850b08f4532426784a63522125c68d0e91081e133804a82cf081c102824a82b3059c0ac8438843f099c10f424984360c8206ac24901a909fe27a8b3c8497246c190424981ae03444d440d5926a03544b641278a22187c093422f84862b52112c50912fe34b20e8c2531909068e0e98a65005a068c1298a8d0a9608944b5825714f6141412b8a7b04a62a342ef89c100fe2cd40e8422584ae29ec112807115a508961bf821386b22b420f1c2531415074e1298b8e838b140c4b5838507162b4c5688d2b0b3613844c3805a836f13b401081df00760d4c6d88cc4836b00e406680a8836303c415185df062609ea0d5cad915b62b5c56e890114f6069c01e85df1381069e2ca85030a8e331450686d10e6a1a042e98562824b13a42a381a715a204941bf859715a5069e0108b4c834707640e341a1828e04961bf8251024a2b4a0a3c96b028e2b42000c5050b4e13841a885230e761cf439c86fb03a60004197419f8b3e222a0cdc38516b5066649986d6832f090c553414b81ae0e2c68d8ad103b2006c1a9819715ae169c02d84e1129627fc37f8a7b0e8208142938acb1b8a052c67489e2832f006c0ec820914f600ec0c7c0570d121a2c39c86fb065e132c0e94187848a26ba0a3cd2b00b62a940a3416582ca070a0bec0eb146105ee4d7814115b105de4d78ad9048a2a9a076c0ed146105ce553887315b105be2d3836a824b04944e0415392d62b44695801b09c2227c6808d28828f1654693407d80fa01ec0a3414f81c628c207dc0fb1461053607f8a30828f17544e04141848e2992093c61d0089048e0da882e82171da4568410581de2d6a05ec23b14c9019e11d89ae809f095c53d402989ae136c2b84011800600440a48077015a191c4958929009e019c09685ef07fa12846f28895005200ac50a8a050222044c5328ac90c6e0e2c5a58ad10ca600842e48adc80cf013c05680770022000c0828de5117a22545c888b700ce04ec553828305de2154032832080cf04146f28003112a2e4445b840d1172112c2f48127163215a444e851915ae) (ReplayFast.packedGroup 6 0xe144d78db50d16153407940bb808a095c01740a98522011204ec0cd018a01ee05d8ad280b725ac4e0803900020df45688d2b00b50116017896b00022a9c022809d018207c40ff8a6515ae346c28885b30b7226bc56d8ad301aa01ec4e08261042101ee27d8593007201ec1ce80a90d321c440b283cb06961502060c09d008a00bc06089c104de07bc2e2826102e5030604e80450b262a9c4b580030196030456d828f0dbe1b74346869303422b5c6cc8152834300e400085b915a60e740e980a906a601ec10f40c1819600e42c98003000216d42d98ad315ae0d5c0e9868f0dc20a3a04ec02f036e07640228aa7005e00044e080c115ae027456d85c5024f0df40a9409d8182049a022caa7005e25ac000804515ae07fc0d881c5013a09bc0d08adb0b3a21ec0f081a70f4907860d681b3104a1fc40e5c137088a2f1a0e2c1b1154e25ac0228ad703fe00bc00089c10196072c56d859d02a61e940e2837d0205077e5468a03046e346c4d741cb84c6280c0008d1b03c106c601781b1036f09841358321040a280a0d8caa712d6011456b81ff0006270406581b115b6140c2ce8153051e1b7c36e873f0e6206dc5698357073a133469441b786fa00020d8c045024e00ba0b9caa702cf00041c28210824f098c0b38a02808b2a9c017896b125624a4000851109de01140ec81fb0a7a033e0938aca808b00bc2888045019e06c46cf8173005d06c65538adb15a6167c00084ef0a2227041ce80c110f22c2c29f4173841e09ac19040cf800207ac060c209041e097c19040458002033c022402f805e0a64017859314f625ac0018001154e07940608ad702e62b6c6d287390dba0a3c0d3c0d1036d05ce53d896b005e2a9c0608ad703ca164c00180010b6a2b4c06b836b03ce2702060c1e5000600042d985b915b606c4569402f94f625ac00080c1039600bc56b81ed02e62b6c0d389c104a22a3409281b7838a26ba092c23b024a29920d3c1ed0076349410a86d315a61a3c066835703a505ce12e896b03da00ec4e0807d15a603341ab8a3903a501f60008385135e25ac06281ed034e0002017c1cb018225ac53d817304a22a3412e8adb0a9a077c569802f135e01f40798a310da20c7c69681e9159500be0008d1b0be6299401781b715a1077e0008251151a0e144d7823b040105ce00081cb018229ec4b589c102e62b6c1098ad30446077c0f48a6519122b2a111c39d019a00ec0008d2d0da61a3c34b81d301520d4c03e821f95a208761c589ae8427084c10ac001070a26bc062807d007634b4369868f0d2e36d4054834b073628c407f83f282e7000406081728427077c100cdc314c9072e0608a7b12d6000c55381e503962b6c0d88ad3000207ae1c281e183c200020e5ca7b0182072c553800103cf09a40f1ca03197208420e9c00112f2015c4d780191a3629920e5c96b154e079400180011382074c56b81cb15b606c4569838503c312945ad41d3954e25ac06581e5000600044c4816f039f1b4c569868f070a25ac4d78b5b1b6a2cc469541cb800205ce2a7862b0a162c340b940c1852203020d1c3570076000439683590da62b44347838b12f226ba060c1a303b225ac53d8003154e0304569814b8362052c56d41b181ae058a0a5caa7000209a4501814b042103060008aa70346076453d896b0006030456b8227197226bc06881b115b636942ce86e2836309a42c540c1954e00041c28b5b018208420b9c1730b21068e14881a283570df410941a3800629ec0ec89c1154e25ac06581ab15a605bc56b816315b600040c081a30395058e2cf8162835727040d580010302068c0d881cb8a9e05cc285853b161a16420d8c2ef04f106ae53d8aa712d6032c0ec800115ae089c65c89af034f14540d2c37d1a55068e15a8cc6834309ac19240458a222d64277853f08b6153c1fc8d21008903862a784ef01f212bc2898d1d0c5603841a081a081c30f5c22d847501c106865ac862b07f2187430f8c4a8047008c49a419784e226ea02dc95900b5061e54389d707fe2a2a0b9c2f709de012a046cb6b12f9008e4af823b12a5002e011809b0016001c58c400b801602320b2c5350949053e16982788283244c49082411209035606a8961133e034c54f41178bca0b12085c4f7034903ae4f8898081c32dac31c403d84b62eea000c001007a098c070800101d6082456b8ad9007a09342e08aa70b46222a075c001007a098c56c8001007a09345538adb0b32222c56c824d154e03ac2e04045978a0112070ca6515b2065c01e824d000101c6100828a807b000401e8070819f083c136832080e3370456c8a8d047e2cec4d7403d9b82080c36b401f8b96350a00dc01b002a269a00bc0050016026a000c00115b2005c00f8aa7007a01c40c340c184360992038cad900e2076453d8aa715ae168c06089c104860384532896b06b2042a060c00306d6032c067896b12662b4a038cad9154e090c177824914c900f636b801f802e0a44000401795b2005c5538187007a2b5c56c8017154e168c0018a7b0002076400f80710dae051c07080c306d62702038cad9002e351a00fc03d15ae2b6400b8aa70b46137c0018a7b000207644b58229044e00ec154802d0dae051c50280c306d6270413485c115b606c447785470182069c3b18a0c802f2b64000801f135e005c10a8140802f)) (q (ReplayFast.packedGroup 6 0x15e2478b6c80a3125c0284055863a2902029c70f1b1501461b987250d662e0c3b640398bb233ba00fc0390006126c00f845909860ed466a8bd31af2117405140398212007e00f8cf3037201aa017c0031085007e24d801f08ae131c01783111a1e192c1718031896a02b2017c49b003e115c26381bb1bba014200fc4b500d6007c66a8429198201da00fc7f5003e1f1c00f806b00a2122424d8b0700621d5468b83b505c60c4401784970c8219cc33a8ce10c1615cc4de8119107a05e40c686b10d6a217c354838911e100be583802f02321d1c19c804a8063007c035805109122c1c4438121007100be47a88f7094e212a00fc06b00a2126c58384ad005e0fdc3aa8d17089a0f9418d831d05c60c4402986410ce619d4306860b02be26f42f7802500aa00c400f811101fa122a02ac22b12221cdc3d0405380d600bc68b831105c60c7418d875507ca1134028849b160e014c32086730cea1834305815f137a17bc01282ab0456244439b885080a701ac0178d1706220b8c18e831b0eaa0f941da844d00a2122424d8b070c8219cc33a860d0c16057c4de81190bde00942b982ab0456244439b809303121ac435a885f0dee208c4e18824805f01ac1718887005e223a028c4b500ed013e25a8010808b09cc13b403d928228740fc89ee80770fdc09e40398f6e20bc45084a7115100be2ec80908037006c02680511025006e3ed80530f3100663d387f2800300544b5801b003200bc1288a8d00022b5c151825501ca29ec09289ae8003006c000802f003200540be85ba805f006c00a896b0006270401c8ad3005e2b5c1ab803b15b60e742cd804e8077095c53d81ed034500be01c8ad312d627040178015000600ec56d839d007a1f443e78b0b192100f601c8ad3138200ec56d839d002a000c62988ca8077006c00c80010a1618ac2a780f9068a00f42c840398036006400a82a3029a006a00cc01512d6000c0008019007200ec56988e701a608741b2403b800202fc00c403992d6006c00c802f1382030c00a8003044200e456988e701a628c44d781c3038206740408c69162d00e605f8000805f02740004019803600bc12a802f003600540018a7b00722b4c02a8adb0032299410b8ad70b3605f43e9401992d6076400d802f04a229ec02a8adb1a5a1b4c347803915a600ec546801500060064022805703321f4a02ac02f04ba006a022c0e500cd00e64b5801b000200bc1288a8d070a26bc01c8ad7034a271a01cc001070a26bc10b80bc805f006c00a896b000627040178a7b041a2b5c01c8adb008a2b4c2cd8357073a013e4748b0b11d5011600d802f14f6083456b820314ca25ac00c81d900b500e600d804f005f07640178ad712d600e40d18ad2807301f44e0402f92d6270401c81d90036005410b8a65003200bc569804515b60e7469286d30d1e1a5c02a80ab029228c40c981be808b270400d89bf005e2b4c4b5801b042e299400c80010072076411d89af07162b441a9818e805f006c10b8a65000207644b58385042a26bc0e88ada803725ac0008aa700e2006c553801512d6000c017804514f609bc56d807b15ae07fc2ce886a80f700bc00d804503de29ea022c0150006006c4b58aa703ca1e8c434886b005e011456983bd0172219a022c00301da1e8a017c01b154e00544b58003000200bc0228ad703fe21ac2ce8adb04c6077a022c02f00362a9c4b5892b125200042888b5900f60114569802f00362a9c00a8003000221ac43487a30b3e0ef456d80e110cd011600d800109de00bc288853f16b224a44958aa712d6011403dc1fb019d011600d801500060f8c3d1402f92d6270400d8aa7002a000c0008a7b03ca21ac0178ad71312169c0e7402f92d62a9c53d81e500360004277807f0a9e142c3158045005d006e553896b0002006c038c0d101ae01ea00dc071011e0984053801b15a62a9c56b85a7002a000c4b5835711d20d94000838b0421029e038808f04120984501408f80362b4c03881d9154e25ac001814b14f5006e0388aa7002a000c00d826f15b6023c56b859d01da1f4a047c0710036098400d82091405006e4b5800114f6006c0d58ad6803725ac53d803b0002060403881d9154e02a456d8da50da61a3c053855517660e141be83810c7626bc5ad801b0cba023c33f805519d2046c4f140a79406084410d80e7014d02a62a7850b0752065a038caa7002a25ac00180011382032c0388ad701522b4c2d383570fa623a4081838b06c902a60388ad7154e27040ec80010152049c56d40a98152098c0b940a980e22b5c553896b1382032c0ec8003000229ec0b781ab15a501c60ec8aa700e22b6c03f82090152067c56940a98336000203fcaa713822b6c000896b0196000c495892914f6058c56981670aaa2ecc2518375029d01c628580010a9e13bc01784dd01f20b1408b8aff008b2c341038590805f00040f18aa6802b011414c8045005e09544b58001138202740178045049a2a3400a804512d601fc0388ad680ff02a4022802f12d624ac494800109de2d546578a6503ea033a00ac96b005e011405489c101762b6c03f8ad7007200545698357069a092c0e94015815201144b5802f138202ec56d807f15ae00041c289af002a016a03fc039000213bc4a4834b049a2a3403f80c115a60e740e980fb0369030603f834b0002) (q (ReplayFast.packedGroup 6 0x1140194055808a0a840ec81b301b1011602282a1008f06cc67d4045854206cc1618327059e0b2416682a103b206cc1188039008a2cec02383e9020d011e0738261016609a447f85c316960fec50a4045854206cc574810104c209a402281d9094a0282022c1d90b822dec03d403982c203a2019c1b305421c32015c2a10366076415b803308be0b1c03e402596022d3a010c42d08622d2a003c04100ed00160028029000e106c27b8d111316359c2288555093e0374038838b02fe17d448f838b070a154403c80ed16561bf40884007800a009401583851116001c07c8bb30aaa2a0c548859f1529001e015838b070a0094003800509b2222c57680210aaa00e42b84021950a29445478a9100422a4a01cc38b06f60e3416682cf019236744438047018e1e142458bf709621642015c007000a007c0388555059a0b3c5d985710c4613e4445802b093e221c0628039008222e2015c9230056011454d8925155a2afc245802106ea2ada022c241120e26d424585a706ea26ca015c91714b629ac24585a706ea29a2012c007000a08b4038838b06f60e141c680250056108c023806d175a04440948425084e10a4089807901462dd4193835b075a0112023c191025a003c01dc1b3066100961168071142e221c272823514de299c1ff89d4800f00140148769167e32e46ab8007110e13940128237137221844d84025952e27641ff8a8e804313b401081f706a21b342714005805200146b3831d14820014187801f008202b44578de711710016014849f000a00946a780070ae21da42aa8046804b001424f83f71aae0a5c04d803b084a113c203845308a2178418e8025129a01543ac8b248077367401d85710aaa037a04dcd57000a0b34023c31d008d001e24f840b1a221042002c38b093e00a40028d11082201b40158007052e026a002c38b093e0fdc18e84d90052042c65e8655121a00ac24f80b71656020c00240c1819e06bc0f480c081fb007c5d440fb88ee1a9a079c3851b9503b61b88553071d03ae19180bf0379038613e80e101c902060408aaf1572165c55d4081810216842cd8ac08103020455840e592b6167c2d28af281c316742d38aee81bf242448c40d9894a2cec36340d784a603aa036c49f00d903563048a2e81a701043ee40a9821a02a2068c51d11e9033e53c895d03ea2922066c2b10fe9031606288ba819714bc6be40c7926224b41ff890a8187182422d852c818307744ab40bd94d62b340fa896e8067117c019409f80822122039c041002100f601e8073127607fc4f94093813e024c6dd8138815f010442e40a18b721cda04fc09312ae076c4ae409392ca36ec52d408f89ae0a9a044c9770e8501ce01e81f303e2251a02cc97109ea0b52024c84f10b222fc28e88a0808303145c8888b00820f24443843b092212ec39286b3018205e40c5808900921ca43a9872f0d461c9c39980c51a6e128c31d82e31b6e024c144808f00e61a9406f80a1013e146c28c811d00b219ec344404980922232039c613170a1d82024c04917220312006c00d00e501260208887087601240bc84911b1e12ea024c0c505c6221c17781170092046457d8b8117e6330a024c0c505c602f415b82ef06420a4413e81170646002c020863b110e10ec248882d028a207c25d83c9012608cc05787250e5e20a429486a301be012458b81571976302205ec0410186221c00584b50fc2048405e40c5911e221c21d8491008212ec39286b30ebe0302055c4910976057439240898e4e1aa439286b30e462cb40bc8121026e2f3c5b38de080cf128c33040418f5601045c888870182019c0d98d6f0e3e2232020c089110e12dc3938733087603140208d3705c622346db832905520acc68386188083221c06084b70e4a1acc62180c50112221c25b87270dee1ccc08c8a07015601041548cd11b3502ae0628119140e022444384b70e4e1bdc45f885900820a0c1b180aa808304640d9816b00d206cc2fb843b0232281c0b580410092032c45883ff018e2314451828d02d9032e2a18a2d13f228ec42781f710b1031e21d88b107fe1764450885907860d7a044c887018212dc39286b3018a06cc15b8c4302322e740b580890acd031644380c100cf12dc39280670fe90306005882681570a0c05540bf852e331a05ec12d037a274a005c00b00d502e61b180aa815f12441e284690e89029e13e831901550016002800d014d02062ca8ab2801706a4035800b0c82302c00582f9111e222c02880c4809b10a43058b528017002c17187f5009a031c6d18d4c809b03143fa80b10e5e1a8c178800b05c6060c31d82db017e222a005c88f0102031444887f5001602c43928b830e462e4c0c98003111a2f7463082eb0dd212445b280b907a22212005c2990fea02c43928b8301821fd405780bd109a013404982811346002c4b240af81621c9435980ae81031fd40588725170602f4040888a818b02f43d540c1856a318c65440bf82622c041538b4f058902f66f4806a8177371456540b98bae174c14f40af88aa221a055c0d9154d014e24780528153007c27e40a7828604a2051c64502e902763228cb2811f124404983c9097102060288a1b0f9501fe22f82c70bf6188c302853102a101f605789010b0101ee4db82a514d901c64c7899713d5019e359819480b7277455483ff1585) (ReplayFast.packedGroup 6 0xfcc002847b00aa273c19f400589460bbc03f84810906001203fc2ef0066056400c4015802a01f60048b3b0015005617782910012005400f83490566056a03dcd311402007a02dc05b0b4e2bd456f83ff13c901e602c8aeb0b462bc203bc2ef003d002e00a86ab00310016002800a807f001401f4075800a03aa033c00500cd01c600280be80d3001405d4063800a0272030c0050169017e002813480af00146e34055800a11f2029c00505b9011e00282da8087001416b4033800a0c8a013c0050649007e0028320802b001400f80270029006e13c8033008d006600280148027222c00d83c9078e0f0402b80c1121e004a000c005003237045448a030ada03d467980008033001400c863b094619745ff80431512003c02a8a228033001431d8bb1094619745ff804300322a241c2837b01e6132422c80528087001400484a30c762a24501805f002a24a4041804280bf00144954001800a00040788a8880bb0014544404f800a2d6a00cc019007901360028a02809300146094031800a28c2011c0051b810086002817a803f00140bb4019809e115c0268a3d004615546a08b730062002400f805d0bd62dac1ba8019004207241518b5a803300240dd801f00322cdc02440198012007c0298183028233c400c405d8c7603f2029cd39037501361c28d40804700245b98d41009a03fc011801f022e127431d865f028a0bec0dd80210ad1013600f804c809f007c24e8d3280130024027404b88861562013c02719c900f61fb8c548067082401e402b8006222a011c0030545008622f82b9019500760bc82e71622378200cccf7049e0b7a004c019160e126c0258023003e007442b82ab16660d241cb80090169007624d804b0046007c189831f00a6345c2638253069210a44cc8673166204ea00cc49b0046006418f8d4480330184025801907ce007c0a386d6803301841f38b07006235e4025805d00460aa4620801f0962293417783250c822dd46a48263098202542ff888702660d2400e8543175e0064015887100422fec019404b8046007c018805f063e012c27d819b00c322cc6e5405f8062018432c849b003e131c2648429070a017c27d82f70cee035c19240618062008c62084f70096345c69b84d48097082c18a8b45010d008e5ba860d00c231040188b071ac235e421480f31bd6007c17b83210522012c03a84f709f602ec00c802304a62c22030c01f00c60bdc190806109fe012a031c01f05ee0c8403180619a92094c03040639bd62dd421484331882007c6bc8b0705ee012c190850109ea0a4403a80bb06ce00644b54061803e370202fc571168a18fc338405d803e12746a54039800e00e4443804111f6024440c405790de0d1443b40538cee19d42148477098d00260e381c90012023a026c0531405000e035804d00ca2134001806b050200146d3404d80d600de0028cc8801718ec5c38cf68007000c44087ab006e33346f582a11722001400581050029002e002804d00160052029c6d71972162a01bc0370f55013601c888c806f00141508cfa805f027c0174021804221d2005c00b13ed00c65a880a9006100764b489610486254a005c21913050016002801f11110016035800505e62ddc005882705c6223c44680411b161c943598c430232127c0268c74800b002c41382e3000a001c3fa8445111e2244317801d1afe015c44687250ba21acc06d8c42800b00dc005882705c6223c44887ab021e017c002888d0ba20adc03f40378016209c17187f5088a223c05587aa800b0b8c44582890abe02e400289d0803b110c30786650c0200dc440805d0c5e35fc5ee80530e461c9c39782e90aba2e4c39986f50fc2048c63989db061615cc28b859d04fa007201bc665111e00dc413805f9b161c94359875f0f55017641888c910061194462405995862ad42d08abc80ab060c32b8b4f05bd01260c182fb19ed011e04080e10b460392022cb130919010e0788154807f01740c382390dd62b3a01ec51111f100ee618803a803701043e240198036006201dc4a3177d00e60088de9006f001c3fa8891111e18bc058808900a62fb4392855f0ac2174c359888b104e072c62183a7023e046c052888480671fbc409851d0fe5008601088fd0a3e23ca010c51b01a1001e00382b303660a741984007909a0a5c0034013817a004c0fb81f912cd004e60a8a5e800f011c171803b0072011c00982b700523444019838b00da001c04b8099036619045ba8021030a018c0978bc8806700cc009803b056e011c01c80291a22076425280710aaa15c427c806d000d00ce01c803b056e004c0d98047061a00cc32086750ce6153c5f484f90dda00da01cc03900f606cc009803b056e00e401e803303b22cc461889fd1306072403684d31b3e0164458828312ca29d40f68abe807b07642518705166204ec30d4039807201a400981b300760adc0198036807306cc01d801303b22cec15b8033007900de0ec888b0092356a019c1d916f6150c034803700c205a4049402b94c208bc5504013808a0a8402a8a03054207640d983e90026041c015826f0086243c2e2402b8542004c02a8092802700cc02a804500560a840ec81b300be01a401f8077007209d468e80128073025c03183fb0132017c5a183e9054207f448a80390b8e0b2c08a407792220bbc13b403380aa)))) (q (q (ReplayFast.packedGroup 4 0x5402e8037001e000400682510aaa00140098d13062e00a45d98571147e01a427c81bd00da034c01588b900a22312009c00f0002003418b80050086155401b8bb3189201a401588b9118a01443db400d802a013a000c005001e00542b7800109462efc0068061007a004c00f892305a5004e0008291049a015c426400d89462efc00a800105a2007c002856f002a0004128832d05a217342fc8a3f163206f422982a7027e05c4148800c801f00c400a8013001e005c021400f802a004c000800f054e000c0144017862e0132009c009010a0bbc634801f04ce00dc2aa838b071a004c624841100e5004e042838505de007c126838b06f60e340aa801718d2007c14880150182004c69c80750c2202ba009c01f052200dc00a83f7002624ba002c00505de0a4400f400580ee001401b801505de00cc1f780630032009403f8020804b00dc00a800505de00cc1f7805304a211040de8c5d004a302200cc019000a01ba029c06300a618ec011807f821615c2002c015000a0174002803700ee2ddc00a808100fe177c00c408188be03540408591068a11cc5e2810b004502062a7802280ff0014177801704f624f40eb40058462001402ac1550031001603b803704a2005401082530466117c0858d69178a128c5df85ed011a2a8c061850f0766) (ReplayFast.packedGroup 3 0x2b8a002c00100120114007800707fa205424a84010e2a1ddc002888b199a0032002c3fd00020a5c00480050116001c5d3881b003a00ba008c00305de01ea007c00300fa000415a8070801b000400480388007000414b8002800b000417881ad004d000e177800316ee0032001c003109a019400f4003802201040088003000a223c00684510026127c007804c80270124015400f9b3a35a2006c001000e0afc00f4005805600040038da3111a36dc066851b009500060008031063e00540278005010a002402a4005802a0004053804c8003005400080230012000400a8021010a0152000c00900020bbc0194001801e)) (q (ReplayFast.packedGroup 2 0x6c131803e800b000c65c89e900020a5c00482ef004e03dc008800506560ff4006800f000600b40038039006a03ec2b580470256222c03c80590b4a016a006c01100020a5c177802701de000c01d863b069208a465b89e903aa135c03340058022000414b8003000a2e44445876913d232e45558ae10b46) (q (ReplayFast.packedGroup 1 0xa5c177802701ee00b400380fb00be0732002c02b0022000414b800316760bbc01380ef07fa0d241148007025a1da400285d11972003c07180f70b26) (ReplayFast.packedGroup 0 0x6b0012000c00580030ed200144438cb90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18386 : (runProg 6 (evenMask 217) (s18386,get4 s18386 0) p18386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h26 h27 h30 h64 h78 h87 h90 h91 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4421 u26 26) u27 27) u90 90) u91 91)
  have u81 := (R (R (R (R Z4422 u26 26) u27 27) u90 90) u91 91)
  have u33 := (R (R (R (R Z4423 u26 26) u27 27) u90 90) u91 91)
  have u97 := (R (R (R (R Z4424 u26 26) u27 27) u90 90) u91 91)
  have u14 := (R (R (R (R (R Z5115 u26 26) u27 27) u78 78) u90 90) u91 91)
  have good : Claims4 f s18386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4988 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,(R Z7310 u16 16),Z1009,Z1009⟩,Z2176,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5588 u26 26) u27 27) u90 90) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1213 22),Z7574,(R u22 Z1213 22),(R u22 Z1213 22)⟩,(R u109 Z2322 109),Z3327⟩,⟨⟨Z400,Z5976,Z400,Z400⟩,(R u87 Z1618 87),(R u113 Z2558 113),Z3641⟩,⟨⟨(R u109 Z659 109),(R (R Z6923 u16 16) u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u102 Z1983 102),(R Z2810 u23 23),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5196 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1033,(R Z7341 u16 16),Z1033,Z1033⟩,(R u43 Z2225 43),(R Z3099 u128 128)⟩,⟨⟨Z305,(R (R Z5622 u26 26) u90 90),Z305,Z305⟩,⟨Z1247,(R Z7655 u30 30),Z1247,Z1247⟩,(R u109 Z2361 109),Z3397⟩,⟨⟨(R u14 Z472 14),(R Z6458 u30 30),(R u14 Z472 14),(R u14 Z472 14)⟩,(R Z1673 u128 128),Z2650,Z3756⟩,⟨⟨Z774,Z6978,Z774,Z774⟩,Z2018,Z2852,(R (R Z4786 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5257 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1107 22),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u43 Z2247 43),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u87 Z346 87),(R (R Z5648 u26 26) u90 90),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u93 Z1493 93),Z7682,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2479,Z3463⟩,⟨⟨(R u107 Z545 107),(R Z6767 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1784,Z2678,Z3799⟩,⟨⟨(R Z827 u78 78),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2059,(R Z2888 u128 128),(R (R Z4842 u27 27) u91 91)⟩⟩,⟨⟨⟨Z176,(R (R Z5360 u27 27) u91 91),Z176,Z176⟩,⟨(R u87 Z1186 87),(R Z7456 u30 30),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2299 45),Z3209⟩,⟨⟨Z380,(R (R Z5700 u27 27) u91 91),Z380,Z380⟩,⟨(R u93 Z1518 93),Z7825,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u49 Z2525 49),Z3550⟩,⟨⟨Z605,(R Z6820 u30 30),Z605,Z605⟩,Z1884,(R u22 Z2752 22),Z3858⟩,⟨⟨Z993,(R Z7261 u30 30),Z993,Z993⟩,(R u102 Z2087 102),(R Z2971 u26 26),(R (R Z4924 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4995 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,(R Z7320 u16 16),Z1019,Z1019⟩,Z2202,(R u107 Z3033 107)⟩,⟨⟨Z244,(R (R (R (R Z5593 u26 26) u27 27) u90 90) u91 91),Z244,Z244⟩,⟨(R u22 Z1217 22),(R Z7601 u30 30),(R u22 Z1217 22),(R u22 Z1217 22)⟩,(R u109 Z2327 109),Z3351⟩,⟨⟨Z405,(R (R Z6100 u64 64) u128 128),Z405,Z405⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u49 Z2588 49),Z3680⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z6930 u16 16),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,(R u102 Z1987 102),(R u87 Z2823 87),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5238 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1040,(R Z7357 u16 16),Z1040,Z1040⟩,(R u107 Z2229 107),(R Z3103 u128 128)⟩,⟨⟨(R Z323 u23 23),(R (R Z5635 u26 26) u90 90),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1413,Z7669,Z1413,Z1413⟩,(R u45 (R u43 Z2394 43) 45),Z3434⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R Z1677 u128 128),Z2654,Z3761⟩,⟨⟨Z809,(R Z7003 u30 30),Z809,Z809⟩,Z2032,(R Z2861 u64 64),Z4797⟩⟩,⟨⟨⟨Z141,Z5305,Z141,Z141⟩,⟨(R (R u22 Z1119 22) u30 30),(R (R Z7410 u64 64) u128 128),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,(R u43 Z2251 43),(R Z3179 u64 64)⟩,⟨⟨Z357,(R (R Z5652 u26 26) u90 90),Z357,Z357⟩,⟨(R u93 Z1497 93),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2485 u128 128),Z3488⟩,⟨⟨Z565,(R Z6775 u16 16),Z565,Z565⟩,(R u107 Z1828 107),(R u49 Z2687 49),Z3821⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R Z7176 u16 16),(R (R (R Z931 u81 81) u86 86) u90 90),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,Z2069,(R u49 Z2902 49),(R (R Z4847 u27 27) u91 91)⟩⟩,⟨⟨⟨Z185,Z5377,Z185,Z185⟩,⟨(R u87 Z1190 87),(R (R Z7478 u64 64) u128 128),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2307 45),(R Z3234 u64 64)⟩,⟨⟨Z385,Z5757,Z385,Z385⟩,⟨Z1582,Z7834,Z1582,Z1582⟩,(R u49 Z2529 49),Z3612⟩,⟨⟨Z610,(R Z6852 u30 30),Z610,Z610⟩,Z1888,(R u102 Z2768 102),Z3863⟩,⟨⟨Z997,(R (R Z7291 u64 64) u128 128),Z997,Z997⟩,(R u102 Z2091 102),Z2978,Z4935⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5001 u27 27) u91 91),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1025,(R Z7327 u16 16),Z1025,Z1025⟩,Z2206,Z3067⟩,⟨⟨(R u14 Z258 14),(R (R (R (R Z5597 u26 26) u27 27) u90 90) u91 91),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1232 87),(R (R Z7622 u64 64) u128 128),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u45 (R u14 Z2333 14) 45),Z3359⟩,⟨⟨(R u65 Z437 65),Z6304,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1654,(R u113 Z2605 113),Z3696⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z6937 u30 30),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,(R u102 Z1991 102),Z2834,(R (R Z4739 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5245 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,(R u107 Z2236 107),(R u45 Z3113 45)⟩,⟨⟨Z331,(R (R Z5639 u26 26) u90 90),Z331,Z331⟩,⟨Z1433,Z7674,Z1433,Z1433⟩,(R u109 (R u107 Z2420 107) 109),Z3451⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z6710 u64 64) u128 128),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,(R Z1755 u33 33),Z2665,Z3765⟩,⟨⟨Z813,(R (R Z7021 u64 64) u128 128),Z813,Z813⟩,Z2047,(R Z2866 u64 64),(R (R Z4831 u26 26) u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z5345 u26 26) u90 90),Z160,Z160⟩,⟨(R u87 Z1177 87),(R (R Z7422 u64 64) u128 128),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u107 Z2271 107),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z365,(R (R Z5674 u27 27) u91 91),Z365,Z365⟩,⟨(R u93 Z1503 93),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3500⟩,⟨⟨(R Z588 u16 16),Z6781,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1849,(R u113 Z2712 113),Z3827⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z7186 u16 16),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u102 Z2078 102),Z2946,Z4863⟩⟩,⟨⟨⟨Z189,Z5386,Z189,Z189⟩,⟨(R u87 Z1194 87),Z7502,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 Z2311 45),(R Z3258 u128 128)⟩,⟨⟨Z391,Z5799,Z391,Z391⟩,⟨(R u93 Z1601 93),Z7838,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2550 113),Z3616⟩,⟨⟨Z615,(R (R Z6883 u64 64) u128 128),Z615,Z615⟩,(R u109 (R u102 Z1924 102) 109),(R Z2782 u86 86),Z3873⟩,⟨⟨Z1001,(R (R Z7298 u16 16) u30 30),Z1001,Z1001⟩,Z2095,Z2989,Z4948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R Z7333 u16 16),Z1029,Z1029⟩,(R u43 Z2221 43),(R Z3077 u64 64)⟩,⟨⟨(R u102 Z286 102),(R (R Z5618 u26 26) u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u87 Z1236 87),Z7647,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u109 Z2356 109),Z3390⟩,⟨⟨Z459,(R (R Z6348 u64 64) u128 128),Z459,Z459⟩,Z1662,Z2645,Z3715⟩,⟨⟨(R Z748 u16 16),(R Z6962 u30 30),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u102 Z1995 102),Z2844,Z4748⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5252 u27 27) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1099 22),(R Z7388 u16 16),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u107 Z2241 107),(R u109 Z3139 109)⟩,⟨⟨(R u87 Z336 87),(R (R Z5644 u26 26) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1459,Z7678,Z1459,Z1459⟩,(R Z2457 u16 16),Z3456⟩,⟨⟨(R u43 Z521 43),(R Z6748 u16 16),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u102 Z1774 102),Z2674,Z3774⟩,⟨⟨Z823,(R (R Z7036 u64 64) u128 128),Z823,Z823⟩,Z2055,Z2878,(R (R Z4836 u26 26) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R Z5349 u26 26) u90 90),Z165,Z165⟩,⟨(R u87 Z1182 87),Z7430,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u107 Z2275 107),(R Z3205 u128 128)⟩,⟨⟨(R Z374 u16 16),(R (R Z5691 u27 27) u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1514 93),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R u113 Z2511 113),Z3519⟩,⟨⟨Z596,Z6794,Z596,Z596⟩,Z1858,(R u113 Z2726 113),Z3842⟩,⟨⟨Z989,(R (R Z7226 u64 64) u128 128),Z989,Z989⟩,Z2083,Z2958,Z4867⟩⟩,⟨⟨⟨Z194,Z5399,Z194,Z194⟩,⟨(R u87 Z1199 87),(R (R Z7530 u64 64) u128 128),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u109 Z2317 109),Z3263⟩,⟨⟨Z395,Z5854,Z395,Z395⟩,⟨Z1608,(R (R Z7852 u64 64) u128 128),Z1608,Z1608⟩,(R u113 Z2554 113),Z3632⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z6918 u16 16),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,(R u102 Z1975 102),Z2795,Z3877⟩,⟨⟨Z1005,(R Z7305 u16 16),Z1005,Z1005⟩,(R u109 (R u107 Z2140 107) 109),(R Z2996 u90 90),(R (R Z4984 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4989 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1016,(R Z7315 u16 16),Z1016,Z1016⟩,Z2177,(R Z3021 u27 27)⟩,⟨⟨(R u65 Z225 65),(R (R (R (R Z5589 u26 26) u27 27) u90 90) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1214 22),(R (R Z7577 u64 64) u128 128),(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R u109 Z2324 109),Z3328⟩,⟨⟨Z402,Z5984,Z402,Z402⟩,Z1625,(R u49 Z2576 49),Z3654⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6925 u16 16),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u102 Z1984 102),(R u87 Z2817 87),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5199,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1034,Z1034⟩,(R u107 Z2226 107),(R Z3100 u128 128)⟩,⟨⟨Z309,(R (R Z5623 u26 26) u90 90),Z309,Z309⟩,⟨(R Z1253 u86 86),(R Z7656 u30 30),(R Z1253 u86 86),(R Z1253 u86 86)⟩,(R u109 (R u102 Z2363 102) 109),Z3399⟩,⟨⟨(R u14 Z477 14),Z6476,(R u14 Z477 14),(R u14 Z477 14)⟩,(R Z1674 u128 128),Z2651,Z3758⟩,⟨⟨Z775,(R (R Z6981 u64 64) u128 128),Z775,Z775⟩,Z2020,Z2853,Z4789⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5275,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1108 22),Z7399,(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u43 Z2248 43),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z353,(R (R Z5649 u26 26) u90 90),Z353,Z353⟩,⟨(R u93 Z1494 93),Z7683,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2482 u128 128),Z3464⟩,⟨⟨(R u107 Z547 107),(R Z6769 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u43 Z1789 43),Z2679,Z3800⟩,⟨⟨(R Z829 u78 78),(R Z7173 u16 16),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2066,(R Z2890 u128 128),(R (R Z4843 u27 27) u91 91)⟩⟩,⟨⟨⟨Z178,(R (R Z5361 u27 27) u91 91),Z178,Z178⟩,⟨(R u87 Z1187 87),(R Z7457 u30 30),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2300 45),(R Z3210 u128 128)⟩,⟨⟨Z381,(R (R Z5701 u27 27) u91 91),Z381,Z381⟩,⟨(R u93 Z1549 93),Z7828,(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u49 Z2526 49),Z3553⟩,⟨⟨Z606,Z6824,Z606,Z606⟩,Z1885,(R Z2755 u38 38),Z3859⟩,⟨⟨Z994,(R (R (R Z7264 u30 30) u64 64) u128 128),Z994,Z994⟩,(R u102 Z2088 102),(R Z2972 u26 26),(R (R Z4925 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4996 u27 27) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,(R Z7322 u16 16),Z1021,Z1021⟩,Z2203,(R u107 Z3037 107)⟩,⟨⟨Z247,(R (R (R (R Z5594 u26 26) u27 27) u90 90) u91 91),Z247,Z247⟩,⟨Z1219,(R Z7603 u30 30),Z1219,Z1219⟩,(R u109 Z2328 109),Z3352⟩,⟨⟨Z406,(R (R Z6230 u64 64) u128 128),Z406,Z406⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2602 113),Z3683⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R u102 Z1988 102),(R u87 Z2828 87),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5240 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1041,(R Z7358 u16 16),Z1041,Z1041⟩,(R u107 Z2230 107),(R Z3104 u128 128)⟩,⟨⟨(R Z325 u23 23),(R (R Z5636 u26 26) u90 90),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1430,Z7671,Z1430,Z1430⟩,(R u45 (R u43 Z2395 43) 45),Z3436⟩,⟨⟨(R Z507 u78 78),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1731,Z2659,Z3762⟩,⟨⟨Z810,(R Z7004 u30 30),Z810,Z810⟩,Z2043,(R Z2862 u64 64),(R (R (R (R Z4826 u26 26) u27 27) u90 90) u91 91)⟩⟩,⟨⟨⟨Z146,Z5310,Z146,Z146⟩,⟨(R (R u22 Z1121 22) u30 30),Z7411,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,(R u43 Z2252 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z359,(R (R Z5665 u27 27) u91 91),Z359,Z359⟩,⟨(R u93 Z1499 93),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2490 49),Z3491⟩,⟨⟨Z579,(R Z6777 u16 16),Z579,Z579⟩,Z1837,(R u49 Z2688 49),Z3823⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z7178 u16 16),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,(R Z2072 u38 38),(R u113 Z2921 113),(R (R Z4848 u27 27) u91 91)⟩⟩,⟨⟨⟨Z186,Z5378,Z186,Z186⟩,⟨(R u87 Z1191 87),(R (R Z7482 u64 64) u128 128),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 Z2308 45),(R Z3235 u64 64)⟩,⟨⟨Z387,Z5770,Z387,Z387⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),Z7835,(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,(R u49 Z2530 49),Z3613⟩,⟨⟨Z612,(R (R (R Z6855 u30 30) u64 64) u128 128),Z612,Z612⟩,Z1889,(R u102 Z2772 102),Z3864⟩,⟨⟨Z998,(R Z7293 u16 16),Z998,Z998⟩,Z2092,Z2983,(R (R Z4939 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5026,Z35,Z35⟩,⟨Z1026,(R Z7328 u16 16),Z1026,Z1026⟩,(R u43 Z2212 43),(R Z3073 u64 64)⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R Z5611 u26 26) u90 90),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u87 Z1233 87),(R (R Z7626 u64 64) u128 128),(R u87 Z1233 87),(R u87 Z1233 87)⟩,(R u45 Z2335 45),Z3382⟩,⟨⟨(R u65 Z440 65),(R Z6314 u30 30),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1656,(R u113 Z2614 113),Z3708⟩,⟨⟨Z724,Z6942,Z724,Z724⟩,(R u102 Z1992 102),Z2840,Z4742⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5246 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z7379 u16 16),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R u107 Z2238 107),(R u45 Z3117 45)⟩,⟨⟨(R u87 Z332 87),(R (R Z5640 u26 26) u90 90),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1456,Z7675,Z1456,Z1456⟩,(R u109 (R u107 Z2421 107) 109),Z3452⟩,⟨⟨Z512,(R Z6715 u16 16),Z512,Z512⟩,(R (R Z1756 u33 33) u38 38),Z2669,Z3767⟩,⟨⟨Z820,(R (R Z7026 u64 64) u128 128),Z820,Z820⟩,Z2048,Z2867,(R (R Z4833 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z5346 u26 26) u90 90),Z161,Z161⟩,⟨(R u87 Z1178 87),Z7424,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u107 Z2272 107),Z3189⟩,⟨⟨Z366,(R (R Z5678 u27 27) u91 91),Z366,Z366⟩,⟨(R u93 Z1506 93),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2506 113),Z3505⟩,⟨⟨(R Z590 u16 16),(R Z6784 u30 30),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1850,(R u113 Z2713 113),Z3829⟩,⟨⟨(R (R Z960 u17 17) u27 27),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,(R u102 Z2079 102),Z2947,Z4864⟩⟩,⟨⟨⟨Z190,Z5387,Z190,Z190⟩,⟨(R u87 Z1195 87),Z7507,(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u45 Z2312 45),(R Z3260 u128 128)⟩,⟨⟨Z392,Z5812,Z392,Z392⟩,⟨(R u93 Z1602 93),Z7843,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2551 113),Z3618⟩,⟨⟨Z616,(R Z6901 u16 16),Z616,Z616⟩,(R u109 (R u102 Z1925 102) 109),Z2787,Z3874⟩,⟨⟨Z1002,(R Z7302 u16 16),Z1002,Z1002⟩,Z2100,Z2993,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5049,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R Z7337 u16 16),Z1030,Z1030⟩,(R u43 Z2222 43),(R Z3078 u64 64)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5619 u26 26) u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1237 87),(R (R Z7651 u64 64) u128 128),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u109 (R u102 Z2357 102) 109),Z3392⟩,⟨⟨(R u14 Z460 14),Z6356,(R u14 Z460 14),(R u14 Z460 14)⟩,Z1663,Z2646,Z3716⟩,⟨⟨(R Z749 u16 16),Z6967,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1996,Z2846,Z4750⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5253 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1101 22),(R Z7390 u16 16),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u43 Z2243 43),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u87 Z340 87),(R (R Z5645 u26 26) u90 90),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1461 u90 90) u91 91),Z7679,(R (R Z1461 u90 90) u91 91),(R (R Z1461 u90 90) u91 91)⟩,(R (R Z2458 u16 16) u64 64),Z3458⟩,⟨⟨(R u43 Z525 43),(R Z6764 u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u102 Z1775 102),Z2675,Z3793⟩,⟨⟨(R Z824 u78 78),(R Z7053 u16 16),(R Z824 u78 78),(R Z824 u78 78)⟩,Z2056,Z2879,(R (R Z4837 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z5357 u27 27) u91 91),Z166,Z166⟩,⟨(R u87 Z1183 87),(R (R Z7433 u64 64) u128 128),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u107 Z2276 107),(R Z3206 u128 128)⟩,⟨⟨(R Z377 u16 16),(R (R Z5692 u27 27) u91 91),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1515 93),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u113 Z2515 113),Z3531⟩,⟨⟨Z597,Z6801,Z597,Z597⟩,Z1859,Z2731,Z3847⟩,⟨⟨Z990,(R Z7229 u30 30),Z990,Z990⟩,Z2084,Z2960,Z4873⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5408,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1200 87),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u109 Z2319 109),Z3317⟩,⟨⟨Z396,Z5866,Z396,Z396⟩,(R u93 (R u87 Z1612 87) 93),(R u113 Z2555 113),Z3633⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z6919 u16 16),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,(R u102 Z1979 102),Z2801,Z3878⟩,⟨⟨Z1006,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1006,Z1006⟩,(R u109 (R u107 Z2141 107) 109),(R Z2997 u90 90),(R (R Z4985 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4990 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R Z7316 u16 16),Z1017,Z1017⟩,Z2178,(R u107 Z3028 107)⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5591 u26 26) u27 27) u90 90) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1215 22),(R (R Z7596 u64 64) u128 128),(R u22 Z1215 22),(R u22 Z1215 22)⟩,(R u109 Z2325 109),Z3337⟩,⟨⟨Z403,(R Z6066 u30 30),Z403,Z403⟩,Z1630,(R u49 Z2579 49),Z3656⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6927 u16 16),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u102 Z1985 102),(R u87 Z2820 87),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1036,(R Z7348 u16 16),Z1036,Z1036⟩,(R u107 Z2227 107),(R Z3101 u128 128)⟩,⟨⟨Z315,(R (R Z5624 u26 26) u90 90),Z315,Z315⟩,⟨(R (R (R Z1279 u17 17) u26 26) u29 29),(R Z7658 u30 30),(R (R (R Z1279 u17 17) u26 26) u29 29),(R (R (R Z1279 u17 17) u26 26) u29 29)⟩,(R u45 (R u43 Z2383 43) 45),Z3432⟩,⟨⟨Z489,(R (R Z6490 u64 64) u128 128),Z489,Z489⟩,(R Z1675 u128 128),Z2652,Z3759⟩,⟨⟨Z776,(R (R Z7000 u64 64) u128 128),Z776,Z776⟩,Z2021,Z2856,Z4795⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5278,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1111 22),Z7401,(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u43 Z2249 43),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z354,(R (R Z5650 u26 26) u90 90),Z354,Z354⟩,⟨(R u93 Z1495 93),(R (R Z7684 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2483,Z3465⟩,⟨⟨(R u107 Z551 107),(R Z6773 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1815 107),Z2680,Z3811⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R Z7174 u16 16),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z2067,(R Z2891 u128 128),(R (R Z4844 u27 27) u91 91)⟩⟩,⟨⟨⟨Z179,(R (R Z5362 u27 27) u91 91),Z179,Z179⟩,⟨(R u87 Z1188 87),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 Z2301 45),Z3211⟩,⟨⟨Z382,(R (R Z5707 u27 27) u91 91),Z382,Z382⟩,⟨(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R Z7831 u64 64) u128 128),(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R (R Z1571 u78 78) u86 86) u90 90)⟩,(R u49 Z2527 49),Z3609⟩,⟨⟨Z608,(R (R Z6828 u64 64) u128 128),Z608,Z608⟩,Z1886,Z2762,Z3860⟩,⟨⟨Z995,Z7283,Z995,Z995⟩,(R u102 Z2089 102),Z2973,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4997 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,(R (R Z7323 u16 16) u30 30),Z1022,Z1022⟩,Z2204,(R u107 Z3042 107)⟩,⟨⟨(R u14 Z249 14),(R (R (R (R Z5595 u26 26) u27 27) u90 90) u91 91),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1221,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1221,Z1221⟩,(R u45 Z2330 45),Z3353⟩,⟨⟨(R u1 Z414 1),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1652,(R u113 Z2603 113),Z3684⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z6933,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,(R u102 Z1989 102),(R u87 Z2831 87),Z4734⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5243 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R Z7360 u16 16),Z1042,Z1042⟩,(R u107 Z2233 107),Z3105⟩,⟨⟨Z328,(R (R Z5637 u26 26) u90 90),Z328,Z328⟩,⟨Z1431,(R (R Z7672 u64 64) u128 128),Z1431,Z1431⟩,(R u109 (R u107 Z2409 107) 109),Z3437⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z6650 u64 64) u128 128),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R (R Z1752 u33 33) u38 38),Z2662,Z3763⟩,⟨⟨Z811,(R Z7005 u30 30),Z811,Z811⟩,Z2044,(R Z2864 u64 64),(R (R Z4828 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R (R (R Z5340 u26 26) u27 27) u90 90) u91 91),Z158,Z158⟩,⟨(R u87 Z1175 87),(R Z7414 u30 30),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u107 Z2269 107),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z360,(R (R Z5671 u27 27) u91 91),Z360,Z360⟩,⟨(R u93 Z1500 93),(R (R Z7762 u64 64) u128 128),(R u93 Z1500 93),(R u93 Z1500 93)⟩,(R u49 Z2491 49),Z3496⟩,⟨⟨(R Z586 u16 16),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1841,(R u49 Z2694 49),Z3825⟩,⟨⟨(R (R (R Z934 u81 81) u86 86) u90 90),(R Z7183 u16 16),(R (R (R Z934 u81 81) u86 86) u90 90),(R (R (R Z934 u81 81) u86 86) u90 90)⟩,(R u102 Z2076 102),(R u113 Z2928 113),Z4859⟩⟩,⟨⟨⟨Z187,Z5380,Z187,Z187⟩,⟨(R u87 Z1192 87),(R (R Z7485 u64 64) u128 128),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u45 Z2309 45),(R Z3236 u64 64)⟩,⟨⟨Z388,Z5779,Z388,Z388⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R Z7836 u64 64) u128 128),(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,(R u49 Z2532 49),Z3614⟩,⟨⟨Z613,(R (R Z6873 u64 64) u128 128),Z613,Z613⟩,Z1890,(R u102 Z2774 102),Z3866⟩,⟨⟨Z999,(R Z7294 u16 16),Z999,Z999⟩,Z2093,Z2984,(R (R Z4940 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5042,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R Z7330 u16 16),Z1027,Z1027⟩,(R u43 Z2213 43),(R Z3074 u64 64)⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R (R Z5612 u26 26) u90 90),(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨(R u87 Z1234 87),(R (R Z7631 u64 64) u128 128),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u45 (R u14 Z2336 14) 45),Z3384⟩,⟨⟨(R u65 Z449 65),Z6332,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1657,(R u113 Z2617 113),Z3710⟩,⟨⟨(R Z746 u16 16),(R (R Z6945 u64 64) u128 128),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u102 Z1993 102),Z2841,Z4744⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5249 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1096 22),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u107 Z2239 107),(R u109 Z3134 109)⟩,⟨⟨Z333,(R (R Z5642 u26 26) u90 90),Z333,Z333⟩,⟨Z1457,Z7676,Z1457,Z1457⟩,Z2435,Z3454⟩,⟨⟨(R u43 Z516 43),(R Z6722 u30 30),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u102 Z1768 102),Z2672,Z3771⟩,⟨⟨Z821,(R (R Z7030 u64 64) u128 128),Z821,Z821⟩,Z2049,Z2869,(R (R Z4834 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z5347 u26 26) u90 90),Z162,Z162⟩,⟨(R u87 Z1180 87),(R Z7425 u30 30),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u107 Z2273 107),Z3193⟩,⟨⟨Z369,(R (R Z5679 u27 27) u91 91),Z369,Z369⟩,⟨(R u93 Z1507 93),(R Z7787 u30 30),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2507 113),Z3506⟩,⟨⟨(R Z591 u16 16),Z6788,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1853,(R u113 Z2714 113),Z3830⟩,⟨⟨(R u87 Z969 87),(R (R Z7201 u64 64) u128 128),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2080,Z2952,Z4865⟩⟩,⟨⟨⟨Z192,Z5388,Z192,Z192⟩,⟨(R u87 Z1197 87),(R (R Z7511 u64 64) u128 128),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u109 Z2315 109),(R Z3261 u128 128)⟩,⟨⟨Z393,Z5814,Z393,Z393⟩,⟨(R u87 Z1606 87),Z7844,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2552 113),Z3619⟩,⟨⟨Z617,(R (R Z6916 u64 64) u128 128),Z617,Z617⟩,(R u102 Z1972 102),Z2789,Z3875⟩,⟨⟨Z1003,(R Z7303 u16 16),Z1003,Z1003⟩,(R u45 (R u43 Z2103 43) 45),(R Z2994 u90 90),(R (R (R (R Z4979 u26 26) u27 27) u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5050,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R Z7338 u16 16),Z1031,Z1031⟩,(R u43 Z2223 43),Z3087⟩,⟨⟨Z300,(R (R Z5620 u26 26) u90 90),Z300,Z300⟩,⟨Z1244,(R Z7653 u30 30),Z1244,Z1244⟩,(R u109 Z2358 109),Z3393⟩,⟨⟨(R u14 Z466 14),Z6384,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1665,Z2647,Z3719⟩,⟨⟨Z755,(R (R Z6970 u64 64) u128 128),Z755,Z755⟩,Z2006,Z2847,(R (R Z4771 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5255 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1102 22),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u43 Z2245 43),(R u109 Z3143 109)⟩,⟨⟨(R u87 Z343 87),(R (R Z5646 u26 26) u90 90),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1462 u90 90) u91 91),Z7680,(R (R Z1462 u90 90) u91 91),(R (R Z1462 u90 90) u91 91)⟩,(R (R Z2459 u16 16) u64 64),Z3460⟩,⟨⟨(R u43 Z530 43),(R Z6765 u16 16),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u102 Z1776 102),Z2676,Z3794⟩,⟨⟨(R Z825 u78 78),(R Z7055 u16 16),(R Z825 u78 78),(R Z825 u78 78)⟩,Z2057,Z2885,(R (R Z4839 u27 27) u91 91)⟩⟩,⟨⟨⟨Z167,(R (R Z5358 u27 27) u91 91),Z167,Z167⟩,⟨(R u87 Z1184 87),Z7448,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2277 107),(R Z3207 u128 128)⟩,⟨⟨(R Z378 u16 16),(R (R Z5696 u27 27) u91 91),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1516 93),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3545⟩,⟨⟨Z602,(R (R Z6805 u64 64) u128 128),Z602,Z602⟩,Z1862,Z2734,Z3854⟩,⟨⟨Z991,Z7234,Z991,Z991⟩,Z2085,Z2963,Z4895⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5413,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1201,(R (R Z7566 u64 64) u128 128),Z1201,Z1201⟩,(R u109 Z2320 109),Z3319⟩,⟨⟨Z397,Z5869,Z397,Z397⟩,(R u93 (R u87 Z1613 87) 93),(R u113 Z2556 113),Z3637⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z6920 u16 16),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,(R u102 Z1981 102),Z2804,Z3879⟩,⟨⟨Z1007,(R Z7307 u16 16),Z1007,Z1007⟩,Z2155,(R Z2998 u90 90),(R (R Z4986 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4993 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R Z7318 u16 16),Z1018,Z1018⟩,Z2197,(R u107 Z3031 107)⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5592 u26 26) u27 27) u90 90) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1216 22),(R Z7598 u30 30),(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R u109 Z2326 109),Z3339⟩,⟨⟨Z404,(R (R Z6098 u64 64) u128 128),Z404,Z404⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u49 Z2586 49),Z3658⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6928 u16 16),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u102 Z1986 102),(R u87 Z2822 87),Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5235 u26 26) u27 27) u90 90) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,(R Z7349 u16 16),Z1038,Z1038⟩,(R u107 Z2228 107),Z3102⟩,⟨⟨Z318,(R (R Z5633 u26 26) u90 90),Z318,Z318⟩,⟨(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R (R Z1304 u81 81) u90 90) u91 91),(R (R (R Z1304 u81 81) u90 90) u91 91)⟩,(R u45 (R u43 Z2393 43) 45),Z3433⟩,⟨⟨Z500,(R (R Z6492 u64 64) u128 128),Z500,Z500⟩,(R Z1676 u128 128),Z2653,Z3760⟩,⟨⟨Z808,(R Z7002 u30 30),Z808,Z808⟩,Z2022,Z2859,Z4796⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5295,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1114 22),Z7406,(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u43 Z2250 43),Z3158⟩,⟨⟨Z356,(R (R Z5651 u26 26) u90 90),Z356,Z356⟩,⟨(R u93 Z1496 93),(R (R Z7687 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2484 u128 128),Z3467⟩,⟨⟨(R u107 Z556 107),(R Z6774 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u107 Z1819 107),(R u49 Z2682 49),Z3818⟩,⟨⟨(R (R (R Z930 u81 81) u86 86) u90 90),(R Z7175 u16 16),(R (R (R Z930 u81 81) u86 86) u90 90),(R (R (R Z930 u81 81) u86 86) u90 90)⟩,Z2068,(R Z2892 u128 128),(R (R Z4846 u27 27) u91 91)⟩⟩,⟨⟨⟨Z184,Z5375,Z184,Z184⟩,⟨(R u87 Z1189 87),(R (R Z7473 u64 64) u128 128),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 Z2306 45),(R Z3232 u64 64)⟩,⟨⟨Z383,Z5756,Z383,Z383⟩,⟨Z1572,Z7833,Z1572,Z1572⟩,(R u49 Z2528 49),Z3611⟩,⟨⟨Z609,(R (R Z6847 u64 64) u128 128),Z609,Z609⟩,Z1887,(R u102 Z2763 102),Z3861⟩,⟨⟨Z996,(R (R Z7286 u64 64) u128 128),Z996,Z996⟩,(R u102 Z2090 102),Z2975,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5000 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1024,(R Z7325 u16 16),Z1024,Z1024⟩,Z2205,Z3052⟩,⟨⟨(R u22 (R u14 Z255 14) 22),(R (R (R (R Z5596 u26 26) u27 27) u90 90) u91 91),(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨(R Z1226 u23 23),(R (R Z7617 u64 64) u128 128),(R Z1226 u23 23),(R Z1226 u23 23)⟩,(R u45 Z2332 45),Z3357⟩,⟨⟨(R u65 Z434 65),Z6296,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1653,(R u113 Z2604 113),Z3686⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z6934,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,(R u102 Z1990 102),(R u87 Z2833 87),(R (R Z4738 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5244 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,(R u107 Z2234 107),(R u45 Z3108 45)⟩,⟨⟨(R u87 Z329 87),(R (R Z5638 u26 26) u90 90),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1432,Z7673,Z1432,Z1432⟩,(R u109 (R u107 Z2419 107) 109),Z3439⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z6670 u64 64) u128 128),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,(R (R Z1754 u33 33) u38 38),Z2663,Z3764⟩,⟨⟨Z812,(R (R (R Z7008 u30 30) u64 64) u128 128),Z812,Z812⟩,Z2046,(R Z2865 u64 64),(R (R Z4829 u26 26) u90 90)⟩⟩,⟨⟨⟨Z159,(R (R Z5343 u26 26) u90 90),Z159,Z159⟩,⟨(R u87 Z1176 87),Z7419,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u107 Z2270 107),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z363,(R (R Z5673 u27 27) u91 91),Z363,Z363⟩,⟨(R u93 Z1501 93),(R Z7778 u30 30),(R u93 Z1501 93),(R u93 Z1501 93)⟩,(R u49 Z2496 49),Z3498⟩,⟨⟨(R Z587 u16 16),Z6779,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1847,(R u113 Z2708 113),Z3826⟩,⟨⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R Z7184 u16 16),(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,(R u102 Z2077 102),Z2942,Z4861⟩⟩,⟨⟨⟨Z188,Z5385,Z188,Z188⟩,⟨(R u87 Z1193 87),(R (R Z7488 u64 64) u128 128),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u45 Z2310 45),Z3237⟩,⟨⟨Z390,Z5784,Z390,Z390⟩,⟨(R u93 (R u87 Z1600 87) 93),Z7837,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,(R u113 Z2549 113),Z3615⟩,⟨⟨Z614,(R (R Z6877 u64 64) u128 128),Z614,Z614⟩,(R u109 (R u102 Z1918 102) 109),(R u102 Z2777 102),Z3868⟩,⟨⟨Z1000,(R Z7295 u16 16),Z1000,Z1000⟩,Z2094,Z2986,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5044,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1028,Z1028⟩,(R u43 Z2214 43),(R Z3075 u64 64)⟩,⟨⟨(R u102 Z277 102),(R (R Z5616 u26 26) u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u87 Z1235 87),(R (R Z7632 u64 64) u128 128),(R u87 Z1235 87),(R u87 Z1235 87)⟩,(R u45 (R u14 Z2339 14) 45),Z3388⟩,⟨⟨Z455,(R (R Z6346 u64 64) u128 128),Z455,Z455⟩,Z1659,Z2628,Z3713⟩,⟨⟨(R Z747 u16 16),Z6959,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u102 Z1994 102),Z2843,Z4747⟩⟩,⟨⟨⟨Z87,(R (R Z5251 u27 27) u91 91),Z87,Z87⟩,⟨(R u22 Z1098 22),(R Z7383 u16 16),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u107 Z2240 107),(R u109 Z3137 109)⟩,⟨⟨(R u87 Z334 87),(R (R Z5643 u26 26) u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1458,(R (R Z7677 u64 64) u128 128),Z1458,Z1458⟩,(R Z2456 u64 64),Z3455⟩,⟨⟨(R u43 Z519 43),(R Z6732 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1772,Z2673,Z3773⟩,⟨⟨Z822,(R (R Z7033 u64 64) u128 128),Z822,Z822⟩,Z2054,Z2873,(R (R Z4835 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z5348 u26 26) u90 90),Z164,Z164⟩,⟨(R u87 Z1181 87),Z7429,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u107 Z2274 107),Z3202⟩,⟨⟨Z372,(R (R Z5687 u27 27) u91 91),Z372,Z372⟩,⟨(R u93 Z1513 93),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R u113 Z2508 113),Z3517⟩,⟨⟨Z592,(R (R Z6792 u64 64) u128 128),Z592,Z592⟩,Z1856,(R u113 Z2720 113),Z3831⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R Z7218 u30 30),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z2082,Z2957,Z4866⟩⟩,⟨⟨⟨Z193,Z5398,Z193,Z193⟩,⟨(R u87 Z1198 87),Z7526,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u109 Z2316 109),(R Z3262 u128 128)⟩,⟨⟨Z394,Z5850,Z394,Z394⟩,⟨(R u87 Z1607 87),(R (R Z7848 u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2553 113),Z3620⟩,⟨⟨Z618,(R Z6917 u16 16),Z618,Z618⟩,(R u102 Z1973 102),Z2792,Z3876⟩,⟨⟨Z1004,(R Z7304 u16 16),Z1004,Z1004⟩,(R u109 (R u107 Z2129 107) 109),(R Z2995 u90 90),(R (R Z4982 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5195 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z7339 u16 16),Z1032,Z1032⟩,(R u43 Z2224 43),Z3098⟩,⟨⟨Z302,(R (R Z5621 u26 26) u90 90),Z302,Z302⟩,⟨Z1246,(R Z7654 u30 30),Z1246,Z1246⟩,(R u109 (R u102 Z2360 102) 109),Z3395⟩,⟨⟨(R u14 Z470 14),(R (R Z6448 u64 64) u128 128),(R u14 Z470 14),(R u14 Z470 14)⟩,Z1668,Z2648,Z3733⟩,⟨⟨Z773,(R Z6973 u30 30),Z773,Z773⟩,Z2017,Z2850,(R (R Z4772 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5256 u27 27) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1105 22),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u43 Z2246 43),(R u109 Z3145 109)⟩,⟨⟨(R u87 Z345 87),(R (R Z5647 u26 26) u90 90),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1463 u90 90) u91 91),(R (R Z7681 u64 64) u128 128),(R (R Z1463 u90 90) u91 91),(R (R Z1463 u90 90) u91 91)⟩,(R (R Z2460 u16 16) u64 64),Z3462⟩,⟨⟨(R u107 Z542 107),(R Z6766 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1781 u97 97),Z2677,Z3795⟩,⟨⟨(R Z826 u78 78),(R Z7056 u16 16),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2058,(R Z2887 u128 128),(R (R Z4840 u27 27) u91 91)⟩⟩,⟨⟨⟨Z172,(R (R Z5359 u27 27) u91 91),Z172,Z172⟩,⟨(R u87 Z1185 87),(R (R Z7452 u64 64) u128 128),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2278 107),(R Z3208 u128 128)⟩,⟨⟨(R Z379 u16 16),(R (R Z5697 u27 27) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1517 93),Z7823,(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u49 Z2523 49),Z3547⟩,⟨⟨Z603,(R Z6809 u30 30),Z603,Z603⟩,Z1863,(R u22 Z2749 22),Z3855⟩,⟨⟨Z992,(R (R Z7237 u64 64) u128 128),Z992,Z992⟩,(R u102 Z2086 102),(R Z2968 u26 26),Z4900⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5415,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1212 22),(R Z7569 u30 30),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u109 Z2321 109),Z3325⟩,⟨⟨Z399,Z5972,Z399,Z399⟩,(R u93 Z1614 93),(R u113 Z2557 113),Z3639⟩,⟨⟨(R u109 Z657 109),(R Z6922 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u102 Z1982 102),(R Z2809 u23 23),Z3880⟩,⟨⟨Z1008,(R Z7308 u16 16),Z1008,Z1008⟩,Z2175,Z2999,(R (R Z4987 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18386 ok18386)
