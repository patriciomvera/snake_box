import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391763) (lf 57349) (lf 57349)) (node (lf 8191210140627843104910) (lf 92369177608216) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276696404100) (lf 139653010145376) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906709733) (lf 720652915320127496) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 3547567) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 9150593950447406153752) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 7600923349557583544374) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 846773496364531724) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898505) (lf 3424633) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607889) (lf 7822284265248361283614) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 7600959383852160712768) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488242360368) (lf 129753110380600) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087250813074) (lf 7527082309176361648144) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524816023593) (lf 9298113868637915480104) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 116011094409236) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 114361021104176) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079184) (lf 138548666662936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57730333745221) (lf 105565196386356) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 846758102933078024) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3490125) (lf 9597722763) (lf 9597722763)) (node (lf 163834346430474) (lf 100066161770526) (lf 163834346430474) (lf 163834346430474)) (node (lf 114912858267791) (lf 9371954895824997842998) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144652) (lf 96766553096206) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 97316511015049) (lf 3441023) (lf 97316511015049) (lf 97316511015049)) (node (lf 29140480991253) (lf 9150512888952648220702) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200349672429731860) (lf 9298113881832055013440) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1085497268139327664) (lf 7674593222366639472676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671546515) (lf 112159850332176) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956087) (lf 112162400469046) (lf 69823350956087) (lf 69823350956087)) (node (lf 1024093) (lf 1044951123033391140) (lf 1024093) (lf 1024093)) (node (lf 1711436586065690716) (lf 1044949469739221048) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 1006706695) (lf 1006706695)) (node (lf 1324114369164148775) (lf 7527091320773662916632) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 128107132035209) (lf 7822320306140008218676) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487591464) (lf 846767998537875464) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731940491) (lf 3359067) (lf 9731940491) (lf 9731940491)) (node (lf 12685025421) (lf 7527082316872943042590) (lf 12685025421) (lf 12685025421)) (node (lf 44535523123217) (lf 131954818023496) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167116) (lf 8781397857995132813332) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7674638256168252850316) (lf 7084261372214724771856) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 1376296) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 9298113886230101524552) (lf 1630359) (lf 1630359)) (node (lf 16980418773) (lf 104464611000356) (lf 16980418773) (lf 16980418773))) (node (node (lf 88520954929289) (lf 7527172381168909221904) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356228145) (lf 2064508) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 1044957720908464176) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 130854635290686) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40133852209159) (lf 3359031) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786663433) (lf 7822284261949826400280) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 9371954894725486215220) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 114358336749576) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113809185431691) (lf 3309929) (lf 113809185431691) (lf 113809185431691)) (node (lf 62126769446929) (lf 9150404802561591132190) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595533) (lf 123159530176596) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262788374734) (lf 855787293226024980) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3556974613) (lf 9371702673355143708688) (lf 3556974613) (lf 3556974613)) (node (lf 31339772813353) (lf 131952670539816) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 1004399483054063624) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 129753513033766) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279072873453092876) (lf 86871619387416) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115489988768) (lf 113263388508236) (lf 106115489988768) (lf 106115489988768)) (node (lf 942187) (lf 127557510332520) (lf 942187) (lf 942187)) (lf 3227913)))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 9297915701458217795608) (lf 106113677910169) (lf 106113677910169)) (node (lf 6912860231) (lf 138555109113976) (lf 6912860231) (lf 6912860231)) (node (lf 1941733) (lf 846753704886501384) (lf 1941733) (lf 1941733))) (node (node (lf 110512261177481) (lf 3293509) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 9372026936926361485336) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 8855337975369133785142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 1071933684510556172) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398541) (lf 3539321) (lf 44533509398541) (lf 44533509398541)) (node (lf 1378131176279400466) (lf 7527172388865490616350) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8855378520966094717072) (lf 9150485886046581620800) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107185) (lf 130854501482606) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1677910035) (lf 9297969740255699828752) (lf 1677910035) (lf 1677910035)) (node (lf 94300641436780481776877608) (lf 1474612) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 2056347) (lf 1071972719723921428) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 12617924658) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (node (lf 1315106070263562277) (lf 7084360455804573614104) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 99135164195684672269221896) (lf 123157382692916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 81372987424776) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 3457359) (lf 10403045515) (lf 10403045515)) (node (lf 11879669925) (lf 112160789856286) (lf 11879669925) (lf 11879669925)) (node (lf 8781650092566125297862) (lf 112163071557696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177963) (lf 12617629710) (lf 16175177963) (lf 16175177963))) (node (node (lf 114910844559503) (lf 5829855753602429288464) (lf 114910844559503) (lf 114910844559503)) (node (lf 103915996995749) (lf 9150539910550412492830) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 9298239982621621616704) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 792723698129174564) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 131951059927056) (lf 12282159239) (lf 12282159239)) (node (lf 1432213955031851062) (lf 131953610063926) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 14832804045) (lf 14161313828) (lf 14832804045) (lf 14832804045)) (node (lf 1711436586065690716) (lf 15972810808) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4765048839) (lf 3309867) (lf 4765048839) (lf 4765048839)) (node (lf 127005875314855) (lf 105563317338136) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044949476249747592) (lf 9298059832039456702516) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789404841) (lf 8560081958509419560968) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112709673787525) (lf 3408225) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906152589) (lf 8855247890182446678046) (lf 15906152589) (lf 15906152589)) (node (lf 53331750395977) (lf 116561923440716) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 792714902036152340) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 82814444134824463330082835) (lf 8264852992934283558928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 131952670539816) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 8855365009061525962828) (lf 5973385289) (lf 5973385289)) (node (lf 1135043461781422292) (lf 7674638259462424887334) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 84122707067016) (lf 9298059812248247402512) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028272) (lf 113262583201856) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 950373882530496562) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1148553160883421374))) (node (node (node (lf 40134926082057) (lf 3211577) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 8265042148516679974936) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 639588116658765836) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113810124955787) (lf 3244397) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369155863667154960) (lf 109961766567966) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 114912858284177) (lf 139652204838996) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946281) (lf 8781587009179482718228) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704425477) (lf 105562780467216) (lf 5704425477) (lf 5704425477)) (node (lf 35737953558553) (lf 7600923341861002149928) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 116011094310920) (lf 679963) (lf 679963)) (node (lf 16712130791) (lf 114360618450986) (lf 16712130791) (lf 16712130791))) (node (node (lf 156136825323532) (lf 7084261376612771282968) (lf 156136825323532) (lf 156136825323532)) (node (lf 46734143692805) (lf 139651667968076) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990885) (lf 1540191) (lf 1990885) (lf 1990885)) (lf 3244301)))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 105563317338136) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503843527) (lf 7379517383576880857140) (lf 15503843527) (lf 15503843527)) (node (lf 1876133) (lf 6493893499862860808200) (lf 1876133) (lf 1876133))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 92369580261406) (lf 128104984289417) (lf 128104984289417)) (node (lf 61028331806735) (lf 8265060179407863906358) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722712141) (lf 104463000387596) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10035389090457605750796) (lf 3391869) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602945179827) (lf 9298059819944828796958) (lf 133602945179827) (lf 133602945179827)) (node (lf 696403) (lf 8855355995265201438784) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 13154648132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080563219) (lf 7527091316375616405520) (lf 2080563219) (lf 2080563219)) (node (lf 94300641436780481642561560) (lf 113261777895476) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 6510321741) (lf 1004393987374891044) (lf 6510321741) (lf 6510321741)) (node (lf 8523833451) (lf 107764756545592) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 12148088997) (lf 8264952076524132401176) (lf 12148088997) (lf 12148088997)) (node (lf 99135754527527676485861384) (lf 139650057355316) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 10738532360) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3424597) (lf 13624500363) (lf 13624500363)) (node (lf 12684976293) (lf 131951999451166) (lf 12684976293) (lf 12684976293)) (node (lf 8781650092016033906830) (lf 131954281152576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823949) (lf 1062937482922655764) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 114909770817677) (lf 83572547584016) (lf 114909770817677) (lf 114909770817677)) (node (lf 103915996881045) (lf 9371954882630858309662) (lf 103915996881045) (lf 103915996881045)) (node (lf 974919) (lf 8855355999663247949896) (lf 974919) (lf 974919)) (node (lf 16980533461) (lf 96768029491236) (lf 16980533461) (lf 16980533461))) (node (node (lf 48932092846089) (lf 7379562399781945344016) (lf 48932092846089) (lf 48932092846089)) (node (lf 140200551833759) (lf 1572928) (lf 140200551833759) (lf 140200551833759)) (node (lf 794719) (lf 116011094556710) (lf 794719) (lf 794719)) (node (lf 1139548160517701820) (lf 12752224318) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13355786375) (lf 3244337) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981128999046) (lf 116558433779736) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893214411) (lf 9150503893848021368884) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 882780298319167496) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 1062946280492531852) (lf 100066161770526) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 53331750395921) (lf 138552156323916) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 96766955749396) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403111059) (lf 9371657637358869921808) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 7379508369780556333096) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 9298276018015710412876) (lf 8120967257) (lf 8120967257)) (node (lf 1135040162306883764) (lf 936839987327336486) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 253979) (lf 8855355968876922372112) (lf 253979) (lf 253979)) (node (lf 106115691421857) (lf 136352327729216) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709958095008) (lf 14161510456) (lf 123709958095008) (lf 123709958095008)) (lf 3195139))) (node (node (node (lf 79791760605869320014209028) (lf 3211583) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 9150503878454858579992) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 116560447045686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255283307) (lf 6493920523659648335884) (lf 8255283307) (lf 8255283307))) (node (node (lf 927828394321764490) (lf 3285391) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879653521) (lf 123155906297886) (lf 11879653521) (lf 11879653521)) (node (lf 123709085556937) (lf 139653010145376) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 11007164452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 131951059927056) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524279136281) (lf 7527172394363048755240) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608356753915930) (lf 950357387439915022) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 936845484885475376) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399822) (lf 7822131139562495524888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111747322053) (lf 139651802185806) (lf 117111747322053) (lf 117111747322053)) (node (lf 133056612319460) (lf 1071972722945146948) (lf 133056612319460) (lf 133056612319460)) (lf 3211535)))) (node (node (node (node (lf 1409359877) (lf 3473693) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 116558433779736) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259987013) (lf 8855256909476329340980) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 6124985639985762959368) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3375437) (lf 1138699) (lf 1138699)) (node (lf 1044931881915957384) (lf 8855193846986918133790) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100949364644900102929432590) (lf 9298086854736732602422) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 10738581518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520417992845) (lf 3539325) (lf 88520417992845) (lf 88520417992845)) (node (lf 133053122240658) (lf 9150503881753393463326) (lf 133053122240658) (lf 133053122240658)) (node (lf 1728659) (lf 8855365002464456196160) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 15973220462) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893331) (lf 9297978747454954586128) (lf 10268893331) (lf 10268893331)) (node (lf 16980091061) (lf 138550545711156) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 122606552809508) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 882809985133166648) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 15369412773) (lf 9371756720948718764056) (lf 15369412773) (lf 15369412773)) (node (lf 128106595147913) (lf 8855301945472603127860) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 846766899026231304) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1140957189) (lf 3359063) (lf 1140957189) (lf 1140957189)) (node (lf 15906201741) (lf 6715425577628246376478) (lf 15906201741) (lf 15906201741)) (node (lf 62127843434573) (lf 112163608428616) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177933) (lf 90169885884436) (lf 16175177933) (lf 16175177933))) (node (node (lf 114910844559497) (lf 86871082516496) (lf 114910844559497) (lf 114910844559497)) (node (lf 846776247694688404) (lf 9372062969021915398174) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728711) (lf 8855365006862502707272) (lf 1728711) (lf 1728711)) (node (lf 16980582581) (lf 1044925280483213348) (lf 16980582581) (lf 16980582581))) (node (node (lf 10330573028832560988168) (lf 8855301925681393827856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 139650863194270) (lf 1736788) (lf 139650863194270) (lf 139650863194270)) (node (lf 1843423) (lf 14161362986) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 15839232108) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 138548666662936) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 9150512901047276126260) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803273) (lf 936852085713534984) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43432789794827) (lf 3309923) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450033) (lf 7600878300367170224158) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 131955220676686) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485263) (lf 882786895388934164) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 7084306408210998558736) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 109962437656616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 9372081019704308629600) (lf 8120901657) (lf 8120901657)) (node (lf 8523817079) (lf 12617826342) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671579275) (lf 8855446040869469945872) (lf 10671579275) (lf 10671579275)) (node (lf 106115624304816) (lf 123158724870216) (lf 106115624304816) (lf 106115624304816)) (node (lf 876645) (lf 129756532932664) (lf 876645) (lf 876645)) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 3440961) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728186064937) (lf 9298086838244058185752) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306155323589) (lf 138550679928886) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 10738565132) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 139648580960286) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556881) (lf 138555109113976) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 11946688562) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136316053) (lf 6715425569931664982032) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638497305) (lf 9298077839840896450600) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056413) (lf 1071972719321268238) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 1062952877964492848) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282391) (lf 9297870665461944008728) (lf 105014166282391) (lf 105014166282391)) (node (lf 117111747289221) (lf 139652204838996) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 15570985064) (lf 7047258149) (lf 7047258149)) (lf 3440913))))) (node (node (node (node (node (lf 90117) (lf 3522835) (lf 90117) (lf 90117)) (node (lf 8191210140627843072142) (lf 7527028270378879615000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026937276964839556) (lf 136355548954736) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1908965) (lf 6124949611188743929864) (lf 1908965) (lf 1908965))) (node (node (lf 110511187370117) (lf 3178821) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 9298167903037351002136) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132676) (lf 9150449851752004452406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 96766418878476) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 3449251) (lf 44533509398543) (lf 44533509398543)) (node (lf 1080969475564830864) (lf 8855301933377975222302) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 132506252353681) (lf 7822320312737077985344) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 1310776) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 954862087049461892) (lf 7600869285471334072336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524816023577) (lf 9371900844932887904296) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728667) (lf 950367283447365652) (lf 1728667) (lf 1728667)) (node (lf 1693419987324829752) (lf 127555160834096) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453030032) (lf 139648178307096) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259970569) (lf 109963242962996) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 7231790284410349322248) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3359055) (lf 10403029131) (lf 10403029131)) (node (lf 163834346430474) (lf 1294366) (lf 163834346430474) (lf 163834346430474)) (node (lf 131405666967695) (lf 9372026953419035902006) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314358860) (lf 1071934784022183950) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 114908697059465) (lf 3473791) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638464533) (lf 9298086841542593069086) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200348022960848916) (lf 9371900858127027437632) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023667) (lf 8560036937906308562980) (lf 2023667) (lf 2023667))) (node (node (lf 12282159251) (lf 113259361976336) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956063) (lf 113261912113206) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 1044957720103157796) (lf 15101305045) (lf 15101305045)) (node (lf 208915598884972) (lf 13959299128) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 2617319431) (lf 3195179) (lf 2617319431) (lf 2617319431)) (node (lf 1324114368224616454) (lf 8264961083723387158552) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1044949476249747652) (lf 8265042163909842763828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751488355205353373736) (lf 8560036922513145774088) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112709673787531) (lf 3391835) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906349233) (lf 7600869293167915466782) (lf 15906349233) (lf 15906349233)) (node (lf 62128917192783) (lf 136352864600136) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 765693304271880212) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252850312) (lf 7379409277394614468624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 34638441930775) (lf 105564391079976) (lf 34638441930775) (lf 34638441930775)) (node (lf 2023575) (lf 9371900862525073948744) (lf 2023575) (lf 2023575)) (node (lf 16980418741) (lf 114360215797796) (lf 16980418741) (lf 16980418741))) (node (node (lf 88520954912905) (lf 7600959357463881646096) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 2080894) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 14161412144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443678942) (lf 114362363281476) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 22541666230281) (lf 3424567) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128487) (lf 8855301930079440338968) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 9298239976024551850036) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063144) (lf 130851011411976) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 87420906365063) (lf 3342697) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369129474381381648) (lf 9297978755151535980574) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 114912858316945) (lf 131955623329876) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144046262788341966) (lf 936852086518841364) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5704458261) (lf 98965710602256) (lf 5704458261) (lf 5704458261)) (node (lf 31339772813337) (lf 138549740404776) (lf 31339772813337) (lf 31339772813337)) (node (lf 778267) (lf 74772361183240) (lf 778267) (lf 778267)) (node (lf 7986798647) (lf 11408965674) (lf 7986798647) (lf 7986798647))) (node (node (lf 156136825372692) (lf 6641539518842936737816) (lf 156136825372692) (lf 156136825372692)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 1594336947366314084) (lf 130856045215854) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 98966247473176) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893181639) (lf 139654889193596) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 76974940848136) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261243017) (lf 3342661) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 92369580261406) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854107422429315212) (lf 9298059833138968330294) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 9395699724) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398537) (lf 3187075) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920813158069854226) (lf 7600959365160463040542) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8855446076609906966672) (lf 9298059838636526469184) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074449) (lf 1540256) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080579607) (lf 100065222246416) (lf 2080579607) (lf 2080579607)) (node (lf 94300641436780481776877592) (lf 105565196386356) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 9224371956932425629850) (lf 14161182740) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615731) (lf 104465550524466) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069458231300) (lf 7379508360984463310872) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 99135754491495030974873608) (lf 131953475846196) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911015) (lf 792721504474628104) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3539279) (lf 11476787339) (lf 11476787339)) (node (lf 12685025451) (lf 113260301500446) (lf 12685025451) (lf 12685025451)) (node (lf 8191291231262545068174) (lf 113262583201856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484331) (lf 104463134605326) (lf 16980484331) (lf 16980484331))) (node (node (lf 97316510998665) (lf 6198790635077291409424) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058227) (lf 9298113863140357341214) (lf 12685058227) (lf 12685058227)) (node (lf 974937) (lf 9372062987713613070400) (lf 974937) (lf 974937)) (node (lf 16980582643) (lf 846773497975144484) (lf 16980582643) (lf 16980582643))) (node (node (lf 6715326495144419672198) (lf 136349106503696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691372703) (lf 136351656640566) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353237) (lf 1004399485067329574) (lf 16980353237) (lf 16980353237)) (node (lf 208915598770268) (lf 1044939579771912254) (lf 208915598770268) (lf 208915598770268)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 9597689991) (lf 9597689991)) (node (lf 100066833784966) (lf 109961363914776) (lf 100066833784966) (lf 100066833784966)) (node (lf 1044949476249731208) (lf 9371846808334429126708) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915977) (lf 96766150443016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758505101) (lf 3440993) (lf 13758505101) (lf 13758505101)) (node (lf 15906349197) (lf 9150395795362336374814) (lf 15906349197) (lf 15906349197)) (node (lf 62127843418185) (lf 123158993305676) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541573222) (lf 846773496901402644) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10134659219) (lf 8855148803294062952464) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 138549740404776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 9298086866831360507980) (lf 8120901717) (lf 8120901717)) (node (lf 1135043461781422260) (lf 8560081975002093977638) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 87971199107208) (lf 9371846788543219826704) (lf 87971199107208) (lf 87971199107208)) (node (lf 1441187619047669808) (lf 116561118134336) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 1044951123972915250) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9408965512754617893054))) (node (node (node (lf 79790579942186610048679940) (lf 3227961) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 9150485864056349065240) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947140) (lf 109963377180726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052578913616040) (lf 846754804666581004) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113810124955783) (lf 3309933) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124835161333628944) (lf 112160789856286) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132506252353743) (lf 131956428636256) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704687637) (lf 109960827043856) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023607) (lf 8265006128515753967656) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 950340894765252622) (lf 1007691) (lf 1007691)) (node (lf 16712130743) (lf 801737494453698608) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 11953940561512800755716) (lf 116562057658446) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925351) (lf 1827004) (lf 1925351) (lf 1925351)) (lf 3293453)))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 1204363) (lf 1204363)) (node (lf 106113677861009) (lf 109961363914776) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893165191) (lf 7527091336166825705524) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 639585917635510280) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 3457353) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 792726454291169416) (lf 7379454321087469649950) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929465414) (lf 9298077847537477845046) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68726792478797) (lf 114358605185036) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035389090457605750792) (lf 3416479) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100067639189650) (lf 9371846796239801221150) (lf 100067639189650) (lf 100067639189650)) (node (lf 679955) (lf 9298077853035035983936) (lf 679955) (lf 679955)) (node (lf 132507057856689) (lf 1071971071261786192) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691175955) (lf 7822239221555506102288) (lf 3691175955) (lf 3691175955)) (node (lf 12953559221) (lf 116560312827956) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 1004399484933111844) (lf 8389402717) (lf 8389402717)) (node (lf 17114833147) (lf 127555966140472) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 11342749829) (lf 8855247886883911794712) (lf 11342749829) (lf 11342749829)) (node (lf 110514274869385) (lf 7379562419573154644020) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243913) (lf 6125057697579801018376) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7453250302387237781643) (lf 3473749) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11476967565) (lf 136350046027806) (lf 11476967565) (lf 11476967565)) (node (lf 1712209) (lf 136352327729216) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 10738630676) (lf 16175177957) (lf 16175177957))) (node (node (lf 114910844559501) (lf 9150269686876188377104) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685058213) (lf 9150666011339979096094) (lf 12685058213) (lf 12685058213)) (node (lf 581655) (lf 9150503904843137646664) (lf 581655) (lf 581655)) (node (lf 16980533429) (lf 97867541135396) (lf 16980533429) (lf 16980533429))) (node (node (lf 10330428896601853558792) (lf 7527136352371890192400) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105565935550622) (lf 1638472) (lf 105565935550622) (lf 105565935550622)) (node (lf 778319) (lf 950367284655325222) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 13154877508) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3309873) (lf 10134610055) (lf 10134610055)) (node (lf 126456052375686) (lf 123155503644696) (lf 126456052375686) (lf 126456052375686)) (node (lf 15772262603) (lf 9298077846437966217268) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 1044909887320424456) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 17043571204107) (lf 3539297) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062952877965000844) (lf 7084369466302363254814) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62127843418129) (lf 139651667968076) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 8707664924895688933396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 92368640737296) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 8264952085320225423400) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 9372081009808703979598) (lf 6510288921) (lf 6510288921)) (node (lf 1135043460841767092) (lf 1044926379994841126) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 221203) (lf 9298077826646756917264) (lf 221203) (lf 221203)) (node (lf 106115691323553) (lf 138551351017536) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 116011630624824) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227907))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 9298077831044803428376) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114897932) (lf 123157516910646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 8781316788803793485836) (lf 7315742795) (lf 7315742795))) (node (node (lf 927828394321764486) (lf 3342703) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16174686377) (lf 131951999451166) (lf 16174686377) (lf 16174686377)) (node (lf 132505178579145) (lf 136355548954736) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856716849) (lf 11141382182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 136349106503696) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542185) (lf 7600959370658021179432) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 950367283044712462) (lf 1827037) (lf 1827037)) (node (lf 17114783927) (lf 1044931877552980016) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960982613777367054) (lf 8264852997332330070040) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125907840344261) (lf 123159530176596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 14161576004) (lf 1876069) (lf 1876069)) (lf 3293455)))) (node (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745617040) (lf 123155503644696) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729259986953) (lf 9150404814656219037748) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 6272559592575707807752) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3391821) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881915941000) (lf 9297915704756752678942) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644899552838074382) (lf 9371873831031705026614) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792429645) (lf 6494001589552452780046) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 9150512907644345892928) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 6494001601647080685604) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671562903) (lf 9371765723749927010320) (lf 10671562903) (lf 10671562903)) (node (lf 138551351550132) (lf 139650057355316) (lf 138551351550132) (lf 138551351550132)) (node (lf 761941) (lf 116011094540324) (lf 761941) (lf 761941)) (node (lf 17114816747) (lf 1062953972912341048) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682362613892) (lf 100065759117336) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107132035269) (lf 9150449850652492824628) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 8560027915313891016712) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5167521805) (lf 3408215) (lf 5167521805) (lf 5167521805)) (node (lf 12685025445) (lf 98966650126366) (lf 12685025445) (lf 12685025445)) (node (lf 44535523155985) (lf 113263120072776) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980484325) (lf 747678905762365460) (lf 16980484325) (lf 16980484325))) (node (node (lf 114910844690577) (lf 6641539514444890226704) (lf 114910844690577) (lf 114910844690577)) (node (lf 1499191) (lf 9372080983420424912926) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 9150512912042392404040) (lf 2023635) (lf 2023635)) (node (lf 16711983317) (lf 11006312484) (lf 16711983317) (lf 16711983317))) (node (node (lf 10330573028832560971784) (lf 9150449830861283524624) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1144019871287656606) (lf 1835104) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827023) (lf 122607358115888) (lf 1827023) (lf 1827023)) (node (lf 14093884494345342271550) (lf 15973449838) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576194228362) (lf 9298086853637220974644) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136905372803241) (lf 12617580552) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9961376916589078724614) (lf 3178857) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416572945) (lf 7822239229252087496734) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192721) (lf 136353267253326) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 1062930883168108564) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3556941843) (lf 8264898028930557345808) (lf 3556941843) (lf 3556941843)) (node (lf 1107986125593821334) (lf 112161460944936) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761939) (lf 950340894362599432) (lf 761939) (lf 761939)) (node (lf 8121147495) (lf 104464745218086) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871821664394) (lf 9372026932528314974224) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115624304800) (lf 131954818023496) (lf 106115624304800) (lf 106115624304800)) (node (lf 942181) (lf 1728568) (lf 942181) (lf 942181)) (lf 3293443))) (node (node (node (lf 110511187370119) (lf 3473729) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128457) (lf 8265096191712208519192) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 139650191573046) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 6494001588452941152268) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854093) (lf 3252619) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751733905) (lf 7379562407478526738462) (lf 106114751733905) (lf 106114751733905)) (node (lf 132505178579089) (lf 139654620758136) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 12617777208) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 98965710602256) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279119913) (lf 9371864816135868874792) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810587) (lf 14161133582) (lf 1810587) (lf 1810587)) (node (lf 1693419988264484952) (lf 12617908272) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 105014166282383) (lf 9371657641756916432920) (lf 105014166282383) (lf 105014166282383)) (node (lf 1026937276964864197) (lf 131956428636256) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7315693637) (lf 15839420524) (lf 7315693637) (lf 7315693637)) (lf 3457297))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 90119) (lf 90119)) (node (lf 8191210140077751713934) (lf 8855193843688383250456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 138554572243056) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 6493884492663606050824) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001391241) (lf 3195205) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 9371954879332323426328) (lf 97318121824393) (lf 97318121824393)) (node (lf 8117504253868195217548) (lf 9298023804341949300790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 846774595876175884) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 3473785) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 9298023791147809767454) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 8265042170506912530496) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 104466222415934) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087250813060) (lf 8264952072126085890064) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524279021593) (lf 8855446054063609479208) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 1044951121959649300) (lf 2056395) (lf 2056395)) (node (lf 16712122600) (lf 11945836594) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 6715425574329711493144) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 112162266251316) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 8707529810309797806088) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3408207) (lf 11476770955) (lf 11476770955)) (node (lf 15771984011) (lf 105563719991326) (lf 15771984011) (lf 15771984011)) (node (lf 113813078204559) (lf 9372080996614564446262) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 9529917454) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97317584773263) (lf 3506559) (lf 97317584773263) (lf 97317584773263)) (node (lf 1387139475112869908) (lf 9371873817837565493278) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14295802005) (lf 8855446067257749012544) (lf 14295802005) (lf 14295802005)) (node (lf 2056435) (lf 91270471270436) (lf 2056435) (lf 2056435))) (node (node (lf 10671546503) (lf 116557896908816) (lf 10671546503) (lf 10671546503)) (node (lf 69823216672799) (lf 116560447045686) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 1062965521542905892) (lf 15101305037) (lf 15101305037)) (node (lf 208915598884956) (lf 15570108472) (lf 208915598884956) (lf 208915598884956)))) (node (node (node (lf 2617368583) (lf 3244331) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192706764806) (lf 9150404799263056248856) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 936859236700815496) (lf 8855337974269622157364) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803303) (lf 91268592222216) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13758472331) (lf 3318163) (lf 13758472331) (lf 13758472331)) (node (lf 15906250893) (lf 7822230222052832739358) (lf 15906250893) (lf 15906250893)) (node (lf 53331750412305) (lf 138551887888456) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 93468420816916) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252833928) (lf 7526983229984559317008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65425170178103) (lf 109962437656616) (lf 65425170178103) (lf 65425170178103)) (node (lf 1108007568218308758) (lf 9372026963314640552008) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16980287669) (lf 792724797640802342) (lf 16980287669) (lf 16980287669))) (node (node (lf 720660063086346376) (lf 8265042144118633463824) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1441187619047669808) (lf 109964048269376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 14966718512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 127557308317776) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 9150449835259330035736) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 9372026952319524274228) (lf 44535388872717) (lf 44535388872717)) (node (lf 8855486620552901755048) (lf 5460875833932270125068) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113809185431687) (lf 3178861) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369155863667154984) (lf 9371765731446508404766) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085573321) (lf 136353669906516) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144045712696983758) (lf 12617678868) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279136309) (lf 139649252048936) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 116007603994632) (lf 680011) (lf 680011)) (node (lf 16712130803) (lf 12617859114) (lf 16712130803) (lf 16712130803))) (node (node (lf 156136825372684) (lf 6715326495137909162008) (lf 156136825372684) (lf 156136825372684)) (node (lf 46734412161093) (lf 131955086458956) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1540179) (lf 1892581) (lf 1892581)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 100065759117336) (lf 106113677910161) (lf 106113677910161)) (node (lf 15503794375) (lf 100067638165556) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 720654014831771656) (lf 15906676901) (lf 15906676901))) (node (node (lf 6198790635083801870468) (lf 3375433) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 6641584558137745408030) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898083468) (lf 9371846809433940754486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 936852085981970444) (lf 1941613) (lf 1941613))) (node (node (lf 10035244958226898321416) (lf 3219847) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1378164161628233746) (lf 8855337962174994251806) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 8855446076609906933904) (lf 9371846814931498893376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074417) (lf 1044939577892864062) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677910023) (lf 7084369458605781860368) (lf 1677910023) (lf 1677910023)) (node (lf 94300641405253634983526424) (lf 109963242962996) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1810525) (lf 1728672) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 129754318340146) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599102173188) (lf 7527082313574408159256) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 99135754527523827993837576) (lf 136351522422836) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 87970057486344) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3375445) (lf 13624270987) (lf 13624270987)) (node (lf 11879669901) (lf 116558836432926) (lf 11879669901) (lf 11879669901)) (node (lf 8781650092566125297806) (lf 116561118134336) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726093) (lf 114358739402766) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697043081) (lf 83572547584016) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170917) (lf 9371900839435329765406) (lf 12148170917) (lf 12148170917)) (node (lf 729111) (lf 9372081002112122585152) (lf 729111) (lf 729111)) (node (lf 16712098005) (lf 7674638258362913259556) (lf 16712098005) (lf 16712098005))) (node (node (lf 1253401) (lf 138548129792016) (lf 1253401) (lf 1253401)) (node (lf 140200686117047) (lf 138550679928886) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353229) (lf 950357389050527782) (lf 16980353229) (lf 16980353229)) (node (lf 16980484317) (lf 1062953978281427006) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10134560903) (lf 3178801) (lf 10134560903) (lf 10134560903)) (node (lf 126456052383911) (lf 112160387203096) (lf 126456052383911) (lf 126456052383911)) (node (lf 1663051) (lf 7600977391653600460852) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 846774595607740424) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758472325) (lf 3473761) (lf 13758472325) (lf 13758472325)) (node (lf 846773498378748044) (lf 9297969747952281223198) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535388905489) (lf 131955086458956) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503521126143666995278) (lf 7231916391796985692180) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403094675) (lf 9150296708473952649232) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 139649252048936) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 9150539935839179931724) (lf 5973385241) (lf 5973385241)) (node (lf 1135043461781291188) (lf 96768163708966) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 87971199090824) (lf 7600977371862391160848) (lf 87971199090824) (lf 87971199090824)) (node (lf 175926222979120) (lf 123158187999296) (lf 175926222979120) (lf 175926222979120)) (node (lf 123709958095056) (lf 1062965522482430002) (lf 123709958095056) (lf 123709958095056)) (lf 3162371))) (node (node (node (lf 79791760605864921497911300) (lf 3277113) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 9298059816646293913624) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344237589254090412032012) (lf 112162400469046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 78074720927756) (lf 1925227) (lf 1925227))) (node (node (lf 711647915559436422) (lf 3342701) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11216124835161333628944) (lf 113260301500446) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 123709085573265) (lf 136354475212896) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946225) (lf 130851816718356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83418980840614172431630340) (lf 116557896908816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772715033) (lf 8855301938875533361192) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 950349690858405902) (lf 614427) (lf 614427)) (node (lf 17114783987) (lf 846774598292095024) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960965571011592206) (lf 7526983234382605828120) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11953940565910847266820) (lf 131955220676686) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990887) (lf 14161526846) (lf 1990887) (lf 1990887)) (lf 3326221)))) (node (node (node (node (lf 80273610948740) (lf 3391773) (lf 80273610948740) (lf 80273610948740)) (node (lf 123705863905425) (lf 112160387203096) (lf 123705863905425) (lf 123705863905425)) (node (lf 1035941177416278150) (lf 7600878312461798129716) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892455) (lf 846754804398145544) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399558) (lf 3490121) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044931881915957412) (lf 7527028273677414498334) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100948774286038799349235726) (lf 9371864823832450269238) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 666610813934665742) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10035389090457605734408) (lf 3441021) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133053122248883) (lf 7600977379558972555294) (lf 133053122248883) (lf 133053122248883)) (node (lf 1745107) (lf 9371864829330008408128) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 13959954512) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080563207) (lf 8264961079325340647440) (lf 2080563207) (lf 2080563207)) (node (lf 139101174472885) (lf 123157382692916) (lf 139101174472885) (lf 139101174472885)) (node (lf 794717) (lf 950357388916310052) (lf 794717) (lf 794717)) (node (lf 16980599027) (lf 129754989428792) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 13221601413) (lf 13221601413)) (node (lf 15369314469) (lf 9150395792063801491480) (lf 15369314469) (lf 15369314469)) (node (lf 128107132035271) (lf 7527136372163099492404) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 6493992579054663139336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 15906201765) (lf 138549069316126) (lf 15906201765) (lf 15906201765)) (node (lf 44535523156041) (lf 138551351017536) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 6493992585651732906004) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97317584773257) (lf 9297843639466133225488) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685058197) (lf 9298239963929923944478) (lf 12685058197) (lf 12685058197)) (node (lf 974871) (lf 9371864833728054919240) (lf 974871) (lf 974871)) (node (lf 16980582629) (lf 103365099323428) (lf 16980582629) (lf 16980582629))) (node (node (lf 10330573011789929414664) (lf 7600923328666862616592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139650863194294) (lf 1671244) (lf 139650863194294) (lf 139650863194294)) (node (lf 1040479) (lf 1062965521677123622) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 13960183888) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208351879) (lf 3326257) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 9371864822732938641460) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 1062924286098341896) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 17043571204103) (lf 3162467) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062952877562298508) (lf 7379517371482252951582) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 62128917192777) (lf 116562057658446) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 97866467393556) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 6641584550441164013584) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 100066832859176) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 9150593983432754987092) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 11140530214) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 8855364976076177129488) (lf 221195) (lf 221195)) (node (lf 106115557105825) (lf 139650862661696) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709957996704) (lf 127557509644344) (lf 123709957996704) (lf 123709957996704)) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 9371864807339775852568) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 131953610063926) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394254614662) (lf 3375473) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953460881) (lf 136350046027806) (lf 12953460881) (lf 12953460881)) (node (lf 114912724066449) (lf 138554572243056) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722695761) (lf 103365905481776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190661) (lf 138548129792016) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 8855337967672552390696) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 1044951121556996110) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 11811618864) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521357615247) (lf 8855148807692109463576) (lf 88521357615247) (lf 88521357615247)) (node (lf 112713432342661) (lf 131955623329876) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 14161674320) (lf 7315726437) (lf 7315726437)) (lf 3375377)))) (node (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 131951596797976) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874309) (lf 9297978767246163886132) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 6493920521460625080328) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 3440973) (lf 2885787659) (lf 2885787659)) (node (lf 19998793738) (lf 9371702681051725103134) (lf 19998793738) (lf 19998793738)) (node (lf 131405666967755) (lf 8855392018564662329398) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016824881924623630630988) (lf 747675607227482126) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579237) (lf 9371864810638310735902) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200349672429731908) (lf 9298086860234290741312) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1085498367919390896) (lf 747687701855387684) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893319) (lf 105562780467216) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 1490998) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 950367284521107492) (lf 8389369933) (lf 8389369933)) (node (lf 1144052860663513322) (lf 12751192120) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 9371810779537410097204) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 90169080578056) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5167489029) (lf 3424599) (lf 5167489029) (lf 5167489029)) (node (lf 11879620749) (lf 7084360459103108497438) (lf 11879620749) (lf 11879620749)) (node (lf 53331750412361) (lf 116561655005256) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 7231871355800711905300) (lf 15906676941) (lf 15906676941))) (node (node (lf 6493974569610265067656) (lf 6715326490739862650896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 34638441930803) (lf 98967321215016) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728663) (lf 9371873840927309676616) (lf 1728663) (lf 1728663)) (node (lf 16711983285) (lf 855787294299766820) (lf 16711983285) (lf 16711983285))) (node (node (lf 88520954929301) (lf 9298023783451228373008) (lf 88520954929301) (lf 88520954929301)) (node (lf 139650796011678) (lf 1966192) (lf 139650796011678) (lf 139650796011678)) (node (lf 2089183) (lf 116011094638640) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 107764890763326) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 7379562404179991855128) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 9371900851529957670964) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 104462731952136) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961593089371192508422) (lf 3211625) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446953) (lf 8264961087021922041886) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912858317001) (lf 138552290541646) (lf 114912858317001) (lf 114912858317001)) (node (lf 1144046262788374758) (lf 1071938082557067284) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704425491) (lf 8855193839290336739344) (lf 5704425491) (lf 5704425491)) (node (lf 1107989974220062870) (lf 116559507521576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761931) (lf 950349690455752712) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 8560226090190170095654) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111373) (lf 9372080975723843518480) (lf 1812111373) (lf 1812111373)) (node (lf 869299194305052832) (lf 138551887888456) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 876647) (lf 1826872) (lf 876647) (lf 876647)) (lf 3350935))) (node (node (node (lf 110512261111943) (lf 3506497) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999369) (lf 9150539907251877609496) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323533) (lf 7379562420672666271798) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 747674507715854348) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3375481) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607913) (lf 7527136360068471586846) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 139654889193596) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 104464342564920) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 7084360451406527102992) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119897) (lf 7822347321140702724136) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056415) (lf 950349691261059092) (lf 2056415) (lf 2056415)) (node (lf 1693419988264484920) (lf 7674728336952530599984) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8191075032088930599054) (lf 92369177608216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 954875284611965060) (lf 136354475212896) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693605) (lf 15973638254) (lf 7315693605) (lf 7315693605)) (lf 3490065))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375385) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 88521357598865) (lf 9150341748868272947224) (lf 88521357598865) (lf 88521357598865)) (node (lf 5302198343) (lf 139654083887216) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 630578718380752904) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187435657) (lf 3227973) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 9298239960631389061144) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707800064226900869260) (lf 7527172402059630149686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846250155) (lf 103363488710668) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361882121) (lf 3506553) (lf 44531361882121) (lf 44531361882121)) (node (lf 30240126951443) (lf 9371810767442782191646) (lf 30240126951443) (lf 30240126951443)) (node (lf 8265082710607389065360) (lf 8855337980866691924032) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507192107217) (lf 114361827065936) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 9150395787665754980368) (lf 1237015) (lf 1237015)) (node (lf 94298575369917379513745432) (lf 100067638165556) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1663131) (lf 1062965520469164052) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 855787295239290930) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (node (lf 1315079681179164676) (lf 98966247473176) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 99135754527527676485877828) (lf 113261777895476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 8781316786604770230280) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3440975) (lf 13624254603) (lf 13624254603)) (node (lf 15704875146) (lf 109961766567966) (lf 15704875146) (lf 15704875146)) (node (lf 131405532684431) (lf 109964048269376) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 936852086116188174) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114909770817679) (lf 3539327) (lf 114909770817679) (lf 114909770817679)) (node (lf 1387139475112755220) (lf 8855392005370522796062) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 990909030104334484) (lf 9150666030031676768320) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1990835) (lf 6567833613938326896676) (lf 1990835) (lf 1990835))) (node (node (lf 12282224791) (lf 123154966773776) (lf 12282224791) (lf 12282224791)) (node (lf 1432179870104207390) (lf 123157516910646) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 16980386013) (lf 1071972720797663268) (lf 16980386013) (lf 16980386013)) (node (lf 1711436586065690716) (lf 15838576696) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 2617434119) (lf 3260715) (lf 2617434119) (lf 2617434119)) (node (lf 100616656707719) (lf 9371765728147973521432) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044945627757707400) (lf 9150485879449511854132) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 846773496096096264) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731940485) (lf 3375457) (lf 9731940485) (lf 9731940485)) (node (lf 12684927117) (lf 8264952079822667284510) (lf 12684927117) (lf 12684927117)) (node (lf 62127843434513) (lf 139651399532616) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438324303) (lf 6567833605142233874452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422724115) (lf 7600770206279531741200) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 123156577386536) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 9372081006510169096264) (lf 6510288981) (lf 6510288981)) (node (lf 15369674933) (lf 846773498109362214) (lf 15369674933) (lf 15369674933))) (node (node (lf 87971199107220) (lf 8855337954478412857360) (lf 87971199107220) (lf 87971199107220)) (node (lf 175926223028280) (lf 112163071557696) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 950367285460631602) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555359906676926))) (node (node (node (lf 40134926016521) (lf 3178809) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 7527172385566955733016) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 9372080995515052818484) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150634525732254580904) (lf 720654015100207116) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113810124972175) (lf 3195245) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369155862660448272) (lf 105563719991326) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595529) (lf 138552693194836) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 7674728321559367811092) (lf 1974385) (lf 1974385))) (node (node (lf 3556941829) (lf 1179664) (lf 3556941829) (lf 3556941829)) (node (lf 35737953558569) (lf 7527136365566029725736) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007699) (lf 122604673761288) (lf 1007699) (lf 1007699)) (node (lf 17114800375) (lf 104465013653546) (lf 17114800375) (lf 17114800375))) (node (node (lf 1279072873453092876) (lf 86871619387416) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 55531042054213) (lf 138552156323916) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925349) (lf 1728700) (lf 1925349) (lf 1925349)) (lf 3195149)))) (node (node (node (node (lf 1138823) (lf 3490073) (lf 1138823) (lf 1138823)) (node (lf 123705863954577) (lf 1245208) (lf 123705863954577) (lf 123705863954577)) (node (lf 13490512007) (lf 7084369478396991160372) (lf 13490512007) (lf 13490512007)) (node (lf 1876165) (lf 6124958618387998687240) (lf 1876165) (lf 1876165))) (node (node (lf 7379382255801213173892) (lf 3408201) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 6715371534432717832222) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 7822338321638029361206) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 12617613324) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10035389073414974177288) (lf 3375485) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 100617462112403) (lf 9150485867354883948574) (lf 100617462112403) (lf 100617462112403)) (node (lf 8855446076609772716176) (lf 7600977398250670227520) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507191877809) (lf 12751994942) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691192343) (lf 7379517363785671557136) (lf 3691192343) (lf 3691192343)) (node (lf 94300641436780481776779288) (lf 112162266251316) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 6510321749) (lf 950350791846445092) (lf 6510321749) (lf 6510321749)) (node (lf 8523833459) (lf 104466221613112) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 1315106070263537668) (lf 7600869289869380583448) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 99135754527527676485877768) (lf 138550545711156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 1062937482117349384) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3391829) (lf 11476885643) (lf 11476885643)) (node (lf 15906250923) (lf 123155906297886) (lf 15906250923) (lf 15906250923)) (node (lf 8781650092566125265038) (lf 123158187999296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 87970862792724) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 97317584773261) (lf 6715299469142098378768) (lf 97317584773261) (lf 97317584773261)) (node (lf 12148170901) (lf 9298167906335885885470) (lf 12148170901) (lf 12148170901)) (node (lf 778263) (lf 7600977402648716738632) (lf 778263) (lf 778263)) (node (lf 16712097973) (lf 8560081973902582349860) (lf 16712097973) (lf 16712097973))) (node (node (lf 31337759285257) (lf 139647641436176) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200686117023) (lf 139650191573046) (lf 140200686117023) (lf 140200686117023)) (node (lf 1135030266232471756) (lf 122606687027238) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980484285) (lf 1071961177536184382) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 11208302727) (lf 11208302727)) (node (lf 126455112851590) (lf 113259898847256) (lf 126455112851590) (lf 126455112851590)) (node (lf 5302231115) (lf 8265060178308352278580) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803301) (lf 103363220275208) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918813498284261508) (lf 3490145) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062952877965000868) (lf 9371756724247253647390) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62128917192781) (lf 136353133035596) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 8707655917696434176020) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 9297870661063897497616) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 98967321215016) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 9298167931624653324364) (lf 6510288969) (lf 6510288969)) (node (lf 1117025763797401780) (lf 103365233541158) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 1269787) (lf 8265060158517142978576) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 131954281152576) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714698912) (lf 14161428530) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3187075))) (node (node (node (lf 79791760605869320014209030) (lf 3162431) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 9371846792941266337816) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827885064449117683724) (lf 113261912113206) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 6124985642184786214924) (lf 7449976939) (lf 7449976939))) (node (node (lf 927820697673220230) (lf 3162479) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12953460905) (lf 116558836432926) (lf 12953460905) (lf 12953460905)) (node (lf 132505178595473) (lf 138553498501216) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856913489) (lf 855774099891798052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190675) (lf 123154966773776) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136297) (lf 9298023796645367906344) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007643) (lf 950350790370050062) (lf 1007643) (lf 1007643)) (node (lf 16577880247) (lf 103365904629808) (lf 16577880247) (lf 16577880247))) (node (node (lf 10551960982613777399830) (lf 7600770210677578252312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565911115702276) (lf 138552290541646) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1990891) (lf 14966833214) (lf 1990891) (lf 1990891)) (lf 3162383)))) (node (node (node (node (lf 872488965) (lf 3440925) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 113259898847256) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 78074452492296) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399556) (lf 3539273) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 7822176178857304195102) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 7822347328837284118582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662989) (lf 792721504877281294) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 133052988022930) (lf 8855355976573503766558) (lf 133052988022930) (lf 133052988022930)) (node (lf 1990867) (lf 7822347334334842257472) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587536) (lf 15570567272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691241495) (lf 9150404794865009737744) (lf 3691241495) (lf 3691241495)) (node (lf 16980123837) (lf 131953475846196) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 116009483042852) (lf 6241820749) (lf 6241820749)) (node (lf 16980599019) (lf 1540152) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 12148056197) (lf 9297969744653746339864) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614601) (lf 7600923348458071916596) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 738665109437841416) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140957195) (lf 3539285) (lf 1140957195) (lf 1140957195)) (node (lf 15906349227) (lf 139648580960286) (lf 15906349227) (lf 15906349227)) (node (lf 53331750412365) (lf 139650862661696) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980517101) (lf 8707601874500905631764) (lf 16980517101) (lf 16980517101))) (node (node (lf 114909770817673) (lf 6198817656675055681552) (lf 114909770817673) (lf 114909770817673)) (node (lf 12148056213) (lf 9372026940224896368670) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038938879508502) (lf 7822347338732888768584) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980582613) (lf 936838887815708708) (lf 16980582613) (lf 16980582613))) (node (node (lf 10330573028832560988180) (lf 8265006115321614434320) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1144019871287656606) (lf 1687630) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 778271) (lf 14161330214) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 15570796648) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 7822347327737772490804) (lf 15772278987) (lf 15772278987)) (node (lf 136904835899561) (lf 9127264264) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43432789811215) (lf 3195235) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062952877964951692) (lf 7527091324072197799966) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 53331750363153) (lf 123159127523406) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 103364025581588) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 92368640737296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 9371765736944066543656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 9372026969911710318676) (lf 5973286937) (lf 5973286937)) (node (lf 8121147507) (lf 882808892198256678) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671579283) (lf 9298113855443775946768) (lf 10671579283) (lf 10671579283)) (node (lf 869299194305052832) (lf 112163608428616) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 843877) (lf 127558314950712) (lf 843877) (lf 843877)) (lf 3260675))) (node (node (node (lf 110510650499207) (lf 3408193) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061833) (lf 9150512885654113337368) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871693) (lf 136351656640566) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960491) (lf 792721504743063564) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 16174817457) (lf 138549069316126) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353741) (lf 139654083887216) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 11812470832) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235077) (lf 139647641436176) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023605) (lf 9371846801737359360040) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810635) (lf 1062965520066510862) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 936852088397889584) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 105014166282395) (lf 9150296712871999160344) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111478853765) (lf 138552693194836) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1071984268823871592) (lf 7047258181) (lf 7047258181)) (lf 3408145)))) (node (node (node (node (lf 1409392645) (lf 3359007) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079192) (lf 136349643374616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120437257) (lf 9371765743541136310324) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 666607515399782408) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 3457357) (lf 2885804043) (lf 2885804043)) (node (lf 19999309867) (lf 98966650126366) (lf 19999309867) (lf 19999309867)) (node (lf 131405666967751) (lf 9371900852629469298742) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 792711603501269006) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 88520417992841) (lf 3408255) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638579221) (lf 8855364983772758523934) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 9371873836529263165504) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367650955440) (lf 846768000416923684) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12282175639) (lf 109960827043856) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211743) (lf 105565330604086) (lf 35738356211743) (lf 35738356211743)) (node (lf 761933) (lf 950373881590972452) (lf 761933) (lf 761933)) (node (lf 2072701) (lf 936856480001851448) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 1324087979945549830) (lf 7379517368183718068248) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 128106595131529) (lf 7527172400960118521908) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 6494001586253917896712) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797105876965343236) (lf 3490135) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906250917) (lf 7379508364282998194206) (lf 15906250917) (lf 15906250917)) (node (lf 62127843434569) (lf 123158724870216) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980484301) (lf 8707610881700160389140) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638247921714299016) (lf 86871082516496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772796967) (lf 100066832859176) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 8855392028460266979400) (lf 2023623) (lf 2023623)) (node (lf 16711852213) (lf 12617809956) (lf 16711852213) (lf 16711852213))) (node (node (lf 84122774184073) (lf 9371810759746200797200) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 2031736) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 950373882396278832) (lf 1826975) (lf 1826975)) (node (lf 140204578824383) (lf 127556100358206) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 22541666164743) (lf 3522869) (lf 22541666164743) (lf 22541666164743)) (node (lf 31339370061863) (lf 7527136356769936703512) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710789) (lf 9298167918430513791028) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 107761266884616) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87420906365067) (lf 3228009) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 8855256897381701435422) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573325) (lf 139651802185806) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317913796814) (lf 9932570644) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1677893637) (lf 9150341744470226436112) (lf 1677893637) (lf 1677893637)) (node (lf 35737953558581) (lf 123156577386536) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 1004392885984198664) (lf 1007709) (lf 1007709)) (node (lf 7986896951) (lf 114360350015526) (lf 7986896951) (lf 7986896951))) (node (node (lf 156132396138508) (lf 6198817661073102192664) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115624206496) (lf 139651399532616) (lf 106115624206496) (lf 106115624206496)) (node (lf 942183) (lf 116012436914256) (lf 942183) (lf 942183)) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3522881) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824421) (lf 9298113859841822457880) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886822541) (lf 7527136373262611120182) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 792710503989641228) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3408249) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030800529) (lf 7600923336363444011038) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709085524113) (lf 7527172407557188288576) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510795824) (lf 127554087092280) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 954846693886673028) (lf 7379508356586416799760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953443865) (lf 8855364989270316662824) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728715) (lf 116008409301012) (lf 1728715) (lf 1728715)) (node (lf 1693419988264353848) (lf 8560226095687728234544) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 8191210140627843104918) (lf 6715371531134182948888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026932878649892996) (lf 138553498501216) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6778560549) (lf 5460866824533992112136) (lf 6778560549) (lf 6778560549)) (lf 3522833))))))
set_option maxRecDepth 524288 in
private def p32272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f2859d0b303dd44f648989110f4d44ee3c490f4a27321d443e891d11a2207c46781ef0ac2171a87ac3a121ea440a857d0af123544de43a83c4a26b16f41d781ff0b121f1288fd11f103d44ce25186dea21f1e6c3cc85f0904f209c88783c8a263079405a813ca25f2344467512d83c6432640a8808a14b07440c590a503dd025e7f081b6812b025400480968c9f193c864506d8c421804836512b8a5a171a894cf891e7e0c747cb51278e5e1cf42f851238ece16f439587350f26448a892c16321a7144486951238f86448636786d30be144662da9118a23f247446350d78b6a435a88ec5bf0756446e0d381fea233171c463891d21af207c48d90d6a1e316d487850d98b42436287cc5b921f1445e0ec80df03f943762a6851121b9445660d9113878e4446467910f91a221f2886c6590f09442e4639109923a246a883c0f903c144162d686b50f61440e2da876107421eda880c16b21c143fe4638c1aa1fb16d43b083a50f6d43661d190d8a1f7154c2e350f98b46174287bc7b721eb246c48e90f390ea0f1a878c5932152437c488852b122623242e350ef8ec20e8486f50ed8b7242e2875c40b08913fde7fb87a4a1d3244c48850e7922a22c429050e5916a234448b87a4a1c710c4457c8af111f244c44748b1920622c2870c59b0a22151c29090011835437e2da878921521edc4888913123d437629081b721b722bc4898808a1b316d43c490a91222244c410891f21af07bc29a87b6a1ab22bc4898820a1a71484868c8b11206433e40b81e2a19b18843e150cb8f4a171c7fbcff7122143263b385bd0c8a17c43cd86cf0f85431e0cf81c6a18b035c08950c38a2a1cec80185f0a18315bc3d250bf8e561cd42f850bd91a2209a85dcff903c520564898814a173169c2e850b7919e234448350b5873e3f3c859c3c72163207c857c91d10e942b60cf877306b142ae1cf836b1df942a63c487a4a14f07447e790a583c6428e40f891d102534e62dc8d38a14307640ff509f804e08aa84ec5a907e2149a84dc3830ab206e284cc62f0c5a151284bc7730f8942562f78155062d424e2f59091809e093a847c907211b2344407508b90ae20aa844c60f0a4a1d4a843c6010cc5421617188ed91da20b283cc3410c3641e2841c62720d511de23b82cc815f02bc2c550818c1e1d2a444c67720f5210e3138287206920de02288370486175c2ee8229111241ea41bc8371072242c486882b108608a42ec907aa0ff188436e507d829e0cbc818507b813e0a8283cc25904812226246882a89032314444447788ee12042c550778c4617c282bc6e920ad103e2078014a0eb17ac2f7825300220c62839c82d11da0b92838c00f0026094c2f68318a0df180c3324039807214940c1506d8e0a1992802c0392009237e47d88dea0d7015412947e7921a1f9a834c8450faa34c23e6c7cd000d419e07d82e2a0cb20dc4859063909a0b8a3e8c7d1000d4186378863ca0bf1a1c2c5505d91f623a282dd03f05d5215e4858856a0b306e43efc7df1021415e33786170d3e178c472890b11a9415602d8544a0a7188433250518c42198a827c69f05ca413647688e6a05f19d4817504b88d22e3a81ac055049d23b6486884e8f9f1f3c81a47dd8fba23b2824c90b106d40be04e8469205e0a8a41dc03b0c2608ea3eac7d51075411e02b84a70c521052822c675053d410e360867d8cf619f42c5504185ca40fe41b890b109940f60d4835ca07720e442dc90d10850c260a383088fb31f6442d50398076184c1ff48418076184c200448d92162102243c48d0aee121a3f5c8c50fd540de47d8886a06b2104150503391d220be47d882e804b17f4012822ea0631c9c18b502f8d423526420890b11c934e62d185ce9a6301141214d2f8fea275648e881e81e714dc4118903117903c6078800f01e52736393832d0e9d270e4e18d49139a132c25a89d4938734bc4e689c70972270a697cd2f1a6212ec69c4d2f89a6131c6974d4989b213342608d48939b27344e884bf138140b6021902b8c32090a814c2990526181c33050278e4e180c3a450258156408e33f82a6a04318ac33c86e4a03f1d643c0901d8796406e480890310f14066482901791f2224a80ac5b909fe173a335c60f080119a633585e50cd1404e2dc90118a2a151271dc26304ae38ea807c5b90ba13fae2dd8feaa01b1a1436f500b9fae0814804c1d90029401e30c8244a00b14943078402a0071a0c340858aa0032324321c913115d190632185d70c813ffe2cd851f03c23ff64588903102d3fee2ca81e10b8a3fe640a8ff7922623227fac44f08d93fce2dc84e51fd215dc2e64fed89ca102c7f48fed0892115c310865d0db93fc60bc81c88a5f14d429787b69fdf16ec205845109ba12aa7f6c5b909ca3fae20584ae9fd3102c2dc84e509553f9e2dc84f10b4a17327f2c45109051ca639483168dc71a1415346e18dc617ac3704fe383723f8640f891d100d3f7e3b983b89fbb1edc7edc82711a224927ecc7750be13f5e0d081d704093f5630186609fa70ddc1e34fd185c2134c05d81109f9f16dc0e88c3a9f9b1aac35d85f0990715641b8877e98770e7c7e54c1b8b62151c2c785c6948b291460d8c8306c630ea522ca65148a0d7c51a4c1b86ea0da460d4fcb832e07ba7e4c59109a211b2053c0a3014e162a7e3c031019d) (ReplayFast.packedGroup 6 0x2434473489f91f2227a3fdc8f90ff514de4818536918b240c48048bb922622ea3ebc9130fad226e489889a90bb244c42e4571923a15c2439c87311e5230e43988e2911721cc44547f3918a1fca3f1c8c50fc521b6478886c900b23c440245e39216178a3e6c90b0f99230648588ee90df242c43747ef92161fba2f1c8d50bc522fe46c85e2917b235c2f14571918215c245dc8c30ae114de45e8536900722fc29b4801917614da0a4c80302911f5e4008148800f1f5c00347d38fa6001a2e1c5b10b85493e0cb81ef8b6e07ba2e2c5b10b8949360cd81fe8f7716d43dd4c838eba320a61dc5b7187543362de90cca29316e48a4524b843245f285cc5bd2171273630889cca49318ac80641578a32055a2e7c5b90b9d17362dc85cc8a4f145429344ab8b7612aa2eac5b90ba912b62dd84ac895316ec25444b18b7612c23e5c5bd0f951f0e2de87c28f8f16f43e35247833e072a101c5bf040507f62df81fc83ff16fc0ff42018b7e08023e2c5bd0f891f262de87c8a3671e4c8d95245875a462a7ebc5bf1fad490e0cc81c4a4830fd4242523f8f361b4c89342058b7e081291ec6991f4d48ee2068544a47307b42b68494a46f11442445235826e0252866c771219948ce3a08731224148c63c99096901f18ec40746a58d4a45ba917c6230ccd48b62dd840b0a8948ae0e381cb02e245e288bc5bf222d48a60d38358a44f16e42d284f10b9d417616f8700910f4174443522583a244fa911c9171143234445050e78a2216848735221916a245a8a9c5b922a5223e2038ff50852223c44d51e38c0e1992895c19f0391439e3d2816b21cd43ee3b387850e5e193a467c8af084d202e2d890fb119e232c4688903120e202c8f148938b6244aa407c0690ab20e1444985350372203c46889070f05038e06f80e30029487e2ac85a1233d478e2ac838500d218ec8f150d38b42434a2e3c5b10b8d48761b7875d0efd486e89681b2912714542ac83850c76486c3c08533120a241c47c88d11126203c21681b307c60564293521b8ab20e14034863b243306e4847878092231d643c485a112221e9290bc8ff0ef548560bc90c6a42713e410d52118b6e062c0f7520f897a476a906c55700d23f8a905c159038d482643a83c8a40f1e5c3ca85f09123240c4485145a28a06ca902c80b120621e41e3481d910220722e9c5a70ba5478e8f181b8a407169c8b65201866a071a8ffc78111fa246e48e85b512361eda42cc8fb10b147f685b8780a3f7205c8a181b2a3f302ec7055119a23214b42958fdca3ef1dac3c245d38b72083c2e951f58b7a1b5c3e187c70ee60eca8f9c36f23e31d743c050978b7e0ec484b44af8b7e1b5c07387c30a7e12ba8f7c0c90029147e288851ea3db02ec0f251eb82c246fc1e651e982c2166c86e45d18b7217442e691e78a06086a8f2c16321b942c62db90b0a3c714d43c051e1879a078c8efc81510ed477633c916ea3b7101c21751998b3e46628ecc2152029475e3c286250a89434e0b590d2a3ab05ac0f147db800e23143ed51d38b2a07448a5c5b72295474630085f0a39f062c0db51cd87023c0a8e5c063037147260ac81e29f9716dc1d28fcaa38f20543fb51b58b3e46d245ac8d111691ffe44087fe9147247445151c58b4e470e2dc820b0ba11fe68e1870083771fe408941b3837614b40d94811902216cc24b88811155470e88488f4a38315bc2af81e2a37f06dc8ded14310f146ee296852b06951486288854b02d6166c29051b9817612ec088509d8a2a42728dbc87f079944462d8915b22223f4a47bc8f911ed46d605d81e8a36716f43b387c4a363073c0f1515f8a9a457a8d7c19b0b7e081c0fe81cb038e037c0b79178a35b233c46891ab90fa0f328d4c4e71fd5469e0b181e2a16716dc85949118efe0d5e1ab8910a34b16840b09151219206da7eec5b51fb946562ac9194a34745ec3bf50f78b6a43da8d0c7892195467e28881630a4105ce0bd81730029467631a842ea337150429f8358a33302ec0f0519788a2162a885c5b10b261e248855195836e423c3bf519382d646462cd90d286af244c47f435586aa150c1ab518f9036234448b518da2ae1dea7eecfdd03dd462e3b991658b7a45928c4c5110a41461e2d08559224942c60f790b10795461625180f0a30742bc1e4518181f60f2288dc57b0ae6446a8bfc087039545f62dc85d2a2f7190c47f517980fe01cc00a517786020f828bac75921bd432e2d885510b26432a8b9c51107ca1472430c91d10c145c647f877e9173247445c8536a2df1db43b885f0a1fb15bc87e516d8b7213f42e6487f910221fa8b5c923115323e445451698d6a13ec2444fc99f92459e2b681e4a2cb1e4c3e2516380ca06e28b0c0bb00ca381a8afc163036d44fe2db83a5227d45761ca83e0a2b715442ca85c6a2171edc88585c68ba7140c2e951598aaa18d43c045c38a9e13542e144af89de12ba8abc531085d45563c490fca2a7169427b85cca2a305840f1514f80ca06d2850c5bf075642840258202a14316fc1d5911d2142075c00a513f8f1244fc7e5514d8a9e135c2e2512b8b2a43ea40fc87510fa2474468881f119e44ac0f7514ba1f6062c46981ef1053220441451498b4a13e42e748639206218a8a3c5950aa643ec0db91459196450e481880aa2831da43b285f0a1af247486b513f9fb6)) (q (ReplayFast.packedGroup 6 0x169c9c953b183de43548c453afa1d21e929d6c16106fa242a9d5c16106c6242a03ec07d00294ea617d83d8a1cf128c28648718f12439a1d3c871074d42ee0b1859b2176224a9d3c36321b94e961b181b6a3970e148e553a3a56a231a9d0c4e109594e7e0178402a73b0bf41ec539b873a0f629ccc58f0b894e5e36b84a8a72b447c60d4fdb9fb61eea9c9c7930ece46cc3e183d10f0a1ec49c2c7350e5618849c253918c42443a9c7c0650c6a423a9c6c7c50f921e143cd879910cb188430185f090c7219443190bd21fb248487e538b8eb21dfa9c4c6090e9d4e1e30493858cf217c245fc8bf09020faa9c1c7890eb21e843bd86e90f694e063cd86dea5fb035c97e8496a6ff197c3c2537d83d608729bdc0d7021d4de606b81eca6ef0eb488787c4a6eb09b47ba5373911620d236dc6db0db217c29b8c3e502d623ca9b0c7c30f8a1b0c1ce936109314dbe0ec80e903f94d1631a85550eb216d422784070d8a124c45388a9268a248c2b387b49f9707447e54895912a245a9b6c1d103dd4dae20a8544a6d305ac772536781ae4a4a93ec5971fea49f428e5365914224929b1c51d22f61dea9a2c8910a6e10bc0c39344a6c322ac41481f0a6bf14dc490535d902627544519305a60a07b28dcd1b90dda11c29adc6031faa4d662f6874aa6af183c1fd535580ba4c2a9a9cff90b8d4d46483934fa25e171a9a6c7250e954d2e3ff8918a6930d943bf5347918a1dfa9a2c05d03954d0e3128fd4a683102c254533fa22e48aa99ec8c924df2054874926ea67716a429383e324a54ce62b58470a66f23144489252a66b07440f1533380f206740e446af8dae1f0a352c6af0d494cc62a181c4a65f1ad427d8720a65b00d41fe532ba64a4ca62a181c6a64f101c8f553258cb61e1293cc58f0a8e13241f2927881cb039400a527fa4fe4622991c4010c1612227f2c4e11fc94c863398570a31b019c31d918ca63f1d9c3c2531da23e171298dd0cd0cc94c6604281cca62f1e4c98ac7670f854c4e04281caa623073c102530f8a820722986c76124e1195e32b85f0a6172244462928c8c27184c2015027a04e0ce2984c8a911994c1e0cd81caa60b14cc24a5303896e47aa980c3e3088d4bfe3628499092e14cc97ec56d03d94bee205850aa5f30e743e252f7809e0a5297ac81503c14bce29f84b0821b017408652f1876207fa977c8a912461eea408c18b01ae20440db52ed8c421b7a871c3e50b2e438c28f51a3a3464622975c6c30f694ba601a83fe900716d40c78761100624943da52e7892645ac3da52e5a1420a6a971c18b01ae06d48a18e3aa5c31f7c48c52df8a8607fa96ec40701ae4b6c71d5257a4ae462296dc891085d4b662cc816523114b5e0d3877307620d6296ac3e302b2149a969c77307621f2a968c0d104091f6e3ed8852a59f1e24961c75925854b3604792cb802205f2964c7890f694b1e1be81b7258b14d43bf52c38d8a1ed2960c53f0f0911b62b6846ca57f436c0d952bd88a617c295dd1a30a414ae62b587b4a56f15bc3db52b593aa442487ed0fd1f954ace2f884570da212a2958c55906fa2442957c66f0bea18fc956c6a111aa2372955c78925531d643da508f8372423c8f852a78056023a952c01302f94a8e2f68748a54310c494fc8af0a39055e0d181569c77208c4538e3aa53b06e48478c82a5371d643db51f186e247c294cc40b09554a5e22a84848373063c1b881b8a52b1d648855293880e1252948c63d117a2372947c02f07f94a3631a918ca51714c43bd528988a6162a7ffc1a91ffd4a1e0c581d103d94a162c78c1b20021472941c5950b8e0744940c8c713aa07b293fc6431192171a235c3e50a3e11ac93ec89f116549ee2c79266a4f3147c32188c90b89233e2cb83e5119e147a93bc14d03f94676203919ca4eb068400a52738eb249c63c487b6a4df47043d2526d922a1e920abc30f02ad49ae30783fe8ea71144254474d8ea617a43a651718a9a16648c490dd0c8614d48b848ed845623b417652698ada1252933c5c520024622932c1a102ad498e45c88aca4c318ac12951478b3e058c8af83e5228d497e3ed88bea4bb1dcc3e2525b8c0a0ffa92cc6e90925495e86d81b4a07b091c81e5255a3361112929d2530ef51bf634c86fca4a3231492852538a62109a928c6350f0548e63c987c2a3eb48cc3e151eb889e124a8adc81511dd45361ce910aa187430c05f5147a1b6147a89cc6c50925449630283faa1871f4c3f450a58816110a850c02b005e149a84fc1a9205b01442a2500b8b4617327ffc1a300293fee39690c29c7716cc91c491d86ea47aa489c4af23e924360d390a0921716c48a349038b6244e2480c5b7214923ee2cd9124903f16c440f48f98b7e402a479c5111ffd23c62d88ffa91df16848a848e78b624532471c5ff213d23662d090a891af16c48ad48d184c238ea440c269205907c62db81f08b9716c42e544958b66125228ec5110a39148e28885228b9316c42e447b78b6a1eda0f6c5b703d907ce2db81f28f7316d43dc47b58b6a1ed23dec5b50f79126e2d9849a893316cc24c44938b66124a24bc5b3092d0526440814890bf220442f480391a2200a3fec8d10ff9206e468881a912b234444a47d391f61f4a3f0c8fb0fc121ae47d886a917b243445e47d1921a1f42442c90d110920b6486882c91ab) (ReplayFast.packedGroup 6 0x522e42d82a0a913011430c948785ce40fc12154858bae1774350488b80da1f9644587e4a9070274150548182c20de4485547f842a4522a3ec217038d51ee2a187c30f8a18ac1a88252a8f300a408b9458a8ef180c31086851faa1cb42f84f2786460c7c79354758cf21b02a39c6d5082212a2a38c43f0c0a00bc200537b89764dea8ccd1891ffa4662054c14d01520052a23c54f288d51a62a785caa0af17d482b546180aa513aa0cc5290a66171488f81eea613155431a9336a5df130c36292ef0f6a14ac29885c52612124a977c923124a22a489784930a52171293ac6c522721d84977526780fe05dc0e24e3f805e181421f83fe9c6b0a9c1664e3391ee23325aecb5d04de098c13d8e3296bb2d7413a825d1c7d2d76a308e348f5b0e5c1ec87ad0e862d728eec97101762f928b2c4ab0dbd3da609d8f0a8f5b1eb41cb91650eda1e4c3e391b3248a45bc33c86850f6216ac2d68f691f120c64009800d05ea033c16a4f69939a3e227afc00b002605fa4e1c009002205fa1a3c347173920de382908683eb07d405480ec8f5b0e5c8b2876d0ee21e4ca1f8b5d072e45943b8876d0a7e1e4c3e391b30b56169c2d687ad046208dc11c840322421b6c93a83d905ea142c22189c31f691eb63d68397060a2d748b287930f8e1d0c41b916f0d0a0b540188338906f0e5c3c987c7106e0b3c7a1c2d71d5b1a14a0c483796ba0e5c3a187930f8e459417782f705ea20dc16a868522dd20de92291650ee209348d9927516ba1d0c2d685ab0806169c18d876d0a7e1e4c3e382ad019e028436d850b088620da675c54724cd20de4e1850b1f463f147b48f431ebe3ab4139883696bb2d74667c2f728d12d761cb8b5d05de0f621eec2f507b92d768ee85ad0b4e16ac2c691650eaa4914667947116ba0e5ca358cea999f0e5c8ee85ad0b4e16ac8d98ced185a51ac6675471a36645943b8839724ea3eda9d9c20903fd333e66789ab27663392a37c0bb022951b61b7906aa8d70bd41ec5469872e0f62a33c4df0b99519610b90ec96bb2d7431b8b4e99d730ac6758ce3135233349d9c16b28492d7631b8b5f16aa2d742a893b2a4eb180c33151dd872e45943c987c7236649d43d8874123b94f1e9e38820a8c74c740f6485f8a4205ac45b885f064d01e603c8014a8c309a478d506b8aa218dc8fe85c68eef004c0c141e98c5641aa0efc1df0ac207a2311c6230eed517e24b855d0b8951762c885c4a8b700d4a2cc0a1019d3f26464889b102a16547e45457814a033aa2ac50728a71c842518718a8a300dc01d8526a89f094c3b8862b0f954f560cb875d0aa20e949ea93a3a746171aa26c6a50f61512e1ce91d2a89323146414f11a13a056478854478b261712a22c8251152208c2db80d7080e14dc2b28494a5eb208405d859f25e9510e2ac81b6a71f15649c754418ad6124a9b2c44f0d8a11c49b287b49e231d74788543f9f9a1ec27edc3a51fb63f2aa1ed207269947d605d84cd021d402601880350a4d038e0d080e28d4b1e4c35291f481c7038c0d0820304020694804543ba2de1f22a1cc0a101dd50de31f9435918620d2996c143027a11ec280932ca72b4e549275433990642dc449408981121112a18c60f088d50be2f7874ea85b1d8488541a183ae06840ff527f8b1e49faa15d37307d550a62808144a4cb075c93243578efe0d5c3d554278b5a1afc3d854258a8e166c2689266a84718fc03688e18fc62382a10c4a30a15507e01480cea83b0b3ca0dc2d728330294153541782d63aca8b3d16708e14aee2a592baa82b1adc3d854138a96464a9ecc5850f8d4e260c793d8a4eb45943c9876d27121ec292cc1a524e944e6265844f080e44e2235c4cb089e4964235409782c615340e88096a8230f94a07c0bb24f94b7e807857b0af20ebc96f940d875e1f12a05c1611d654f1634693c49d2f169474b540989fe1752a03c4ed0dbd50160b18eb2a3cb166c0c791e4a80707449085401918a1e029ffc4fd0ba906e62ac8065037103ce20380f2a4c7101c93153a782ca4e9a9fec45b0b15025e0cb8097249d4b8e20392e2a1cb43948c453fb8f361f2a9fcc82f0fd132963ae875919494fde35b82d6a7eb052c0d553f3973a0e945514a7b8aa229ea9f8c6b7059d4fbe0c5809724214b8e03292e2a7db157c2e34a7b8a96156453d53eb886a15129f4c6250c461512871c58f2311355626590e294d3151c2a6854914d129f653e85531aa94f9e07381fca7cb16fc2de83bca7c71d643ae899aa7c3063c0db53df87ca147a9eec77f216e17129edc559118a450c3c08535036d4f660c58ae0a74f16649d353d7813e0a729eac5610abe3f728cac2ef05ad3c460c791949d2f13dc2e74e6788463c4242dc85b109d38367338e0d020a3a5a9e9c4db0b914cd62ca9334a7a30e7c0cb8903078d4eee2ca93bb11ad4f3e0459246a79b0d8c8d253cb82c2242a9e4c7dd0d414e960b093a49fcb1ad47f253c7902a07929e2c6c30e314f0e90f878921c94f063b5910ca003246c4634185a00214820c0c185001a0602192d189116e217c19248f189a202ec47853a7831e4e9a91fc7670f8a48fc3e453bf8c4e094a9dec59b18364eee464881526694ee6005808ea76f035c7525107831607442a681630b36495c8c488ad116e275440e910703d94ed62a4846aa76705ac1b291a2a727))) (q (q (ReplayFast.packedGroup 6 0x18ac14c557d8bca55f2acdd3e90cc1566684881caa347152c8d155978142565602580ec86ab0d741aa876f062d50a604394288c2700ec309559387fa0fec81c802f0c0a0a6aac8c7070f85397e1f280691cbd563e1be83711839563601b823aa433018c90c558b888219a2ac4c0a101d9561e0a78316ab0b1dd43b78fcc8497092c12680592131157693594f087ff10f485083fe88e702c4153446f88de1574239558385360a4c3138fd4a11f018c31b908eab0308c48ca525b8876496aabfc54b23111e0e46287828c1b183411d46c18cfe1b02abec5eb0d8155ee17b83e0aaf3179c2f7874aa69b1c943ce85e7269955de1d2898aaaeb012c046525d8c6a292a780c3ad24b938be7178f009d63179c2f787489c5f3ac40d78e2eaae70d541ae81a3062d550e14a9543053555a6a2e95689da7062c9bc4eb79db63adc18e8ed2aae31dcc3e4556f8e4e551aa2ec5e90bde1b02072c4b728b9038607080e4aadb0c041ef556b8c2208eaab4c6090e9143f641190fcaacf104c25855658f261ec2ab1c2cf0f2e506aab0c5bb08164042aafc60f08854bde97b829aaabb0bdc1ec555b875a0f62aacc23705ad555e35485f0aaab53dc11892f7a5ee023aaa9c27904fa044aaa8c5510b8e232c4629143258d4bee22392fb0895553e0f680d10961553606b9360a6931d749a4554b87ca3f0aaa4c04f0121551e308874aa7f71824a3a93fb0d815516304941caa87013c129542f8bce50baaa0d0a1038954fe1cf8c7aaa7b531c57c553b878e42cc43b95398ade4ebaa9bc009001603b2a9ac4e521d5407e1d183cb0a5a407a879c3a321e622f64ea9109117954ce1d190b30ade43da99cc7a70abe4ce2879c38321e50f2e3ac83a3079642c443a856f123501f6272840b08861124017807caa631a643d148bd87461a5e94d856f24211a4634b8691117954be2ac83830f0148662ac9218aa5b08c4149552b8182031c00a524382e2490aa94c5e70bd6199a6ffce6f1bfe0984738529f8a76145c18b835a884f012c014809080e34a7c213406f80de0004038477d8efa14ac3c15527833e4c4aa92c3390e4e0c62a91c39f13154066a7883e30f064064213552189da173a9efc59727bd50de1379436a913098ca44551f8b2a4e8aa36c75d28d947b62cf91eca74b063c9d251cb8ab2472a6aac5491aa94a762ac929ca11f1564847527b8aa249eaa62c3a1298933ae2c78ceaa50b09b4a4d4a7d94f629f28f8c5472509144e2ac91f08293144c0a447d78a261f5a86cc1d121b1440e3c49102906f188441b54678b4a519a9d9c19b276551ee02c947aa93b0134a4e52f1834e4bc296cc54d25b14b7e10892deaa3b169c2e6551ba026402c25090470c5213f436f547d833e51f2a8cc36b21694e4e9c990ecaa2f1b14a2087b8a77b05ac9de55158f120e8c88c5513904e07c2a88c21721f1543e3b8876d221e44843e3550d897a101c249550b833e022c7f8550986721c9c3a45117840e066c0e5911722f13e567ca8e8708d23e42a83c0850cc94d9625c9364aa0b43a4854550385ea3e861c983e09ebb0e741ef4e498b4a403a721cfa11efe097c7ae4b5d8b121ec2468cb5d1c922344791826d1c85540629a81eea9ff0e5c17a83e0a763166c9d854fd8ee653f2724cb5d1c923cbc12d8f4aa9fb067c2a254fb8336071a9d8c16b03a24ec2a7cc1a706b953de11882ef053553d60b5859b214d510e177823a919f0e0ca21467ba8ea1b0433d87c28f53205487491c10f5111ae203859f0aae0f940b1851f119e22b4451846aa9e7139c85254f18b46149a0a5d3f5029600240be46578c9a195a47dc54d11f553be31086810be14e363b3938c8f471e8c2af87aaa9db157c2b7914aa90f0114a43508ba1160c32a75c04f011942be85787ba9acf0efc2de85bf0772359c6f754e9824a03c2a73c6270499536e14494daa9cb1f8c41942518c560942a71c44f0f124bbaa70c0c50029537e2208090812f0db404b54dd8c4e0942817c5fb205d536e313804f04a1536633a82a0a433062c90c4dbb8d8a2fba6d7c62b0499055e0b781569b572ac46d1c0d717d936665528bc901ae25a26c9c66f0d4136461d183a5173d359e2de85bf17860e8c5514d618c4e17c26afcda31abe359c6dd825904e235826afcda304aa364c6cc825f04ee3644a698d5e9acf095412b826b04da36bca698d669ac309546d18dab29a63582a6bc04f0495535642d82e8a9a7013ca68c627049d533e2be85732829533607c804100d5532e428882f1b81141622e8504a9931bc417254c787460e8456854c5874a2b9aa61c3b906b1530602194aea97f19d4a4154bd850a52ee027862b049d4116415848d208909160218244a97311f4a1054b78cee0a82a1bc5f90de2185ca1b8228a96b1bc4a59c6170c7d52c602294af8c36090aa56c677291552ae33b949ea9531ab42f8502b808a40aaa53c0ab0dc552960e8859503c14e662a39398a0031e2480085c8a9471f8442854a1918620faa4fc09f2917522c1714dd78c5640d26e0c021044d368e6d18dd71b7609bc6cc4da39b4637041398d929b4709ac13c8da2a93b06fc9fa549b803608aaa4cc5fd2926525e81986a0a92b185ca4a548d813a5232a4ac5f9286e524a899c6790c561c1c8995493804208aaa48d03907fe00bc14d548f887a40e2a46c67705ce) (ReplayFast.packedGroup 6 0x31d4b2b8cc8acff21dc40a91c098eb58fc5ec965718e959f67e78b9cacf70e7c5ce553f874654fa80fc2dd0c6e407a5eccf0317b258fc1c093bb02b24c645a256798746331a8bec5a722f959de85c8d2eaceb07440b093eeace70984a60567193aa59be0e881f0acdb0ddc505566b8db61f2ab1bc4f52c6d44c616c9130acd315e43e2566790ce0e1ab32c8c92cc72054b2a56619192205499a565f8d720be416b565d84624f42b2dc37b1221596620384b50851595e0439246acab431cb29c159266905fe018817e915722ac41481ecac931e0c5d844c38986135425e8cd8898732ec2618cc0ac8f591c483556d875a55b2b1cc37b2c71591e897963a9fc7062c7f181eca1cb1664872562789ea0fc4242514b8b26452aae7c4fb0289339e1e491df03c9275e6628ce719a1274e4eb89c907ca274aadfd3ed25354c8e9918484a82356fc4ba53d1810a0bc40e5829b052606749df5367873e4d560cb90b0a6530b745a552f989f234e28c0cbef01ae25d23c1c7831781044608881f0828301cca958140a18b13ec2434efbab9e0f1a664d519174d1e0e66487831775332663a96172c7e067c1df81eb277605649948cc91e16338e19594c299934eec0ac93290b261544b1288c9102a234c43f90e9118e275466483810f4a1e1c5a0931925f246044b34cd58f0e1e92664d6170aa25894469887f078e3bec64ec39d065642b263ad3d11739269622884e30911264eb238a3a915f3c0c1c18a528f0758fc0e895190f0622bc2a5919102b2431cb0093ff0baa12cc2758e97131631b4635941118dd22be3c1963f2c2e22bc2ea84f72a3258fcb0b965318e122be90a90c702b2589c40988a32c024ffc2ea84eb1d2e332466a8cbd26ce26923c1d51903a258fcb0b8783244e1694a3f85cf0966137c4c9854b232205648638c750a9607448c881592a32262c6358c6f0c6a101c06b88af030e07349aa8e3a932716942e784df096651fca8c899318ea31c40bc85a50b9e137c259947f244e1684a8c898b18e231ac63794f10aaa18d420380d707c6592498485351c75264e90a9247218e01740ac962710321fec5fa89a519aa0b848624783aa320744b1f89930a9646440ac90c70f0632746714783aa324c6467196510d321e8c5aa8915070218dc3c15651aa3231b2671d51918e9327663696411315323e43f83c8932754640e8963f2c2e338cb2889932ca634e24c9cc8f193a59044c956538b4605e4a78860f07fe0732b28d5192ca234e4638565189fe31c42d181790aba42840e64ce3ac7e585c90a90c702b2589c40e89190f46338c34c8cc8ac9f0c342ed822ea30307442d081e5230207c2b26c2d90281592e8de83ccac931dec47e88ff114643a424a856b0f49591e1c18f02ac8b015407655a987ca56a499343f7a012033a01ec3f721424024a28803c904f209c0f75643ab7a1b5c27585770af212a429f87c2ac831a642d080bb09a6079440c881d113e246499c563f9e0658f61c18a0ea64f12d49934561918e15847ee563b8aa25892b13c1d12c4d55fe2cc957eab9b07940f683cd016a5732b1cc63b0ef922be2cc84070aaa071c0e5815900ba55fc457842e80ef0fc420780770889407680e877cac6f032c0a2563582b24eeab19cc152c630b8406b9512ac5f0e0c505562d89be173ab15c0ff12c558a6ada901b078d15862b085c6ac4f16840f156258b26171a9eec5930aa24f72b11c8792c4323143be561f8b16400c22d561da36e2422b0dc87f116d54ee1bb83c710f22314962953b0ac242ca962c52d2589573eae790b2ab97581c17095caac330e0c8e754018a6a5002840d0810a4d585e1df961587363c2ab09d18f03c9570e1f195c2ac23140439050198aaa1e0c80c520ba416078a9aec0d7089e4d740f25301880a4c02b07c2e112c958369ac960baaf21b7aae7c8790a5a573a80cd019102e4722b04c1d106ee3f4c85995cf10f1581e31a85550f0558160ac81c4ac070b741e6553386ee54cab00c5030ba922ce26588b2abf7152cafd55ff82c6282aafec3a3173557ee0e89192abf30dac1bb838314494f462a8836b27a157de1bd95daabeb0e7c60655a9ab5257d2459c59707ca18d445955f58a96165c28e55f384620a6aaf8c53303dd57be7418e4b01f23a8291dc775247550c60458231261e54248139430a02316f40cf8773202210cc0e455ed8c160fea459c5551165573606895ccabd71e4caf4c3b30f89579e3ae8356a8530be4a14553387464d1e3ac9533078e14b49a38878abcb067caf1c08b039157863a187330be1577e2aa859722e55776275900aa6c7152c9b1525389ca1732459c51d1166190c80b88ff24a5576e31b877cabb340743bf55d78746288aaeac68908b5574e17083ccaba312ec7fa55cf918a4b129b3c4cd089e4d9aae6c2d90279144e31a8512ab9721e41e655c9883614daae3c68d0f45303e1be8371181d57163fa8112ab870564a7855c1a0121572673c3e519cd56fe1708c049a5f0e8c5e141119a5e0442adec4eb0b9956ee89087c2ab731dcc3e155b789da34e2872c16521c956d63ae836b0efd56ce1d1839f194156c65fd82dd168d56be3049508ab5b0e7c5d3469793aa442434b55ab8f265052ad4c8a91165569e1d18cf0ab4b0514251813cab47179c35995a1854e0b42acfc0332ad54d662f29358ab3b)) (q (ReplayFast.packedGroup 6 0x4d1625c9344a333166c8cc518d8aaa4632985c54926154b1e2ac92c68f5316843d455158b265452788c3711e2151162609444a79b063c9e653378aaa4cda950c5492541451e2a69146a6e315249b853778ee64dda92bc54d24ad223e25a888e88d712e423552f3a5e61f22a87c32d29db1c9c3a852eb880a14c497584b0a98702acb2248ab81ae22ac24b4c8f991e234a998d2b5266151a61438302a8bf0564870402f805e19aa86bc3a321ad50062628c0e8a5f07c40f9856f0a5d4fb626b9468a7b7192c2068442a77715a445c53a1a75e21da48dc91b10e94e5e4ea91090f721eec2b7950092070e8c43a887d1206442489793ed0a5d4d4e3c4835f21e91836169860d05994d4607e85c8a663231c2e4532d8c961e12982c7890f4d18ce319925ea6031eec2989516a4d31144ab34c0f9146275406b81f303e214cc9344a3d82b25792364c3b306951a5e6078a2906ca28f22b0d4ed031615443ac86970ac1036606c86c924bd191e32886470be14bfe1708bbca2f71b5c8bd52fd8702576a946ccc72bca2d922e5c4db0b9549464179492a3c347844d884db1a0d482e22986290dbd47fe0cf94c2a3c3135c26a89b8a39b164c85444ad88a212b22c7c58f0a39465e22884e1091145f602e81c8a2f711449d051698b76465a898c4c501ae42c645189d50ade15ac98243f987f2149a855c0d725fd426e2a88d8d24a2232a80cc88511b93f7606b8d449e2f0e148354eff875a28326abc0652519351697e85330931328e22884dd2681324626285910b8a231c4ea88a3183131d63b983ad0f9130662278c1781ae4c125ecc82513aa22a4463945e96e711442709396825f04c4097872096a314848bd877c946716b48b449938b2a59842e248bd8b2a4d4ca524411882215120c2c18518351e06288851f260222e22e7c63723e50f2e0c583ca8acf058c99a43cb86fa47a2003c00717610d2e3c9874102db543c3e240758b1e0594aa8400786961e0431a816d000e07445ec85552c92546403a85670796169ca3f85cf096613b445e83a316a20ddc6099345182922f6a8c81d1183e325464d83772bf6167c2039019193d1e060b6800717b25924a8c87810ace0f2c8be8ca32a6630621e5d519010a074445e899321660f1c0c3853510fa44bc46b83cb2c0a244a4c9c1d12b66165446b93bb118e2324469815913aa205443f95be922743dc402d67f078d1e06a8c8bd90ace1e0417f8ba88f0354642b38ba917b2001c0b695192c9242e445e80850f02201245ec377263258d460b4805aa32001c0e8834b0aaa59245a890b3078e18c40c3887710fa4cbc40a912f11ae32442cf920a8f0342e43c9839d2b5a1f149dd81592661159e003952717b105b603a8bd9000e5924a9381eb2a7e0edc1cc8f0480eb001cb2490b917b24c640ac93bb1775001eb1e9649000e01d40e8834b0aaa59dc0b6863516a105b6b3b917d0aaa05b42b396091465159e0e885550ace4fbc0b08c6482db59dc8be8a1d03a215542b393ef02c61d146ab400780ea0d2c0038f030706575c50d863503a2155446b88c7119627544628780800f22f41c18a1b069601d445e83832bae0e0c46b88c72ce229541c181d111ae231c4ea81ef0322065406888d310fe232432188150b2a0ddc9dd81e518ea007c04d84fb000e293440295df02d922f603a88bd2b4e286c0e8818b216522f646b88d310fe0f1caeb88d711a621fc46591431192205446389d50b2a07440c5909b16e607b203ac34b082e59243bc879300ea1b9c31a8f17115f43347ea478183de14d43bd4075ac9242e4457807511ae231c4ea8fcf132501d65de877311ae234c43f88c9102a231c4ea85952c921e4c2de81d117b20d2c48987c50f860e7436981ef03e2061c0688c750e163c5c91980748acf062c2aa85b70eb20e8c45e856711fa201c2b4856f1a8a1e02733d3db10f134fe4ea84d51a7d38b640f83c89b1b13542e54d45a1364a6c20d935e9a7f231ca344d3590e620fa03acd8d05fe105c2a28415208e01d49968e671c613226935852698eb07941e480b52c992f668e68b4096e7034402e913096a32d441e34b71a69e21f25a8d0b3280221e22afc75916a21e042af935096a31d648ff45678706062c2aa85b70eb222f41d18fdd11fa201c90885670f02426cae4882286975924b1f8bd92172169c80a834b2a4e07ac1db90ab18d5218ea8c8c6a86972f64b2485a72c7e173c27684b3202a45f485c947f03a2218c5a8838128fe42e48be85a7202a173c25984ed03a22d442d385cf202a45f485c834a96a32ddc5b98b7116ea1d641d186c50f76248c49288a9217a57c48f5434b8696491c09c8d351ee90d2e5a8901f07461d6469f834b19112d460e88d45191a0b749b3486397b259242d390150e8a31d4b1f96490e8a2f64a3f90b922fa169c80a85cf03a238b403f81390aba05644318f751a6a2d42716d63f2c921d145ec947f217245f42d3901503a21de433481cd02b2218c1d18b511dfe072c716818704f642c25a8d53316a134d616e8bda90c72ddc69a8d450b3e0b748f043cbaa3232821a5c54b032e43f443183cb118a0d2c13191f281eb04f40a284e901e933262a88cc8ab7f071c0c395cca26344c41e6403d82ee00f2664c87510fa442489795be98eb0ddc1c08b50892b04f40a280d1096612525ecd63f17b2) (q (ReplayFast.packedGroup 6 0x444c44956e781f206d29b3c1d126cd5b961b590f48147028c06756e3957e0f945624e778a2e0c5a056c0ad01dd38ae73b80f91c555b86b3d8aa2acd7443cb3554fd8b7a53f2816c19d20595b7e21b805108295b760cf819b0765486631b83852431495e0b1859b24ad156e0c793a502c2201c40488b9102a15a42ad81e2adb70854a934cc999920f22331c6630ed61512b6cc36d1f2d49de7cb8f3f04b23d62090c19b0396445c0909276adaf1c34b5756d5879e0f4c7854f1f84e2099478f56d38b7a0eb43b985450b021f12b68c4cd25430f9495056cf8c061e12b66c35f216947562cd91d4a08f1d9c0cd85bf0416403c2ba85790af6151498a904703f95b2e10585d4ad931c2cb5754e983f653a2b63c5fd2925459e2d080bb260a245c40d88a122cd5b16451910923d614c43da56c38eb242dab60c76b06b15afe2a9910aad7b067c1ac562d8b4a58b2b5dd0c7248e00ac0c156b98bca1d42b4ad69504055ade0cf876b0b72085ca3e915d0baa1e14923907d0aea4fac30193e906b60a243324f5b830607226f6cded04963d6ab5acf9d079e3dd2b56c35f078d4a562a8929496e32dc41e4534f8a564d3a80fc381203d56ae1cc95aaac7f1e24b5644ad89be12b295bc20b256e58fab59c7610742244ab58c05b049d5abe327879926294adeb4a81fe920721d4481881f221214ac95b41b7831e0dc40db56ad86d243d2904c3a3272e48229aac35f26a91ac635885f09913428464456ab8b4642842ae56a985ca21443ea94b0a0d341a483d56a78ece1f22845c5d90bc2422c11756a58c4e40d2200c60508015a8e33a907aad43118c20f83ea87f710ec1fd564f908a20bc42c964ead3f21cc366569d8d72121ab4dc43f25153a66007800b012139e677b8e9901f639e2b4bc00f00160232b2ec6ed1b2555f63758d92aa6b027c44480dd0fe62122122c33f048920fe41f884b28c7090c00282a0888b516ca3c8444a853069c2a093e18b120812480c3a312014afe1b493e0a52f083ca04528b8c0a199a940c4ff0b9949d610a900ea2c7155c8b1407b881e005403d8444874b0e9493a521d875e1eb28f9c04b287144f60cd81cb222e048c0eb81fca27317b418b48a58d3216843c49139227a22928aec217201d3e1695f90749833228c4ea81d1183112ae27684aa807b021c2d483f1213a13d401e844502e2103c06192969dab3b5419183211f093b5676f831d1da9421e79f8ee506423e22811ce5b08463eca56fc45709612a56008801301dd264e005969c8f57408c16b4781829a076a0a2d57d210d03d64c98213010e0514ae681cb039a066407a80c72cba060a07ac1450426021c17a8993039606740cc9535039a5734b2e80f50016060a0a2c213010e0bd4b4f8187033606640ce952b0b2a1e045598145096604f406892808f031544109808705ea58dc4c9969f033a0664a958595028a13a4259813d01a250a40cf819b030e16c43d585c5118e23244658643118a2a54a31852122ba2a6456f91f30eba5a5c31881590f0145761098a8b0b9e457455c4a958aa25a6c54b8adb0b9e2c9a3d5c55105ea051425985c511962314b5087ab15c62a6c2e78b348f57051425985510b8a232c46288c7114648743d585cf0c6e2b649458ad68f5715442e288c921d22a543d5521d9532487456f56a185ea04f4068969aa517113c9458494a503074494085c8ad3f084c8bf569d8156183254aca9b15321a6454a524383a24e524c9c213010e490c4c9952b033a45fa6a7c59f0b42353aa31c1d10aa21654a314993810e084c17a814509fe12cc0e6953502b22a8c5df8bbb0aa2264ab4dc55125055a6610994fead2f084c04381cca02b083c80a4245a092215c12285df061542de2a886350b8642dc3bd51358412066c3b39134ad2b072c0e3804b005602a2b49c02d2d23181c11d568f8a3214540c1554182ee5502b46c7270629563619b958cad17010400b80f900d95a262fb888107d6221441c56878a4205acb42c8b72d0720740ef5681801603baa30c52d0a6610baa27c067099a39820d2d44f28c20694102567f92321e9248dc7890746074441383c90a6a246ab3bc55907061dfab38c5270ea159861379492ac9b026c05f4093809e0a040494f399e523ce41318f1cac9342649b5564582c22402a9ac19b0412072a60bc8a313aa305a852c4dd21494f7e2c884d10b914ae60a6817ca373145428b87508f7b022ca9a45418ee61f2a24bc499092e14c495c44ab81ce4f7c10785770af612ac2a081fc83e707cc0f885330a6a15b42b7849b22d61ef2455c44f0976035c2cf80bb03a207b44558821104a226c3fd91b8ac7f066c1058202ac7b108c1f54d0581ee478468284d91a4958d60cf9247218e1dac8fb907d0522534c1ad5609873e065cb02c1d1104d46be8d795f183ae445aaedc767264946b617091ad27a5575e0b193eeab9b084ca9355c983164eb2adfc5950b8d56ce0b189008a5f0e8c297554f830e1504aa74655a8e2122a325c6550c96443a297d10913aa14baad6ccab0746337aab3ccb70d8a32c2a99c8a313aa3f725ecc82517b222a42948498aa43164c2e44d4581ae27544518c0f073a1f243618d44aa2f54fca9e53df841e5482871c54721c5163e2a3858ea0eb15249ef4427822e109a239c68908e541c61a6907120ea0a9a99dc5552675) (ReplayFast.packedGroup 6 0x2ed487c8bb90b2e4ffc5d983e50a92175427580bb111e2edab5fce97176a43e45dc859727fe2ecc1f2854903365b2c27581cb01762edc02e888ead033f1c1664e0181f63802af8c18300125a02a16c04b1d3203baa12c3332ad52d16a1289fd00ca2d12a12c06300ce284a7b8cbbb1c860f44104812107560ebc7b85263a25e54827b8c39d12ce2e745e18a0f0ec25afc5e09433177e1cdc5dc81631ee144f61b28f969c872eec7218f0a9ee31cdc5dc9425176a44143cb8f518c8a42fa721c3cf1c863bde1cb8bc09c8704844b383ab173a0ebc5e18761073a5afc9868ef7141e247c49294fb102a44bc0ac81df021254821cad6250a5649c2090c3951776048410683ab075e12ac7218f51031e58046038bed0b6a1d8487c8bf528124524288854d02c62f6c5f2926320e93d46b008ba89c870eac5ce84ab1c86048410683af073a3d44a048bb29ea3063c2ab8f1902c63d445f8846b22922fa27a8c5110b6a1d84986891f1242190c29b9075080e45245f04f19a1f22ee2721c395075e390c60096fd1815390e1ca820d075e2eec5e084ab0ba62edc3708bbd0d8a3c62090c121141d0e560908a0f072a390c790c8931196450ca068b88872b390c09083af073a3c841ca8bc1141e2f0c2a9942c9e4308347854e4387562e72090d1af033608341d59313038e57c40cd81cb29ae01fc5ce8b89168244f409083611e423dc47a8969104c6390abbad465177557c6bba820d033645fcaf88bb3097a2edaaf8c19b041a039caf881fcaeeb2eec25996caaee709ac7a653bf85264efc14d544184a640a2989c19b26254eae0c793aaa64f0bfc32d8720a37b22a4993513785c20e849809136915f1e4c457516382c246f2046d09f214202327d4c6c51f5112fe20384bf0d8a5104954490580ca18d426c9159120a241c80b908d22c53dce12c8f7292271d641bb8912aee30e1472b576f8ed64c92bb6c5031a715d3eba793deaed702ec9ef8ff99ff2077a87fd71321fd5da61b5936683e7131c0f95301a212228c36284c726011fd60e890b2897712ec3fa47b98d8a0e743dc41f3874607cabb3c4b90d321e2498286c52d8a243a0f9c6c5092e035c0f951678d32134c8b351838a96579a3dcd1830f7145c61c191709157062c4555765841e5802bb1d4450a6e15a49bc576186ea05948e74443a2da13f432c910d0b4614fc221514f8aae453abafc3b12ae15d7645c88ad2bbd5d6e2d2915ca5bb130496e573389da5ccabacd2b900161e02babc3832bad5d562cd91a6a73f167c05d81d1278e30ea221c4430892183c9cf47658a7e1d949595649a0aa5922038c54907ca12d42038070a3cb0da48f2575383a223eaba8c1d1266a428c0f7574f9ff247b2ba6c1d12e773f2cb9d8820ae970d6c14494d29fcb16b47f25749833e566683e835a9e93067cacc46458ed219143c24f2d8ed21d94ba34f219e423dc47a882571e6d3c867a48f2d04be3c827a4c25904d63d22ba3c721270e1c7aba2c5ed0eea0c5c1ac5743860208341ef52cd80564b32ba0c21322ed58f600e963cae7f02141104f538ece192c3c24f459ea609bc7a24e419e3e3902b9ec1ed118e14b42e253918ece5a9c9c887c4ad5f1d9cb578784ae7720548f65739842a58020b9d46f02e60f0aaebc1d10a9a575aa06c5532749150e2d096448403080c10085430b1250329a0c4e726815cde03385972da1571606b95332b8946960e891a4ae6b08349785733842a1752b98c4f7201556ce2cd95b2ae5f167c9ae525780ca495ab96c1d103164692b95c82f11c54fbe0e893eea3cf43e48f3900aae531554a22544d8b561e4ca26572789fa402ab92c72d224156f6ade86d72e4715e498a5721880e156ab8fc47b24b55c7630292e8a943186431f94a11a615c6e46086cc848b051c12256ef8c320114b77469d910e1a72b8cc01708ca58f2b8bc215000d458ea309162a2e3058c8b8571586ea4f2a716c1d10b2a38b2b89c3a3272d125e4148927104a22a406b86c5092d5c463b5937e87db17fc1f69373a6e6238ab87c05501dd4f669ec9074ae1b0e5ca0a570ba0de47dab84c77306b904f617d80850279126620384c1093137de37686f71bed5c1e0e88827079214d443a8877221220548e087b6ae0b084c98c451f82c6147aaa8c3a323a54f6645688a3264d488e91187a6a6f708341eb52f38b420584aa8519f8b36467a936c8b10ade49b28dec3cd237a06ca484c5a10f491ff647f890712122054846887f02c20dd40ef87fd036547ee8fd81de98334f6497947f5817630643fa937aae0700a40479701801e033ab7fc59b02c60782b7ec21121d957462cf80bb2ba15bee0e89514a31f463c46c56f993aa4db2b7bc21521d9584e0e883a303ca204c4ea910926da14d4938517dac2642a2040c0810391044e8be8112a6bb074405d84bb26b95bd60c381c6ac4f02140e447fd820a0f321fac68308b505ce3fe887c80ef03242c3857b09ea4274b13803d029a4ae4061807702e503262c3857b09ea0fd40648484ade711eca2d56f189461b8295bc19b256d5636308958cacd31d9cb34900eac7b17dcb1e54638c3619dca31507ba092123469885dd20f55bbe12194a10c793f8e0e880d71fc55bb62d483f1090553b68fb860329d95bae0cc816f038d3e161bf816300d23e128a2d1450b8d417631b905cadd3))))) (q (q (q (ReplayFast.packedGroup 6 0x51c184830d06760cfc2ed822f0fa600fc6c5825529ba41866d883331b1d362e83390bd1ada420c6c745df813a52dc246884d045a177c4228859105e0c6c6c28de1003e051c199830d1b42176c135822a8bbf09e4a64422d9b160274a5b884511be2164417831b003e051c184830d06760cfc1b3836b0bb6177c11687d3007e41846d490bd0666378285ec23129ba08dca128db0a0331234a6c4fdfa03218fa7e8c7e310a60b8a7e2c11f2ae93f0e2fc825d0c3218fa69ac139025a0b42691c45d283d3456211968896531c2433c86de964f010407f806c937f0a14a6947c180625a3a0bfc5150a3205fa265c5a9091112a630d94b11a6a1b32253c63b2931128614b922111b10eee2f285e70db904360fd83d31fbe07ec1e983b303f60f4c092821b29d204342509185033e5a44be442978a9245ca086c3d3024a07ec10d84cb2b3207ec09283d329d20b641ce80d1052e0eec8fb819f17a20884a8e900b28ce17342c684a70952345469189bf0176152c0e8919903e2056441281c90ff60432254cbd324e6249485e966e894f2c1c8ba8b04852f56640fd812529d216ec1e982212a3a5f14b21900b0606173458485770af212a43e184a729fa15140f481c1052e08c43a647bd811643aa254c53f0f8212a2265d7cb2b3207ec092953707a653a416c839d01a2086c110951d2c86402c18194670f7a0ff42658b09af821e12265cb271612552c59484cb09b22512594cfc31f8a18d458c83e516512c26584954b12852c26aa58b0916223f4434c934b0f452c9ebe68b2717b55f364a5954b83a2544a593d7cd162e2c9c266954aaf9b2f9426691dd03a20442be5c3d303f60ee2252c5bb0a7212942c5559987a653a409281fb2b320884b2183b8af930eccadc83b8af8f004400980ecaf8b160429d857507a604940fd82212f8a1f0aaccc3d3024a07ec10d83030522210c1d983b92dba44ac3b99598af8b46142e64fdf9fbe0ecabe1c5a50b4e51d281dc67720755f063b58767077540eea60903b05415efe00b810700d941de3b79076af7b1b6c98b57bb82c62402ba4c6c30e0218c498f570f81420474251970eae131c3ca1049038746240ab44c01d2d11264e05089928abf15442af4f45804e3d12a66c017299949fe2a3927e836f15640db56f38b424c122cbc1eb2e9101c62cb8070a5c7155c9714201875e08021f6c02707d95a860cf9708827b084c09e451f8a9a147aaeac5fb2d41565e3b396cea53f146494f43ef8bfe0fba237c21108dd467e08e96f2822f045cacb4d4f8a9a467a049c02d01251e0e2ca8d4e8d8f1e7c3c140b18162575206cc6c701b1355e2aa8d56aaab0bbcaaa53d1aa4e4f42855c4c7215540460bc9010a53f14f494f53b58b2e4ed2b2fc0cb2cbd36362a78d8ca82b169ca0a55c18b4657021f7c02707dd45ae3da916b09314f969f2825300b24152bdcc7690c4e1e12a15c7690c9a1e1298ec5952639499e2ce9003902a43a486091ec9ee744bc9e94f4b8336499c0714f458bfe50ac4714f39876a04841de4f2f8bfa08aa791cf2327f25b1a791c02108ce03f405f4155865605548184f1da12a400a1fcc5a907f13c6e78d8f731e72097c1338f2e9e373c6c7a2826b04e63d2a78dcf1d1e3609e47914f7384ae09747b957b78bfa526a34ec5fb0d3a0fba1aac1a706a95ed61a082e5207e09020f0c0cb0d7213ecb4e871b28e204fa05cc59b017205a40f057b38b2a3f62813c231204d5d762a585110b66101cbae52e389824b8abd8c5a50b1524864538921097d5ebe3ae818f11715eb619b8526a4ff058c93f57ab84325802bd4c21928115e9e2cc90ee892f131c24b564b86d2592c95f57a58b4a083c80754e3810e0722948c5f7252116462c894e2a23f447ca9057a3873a4db2bd0c63923b55e7e2d48526af3b084c1ef579b82c64afabccd10922055cf68ad88c897b316540e884c501ae2f64a99973caf2f086487c51a78b2a469a485c385121555b6109956caf2b0ebc9d957938d8631d2bc8c207033645fabc7d1df2ba55e367f38be8af170e0c7cb57898c6a3e92b4ec4fb01965a72bc3c4f30d725bb297cc20f25f15e16281820f1a715d262e0821ea8530ec4a1452178f4a43a490b53e18762425c0d393e0ae870ebcba1531da63a4db27a4c76b218e3d24ba4578384ee09947a65319842a4c62bc0c7672bd14c4e1039312aeff169c2e8560386fe580abbed12d239d43962a690e4aef7154493f558187265602b49c28f2d255de60ac90c6aeef152486952f583a24bd49b656918b0215f42a2520f8ae615d49f450338a9e483a34fc66f0bfa1a7c819949a96bb15ec5ae52d183ca043c0e792d0aaaf15641be972caa1f5144b48533d8b4a1732835c6b32aad21ce439884aa0031fac3f980bf0002036a485c59520d614d44854fd99126058499e4f218c22543a74bc7272d1a3f64ab94e4387b20f8408f81fb2b2904861d583af073a048474b8e43042208245dd9001173a283c5e094331e421ce45df4e4388de390a800c59312ce2e745e18bbd09b61d8480056bf872e3c2a9b2d1ed17c93dc62a486350ef511be1d58b9d075e2f0c3b08e97177a04844b3839d21f22ee487685d5201e2f04259858d0b4a1e249388bb5123e1a6405d889b26ca11bc5db83e509ca2eca74bc1211ee208449ff896717665afc50780651d2e) (ReplayFast.packedGroup 6 0x15e43c286211ff52d86006809090cb084cb2b47d98ada078a2f9d5f91f2d06f6afa8aba82a7054c5c441a392c60b845cb41538fb21d9c3cc879b0b0216f40d1872902a61e14acb93e90be1068e3ec959716c21e4c1df839b10ca17cc3ec81bd0ece1e643cd85810af216f43df85f10f0a50ac9f4958d0346069c0be821f0436002c01885cd054e04ec1664b618f260efc1cd88650be61f640de8a0782961efe7c48f970bff0c7c772414b8ece1e643cd85810b7a060439d85f10f0a4fa49c881f9029506f63b385810b7a17fc3df81bd0f0a4fa4301910e8f7f1e643df85e1062a1d9c3cd87930af21e14301967116c2421a2ffc5ff1dc21e643cd85810b7a3e3c191831f1e7a3e1c30883151d2e067c84c85f08bff1d9c3cc879b0f2616042de9587038606f46b28f871f1e5a441af831d1e7a563430886572bb61d442f88fab175217fc84c8faf05321ba415f8fac8fb32efc3c983bf07361f62475c7a5122e245484688c5258d21961df88650f265852432c39d271a0e74432877311d6069c3cc8d5d0f321e4c2bc90810f261d32475c3bf1ad2086c10f8579073a21944758a070f2617342e884ed26b20e749c09570940f1e6c2bc976f2ae21734a15940691d735a43c983bf073623ac28d830c91d735a43c983bf07361e6450388eb1dc9356e1ba8ed6940f561c6b488650ee60e743c98799271a0efc1cd8359034605f40158d5b06e60ddc1ba8a069ad70e6c7724d6990ca1dcc1ce87930f3215e46b28d6921021d326b4c799073a21943b9819f0f261e6c2c085bd2ae642b484c85f10e7653b26b2c19f1abb561c1ac4d5b9c9e42243a595470c063e4479a8f93084609d41f64b618cae20ea475c161141d21965ce835f0f260efc1cd8f9690b34e84ae948578b421e1c9d74847a502086a3f6c83b0c2259c23f4d72f19311f661bb8f968fa70dcc16d8f6e8f5f1e4c5e045ff8b1215e42de86291ff517ce3c996168bc31e643cd85810b7a067c8fb8f532d5e195c9f4970a8a7b146473b453baa0249c21fdc3c721ee4d3c43e430d83024da2012c5fd292e0092117c1fb024e0882116c53b0a7a0d620a3cde7045a36e415b85f3028e0c6c117830d0fa6178411388350fba37ec1fd8df70bfa0b6418d85151bf237f4a1b866f04de105ca4c8df308ba564a2f9c31b045e0c343e985e1044e20d43ee8147045a36e415b85f307f714546fe8dfb0bfa1bb4337826f0d4237cc22e84670c0a0fec6fa45f385b21c646fc8dfd0de22d822f0c30d1b51177e21e928e88cb03eca4342b18bf609ba117c22f04ae097c6cb822f04be08b42f08db8845f08bc6db426f8dda19bc23486a0845f09540a3822d1b720c6c28a822f003e0ac42ef826f2d4a189c23285f304d609b46b294711bb200942ff88331af237c43f5809b01f611a405f45ff8a2a51c418d85fd004a1bb433788350fba1a842348dd28be7189c23282552d4a14546d38d6d0be623ac6d286ed0cde17fc6ce94711aba09dc6cb45ff8bfe17ec35044658a2e11922f9c0fb0136007c3f585f31b3a02fc2ffc469056e36922f9c7f30fd603ec04d851528e218146ae804101ba124405f8d9f08ba0fea137c2b10be609ac1378dd48be71ebc6d045df8562177c3138d9b04de37822efc2b104aa42446cd826d1ad10ac62ef82a3045a36e42f982b11ad117ce1168db904ee17861588dd08bbf08b46dc82b10c4e37841168db9056209e46e8422f845e189c6c282791afd08be18d822d1b7208bc1518d5b04ee35fa117c2550a2e14543e98d7d04de09b46c28d5b2d4a189ca388d6b1b06026c07d85ff045e20cc3f580bf0fd2119633f91d08807098c81541479bb6051c186c22d1b720ac46f3414785b208b46dc8685028e0ca405a82d7061a18ac78d86150636529c6cd8d8b105641246bd8d311b610c2e315824f0613003c3714147845a36e4a5382b70fa61a1416c831b06560ca40a382951e360c246b68d8f1b4a368407d86f729110c2629d853d06b636e43428329294e362c41588332092215c3f58309013603ec05f8b55061636b48158dca8617117428a833f1b6a11a46d986e30c1e002c20143099ae235ac6b7833f0611051e1168db90d0a0ca419594a7056e1f4c18d85170c5617c437185f30c1e003c04c824f04a6095419d85df1b1620ac42b84651ae235ac6bb8d751ae6051c37b846906161784a4c44659b1620cc3f58db90d0a145c2f8860f01f602fc3f487d908ca371a3f4cd8708d2360a3eccd8b1056215c19d83088bbf1f4c6be8d6d1b4a36546d08d9d01f6051c37b8469017e1fa43f688590fba0c2c2f086a08653145c432422d9bb608b46f383291b52027418d8d8b0bbe20aa3e9c021003e35f23d7c2791b2d08b61168dce8bb74064415446588ba11942348dcd1b9218243d7870728e90c3628b938685470a0484842418c360902116c22d0546365c1998dd0854708b404e831b00420a8c0a38d7e8547422cb2782a2845b027418d822d0bbe20ac6c587d9003e051c2ed830d0612178419d833f054621143e9803f24c241823ecc31b013a177c4158d808bbf123414e422d845a027418d8d891bc6051c1998da71b1620ac24688570546178418645db8fb2211c14e422d813a0c6ca5b8845091a20bc426822d0bbe176c6c0cd811b160ccc6be4d8b804209ac11345db90b220bc04e831b003e)) (q (ReplayFast.packedGroup 6 0x39f474494c11c0d3a5674a8ebb29623b7200fc01f1f2a02fa763ce831ede3a5e0c08e971d6b3b2c18f8f6c9d2f06046f18ecd20963b3a73bc6850e1656743724df9827e529c38e4df78b0a51cc9034df5872e45da6f9c59503a24f1c0f84df182c229426f1d5ff1725366e0908d9a9bc30604a024ddbab92283a6ecc6790e0a41fa2edc09d0bb65b1a325ced50c963ae26ead3e90ccd374684c93e91e350c866e88dd51d920c847b54dd586460c747634dd19e523c9c75a477780161dda0bec1c3005605f20aac53d02aa162a200c0350801373e22793b49b9b17949514dcba016168c28a85b92142023c2789253087a372ca784151802205449b54dcb84024ae49fe4dc9875a5a826e3d6d507b536e61b68baa9b6b0174a374b4785de2d1a6d9c1c703325492549c0651525180e975842e888f05ac97a43558c06111a101c2ef168106860d081a704060d54ba290349b63052c7804da98ee636826d3d3b30af6470a6d2c7671b43052c3e24d9f842601fc0e64d9d829643326cdc20903365a549264d9786ca24426cac14b2f01132e35c969d019613ecb2f82d3108211cc26543318e3a1c84369969a83072a54af84037806e43e40c1833107c129f6269869914f9364e18095ce8dfb133c37e4d8f841e43b26c5c197263936263c693210f4d361e84e8d8582b235e26c1cb9d1f962f0a467c20f12cd22862d0912d119d017e0ef81e30366005c0ea81d300c6017c861446d8176206c450846d23d90e561e4887510fa442489783949b03168426980bb0d3229f48f64d7fac920d6a6bec2fd1e5a1e126bcc5a124dd35d610594fa9ae705ac8ea8d719ffa41d26b4c04b0946048c65e4d65865a55aa6b0c6e91b2535762fd802307d5335e37492ae997b02ac0774caf8bf209d41154cad813a096c81d4c19823650e25b9cb7317ca13545eb4b73899213444b5485b81fe5a8c42d82e6950318ac6d7824f00b6198a53ec56d0ade488c2384a7b94fa29ec2a3854d150129861bc972c94a75ad47a0831d1f15281e07c8952934f1e643cd91212875215e409852d2df11fb61b88f968f5f009c476472980124b2a32bd3f9017d192e79d831f1e65158eac687ec8987151c869436184920d721a3c1811dc90c560b5816114c1080600592a4836f05840a9c06523f5052e0a98bb1036e052c5de41b784020c543d78b890b420d1c0d681611afe15641be955706c22bc4ba181b7279a35a463941b7868e06b46bf95570b4205841be836115e20ebc2c289a709861b5c9a08c192ebe1f2465f80d118e614fc03281b716e6203466587fb23e9130e1a385a102c206b46bf837d2aae0d844d38af10b0a335c2618cbf0e5231cc0db93a71012338440a81df01765e1c66544c38ada15a42b1855900ca130420381b3100e228cbd784932f2631ca1b0c5590af24b7c925916d2c8624fc5748aed00ca16cc2608407243606cc2b4856d100e5ebc4518ad12f26124a1a3c5a10af20d1c5298d85249645b4b2181d11262292c527935d2eee2934b988a50868f15e48ae8bba862b1ebc1008d6d177d08063cc8d7882972e240a98bb1029607443d78cad0af208048ae8d6f062a150c51d924f10ae208218accad073a4e32100ccad02961d9c37387990f3616042de8bbb04020c5498f95971aca35c432586570cca3c0c1ce8ef923ae0c7c0c39750862b08040a587af277a32b40e887670dce16843cc879b0b0a16042de83150e76215c2f8882111923d4c6ae91d72a9e130c2e443158302502c528420182961ebc9de8cad03a2080418a96a70ece16842de8f531aba32f4528973d0b850c563cc83ad07a20c5450342018f321e6c3c98579263e565c6b28d710ea2195ca8783d12251052e1008bbb068e0804656857925be45748078d6f1b0a2b440b0836302960f449c6414b995a052c76b434782a62ec2100c7af0b42054c3c9878704020e6c5738f0b068e081c4ce84db1fee17221a3c7af0b42054c7ec8a48840332b43cc858906c20ebcb538caf25e20804787831503d23be41a38ef2995f1ebc3c38cad226a08342d087a51fb2245c7b9893086c332b43cc879b0f2615e4657931f2b2e35941b087510cae35841e88d73152132be3d785a11fb2279a1b0c7990f364c7c6ba86571e062b441b08a90995b1ebc2d081530f321e4c3c385791afa32cc61087a5122e245440d908d116a23142908cad1b022b9c6c190cb195d360e6108cb30f321e4c2bc908102b2360c10592c71491360e2bc900e9b0316840e88d809afb2e243d785a10f321e4c2c487870af235f46c1979522ba33b457881d10f4a245c40d88b50a4236046704d839afa16843c38d7f0f4a245c48a881b211a22d446285211b0636140b092c69b0b294c96f89e69b0735fc2d087990f2615e4aab81d114a236068e490809aff161452b8ced02c24b7c57a81d1031623bc409881713aa450c45881ed25b2034467297971356035c8a78cdb1fd2330a6bec5a11afa35b47ec8a569afb1e643c985890f0e15e4bca8d7d0b4233526bec9171036432c57a93bd266a33940ac90809af3193c98f4d778aa2591c9a44d758f320eb40cf90ad2b0e071a6b9d50f24ed35c63b387990f2616f418a94ed1aba17826b7c3ad271935b63c390ca9ad331d436b8729875a1dcc2c49735034e48a41028a950e5135963cc96a7263e565ca774d5d8b12) (q (ReplayFast.packedGroup 6 0x59a41d8900f0af24c542ba96690ece17541df8f0b07361cf419997c30f0a43343328d35a01a4f941788d3505253d5666e8cc527b233427a9ceb303023d2619a8f0a9e7b17bc36f47d98fb2124a79dca0f24fe2eea799c16b1bc53cc627c933c9e5b3c5c43b4f2986d2481495f4f27a5c21e9a792caa32ea6283a78bd0e92a613c4e2cd8a3b18d60f9428f4f0fa6de03ac00a4ee18d66194c3904edd86ea59d276ac37522c53b3e22e947891d716840b088ea9d9b4aac9e296f29d97081ca934847908e403a764c6e11dd93b1eae991df1b01377e26c89211122377a760c1eb04361b1a75fc20f1ce5377e2ac8065233936fe2bf8dbf1bbe0b0c1608488912f0d747308289050a3dfa1f7c3ef00d2416444b4ebd8426580275dc76f06b13ad65fc974d17493a8e118958128ae0b3a6cfc1751b3d3a7e556972f17d5369e109950288df11bc6d34e9d84624f4274dc73917113a5e00497009d2b13fc25c8f129d130bdc6d88df78726556a372c7670c1219ea270c21d1e150f761d7820d07260f72260c0d7080e13049b0440189c23f943078df685630ac438e840108a21b924d3c3ab07ad10063908483080212220b6c9a702d904560ef91c702293a1e7bd83d31f613a16362916a9cff3e5c81885fe9cfb067c923876b218e1e1483e974a9cf7021cb1b45ad833e16b273bc2071ce74bc42c490968b5b1ce42d6876b1ea21914992879708a644140aa8e0f86b6383c008824e9ce316549e94a3394664f4a372c4530dc9138e27184869cdf021ca834e65a3ee196c3228f489c9b1d6478b4e3da25e4fb2713c5ad072e1afcab24e1f8b8207ac99a82212ef138660a5931482270ec4856819b206241f47eb80d102251ac63c496e48d4f1a9c3584e13819a5562708c3770799383e32293251c092186430912f2376171a701c05d1c053816127909100123d6a701c639206537fe93189169beb472c29a8f169be30e4caae4d7d86f2017a6a6c8c92b7d33a61c28f9699cb030c8f74ce188f60b5a647d23f1b4929ee32d8d7c94670b84647490d8416491c486802b28f91b069558383236e249a1c4c5770711184616b82cd0c121b021a9c39328390d461a883532c9115de81c97ac8acb51449724539a5ce159440144a58d8a1e242ce86992d8a243c3d043ef8aae01a4bd04389a8a255aa0e2c20b03360712056c5a522d1015e02b85390b1612940564275a6e60fba097ce5b1e7e09d47db40c794663c6a060c5532289007e00f83972e81007e180839707124fc435b82d3018e007ca7f820d0262030438e8ccf025e55acaf086cf077904be180839707124fc435b82d329fe03043088119240e5c342d5812f041a007c1df86e701ee095411882832d1a060453d85770bff17fc7c44b5d80861864a11457797262a7c2f58a0a816715dc2bd80b294f73d8c7ba8ea51eaa0bb483d884c946729ec51994db16ba3dd412b8f5496bb0964bb94a7b9e763cc413b825f1c7a536c7924a5194663cec79882771c7928ce5198e5704d6392a519c27126e928ae06e87f38fe6214a368ca4d14a20a5c52545eb8316353c45683d913aa5e8a277ca350cb228aa1c4c01f072e0c041f0820d07b21adc1de9123289a0e24159861109de0a9c8b7800f001648e493086d32bc228cc11d8df90e160a62277c6b70c220c04367942f0e3a1c6491c82310a0248ba1c4c3970d6e0c049fb941b02621b3c38e42b18e3a188439040c1826204bc310871c803f007c6fa839706021adc9fb82cf018204c4371871c83bb309461380711845039610c8bba803f0c046fa8397003e1d0c39981dd0d6e0e2407283d9073a083410c82b0871313bc390871d0c421b442f840e59bea08640ee801f0d6e1ce453d839706020f641ce87330e86083492280e5220a13ec99794ef0e3903961c485eb01ca336a2f5ca711a9a56cc58c40e581ca23243218ce51a9e295a1c4ca0f24fe33a42b08aee8563286c67095b315e107763a2801f9bea0c0435b8611003e04bc09880c1018e1c7411d86210cb607742d592072e190776308823b050650bc4e68fff20ee0d6a00fc3011bea1adc519839701ee0b4c0ee883b2b1a55acb4e8009001600345ae81270a0240c400f86e30e31007e19d83970d6e0b4c1df86e70e160a9c2f59529049e1de439b801f05620e246f88dff013638141328e7a9bff3a6c1328e109be33a7c04d8e7e87130e246f8809b1d0d37c670982611d390e2613b825f1c06026c70742b1967a389c17682b110a21f544358df1000a0e2404d823f1cf90e267098e9d2ce63a8a00fc01f07120ac47648e971ce10ac61768851109e1f5446a8e95056239921c4cdff0712386470f82611d75386613b825f1c310e2674b8ec8803f0e2400f8e271bc5007e6f18e4d05d2213c3f3801f1d0d393618f82771c990e2659e8e2705da40fc1c44e279d6a3dba1c4c2ed10a2213c43587e71d120e246f8c161071d2d761808df8946704dcb49872083bb0cec6fa839706021adc1698473146609543088b5d299e086492283bf0dce03dc6fc81270a0213bc81c8e770e320a0c324865b253e481c2c585ab030250bc53d89cd054e026476382ed10a2213c3ea87e711aa3a2473282b103ba378c8c98df08563389c75f8ebd05623b02713c241047e010c7134e6583023a147328e6f296239ca742cde3063e3a12744ce95003e) (ReplayFast.packedGroup 6 0x1534bcd4c0f831e0da48a34b7b903a2464a984b3f957258fc4f14a69a8fe166cb0490a705ba056498c8a6916f52c561af96b29503146c6f089e294d3074461d8f171041290e1d892b6946718e46aa4a318732509a35ed2db10f1194e35e94a88bcb17943299542810305d40404a2faec243248ea4a2d83a22bd24f7c4df246d22b61798ee090f71dcc1d881a70f8a1624978887b040901c60388bbe910b166c8af90db0a3d21ee092822290af1dcc1d894f88a6f48e4355916e898f00a474c80ce86530dcc1af8a8e82ab304c60a972f12f101c60aa807121f61d9c1df814b262a1b4c36786d71b4a576c2de96dd0f0a1c34382910d1ea20ca41cd8545098e0c2420a44ef802206649b544c7859e567c169407182aa14dc26390fb10ae36941ce91532b7a4c7c31886d909de28bc0388a2c898f0efc87d8857098d1f2628d8f32898f052c98a86d30d9e1b0c6d291532b7a1d9c2de8443264a565c98f87c90e1a1c2ca8e85d52372131c0fc839b0a8a1054004823b2839131e4f189eb13de131c4f64857a1f6146c0c08163077e052c98a91532b7a110c98f86310e1654740ee839b1ab51f2638887052e46173232ac3b302d914de29b86550a3606046d2839d077e07ac10f94050db2282a32ac5371b4a19541d883bf043e279c3e0c51b1bc1195629b81550caa36941ce9123077e0e6c3e087c92202289a3e4ca3106be290a3e0c51b03023b5c0b59115146119560b18767221a29a40a593150dae1b0c2cd9189232222b445b856d11461f7c95f8c6f18e6543463541a5834a279c6a7864315e22bdc46496248bc30ec4647453782aa1ce45e0873d0e5e1d9c8868a690b36448498a878717760d167fb962486330da41b38a00834b151c2a689f282ab3c940d28155063217846d2839d0db22e5a18cc319077e565c39785370db61d9c3c283bf06320d142f085370c42565c36f86790d064e441ce96dd0caa1f0440989d51b4659ba3e0c1d126c919560e885a5267a12cc32a8813181e2fb232ac59b0a36078c0f28159016a19540e445e186322ac2263c16b27b10d1618c83bf068a25c20aac51b1e4a069418c87670b7a0efc263814b1b4a1f0c2f080f70f9254742d3873507665b748fb8d9d0e5642fcbde86850cf21a0cab2815506b651a437f85191c0a0a2414181c90f820b423e4c2e101ee1d9c1df84c71b4a146c18c839b07665b748fb94ed06b651a47bd45e19e4a06942638da5073a215c2f096f70db2258a37fd3eb2c911b660e886fe8bc33c940d28767077e131c0a587c31b4a146c18c85bd07360eccb6e91f729da565c3e4875123720d6c2f094670db25174a348a810506507242bc767098e052c3e1851b0632565c2f089388f931d9c3c287511b3a3cf237fd1d510ae464a2f0c7670f0a3674b7b97331e7a1d4228bc1a306be583a263c3190e5e145c26387670f0a565c0e883bf0a6e4e4436d839d2c622eda263c3190a2e1cbc3b387852b2e1ce4263458396223f9c58d44c7877e14dc2638ab48a6f1d9c3e493150bc20eca263c6310ece131c1ce94ef0f89145e18c83bf068a259a263c2e10d860f2443d8f2d11ee1c0425984c7267a1b6c58a43458ece1e14acb821524ea59a42bc90cd1cde491c1d943198ece16f40cd90472d96470c2ba854527d64b020d2cbbd1776151c59f8f25077e166c2e388cd11ee06941108319067a0b8426d834523664c5c36187010c622c221a2c59b0a363dbc86396bb029e42b41ce8a328633151c2cd85c71192205446389d5063228cc1ce96e1215a0cbc8634319877e0c6470f8938863325947e78938834b2eec59f8f2506320cf426d82e10336151c2cd85c711a61ffc46587670a2206940898343a2022e1a19ed10112c50c667928bbb167e151c2cd85c7119243a44b3831909b61ce446688f70ece0efc8d68a33073a0cf41818343033616f46e8434385c21d9c63c8b5506861b0c6d787010c62099c78d83331e8d0cf67928b3f1776166c4b38a33073a46b418c82e10e720c6c0d682551b7a0e34434888509b6151c2cd85c7119243a440a876718f2360419e834399aa1f2a19ec5470b36171c46688f7119243a432188c711461b0c37f87010d2a1cf439790e10b1e1e9436d816907d610642b5849318dd0c660cd85470b36171c46587670a22069619d85b10b7a46b4519833d068a0d0c1a0839d0a6e1014b4885450a32145c2c18319034a36b26e8cdd106b93c8636d80f09ba3374496994290b02426481a4dd18762066c3158dd7049e081402d858329f936f63b3819b07620d741248dbd25a61e6c8934dbd876242b4188876703360d742de873d065641f436d81c92bca59241428dbc967f2ef47928bbb1ec62cfc7b693bd17112cfe39c85470b36171c469887f1192205446389d50ece16f428d8b3f033e3dcc0ac90c70392589c039813516820b741e4839d215a0d741958f21049e36f46e84f7f85ba2d0259fd6e107920b6416e8b3f010a08c49df933302b23dce99a8aa29ec746bc0a582072c2e1cd47b14f6f8a8e166c2e388c713aa3db40e88c3b170e130c5d64f6da2022a7a59fca8b1f9e2cfa7b5c58303f93d8e98987670f0a5e4498d4f538af607f2794c36726cd3c967928a0f077e146c0b18f2904363d4a794cf291eb70ec49c64f2982c615349c6839d1e522e72792cf251e76363c10784ab252e)))) (q (q (ReplayFast.packedGroup 6 0x47142cd81cb1776151c88081fc839701c4071811503060efc1da87391786471437382550cb64c943aa81cb0686306c7df88c71192442432187b70f76163c3c8878f0c2e4a421a1d1c5177507f60fe8b4f05b62dc20fec3a11819072e1d08343174d071616d8b4c80ff01fc39c91c5033616fc2cd851b039616b43b5910d264a4d5c0e28c1b21c223240b5864313020a5c4bf41c58b3626144e789c512b605ac2a483e506e60c946e983051d3901fe28d83bf040e075c03f4183822a038c28d857f126a066c10591c30af607f4b6584eb27fe5d940c181c5265650b249ac20b1e9235d2497c19b0b7e4dbc7878dd1002924ae2688db4899b0b6c266476585b6471c2664319a0d60b4208ac0e31e765d9418c811524061d9449880bb0e72289c0b58a3f14951d968a98a4c822b038c79d83192a3a12cc901976522a6146c0b187650e725dbc9ab8181012a353c45b881d022a46d44cf8f8512ad04560b189a10dce32e45ad806505b6388c71081151c3a1adc1558e25205e386a3b2c0e302c6480c3b2892b01764794b428f129257262c607899e8ecb480c8a989a118da063c92b8cb88da3205c0ef431981c63cecbb2915300e2290451184432eca0c64bb791530ed61e1431886d1126a29cc536973714111b462cd851b11b2245c45a86d08633454c22191530eca280c52c8789125624bc18c8a3a8ecb1d944ff44cd899a019ca374a4181c6454c0388a412ede29bc2218d4f1162245446c8cd1198a3e145b14a6faede454c35a8cd314de02ec0b18a79ad0a353a520c07101c62904534d1e51a9e22c448a88d918f129068a986b502c629a466949ffa2a6110c4ff4a378176463c0ef49ffa2a627fc61d893514da28dc05d816b147f35c40ef49ff94e65e9c520492f8b3644ec51f89ff07ca133416d846d235524ae4978dbd1255280e5398a41140629d63c48dbc8ecb454c2cd865b0e7a1e143228a75187624d453680bb0a920f94266927d0eca29e261dc59b21de236451f8917116a0a5a53aca7321de29023b2c4eb0ec929be4e58f8512c129a653480bb03be205c8a188b1187641d46464a699336303c4e546b5a2a6110a02fc1630b36117439c86b51a9e33ac45b84b30fbe207461881df06ea06cc02f810716ca4c9c4d743c5a3ca31ea161c3c519e1038e5de80e31afe01c41618a750e7229bcb7b8b8912ce0b845348aa294eb547453796f70e72166c55b8977173607440b581e3102627548c9852d0a924de45ef84e517e129bea8e90ed0b4e0efc423821b1e6213b4370873914de146c0c087c91dda1b145558b91145e285a537ce0503a229bc5178b9a8587038c6bf8e95238a146c0c08d8f077e1f24772896705c23b4418182c305820aec155825514e93bae5ca8aaf07461b626bfce95177644045c441d7833616fc10391171afe075c9f34ee1a7462e72762c76b2d793ae63b08fda9d3b26541ad4e958e72038a62ad39f18a935ce1cc8fb094eb39d475c8eeb0bb63b12537ca3914ea35cc5374e0593f62c74589846b164931ce1f28fb2839725ec4d78c73131501ce0ce8073039536feb718ac091f70e8cb8340e381c62ef244bc5492889038e0718bc08f73082cb1640e38afe36743c480e305c2459c48d8bb5154623ec507820b2c5a4adc3dc8bb68d7b36fc44b8545073a101435e83c881c7038c4b34dd19ed640b21f9c65307e5122626c82e10792581443c889128c10fce243848907e64af2534c3a302d65c1a519c3e51f791d4e26f8752932b151484c96b0929358245d748fb8b3623ec9368d4e8aff01c45e0859b1776306c46490e921522f0a271c4e318365bec46397991279138e4ca922512910f168808b9a85bb0d7c7cb40e380e2138c2bf947f042a29a4071819f2db6431c923917f02b2017467a8cd116c628cc66240e3877e038c1db9517078a0b7254eca9b06ce2b8a16eccf515ee2d8c63c82dd1e510f1610a83bf1e0a085474e839a81c712ac9898c0b078a33d203fd30700fe0ed407143c599ba2d8c63c86c505ba0d9c1d08761215e0f12534c4e30afe29a4480821528fe2a740cf96db218e491c8bf815900ba374486c8af29ba343645758a9114662ba254ecaa3244a2e72534c07109c615fc480821528fe166c534819f2db6431c923917f02b2017454e81d103c6205c4588cd320ea331a534c07109c615fc4808cf718f629a457c4dbd86ce43d26bfc19b0ed646bc86396bb2f2214640a78d7e8aff2f042bf84e3120243645788dad9836368e46490e911b1240610391af2c2d15fe0388cfd00e2138c2cd851b19e233dc8808c1b1862231c4648d67235e275440a90e915f23f3c0e8933518f607940ac819f23ee02d486394e30392589c09b970b00fe54c490793e919a615fc991451f94aa368c4f344e39b3a138c28f8a5902c6138c6ce851f00e2166c6d6890115ed36b667a84ab041e36ec66e91490dc23d5474a8cd08a3f147c5074da38956083c52791492ece293228fcbbd0b36058c4808aa30956083c5db91492ece2ed2271cd9d17822ef450787890b36058c5dd8c1b1192205432190e9234e077c28f96f30ada02d41f1868d0d324bbc5da84e3176d36760388bc29b03331c93c8cd29ab741bc3c24a9d953a2cda517c1d10a9a28ba6aad0d120e92a7658e8a9d14662c4a647c3a303a25c1c41381592de931ce0b58b149877) (ReplayFast.packedGroup 6 0x16fc28a81a70a8a101444988c711464c0c18b8cf51126232440a81a71856336447780e726210c5e1da8892852f0324071873f077e0e6c3c1829717762ed418b890114a90c5e26783170b924c4c10388c91e0e43a4a9893291dea04e49834297872a2eec4498297076b232478b8bc0872b332c63688931196450ca068c2486cf287418bc4cf0b922324874953114410a5e44988cb22862ea4a068b9681935e9401780c9052e2f0a0c8c19114450a5e5dc81dd8e761cfc0a597252629032601780c902aa081c5dc81d98e7e585a064c02f0192055639b8bb881930324511802f01922ee4600889311921cfc0aa819182c230c20aacd7919f903260648a0e80ef16a439d851507e2060c2f8807725110326071873f0192052c84b88931196450c464855302aa05845c44155a57e35e463c40c981c61cfc0a5819103b2425c1df839b01920a5c77240c98b0e0efc1cd85a902b24ae42928ba720120324a28815509160b643568e348323038c39f814b212e038c39f819103ba0a5e0b08c2883bb0efc6b541918b7e038c2d485150e7e052c2c5845308aa11cc1df839b0e761d9c0ac8ba70e5a14942f8818302aa0b64ad880cb059a08cc92c85450c524c520c1c4f527b50556b258557197d038e0178bb881b3166c6aa407f8d6e5054179956280e31b149ec402f805e2efa02fc0b527ed00be071807f00be00bc03880d903220e8c36c81912e72454c0c192032a3a13ac0aa91f70c6207720aad20302aa07442cd87611f9e065c410881503ca065405d897a832b30fc4c088971899060e0c8973922a6166c28d819503060a5a0cad73922a6166c0ca429792f2307460980bb2c2506560e88fcf104220a440a892703ca440c62980bb13110646b9c915303220654901816b127e2bac1a18ae8832b064428d81832e72454c0ca816b2e72454cbd38b1b129e02ec51f8443162106560b58ae315ae28dc49e4191ae72454c28d893b158202ec0c892032a3a2afc6df84b309d6152493e8ac28323166c28d8acd21de2ae40c1d76f29da060a06cc071005e01fc071859b062e07441d183671dd643fc60d9119272a231c464878f13aa14bc321936d032a06449de8c0d0ed64434611858f052e0fa41f183e7184a03647f28c2686cf0d9cb7d838da77a30ba1b3c3a30db2436462f43179eda2bc2161c76b23fe1c9cac381fda18e5cfc89541838c8a067c3b58e0e82bb021c280844880e300bc02f807f01c605748a9973908861ce40c180712ede47dc31890d916c626b4662973719a101c603880e300fe017c017815d077e1ce40c181d122a6110cb9c859b0a360edc16190d903fa4d5c1c683a303a20d9cb9d89d31f310b0e071807f00be00bc0ae873903060b0c39c915308860c5a1c6c999191647b47fe8296862f166c63c8cc519a23f3c86a8296858700bc071807f00be057439c81830746166c0d2922516a9060e8a984432e72060cbb791f70c620b0c54d8b1b129e5cdc58842c38b36236448b88b515d20a5c57541e18176339a0c1c59b03062bda0d2d3250eaa437a0c1d0ef15a1057602f802f00fe038c03883bf02ba069439c818307460b0c86c831721fe306c36188c70a5e034460d88c713aa4db429988cb1122232440a8547033e166c28d83bf222a2dc470f933504f209dc16c815929c6078466289d708590c5e86c873919dd0b0e5b1802f2df62d7a0c1c07f1545057603f807102ba060c39c951718f207449ca8cee830700bcb7d818282bb01fc0ae873915ed057603f80712a2e00bc0ae84e305862d0416d8a75072a2b72161c3bf00fe01c41db815d2a2e088402f8efd005e0c6c0d680e30dce095432d82311e1a3bbc2fc8229106220d443688c3071a19043b0854922162bc20aec02f00fe017c071815d168229d456841fda2a62f9a0c1d225174d057617c865b030500be02f807f01c601c4017815d0586454cb9c844303f9057657c8c7b29ea30c2017c73900be01c4071807f005e454cb9c844315f205740fed76f23ee18c45b28cc719a65cdc4d7415da2a631ec669939f135d00be03880e300fe017c0fe8317180233f428d819f1836232440a933502b20efc70f94e3039200bc8638137026a017407b81d10b36079405a815d02d2232c44890e9118e27542a383b5078a4db4b3781950136331c66987d107ca59643f880dc878b59e466984c907ca3e7c1e08f7c876b571c86241a5833e1dac8ff832f03490c5ea8b8cf103a24e5463d41fd80e201fc57c41cba9ea31520e3c1d116ae32544cd8c8d0eca47b20d2d6270442071a0c1c0852be5017e071807f00e2146c1df81832efe087c02f87390302505c513405f834a0efcbbf8a2f00be554439c8c2880bf058c1df977f19e20f1402f876b221a36020d2c9e7077e5dfc10f87390f81060e0c18d9d034a436452c41a58b365eea0c1c07101c601fc57c81cb034a454c22181828397038cbb7807f00e2166c57b8af9039643bc4f241cb80fe01c45348af88307166c0c189f913da12844f541839a9e22c448a88d916222a6c7c28b1a822b0e8c557407f80e2038c08a818300fe03dc8e2819b0b7e146c3228739039616b43b591f7221a4c94395863103fa43840ac81c921224a7c1ad902d16c20c5a0fec59b03fa05ac65f8ccb068702ec51f41fd96a6310c62780672da1072e03880e3022a060c5e1873900fe)) (q (ReplayFast.packedGroup 6 0x1cfcb0290b524ea145a089cab102262a821b4c87510ee228c40a87d88227044c39b8ab486bf0854adb41138a92168c39f879f07ce2b3c1af811324ea08ea089c5a10b460d24ae988590a5621d443b88790ade15ac451881521d235e444881e50f46056405a868d29e242741f18b13022627bc592411389b2101c949849301f21ba42154061810e038c009806109421cdc0898ba909c60da4b668c6286d33f3c4148927073e440c544854318c9044e271857f03a2044c1b490d9183e161c64a8b7b11dd0da608990d9183e161c1ba818b234a155c7f38c8c822748941f4858680c3038c39b808701c6168c00983bf0942044c59a8ba913ea2b24807900b108e086c5868f3109da2c5c58f85b3080e0182089c4a101c6021c00983bf21f2402c10d837306d2044a1b9c3fb06e62b8a089c9fb02262cea1b4c3bf21f2086c7988da5073a2a8455a89e106d20f1c43b90e91af254c40b08ac086e713b427f84f906e50fee1fd89f901922b321fdd353167d044e5678ae509fe13e4589852b0aae1a64089437395aa2b644528ad6865359145c9431783a24844b228825188246f462b42ff8b1a167c80785cd24262f8a0aac39f18e1021e043802f02a9021e009802f010e0c5c1df82212c2d0b0e1ba978f11dd08f632c83f129e508ee49e8951129e4d4c49d415da1f62cb2043c013077e038c224855b0942057411d8087047a0bfc161859512065bec1d183c717320dcc5a542ffa1b22ffa11ec15d0ab60efc11e82c30b2a067c0e8851505fe207c1e38b9b06e62d3217fc76b073a57f41ae8b4d132a0dcc6ee423d8ab63002043c23b0942021c86c857e810f004c07184490ab6128411d815d047a0bfc5d785951f9e0d7c85389d502b2231c04385c70a9e312a17fd0b5175d08f665096cd18c108ee00980e30892128411e815d0ed61cec0cf855b077e0e6c1dc82c305fe3e3c28a839d06ba2a2c4ca857305f2357ca28823a85ff2a441b98aba847b004c25080e3089205742ad84af002608f455b953d156a1654297878906520fea11ec595010a0bfc32d8299047a2adca63857d21e22b8c1af8acc8afb0fec1e3878910ea21f44308ae2895f2b1c56e8b2f26a62cc20aec55b02ba12bc0e8857d21b20e8c5418c5f0b5f062c1ba90b28afb569c2be45ad896a4a4a0aec55b0b5a16bc55a91cd122e44bc0ae45af8b2a27ec5678fd9167516b656389f3166205841ba811506cd161e51c96cd148d15f66308a850a8635620aec89313c1021e0438659261e05722adc54923ee1cb43274549877e1cfc6ca444981c6004c250844917762a8c2be8549180a5bec60345498ab615242ca8c0b0746240c1e493292e22161c5ee45498e7647dc0cf83bf2df60a5c2a48be91cde00f40e48bdf02b236346bc88c88ab716b42bf96fb052e156cb668bae8b5b2ea4b668c652df6318a2c3c54f09aa363498e88c9030e2054b2996268afb004c07184a108922eec55185bd0ece15f45de8bc1033e145414b858702b2589c4ca835d073a3dfc7164587a66a20545da88c9007a36345d9457d954615f45d496cd172d15f62be857f975a5b345cc457d852e156cb668b9c8ab72e3c5c3803d1f9e34fc5c64549a3ee067c3b585152f724fa4310835d0afa5f22297cacf157229d454642978b2a0a5a295cb1d15ae4d4c56044e3877e36520bbc17707f112be2578a212aa2062cb8a8c66895f5bec511818b23a65c54afe444980261124250c73f01c511261df821f2c2d10de99a9751102a14b46a6442d83165c521f4c3692169004e0178155002600bc1f4820b1e310f16105819b0b46550469c83c50a2a16fc3b590c7248e404c0b8892f086e5924b6f913906b5023628a808c87d3038c50783bf0e7e0e6c5c483751f2d0f160bc8d74876b35e440440bd841643e2030c557201612cc0b093cd257e156c0ea81d3101220343b1875f102a405c0ef80bd0f521a6c349846924be0184214411382c216849e692bf0ade3c9a009c02f02aa044c009802f17722eec18b896707d2066c5e083b5073a43c21dac3b5173a0f145da96c120fa236484e89171c7a2eca1f4cbc10b2a283c7ec8b88876b0f9c1d08595185e0d7c58a96ad076a056443e8cd1213a44bc4738cc487cf168487743c59b464f7a089c02f02aa038c0898bc285bb4f7cba795391191076605d8fc927bd044e0098bbb05ba044c2f08b9c822707644b3873f0b2a4bfc5ce8bbd09b64f4c46987ff02250b7639f83bf07360b745c441d9877e088c0ec43b5a2264f7a1a4c0bb14fa5902009c02f00260d24bd2820f1b1e5d9487c84ab17c62fdc2cf8bf52ece2faa1a4c02f076a2ee41a48a0e876b00bc0098bb90e6e2eec44988c921d223645e04367900a0d9a1cac16123610d9e87b83c70a6a14ac8df40c982c22c52009c0130192083c87c43338a2a182482140c9802600bc0648bf9041e12ac6c797651eb64a5c3b3900f0af21f0c2ba85d52cd2585c785873d06661e1433d86211a6a356a1a4c19b040e4cfa009c01317850a5e26785c91e2e2322009c02f02aa03242df802f077e0a5c2f0831702963694b0b9315095e081c0fb86d300261cb439d912080270e6c6f385af174a162c1fa800f0026094c1898f591f120d2419f8bf314324f2c5c943178e7e2ee214bc0c90f061d9c071873f02960a5c73b83b10a821b0c5dd8bb506ce) (q (ReplayFast.packedGroup 6 0xefc26680f7043610d40fa8ba9289221e497f83cc80af02b451080ad099a16841a483e9142a00bc1df80f70436015c51d875d06d6574c43b8879118a45646c38a4a80af0ca43a380f700ad0fa62d0834905c229340178a2706ee384443b88791af223140ac877d213a49720fac3290e8e015e2d185b90a2a1dcc1d881a72026015c4ca8856815b02b45e04057834e1dcc42b903d049223e488781f500ad02b60178383099a3b1c5da802f0706133417083cd10f2588431a944909c60f0c1df80f7043616e428a87790a2e1d1c19483e916b231ac3b983b1034e215c81e82492c9223e488780ac8a2f16e428a814b181a308c9698773034e48ec916960a899b2ef450784cd119e2f0401783830a2e14ac0e8818b2cf642ca295c5a10ab22bac56886992bcd145e01783830ee62a8c0e8818b21662ed41ce869927f63e9a271c3830c6e588cb0144cd977a233c26641a383460f32266cbc1099a138c50744f9adc20f1a271c3e9077e086c27c845d09c62eca1f4c02f0706117428d909d07e2056419b833507d23e4413a8f3489c700bc1c1863509c6588443c8915079a1be43d144e3805e168c407838306361684b038823102e2a8c5a0823103a24a1c79b81e303ca026c0af86571b81133650783c3171112be1bb8316895b168c18b8be8894300bc3ac85a107060f34360887710f243a446293050dd254ba221c6350d8a1fe4967443587862e5a219c6f71f6d104eb03892088232b3c56084a515850fa61c186371cce580a1e1c02f070623ac0b0856f1af2228447f92c485ff02ec2cf82ff07850f9e36191a8873f035c2d095d310ea42c442c437f842a5db2194c17b07f10c5e05d84d30b3e574c17fc87710fa0b0e40a846d25aa077a11dc0b5232d071e0d387730762425cbaf85890f36546c10241c58b424eba0d2d0b91e62086a0a8c5150b4e16e43c9877329fa56e42c5862902a2105400781da82e716ec3ba841082ab115484e83f109e605c403d4113889e16b2071cb21080e2c3a043c6a922de564203bc56d11dd01863c995b90e821cc436d402f977e004e0178013010e16e4030807701c614542d1900b0e7e45b427581130ed6067c8fb86ff06b61914277903082271cdc80584eb0e7e5ce48a9815502260e8c86c817312ea0e8c0e881a52e761fa20d2cc9316f2314c16d935482e71cdc80584eb2e720efc32d8b0901e24604755411382aa1ecc39d872d0e6e402c25985a322da1cfcb9c9153022607140d281c707420f9c54e8b111536019c16d8172838f167c56a8ae3151e019c85482db269651ba0d2d1530e7e1cdc0aa87b3038a167ca6381a5156907162958b1a82ab0bfc161823b2016168c8b6873f2e72454c0e88155038a071c5cd839f26a90bfe805873f2e7205544bb42c38476402c275973922a6576c4bb8be9273e5cbc64d423ba0161cfc55b815582964c54385931e822708ec3b3814b2b75038e03b973922a625b4071976f0886044c57790d902a90576903941482ab07448a98be323da5cbc40c87fb02aa54742758b7d099a34da0aacb81099a3502089d15300ee038c221976f2e7225b45f1811303a247b440c87fb02aa590c74f4155970613346a14113a3ee5dbcb9c896d077e2cb40ae8a9722465b5c562839b0fa5038e8a98be300ee5ce44b680e30f663ad455640e380ee5ce44b6915317c62ab49cf972f193e590c64b4077a2a60efc8f3977f022601dcbb78443155a0e8c071407782260efc8f3977f00ee43645fb4113877e479c5fc83bf23ce17442bc81550ed6044c17f93150f8a0b0c1ce832914310b0e36986cf224d05561df91e717f2044c1df85d10af2479c17f915317c6590c0aa93150d861b3c369912708860c5c50c4113877e479c55640e3a1b229fc5c08d410316500c1bf920c80ef2b6c4f8963f16550186043801301c6018455180770e6e044c86c8c0521b21cdc3b5819f20260fa499488fb2412323c0ac8dbb042a104c16143e9a1b20e8c0e885a32db6504447d92092a2605643618dbb01a253c489595e5095a4284935411382262f0a1bac2e112ed0b0e2d194f1039242842198090815b07d405640778026021c0718aa30b460efc03b873f0e6e1cb41ba8c07201e0b0c805821b0ac60e6c09884f9027618421bac1d10746436454385af18c501de009808701c62a8c0e880770e7e1cdc1ba83a3144216bc5cc43758e6e1cfc2d183bf1816403c161900b04364ca409d839b1ef50b0e39f85a30b72403c6d2814b0586402c423942b2f92086c27c855d06e75d647fd42c3801a002c39f85a30b7236940a5942b2f92076c7fd41918b3e5df203bc013010e038c0308aa30b721cfc396873b21b20dcc0c890d90b4207440f1881d12321e94a988787144607445f48b9b06ea5cb4161855712ee01dc5ef43738f3e2a8c3b585a3077e403c6d2814b2016086c1ce87c3073613e4a3a8fb90d3228542a18b8e848f06a4123835a82271cec396876b033e404c2dc873f0b4614540a587c3201647dc8eb86db0dbe10d4b248f1d06b5018604380e300260184089837307d21cdc67a43e986e62ea47e78829124e1cfc88185492d9a31921b9c37307d21cdc5d64449923625221fdd0d913350fa61b983e921b22eba1f4c1d10b461cfc3b38da502961f0c8059275073a259417096312c0a061c809849f17450dce0cb839f0b46) (ReplayFast.packedGroup 6 0x3fc16887191c0e0a3c1c44023802600bc50a8bd70dce146c03284a705e60b4438c9039051e394472a8e0700461a72253c515246a0e246ea8e551c0e394c2538e3681930efc02b91e72f0a17843a289af131624c4064897a8bc3015c3a283bf0b46479cbc2915322da17242f045f3a59a5aaa2f0ce8b01762fa46128c6d019229322e4c5a32012033c10095c08b7f01940338a00840f081c7a545bb8c361b322d7c5f51ac116b63b596ce8b0f026c791412982525c22122c31f0489160e1d690ac8aff006c657457d88d235722bbc32d2add15ce8b8802e8ad70074aea455baa3200ba2a4c5f92cc1150eafd802e8a5f44440174035806a5c7a295c8d7005d004e3bc80128a3f04a48c245178bda5ae2271cdef1bd9133626c8d56895f02ac72144ad8b32460a250c5592f5d09161328244890b185c66b446d8b72489cb1696488893383471580ff1c01110e2d182d7059e02941fb4057a1f22f0402b84430416112202bc0571785029e05383f68887110c5e0445587464d1c017444380ae110c5074449a1b22a8a221cbc3005e0e0c2ac8910886b074455b4411a776201a1e1d451059907d6879802e838f57f454f41bb8a7e1dbc959413b86ee58ba02bc05717810026b93964322a6168c2dc851529fa56e436984150012003c2ae87812c3d015e02b96432e4e454c2d1802f0376071c105817919120e7c895839d02760f0c0fa855506d658a21f4c0fb1c2d07d61e48ad08277168c8a9972702f23224895813a838f06ec02b9153077e479c0e381f5173a0fa40ac802f141e2ed4a2480bb0da10fa6017915320160efc8f381c703ea2e741b585a1096653c41cf83e3073a0f1c43c887d289211b4526439f8e8e05b20fad00b0a06259a0ddc02f00ae402cb2191530a2a06ec10581f5073e04ec017951907932e84b978ba28277402c281813a873f052c2819643077e1dcca7e95b907361f1407886d30e1e0e7475496df1ef654ecb158e5a83eb015c8058503005e06ec105964301e22a7c02b97272016140c01781bb04160efc28a81f502760fec8a98779073e05640e18d791cae3a9443b80ff1c210e7e2d194f1210240e4393864a83eb052c281964329fa56e41cd80f10da61c3c75496df1ef6396c07f89388377052c1df91e7212e0e6c2f94171874600bc1bb8fd30fea21e429688c52715015e5de8057041608542d1802f02e20e7c0dd83c905c207d41708ca516762b8c1b583a1226e5764591855524a62c421e4c02f13ba253c4cc92b506d65da475c88fd0de21df20ddc39f005e05c480584b300ae082c10a819f12ea0b841f483c902f253c40e483e300ba10f4b559467037607cc66e41bb9a8e06ec6a943c980ae082c0b8802f073e08544ba83e92016168c1e484f124a610440f98c5b095e352a208c02f18ce0ddc25643c980ae082c0b8839f042a25d41f4900b09660744170802f08220e8c47d83c9104e056443c852d29e223141f1938b26120ddc6244411805e319c6a3837708550fa60cf900b096600bc59d83e902f253c40e483e3087a5aac58894672612248459143e9805e168c5668377062e10ac2c1439f82e2402c02b820b042a0e7c1f482e1089216840178349082213c45f486b115ad10462d0802f08220dac5728ad50eb21e2431a8555242d0fa601783e912a21ac449e43fb86d60ddc55c43e9aa320fea1cfc02f02e2402c2598057041608540cf839f02f253c40e483e300ba10f4b55946707d20b8421a90d919be331c0ddc0d7261206ea21ac17929e20f8c2d0802f154e4c2448a90a9156d10462d0843487d300bc20889511286251c9848920873f16840178171201612cc02b820b042a0fa41a4844321b22fa4a338fe7073e0ddc5cd439fa1b210ac1cf8d3c8887168402b8215041605c41f4834908aa3f9c22144558b4200bc5f48ac10f120ddc42c444380ae08541058171005e0fa42d08a9f06ee10d621588590f122c4a215d5cb005d0fa62d183e9082343644bb43e98b4200bc49d895106ee24448548555121e250c8849253259e251a0fad769175905c65e085a1005e015c105821502e205e4a7883e303ea04ec1a483e9213a594457543e985c200bc1e1863509b24cdc43c96e1079107d602b817102f253c4017820b042a14543bc94fd20224c3c9a1805d12ce2a8c5d98635091232747db41718b42015c10a896702e20d245da417180ae052c2d185b90a2a05dc0fa83e9213a0fc4278817100f61154053848487d30efc1cd802f00ae082c3bc83c30c6a4d6c7db43c3805e218c57441f580ae0854105896705c2168401785150ee653f45c48e1110ee35e40ac909d080a0b842d1877929e242041f187272d7a0e741e4887710f243a444887a50ade07d41bb930f1846017431a84d9085507d61e48879118a40749628635104e2ba209dc02f12ca546449c4057977a015c09d8a210b4200bc80584b314b6436428f893105c20d245268fe728ce292c2218a4e8277015c5e0802f070607d409d82e11d8e12845f4413b919e07d401784e30786402c25985a30ef20efc10d884709da04dc09d83e90aee560c5b290d915210fa620890d9186107d601783831e623f9ca3381f505c2574c25088792c0e331a0fac02f070602b64d7899f0826268a02bc057143a015c6028057099a02b40178383199a4bfc1e6926710ed02b6017838300ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ecb4380bb238a2baa09dc0bd0012471455640bd86360024009874c815b015c017831b0012004c5dc854b0a425a1c45b80bb0fbe2fa43a68a4d15d64e949188c6c80af169402b915304e9015e22e802f06ee0c6c004801303022ee42a5859b02d6148442f94132d0e0c9445880210ade075418289150f4a015c35f82251dae3b6c2fe86a311ca23a4246882f29b23cbc76182db05560c8202bc31b0e99002602b80090e8a2e22030cc132e5e3052011cc272e5e3092004c00902e2168c01180ad23b201844b340ad815a00bc00480bd00c2008c09d893f15d62ba41af8215268a2bb209dc02f0012008c2d1819b041655042ae815912260e741038966815b00bc0048377017a01843d9802328fe24fc3dc80ac817b018402b8023177a0dfc8e2893e80c300bc1bb802300ae168c03080bd062e3f9c5da4061805e0ddc030842b17650186017800906ee008c02b85a300c217348e284b315d62ba42cf80bb0aaa4e2c47f82c3120d01868a98bbc801300bc1bb805700460efc09d81d12e2e05440a9815100c23f9c2d192530b9a12cc017800902760ddcae9831710ea06943b98d4517c10696b6683c880c3015c0a8802f077e008c09d971703a20ddc03081539df60e748c5952280c304ec2d1805702a2173401780092d9a1b9c1df80232e2e07441bb95d3062e10ac43a887913aa23140a9850900c2321a0a9c37728ce4b149bc8cba82a300bc1df802302765c5c4d78151005e00241bb85a3062e5e320a8c02f077e008c09d9717135e00bc0fa8009805e0efc01185a302765c5c02b80092406054c9298fe712e2168c02b85cd09661e4c0e880230a2a07dc5d494fd0ee61014aa68bec801300bc1df80230b4604ecb8b81eb00ae14540a987930b9a054417f8009005e008c1df971702a206944d442ffa2a626a20a8c5a300ae17343c9802f077e008cb8b81eb0a2a054417f8009801253f4adc849f0a110bfe0a881a5175207de9cf8ccc834b015c0f583bf0d91054602b879303d6008c28a915328ce06940a88ba8834b00bc3ae8fcf032e3364b948cc082a700bc1df802302765c5c4bb815317d233dc09d972f2bba2fc20a9d153180d04ee0d2802f06ee168c0a98317027607dc7f38aa883ef054c0178377085607da0a9c0570046054c05ed203017a2bca0a9c2ff2bba054a17fc0f70046015c17f80bd06960c9c55b80098f260022193c023017a0c9a1a5c5092a390c9e02b80230b460efc13a83b306962ada0a8d4fd02a2482cadc42ffa2a6054a13ad1c3156107e6362870111ea228c88484be83ef04ec55341f586ee10ac5ef41a5804604ec2d18191a4ea24e20a9cab1027702f401140c98de254ba011c02300ae0e64017978b141d008e1df85a30192211c09d80c902a60644011802f0706168c80a8b8f062e258a011c02302a62e5a0c8ca0b02a703242d183bf108e00bc0fa85a3019240541bb8153062e259a0a9c15302c200bc0fa85a3019240541bb813b24a63b7c100872907ee3a2c0778ea513420b8407c8ed482a707d42d180c9202a04ec01785a306ee285418b892c81932e240d2802f0192054c8798aa282a700bc0a980c9034a05841c1813b0046015c2d18013032207dc45785cd03f212cc2768cb90b3e09d43c98161005e15641c195b923161b0c1ce8edd05fe0f1c585853106d109d61df83b32dc23e720fbc02f02a603240d28161070607dc2ac91432c42473c31a8b1283ef04ec5f4859f02c2205c21a81e2832300bc02b85a3077e086c85c8be90b3e0c5c4a889cb03a2581c8674153819206940b0802f0276008c0a984130321054e0a980c9034a00bc2ac802300ae168c2e684ed03ee2ea48c5839d1dba2bca0c8c02f0ab20e0c59b8be903a20642064c0571b1e00bc0d2838303ea04ec06482750eb2259c4828bb2819300bc0fa81a50706008c02b8013115e48c40fc80c9133d09d601783830b462fa418b89cb0c6a588443c83751c2107d60118bbc82a706940b0802f070604ec0118bdb12e247740a941a5941607d40d2817113c1069601180570026069451188af149607e601783772f1107d65058023005e0ddc0fa81f9143a284c25596071242285a0fcc057041e42e451141f582760694496802f06ee168c215831714cd06960118a1c82773f9c017813b077e015c13a81a5064e07e45cd81f5157507e679881f8882743cc55841f9864e0efc02b8275034a07e4011802f043658b422a84a721e6250c2098946894f07e413a83bf00ae06944d74455929605c44ed432784ea0c9c22a89e0864f0efc02b81a5144509d60fc92f912cd07e67f38023005e07e41c18275185610ac61142758b46173425981f908ba008c28d87fd02c200bc2ac8383258e59dc9628809101a14c448e881510ba405c17082db03be0c9c660810504ea10a20fcc02f2cda008c52a842b149507de017875d0ab233642538cc0819300bc2ac87fd19064b145d482e11239008e1df805723ce5e143a2896700ae0efc8f380232462283c0178bc30eb259dc3fe8b888047015c01780230e8a57e2011c5a300ae1734aee90ed077e479cbc2915322da1e7c28a85b901921e4c3a087310e8a1724919834b0d4a56ec1ce81f703f607e43aa916f0b1619b43448023125a00bc2ac89a31316267c4bd84a78b665c8217fc3c7203659da011c4b3004602ec17f8e6905b2) (ReplayFast.packedGroup 6 0x34bc1e34153969654545a64143802614ac46389d52cfa02f2056cb89017a02b4009852f073a0e8c6d48bc2817b008c55140ad802614ac46389d5015a3f3c606801300465b8429740ad802614ac469887f005e008c1fd84f8804b1d0c8904023941e008c012801280bf3b340174025805e02b41c0836b004a259c5a08ecb1739009602f80bd015a050c5e0802f06d616545ce838116820f041ce80f7063614ac46987ff1192205446391090eb2066c00483990462054c3da86c3004a2ef426d92c31f6a2edc0c88bb50a1e28f4bb54191994605beb618bb2804b165437386b705e64fdc795941d1ef202d4336869f03be009426892d082a715bc3c3974f14622ed20a1c52b02232324079d0e92399017e01780ad070202f494a8b41178208c41cc802f0a56231c884929b0ade232440a85951992079416c805f25fd02f601780ad06ee2e22056c02f0a56232c4628551271501f6889852a80c31e3c82b405782de0c3c932402380262f0c01192310a56232487485951782335484b40238a56232c462802f0aa256d45ce401397760026004802f015a0efc0099717141d002600480ad1772166c0e88163225a02f2009c0f30026015c4b14013815a01841d1802f0eb21ecc0e8801300120efc01181f3203e2ee41708153032a050c03e8bb7037a07440f583b9141e2ed40cf80bb09a6020408880d103222ecc1fe8a32837b02b40118061005e407c5a0407d8732166c2a585a70d7e2edc26f845113de120c05a80c5019a0f8c4798159168208c419c866b061e4d8c318807c828702b40048bb902862e720cac057171106460458fec828700bc1b58142804703cc011413b8b36167c5f140f3815a07ac1df806107461ecc1dc813a804703cc0098057004630ac275951c804702b402b802281e7004c5de84f72a39018605681eb00260efc0c8951d01e61e4c03086e70b4e015c0ca95b912c60e647858de70f62086ca7e86ab0c52127c36f4195815a156c0798964832326bc079c0f3015a004c2d38bc30f26018417080091772166c0e88191032a462c399839d2c62339c41383990176061c6f387b117c205cc7e6419580c20b8405696091739064605681d10026015c0c8918b073a07845c74191815a58240e881eb00ae304c0de81e081e702b40098bc32a3a1e4c03082e12c12074402b8fe709be28c43c980f30ee62e442608b8c81e707ac0de963280c3004c03081910f2603ccadc89710d86004ca8e800912da015c01792032c8613dc36986cf2bc225fc4c195a9130103ce4d480ad03d6004c1df85a72406590caf587552b5600bc004896d0a96144405685b700ae25e44bf89831f9e065c0794191935e01860308191002654743c995b90ee606540fa80130f2602b40f5951d0ee656e40ca81f70e66169c1cc87b10e861aac36d83bf0a121b7c423840d1bce53f20fbca31002507d602b8b96832b004c90196430da61b3c27b95e100261e4c05681d100ae06540e5d72f1721065662684c1187d064660380ad0026547427584f717d25cbc66f4061802606442d380612b562ef2030c0ad0026547402b8195175213ac27b8060832b02b49cf80ad032e3f3c017875d0026547402b80091856480c27584f7032a2f8a0c8c191077e02b40f583b72a7e04ea0c8c0ad0026015c0048c1f18ba3194a8e84f7039502b65518013238a00245dc80ad141d05c631a81f881b3058c06c4169a38a2a8a09dcd73002502b62cd813b005d004e00980ad21b22f020a1d0fd118a1d642a5877e828305040a14153aeae00ba056c0ad178102f6017854b02c65862056c02f017a0efc056971702a6259a056c191015902f601780ad02a602f40b48171148607d4a3f82152e72067c5798aeb116645fc57441f5815a054c05e816902e2290c49c4171815a054c05e81690ae605c475f89e082e315cc49641698322259cb9c802f173a51fc1b584ad177a1a645da41539782004c0568bc302a64bfcb219153176e5cbc5da415382e207441df80f7005e3b040cf81690ee6152c8c881590b6e16e45da912b02a616948a9805d16822ef4af28bb30c6a136424486bd26160e7426f8823114e55c45db86c31fb905c62ad8b9c82a700bc2cd838102a60f34801887682d300bc2a5919102b2166c80191ed0fee205c40e88b1123214743d181c908c636d20a9c02f070205c4017854b232205a42cd8511079a054c43a88770eb61d5c32190e90a3a1e8c6c485fb117d05c61c0863b2c460f32009c013178104ee0b183830275004e0568191154600240098170834b1a9c24141918ae6283a09dc13b21b902f605e800900262adc0b8c19b04163c2c900874c82a758743bf413b8a6a468a05ec0ad181615cc51140ad80122ee202bc00900ae150c5dc4057805e0ddc0048057015a04ec5dc854b0b3605ac42f832516a24aec11283050c6a18dc05e815302e2082c10a893e82e3169c3ae90b902e247645bb9527191905c69f189cb279e25820a9c31b0302192a056c02f06ee0024056413b80ae04ec05e85a7032202f48e2813a82a33d4c8e1413b817a00bc0048bb90a4222dc3ef854b00ae0ddc1df813b2efe2bca09dcbb902d60c6c0c0813b24623abc1078931274a262a09dc9af0ba633da02bc02f06ee002402b8bb92ba6586c2904057801200bc1bb8057015b1d6495d8bb880af015c01780ad017a)) (q (ReplayFast.packedGroup 6 0x13fc3708ee8802b050c00381a11a42058400a8d13017629e200ac007028606840128d210a2215340d18c850ed6069c0d6818102c216940d984df08a206449168fef0a3203a40758015019a49020c8c00701ee06b46858065073606420d9d153000e34a468e86c51d91068e2da8161000e063c3b093a5100e202488488b9102a10148e081df0f6a02ec3618d130ea6454c68e86c51a5106860d0802480ef101c03b41a18f1243940038bca8287050c01281a1034600940d98007038a06f42558bc8838b1b9c24786c5037a083c1cd86e11e1106ce2d18007036640548b689b88367001c5e78161000e5d94bb789b112b20de403483b5036506f6003899c83471e242d08161000e07140de81cf0b42001c0d18d10837b069c28a85b90e7601f40de923b09e21cb432985f108a65bb20dec007178a03dc0d3876b202610140b081ad000e019426c839b037a01dc26f8caa80ef13640b086c5038e14d48a788071012228c40a80770925071e3c492e70f6a15b48ad891e838b16840b0800722a65dbc6bc87a51012245c40d81df017635f45b341a1804a168c00381a1038e071403e81d7202a25a20ebc00703ae26c467f84ab1a0212e425241d78f121684003855703ae12ac4c681e11365075e2ab87890b42001c0eb8c811a1e07869d286991e4d075e2ab8789000e1b14452840718fe200c2b493cc838b001c97c898d1fce26c42ab81c483ab1b142038538838b1e249d281c51011071e2da80072eca17348b6898d09d626c40c78761136a155c20393a508224f320d0c0250b42001c0d081c700fa073e1a48bc6838f3f9c0038ca70aae05840038d7910124e9463441bd9dc64b3472c41bb8d8a1b8477692cd1cc506863c485a10b4605848a9916d0342068e05d81df103a59fa0d0c161000e33fc63f8557032b0ed49d240c9802603240c441919dca4b3472d40c98192001c61e8d2d1a5606360b08d7911fe202496340c9800e2f449588bd2802703240098bba82d3139c0dd9560802705a400941718c6a155426c87591d0a24842038171112203fc217401393c25bf4009414f833e42043b7872706b1050e0038cb4819303240a18a1b022a2abc10483ab03420bbc1ef4143829e050a0c4c0071715053e0a7890d1545054e10b8e652d6d053e0038aa5000e2f4c0a7802502a606220a7c20b0736067c2dc876b078a491c86381d72d7600ac3bb8519029e0d6c74e851708da0a1415180cf0f560b320c4c00717a1054e105805f073a446c8e1414380262784108911d0af6084480740c981922eea08ac007179903260608a0f042e11bc1de8ab727e6032455c968d07be0f6c16c82bb14a503262378ab727e6032457b40df98561a647248c24819316849869505123d03060038bb080fb001c6584061861a2ee202fc5a122e900be1b292ba804b001c5ea4023800e2a92009c007142100263ba8360800f00bc003805f0732037a003cb89002614ac469887f1192205446388a30b2a0094003877300be1e4c0048023035a0efc030821f005e0e0c9e5842d0a5e05840a18e110a660e7406081df0ada0b643e5805d020a02d449c84952b4a2bb2003c009004606b41df8061043e00bc064852b1192205403e8007153e05847b9407d8192045401780c900c2008c1c181c700f9045629588d310fe232440a802f0b2a01840118383085a058470880c103be041449f40c9801201840648023005e15641c18b9502c24fbc1b38b308193569c08a8b3080c3017c064806081bf5e2c0114061804a069c00980df2ebe0ec43618061171214ac46388a3004600bc1c193cb028614cc0e7856d040a0344073849b176d0186012800900c20efc06f80130a56234c43f802f00460e0c0d6822325e2073c0d181438a56232440a859522a2008a06fc0130a56234c43f88cb118a232440a88c7221200bc030802317861d64a978bbd1712058470891c10de24aa2030c05f00c203260a1801280c3017c01292310dce069c0098bc3019203dc011802f0a56232c46287592a5e234c43f88c9102a16541c183cd17124f2c0b08189031a03040ef81e304f6005c0ea80608193008c0d68009077e088c011852b11922054017859507065ba41ce81ff072a2e2202fcbc1004a00bc009802307065ba41ce805f0ee635b43e2405f805e008c1c180130a56234c43f83cd00be232c46288c722122ef45e1875901924aaa02fcbc100be00bc0048023035a0efc10f86c71545017e0a98023035a009402f8009077e037a0a9c05f004a1dcc017801300460e0cb74839d1b41051e9798b8880bf2f040098bc3005e008c1c1852b11a621fc1e682d91196231446490e9118e44243ac805f0c6254ba06fc3b1034e425c43d8e730b12088c0b68205023208e406f95a28287008c05ec745015b49fc5dc4025973a008c0099433005d008e01283bf0012283c01180130a56232440a8f7302b207f40a140618fb60b9a012c025002614ac46588c5005e2d0497e8bbc804b050c05681470e661adc03087730f2600943e14061828e1e7c05e8013004600bc1df83b902a6074429588c7005e2f0c1d190d72e26157c0308f9a828f00bc0a3815387022d020a3c143002602f40a987730a56232440a80230b2a3dcc0ac81d103ca283c056819f1ace234c43f83c7079a0e740a3899506b9054e0e8852b11a621fc01781530702) (ReplayFast.packedGroup 6 0x7f47dd4375805204b4a6f436b88c63d12161d03905863ecc00e888b0ad50da67dc8fb70bea3dec37b811d05663d9433a83671eb25c3c7dd8719296a185c28588db091e5c6a1b3c6190c7e230c41f4361823a5154287435f8a1e1b9c1a5c85b06930acc7b243479e7e085472d43438dd252ca193c6e70e2a1c3c7db8fbb084652ca182cf3f1cb60c9c7d98215096617f472d801b2f6e20cc41a87e30fba0c143078e5b25d2105c036803f0082010c7548f59108643ac60c430589a2136c15683050d410c9e79f8e5b083e118c10a8f44864b04a4a5e8ea91eb2097483d882b11c50c8681a8ea88247048c048426b84d63e5a18bc02d0096514c1478090861b0a04a5d43098c420a3c8f143058cea3d9209cc1390a1d0bfe04e82af1ec90b862e0850f1f6a041c23389d109aa270215dcfb51f721c8423182ba85b7182c97442c3884a107c7db82bbae3a3eca14ec1191e1509d609a8f0a844b04c478541ff816a3ee416b846903fd087e23384691f6a10f47d9421b84e63e5a10ac2711f2d083e6568f58840f0c0c93b8202840b3ee47b2867504aa0a4414582851f6e0b547ac94790c3241a47544005a09212349eb829d053e3aa400285dd0cee090c7dd8dd71eb107fe81c8fb283fb3d6433784a88093187c024824283f3100c7ac41f7894640320f9c10301fe07ca0fac03f009e037407f8e5a83e73ed472d808b0a1d079e184926082a3066c0a841e1a91a3d92033c1e113d6019c4ef406992d601a44a941e180c62a4a0ebc3e51285075633f8473015f02bc15341cfa12a162a0e3cb1107ca2caa0e2c59d260906ee239905e83673e5c79f927704e252f472d41a38d0e1e720cec0070b3e168468941958b3655fc45b88b1103a245486081e682a716848be40eb800e250405d8afc81d30eac9bd40c3ae5e345a012c0c3245606640ce8ce480272e24009802501822f0c0a980e9035a03ac5e040e99dee03a45df415383a2463c47740eb872e03aa030d25317e100965dd8013004a0304a32839700c203ac39b8181034501861cb946502a606540c080610347378c7724195a8ca5e5c4969797072e51942d381a3149a02ecb978e8f032a293a0d1d00b072e51948a984f109be509c3c38a57149629540b88a4e832b494c2e44153a8ca288a06fc3c30c19029e28a80a680e3001c5e24025802603040a98a0f0342085c87c8bb9032a392401280df185e26b40b597a91d7a5ccc67a81a31932324c0388c8a8347334466283a519b9037e10b90f91772403c2c68e49034606cc4bd97a92e66037c48f915518262ea460888a51829037e3c48217201e163487480df0f4d06cebd5897a83471e2428881d10b6e05ac46c890f122e44242b8881b116a45540f3852308c231b2012c21721f2065472481d1004a064460e973b18a50686a88874c8323489460641539736004c0608191144600940a94195833e1dac92394ed2e9647da0a9ccfd2a222ee40b582170baa12ccbad89af2f523af4b998cf7198e334c66f86991b9d0096bad9511004a204c4ea82171e063c2c5dc81d102a65a3477c831d23263bc429682bb058e07b40688e7883230304511801303a254445dc941319f5062631a933a804b07440124143ae5e346a012d1ed23aa2f8a00ac4970d8a4de485585351152248c9644013802600540608025177503ae39b8060804b0094b7e8a9e804b0e5c0d68161004a03acb7e8ab281d70e5c074c37d1f2d0336ab38caa81931144b764077817632a2012c737068d00560098015177606b407480c900ee2b34567802512760864bcb8a81177100963c485a1019a2b241a48ac11fce519c99e8abf158612cc2ab8065004a2ae43b587850c62236444a91da819b454c56086b5035a2afc03280eb1772058c1a1407781d2032403b80cd129e0864bcb97ab281245242ea8bb9166a2c4458d84ed08d62c8a066cb3b02c203dc0a18b35019a3f9c58d80bb09a6077c40988171032450c44f8189164613942058ff3088a3a4a0c4c8a309a602ec2cf80070d8a113c98096c523d611c43c7852908121a449d283a6819b050c59a80f7167605840d68b11019a0194a3381bb1645050e0b091530d6a033658d80bb01ee06b4588834300ca2ee42f985c91c1501de07480c915f201dc3c490e517725e5c49c4077819a01dc7f385a1028501de2d0807728ce050e575834915e501de5768ae900ee2bca066c1ad0f1243945dc979722a6168c8b685c90be6058417b814305ee1e248728bb90b4645b4066976f2b1a294454840cd95d2033456841439da238a40828e74822b2e5c3628b9081d303240748acb159a2b3c2d0811527862ee208acacb0eb21e242d085590b465e5c49d811522da2b241a48ac107e242740ac8d79242e247c31892cf214a2b0a08ad79712762b2c2d081ad157e01940758ac90692377c5609467158503aebcb893b22a603ac56040e981922ad43a685a10192168cbcb818d16722534074916d16660d247f38b1881d35e5c4a685a1035a2c3c0328115166601dc0744115af2e25348a98b1901d717cc2e491f881d30d2459094671631032610881ad019237845dc40c9842243e200ac0130192005408a40cd8aae05840ca4015804600540c440258aae1d840ea4015800e06b40b08025028606040d08d21002a26f4255820f22925d9468e8d131a5212e4362846b1a16))) (q (q (ReplayFast.packedGroup 6 0x45c20b863f0566230c20e8f64822f3dec7db82631f7217d430c81171d520d84159845d0765045e13183b706bd01eeac68d651dca3e5c7c485ff035e0cfc122966680af396c7dc85f51ef6001c79f801b0afe23b441a82d701fe230c754863f233e408a001cf7b1f72001c15080031cb60c54310870b2d363ed47d9846305ce3aa408f870b1f6a1884b4d8fb30682102cb49802d2aea015c1f083d9095e045c169405788721c2c7da8fb90c425a6c7d984631bd6379c0038b6b12b22d9c2628487018a3c2c5b4807b044202c436b80570e46188a1a0cfb91e7e0b5c1b58417084d0c567bd86e7000e1c747dd84412d523aa40918427005a0b5a001c6e700860f347dd870b1f6a042c1768851109a20bc3f0848d2f6e3cfc205841706ea01b47478003056653647b242a1876a3dea13ac02d2ad5097600e8b5c812341044404027804e097417a809084cb010c1fe425d804e0d2401382f70123001c5a14027804e3d64150825d04ca396c93b82751f723a3c1328e5b005a1de400382d91f2e099c1548fb71eca5a4c048809d06363ed42338f0b06063a1c1a094d9108a2124435838b035a3f1410e8ea903d603f480042a184ba009c7478f591f72099472d92770542562c208866905523ed47dd843f1eca1bac8178fb284bb009c7478fb905f249dc7ac825d05430e547db425d8dce001c7ac87150e1a3ed47dd82a905ee186c3378f65013a0a844b48bcd10961314b4f409186ee00b418484410a1a0244091926884b70c545144027804e0bd47ac80070256396c1dc825b1685081e0038d24804f009c15e8206804f0ab415e80270e1a1c3c7dc8f591eca3cfc7db8fb50cea186412e8229078e41a47d982f928b63aa2013c2f71f723d6479f8fbb000e2d0c5e6825b04ba0be472d8fb712d21c540138fb509a22f1a215c0590cc5108e3039052884309643158dd71b5e093c1d6877300b61f142c2868122c9096631086e10dba0eec341929920a5080e10182591c823d3a12cc25904b63c7c79a42599c720964727441d8cea20fa20cce591c1203f470a4069968a01a449642a38c8a0a8a206c6190bf218f4a1a94928383109c27391f2816307042a240af816202ba1fdc40d07f5104e2de8293277e51ec82a44118c0e4142206c10b020a3a32205c6210c0e199a204c02d29d510167ff835a87fb005c0364151841605421fdce09021239821efc0ff020a39aa1e6d0412ce50f1e20e836a80030f1c47288e9209220bc4718f2f1eae0004a5743c98bfa525cbdb43c78bfa59721e2c10b11d90f0e33a906887831f54440422984520ee615e8f3e876f117423d8d151f6508a61568f650cea11741d08e5b297a3d6412e94bd1eb218641568f650cea17d48348ea9009630642518fb50dea1a8447288e9209220bc46f8f2f045218f4000913d200d0e862fa845d0afe20cc41a84810fba58f43508fb30dea11ec7da4375882e40dc3f0857d2f7e3ecc21d8fb48693080c181410da93620ac82480431e1604347d88341047d0c3630b8e5b08ba11f423f8fb51f66408c37785f71fbe58f2013c2911e7e17f4337845d055a3d941868f590c36009c754927720d1009e2fe804b084e0dd420b843f1f6a3eccabe8027110e0faa186c843074e3aa47da88891a9255f210ac8431d522224422882f042a5eda08fc11f1e15090607d9488808f3ee47db845d08f6011c2fa8f7b0dee11741868f5904c618641d88348808f3ecc7dc8fb71ef637946f48fbb076e3d6413186170cde17d437b84850b5e108420c88e511d21f7482488c10bc6237c42a824104861b2c3af878f0c7a0b941d0804726be4a6a1dbc12d005a3ee47bd804f0502024420b83170909048e02581228613110418443b584be3e5a1d9cf65076319d49e4883e822f07ec08b42e78df2040ca4382e7209a521212bc2570bfa55f447288e9209220bca5780011e5d0eae79f80271f723dec2fe83a71eb2095c79788350fba59747dd8ead208a3d921d3c04f05120dd21d2c48f0dbd00eeb2e96730b5e17ec7ac8fb71f66189c141803b08764a2cab5873f0cd50c8623d8fb30bf61174b2e88e511d2412424690372ce658f47ac8fb70c4e0a0c1598f652d460c821d1d0051dc904960928f0a872b099c7cb438388d23ecc21d9038870309f47cb426584ca3e5a184c70b06110dfe0938f0a8273015465e4029827200a2193c2bd1e7e0ab47b285c11cb60c147da83472f6e20ac24683272d463aa2193c2bd1e7e5edc41a88c31056123482485fd055a3d94a2d81291f663eec19394630a1e3d6420b884306863eda1bcc2771f2d08ae2fc86191f86236c46e9049105a090c000822a864b52dc001822a8437396c7d99023003a17dc59388e1296904e61bb821b1f6d00a61568f650bfa19d41bb8fb70052105c21e8fb3064a238c7dd883511860d0a014c3771f6e00a409582ad1eca04e43878fbb0c2e0bcc21380911d52013c8348f5886ef1c54220813883fb09541598f6503fa0da67db831784f23e5a0fec675025a11041ba850f0a0e109c02786e70e16123c7548f591f765a8c43985ba83f33dec7dc948f1f6617ec1598f6503f2105c22083691f6e3aa437b96a3294221147ac88df0c7e185415141f9825a0acc7b28f7b1f72143c283848f062e3aa40fe96a31f6e1c6442286d50faa0a8c0fc41fd8dce0a3c1ba870b009e) (ReplayFast.packedGroup 6 0x412403586e90dea3eec7da8d691a623aa2035d6c7106a1f742fa840d040e006405d94990d4619c486540219eb200047db8619000e3ee400182551cb601ac7cb80210dce1ba437a8fbb1f6a0aa47b283c31d520bc4118851f09465bc454a885706263e2419f8c6880d7015c74780011f6e3ee400182551e7e5b1c41a82f305e20b543ee81171d52529c7dd86e90b5e02ec00c405780023edc7dc800300ae0ab4179820504523eec374807c80af0af472d8fb71eb2095479f80210dd21bd47dd8fb5055a08a40948f6500ae3aa2010c2f300f900060038fb900060954000865b0c9a197c0108f7b00d61bb437c8fbb1f6a043474782d705a60a3c0fb8e5b1d520f7c00b82e3109e1f9cb26811d88ba07fa086cfb900423dec03586f91f6a1bb47dd80030002197c32d825503e60a3c72d82b3016e3aa408e90e6816f3dec0038fb91eca19d4150406b8006000432d807c8043000c000865f0c9a196c3bc8f59000e3ee412a828d0522043479f8e5b1f2e3a3cb638021008620ac418883305e20b54824886d0fc6045c754806b05763ed40fb94c11f7501ae00382070032341c05b93ed00ca1f34469838f0722074c0ad830703260522000c007000609541328f7b00023a3c16b828f1cb60414035885105c501ae00382651ef63d647dc80011d1e000c12a82d7051e396c12e8fbb0c42005c082804305a61f841ba806b205206b43858f0b1bf2088a000c2651ef6001c7dc800304aa000437386ed0df23eec7da8621006a3ecc2fd81f3051e396c814801d082e095c754811d03ee50847b2845d0cea0fac441848d053d095e00e80ff1fa22c9a0f9c0351f6618847bd80070006095479f88e3105a0b3c42781f71d520b8c78580f701fe088c72d82e703e500060038f5900020a3c72d8f970086047c6938f7b000e0954172823110a230e43ea8365047d047e1478e5b04aa19740218f7b000e3ee412e82e51f762144427870b0faa23547da82430216047c16140019f723d647bd83151d52095479f82cf00f6396ca3c845d294e3eec0008257006a3ed203dc5fd000e006c12e88ed1f76042c7da870b00f50c5612a83151e7e0a3c1a58e5a862b001c2fe82e510a2213c41787d511aa526c4718d311cb63ecca42845d1c7d09967ac80071f7237946f4800304aa0a341488f3f1cb63e5c021810d1d1e5b1c415883305e60bc416a90490fc6099408b8ea905763ed403d8fbb20f23ec41178f0a8577041cbdf84d5136d045eb6388330fc61fac00d8587022e3ed2132d6c71056006c00382071a4e00642ca85510176041c05b85c507921f3446386730ce2074c2b8410d80063d641328fb9051a3cfc2fe8f970522396c12a810c84cb0a3479f82911cb63ee412a8ea900ae0ab47b2426393b237cc4a5422b867e25e210fc121127104b682d9672824741ec831411f88ba521208bc09b01f25a2c05f841708ba143a03dc62103ed015e83d882b2f6d009e0138e8d01f23a9a013c107020239aa00cc0071371000e0138fb91eb23dec00180191f6e1bdc131805700f600b408b8e8f05a6047c1208ea91ad2048c7dd8417043e121208fcf7b04c63a3c7dc86f71f6a0424a44895d023e3aa208bcf7b1f6e098c0018fb90dee015c03d8b850bea07e41598fb51eca045c33a841706cd01ee7bd82631f721bdc0038f3f05ae08ac172841710a2109c3ea84031d51015e7bd82631f721bdc00386191cb6015c12e8fbb00f63a3c169810529120aea03dc263006601ea02bce5b1f7217d47bd86f7000e3cfc02b801b078a3ed200cc0271eb2000c7bd8fb9076a006472d812d16921be43768fb506123eea096c0191cb63ee47bd8003076a3cfc16b82651f6a11040968035098e3ecc173c45d0755099637c8b85022e105c21f836b1f65045e37c8b75084e13241738ea88033000c7bd83b51f72001c08b80191f6a09747dd8423082e10ec7d983151d1e041413287e50af90c5600c8fb5000e0ed412e8fbb084610ec7d9801d0bf6105c1598f650cea0a8475484a3023a142c22e83eb000a220a150c0ff293d006602183b5000e1be40858b85079a0bb47dd885108461f841ba841700da01bc00c8ff91125045e7dc8f7b076a001c79f82cf022e5edc20b882b106620b48248481109e59cc7dd862120a618147d9856b1f6a07dc75480ff05c5097637683cc822f010c7bd8fb91e7e0b3c00d97b7105620cc82487e32ce601b45938fbb02163aa431081f71f69000e7bd8fb90dce000c3bc81171f6e1c8438c86190bea098cb77863d1d52236c824848d054209746b481f91eca52fc74742a19102396a08bcf7b1f72001c32c83b5022e396c18a870b1f6a0a8474782d308ce0b9c15dd4a71d510a867da8f7b1f72109c75482e708ba0aea08bc659076a1b9c1e68fbb0e163ed408582ed10a220bc81b97b70ad63cfc7d988410e7e20ea001c6e71ef6000c7db87210e321864131811704ba07e474782d31ad2119475441f9808e07e212ecf7b04c6001c1678d691d5209168208402822f3dec0018fb704c63ee42fa86190e421b9c72d8057022e03dcb0884fb20723ecc811825c822f1b9c0018fb70e4218647bd826300ae396c02184b31f7217d46f28de9000e045c7478105002e257c4ad8b5d05da16542a8841b10a217143ea87e1118e401c250806a822f3dec7db82631f7217d430c87210dce)) (q (ReplayFast.packedGroup 6 0x8679f8fb9000a000c000802705ae00847bd830b1f761bb45a440219f723dec2fe830b1f761bb40038020804f3cfc1358f7a80431c6438e96a5006a0e9c7548fb31cb603fc3d740059e7e00147dc800300420ab47478001050a396c12a82f305e2529c08b8ea880430bbc00082871f6e3ee47dd86e90cde0a1472d82550006001c1798d25055a3a3ca4c949508ba105c17882e0800b0004001830b1e7e3ee47dd8005004e00847db86e905ee2d22010c00100063ee442189bf1d52396c17b82ad05ea045c7474005800e009c5a140039f7237ac6f38001000a1b9c00180211ef61bdc7db828300b1008600180050dce3ee46f58de7000209fc0108fbb297a375c72d80591d523edc37a8fb5008e0e0417a82bd140e3a3a023c27f1ed20c0a010c27f0dce37ac6f386e900b23eda001c2cf00060bbc79f800100060a1472d8f651f720a1c7db8675000e0b5417883a1064e2f32001cfb91e7e000402382d505ea00847dd862b0006093c7db82291d2d00860028f651f72008400040279e7e009c00040479eca3ee479f80050dce001c00082d5008e2dac0108fbb297a0c0c0658133060a3ed2010c6e90dd63edc7da83a70041011e16a804703663eea023cfb9000a000437486eb1f6e3ed41d383468043085472d40059eca001c7dc80010042001412a804704fe0a047bd8e5b07c20f6405b8ea903f6016c747809d020a005ca4682ed1f76213c3f380bf08ce3ed4093918480b7046403d4047800a008417782ce80530b94428884d105e1234192401990a220bc942400580323d947bd800700523edc02382e5000a2132023c3171ef500a60008029008e37ac6f38058808f00647bd80291eca001c7dc800105a6016c6eb8ea92d46123442682e505d2040c07f8fb51cb61c2c023405b85a63dec38c871d0c4e0e9c7cb8e5b206a09dc05b8ea880330004010802905ee2d246f58de71f2e0bd402c8fb704fa006472d40598c0e00fe02294e680530b3c0108f3f00020bdc5a480279f2e09c4139803e8043001c000802104aa009c13f828305023dec72d80b705a63aa4014970f0e423ed4085829d137100a638c807c804f00847dc8f650cea001c0008f3f05aa0b3c143828505e60bc47db8e5b1a4a0e8419340219eca001c7dc8001005200847bd82d3004e375c75496a3091a213417282e901fe040c72d8fb50612011e02381fc804f00a401082d31eca3e5c0038f7b0002009c5b6827904ee00fe7db94d31cb5009e7dd80331ef63ee400087190e3a0e9c72d82770642216c11294591d5100860148001004e18aca5e8dd7049e0934754805b00b23e5c72d80071bd6379c0428b6d004200fa042ce5b000e1c343878fb71f6a09f408082f912b1009e0148f65000e009c5e7403f84fa3eda013cf971f763ee433a800700020af474782f901261de41518e5b004e3edc2fa861704fa256431e80bb2559009e421871529a23aa47da8027007e0212049c00705f23e5c6f58de70002024c7db80191cb609f45a140939f76001c31388430e2a181c3338ea91f6a3fac2488bc880533ee47b28675000e000479f82d5059e00a431594bd049e396c0d980aa80533d947dc8f3f059e0b542fe86750002024c350845d1f2e001c0148b6d060609c40958e5a81572db41e482f908ba3a5a014c0071f72000417c8e9729a23edc38b827300520c9c5b540939f762394474848d105e2224754811b10860c0c7db8717038215fc72d40918e46551a042c4912a6901ee02a81fb2b1101ae0fd94c280af536cb49813701260cdc8634049850611040169548804f009c20c40458c4e534402d842a8033006420440218c0e198a00cd09129ae067c84c4003850e210c3868daf29a206a402d842102663a5cb6983bb0dc23fbc8294001800609547dc8f59000e000400c8f7b0042015c74780451f6e1bdc1228ea9095e0432022cfb91ef63a3c0038255008a3aa405582d7051e396c12e86e31f7501160038de51bd2095402280fb0136419c428884d105e1f543f087ef2d8e34c4024823f01b63cfc30e81d1032e0a3c72d8f97002e533419f87cd036206bc3eb880080af3d6402b82b30529015e0528f7b1f72095402b86e70dda1be47dd8fb50c4207dc75482b31ef600d47d980071e7e238c416884f1e160b8c09880ff1cb6348c1d540579ef6095418a8ea905663cfc03d84af1cb5008600c8f7b000e3ee400182551eca19d40108e8f013a520c2ed948b091a3cfc082884d1cb60b941478432804300647b28f7b000e3d647dc800304aa00847db86190bea1bdc02b82450762396c7678ea88043006416780b51eb23dec00080071f72000c12a828f1cb60f841ec80b704ba0e740908ea91f7604648c28fb50df2042c08f82628033000417780028003001c7ac8fb9000609540008fb70c3217d40108f7b0dee01ac74782411d520b5c1698231021a024461c8f9702120bb400c8851010a237c531837d0c79042600381091f6a3c2c11797b51f6104360038e5b020a0bb41e0885080d700047db8fb900423dec37b8f5900060954035810d03f21c847da820705663ee47bd86f70bea18647b28675076213241b3410d8002008414a800281231c846b4871880d7000401082990005015e7dc8f7b0dee001c04840219f7200047db8f590c32000c12a80571d1e00841458f3f2d8e20ac17982f105aa) (q (ReplayFast.packedGroup 6 0x1f9cb8c806f017e3ecc0d7845d0745009e12a80330dce3dec00e8e5b000e000475480ff00d63edc0138fbb0e3e086c23c82eb010a214441787e1056a3cfc00d8549164e3a3c20b82da804f3aa47bd80ff00d63edc12a86e7000e00043838fb5084a009c7b282b91d1e5a2c3f1885305d5009e7548f7b01fe01ac7db80010e0e3ed4212804104aa1b9c003809f05d6214442688df0fc21fbc320968b164e01bc06e80db0ab2057c24788bd2042009c4b7406b84aa000438280a51f7500ce7bd801d1cb600040358fb704f600cc08b80d11bae0f847dd86f1170a046c4ae810502163a3c7da830d0076467c97d411b841a084c54c8a050316154c941404982320002019cf7b1cb601ac7db801d0002045c0248fbb00663ed4212810b0de2185c13d800705d62fec5ed8851109a112c46f87e1118252d403785d90d9a49fc25b8bb907e22f92019c001003a045c0248fbb1ef6396c0358fb704f6046c07b81051d1e028418680cf00660a6a08dcf7b000201247dd86f106fe25c2024c04907b1045e72d806b1f6e3aa408b8fbb1ef603fc13d80070de20bac428882f0002021408cc2b50afe3cfa08bce5b1d5201ac00e862b000219e47bd80ff00823edc13d80070dbe123c03d82b902133a3c04cc09b1456419a03dcf7b000e3d9404f80dd0fde418a035cf7b1cb60de400e8f7b1cb601ec7dd806b1f6a042c3798099016f3dec00e800107c20f6402d8e8f204a078204ccf7b1f763ed437980010c02189c7548491014a2dfc7f5866480d701ec7dd80b71d5201547bd800707c20f6409381fb00d6016c0768f651d1e026408294ac816f01ec7dd80010c02189c7bd800701fe029405b8664814b3dec003800105063cfc7cb83d9010a0ae48388e8f1f12419c18e94ca810b3dec00394ab1ec901ee3138f7b000e000433c83d900f63ed46ec86df0092042c1d6848f1d52079c1298f65013e0b8c3f981f480f700047bd91331d5203fc00091330cf218043138de707b202146ec914126ee4f9200ece5b00023d6400e80a50e121c4c7dd807b1f6d029600e86e71eb2396c0038f7b04c202941e68fba814b3d6472d801d1ef602947db861904c2010c00380010e0e3ed40858100814b098400380010e0a1c447dd80a51f6901ee1578f6500f602ae1628e8e80f709a400082ff20750076000801d057e080a02cc621165100767ac8e5b000e3dec13080591f76186cb3980a5107220f47da882d0fc600747db86f1079900767bd82610086001c000810101ee0414747847d003901667ac805900f6396c7bd82610086001c0558fb70c3204247da810b0df6043621282ed294601b2084c2610086001c000810101ee0414a5c8e8e8203419412140ab9ef609840218007000202ac8368fb5082e042c7e8806d80025efc0368e8f00360b2479f407b9cb63dec13080071d5203fc0848fb7020201ea084cf7b1cb603fc130800720ca100a080c0010cf2180441b906d0c421b7c33c8fef217e51d205bcfd10125016617780591cb63d6405b81011f69029608580a482033dec0858f7b04aa010c003800105c62144426882f0faa123412185d70bba526c79f90251eca520c07dc2c91d1d02de02c8f591cb60a647bd82550086001c00080ab1f7659cc41c883d209220b43f1884d016e007423e8e8f020a0b8a00ec0010a1e105c21d8fb3003a01b40828e8f0592238c79f40b7824e0f82055c67909464bb202cc2ef00b10296379812c80b301647544093882e10ec593801d1f65021625986791bb2188433086df1fde13a4a3a897312de49143d6855112ca0e746c5821e80b33d647bd8e5b01fe0164149407b9f764194b39405984aa000415a8057800e048c7b240498cf218ac36e83ad03d1011e848862d009e53443c2403b88fa143a013c7070e0a18acaad954305020b2409f400f801e4ee2010d37f011d00161fd8e471d02041c7bb40038d7614da000c0011f72001c001800505523dec010825505060a047db8e5b0dee009c1598e8f020a0bb4428884f0fc21f9ca538ea9002e3dec082968b2c9a105c08e40279f720014000802105063edc2fa800305523dec37b82811cb609540038fbb0e32009c1f083d900763aa403580f7024e0bb47da8851084a237c1a1403b873a03fc5fd89710242084c0248ab0804f0014000802105063edc7dc800305521c647bd86f700f90086000800306160004002800305523dec7dc8fbb0dda00845a48001000600141548f7b004e3aa4b528368804f001400180011f72009c7dd82b31d1e00841548f7b0dda001c07d803b1f6620ec023839d02422fec4b88ab11b4e01268e98a1c808f0004001800505520f64013403b8bf61bb407d826f209a0ba2013c30b05523dec0038fb91f761bb45e780219f720aa47bd8fbb0dda001c38c871d2d4a3aa41598e8f01f60ba4428884f0faa23540108e5b007611741c140218092110402b4005800600147a180270042095479f8fb9000a3dec2fe800300023eec37680471f6e1c648ca80b50c2e19bc37685fd000e0b948278bfb10a2213442785a1105e237c46088d52f6e238c1a186cd2cba153c447404784aa3dec003828907c20f6472d801b11da03dc07f806b1d51009e002800305ae02943718005000e3ee47bd8fbb0dda2f3c7dc80051ef63eec376802104aa3cfc00380010e320a2472d90732f6d) (ReplayFast.packedGroup 6 0x142035c4070aaa16dc0cb875d2ec638ea00dcf31003501460038b048037006c06085a5201e0f449c6805080cb31f46198d03031e0d8c8f4401ba8ce006c06085a51fce01ac80590f909ee0f541cb83d100a20e4c0a58f010f8a1f1c3b8876d1faa420439492cd2a8e560c12888d11401009e1c980c0803701b44b9806d0182016c96f85a51fce019480590f909660e5c1e88c090b420e4c0a58f010f8a1f1c9c487550eda1b0c8408159259a006c01381d103c6204c40b95332286453c69d4027a7122c3c590802701c62b842ab914f0b660d8c4038d631171019603680c100b64b7c5dc81631fce28b4baa88172286019469d8b210316453a036c0c100b64b7c2d28fe700d6402c87c84f707aa0e5c1e8806d00de0e4c0a587c50f8e3c043b8876d1faa420439492cd01220a6c12888d1126e555c4aa406f872e25d2036c06d018201ac87c83d1072e0f5480584f700b616947f3839302961f143e38f010ee21db47ea90810e524b34aa3958304a223440c68b4e80db03041cb8bef018201ac87c83d1072e0f5480584f7096614542ac805b25be16947f385b90726052c3e287c71e021db4361958f2102056410092cd0f02162c22688112a8e560c5888b3515c62a6c0c783ee80d703041cb83930e9901965169755102627547698ab280b70304028c5c10726004a026c04d00a2404a02cc0771339015e0038b0080a7001c4a04049800e2bea021c69714890106409881d216259fa01fc053035500ee34c8e2e803b32dc6c8801c80670a4c1248fd48053062c0e8859b02c644b48af4027961e01944a6401da98a2b4a00dc9871596311c9718c5880331a640e2401784164c1a000c0190002006c00281250605000672d801d1f6a009c7db842500323aa400b804100020afc79f812f0afe5394036402780523eec72d80190036000416280271d1d00a600e801b0c42000483688370cf2180412c86df0ece3fbc85f867a803b396c00c80011d52005c00d8005000e00747b48018804f00043008deb1bce0abc15f8f65007e083c79f401d92b20afc1a3401b8032001472d80070002006c07b80171d5200740138fb51a0a041c2258e8f08fe516a013c01d1f6e00640008e5b0036001400382c51d1e02ec15f8f3f0afe20cc240963d1f6611e45e3401d9cb6006400d8001003a3ed408380aa803b0a3479f8e5b002e3aa44218f5900020abc7b282c51d1e32b47dd84a300b1005e00b80008037006400282f10379006600c8f7b000a396c003801b1f6e09ec5a1401b80320004300801b1bce37ac01f401b9cb63dec7ac8261000a001c5a180199ef6001472d80070002095400c801b01ee04140858e8f1f6a3c2c050847d233e00ec1118221019e3ecc20b819b059200c40408f3f1dca2e2c0b583ec8037006c0138fb51ef63edc37d8005000e396c2128d0708960f8c4dc8d250032007468c84b71a220fc48f88bb8803b3ed47bd8fb70df6001c2128d0701ce1ef458185971e15006e00c8255000200741418f97204a3cfc7bd8e5b000e0b34842801b0002238c1138fb3064611fc1d1401d84aa3dec72d8f59008600a400e8f648053010c003800105c60404428884d0bae1774417848d250a520c07d8f3e804f0064002837f0379006600c8fb71ef6396c75480ff04aa001c0138fbb0de20bac428884d105e123402488891ec9009e0138f7b1cb63aa407f804104aa001c00080330c56000433c8f7b01fe010412a83a500f5009e00c8fb71ef6396c75480ff008209540038f590c32040200ccea904aa3dec0028e5b000e009c7dd8029050600647da86f3179d0066000801905723cfc00d8f7b01fe01040038e8f0136419c04c8851109e123c3f087e70126141405f40299ef63aa47dd8e5b01fe01040038f590c360402013cf7b1cb63aa407f804104aa00140038001004e3d6414180291f6a006492482b9027e26e44db91e1099e3fbc4d940199e7e3dec07f80071eca527c17185d9003100a60008f7b000e00a4019d2490572123c08440299e7e3dec00382cd006a0b8c7d9972b10a1009e7bd8e5b1d5203fc0208255003a015c7bd401d800e000415c82b502020b8c7478f3f0bae49444284005800a0bdc002801d1cb6000401382af1eca00a46eb8843057e3eec7db8f3f0cee0b142bf8e8f10560bfc3e74029800a396c0008ea9002e00a472d803307023eda019c027003a37ac6f380010c0200fa014c027000a0bd44a9402785de001200bc0f90155001672d800700023dec01986e7002e09b413d8f3f1f6e0b2438287111d1e3eec00282b51eca19dca6a9482802f005c01986e71ef6007472d80070002009c7548dd71f76016c082810b1d1e3ed416487111e7e0ae47db85f900523d9202dc3e11bae5a9438f812712a5009e01986e71ef6396c003800101fe009c7dd808505d62144426882f0fc21fbc02d81191f6d016e02080010c021c447da849100da037420b841f01363ecc747847f25d1009e07f80410dce001c00087070e0a3ed40868fb6802f00cc3738f7b1cb6001c0008255004e005c7dd805b020a042c7478fb5233e1c447d982b905923edc2fb8f6500523cfa02dc0171f76009c12a80330dce02da00bc02704aa00cc3738f7b003a396c00380010e0e1c147da8fb7273a042c2128f9705360f8415a805b1eca3a3c00b809d05da214442790370fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x4204100801d093a1e042c5401d8402145428483f50b1605340be803906aa1d2a00dc0270e99005e02d80152c86005c00d92df072e010c00e9511042e5ce45dc93ff00462acc02080491356074405d972f26e234ea024c9872e5e3162020c1d118a23544bbb8d328047007400d821727fe54445dc805b2e72005c0a58f012c86005401181d10082504c5dc81cb130625e4043897e80830744a098b8e8047006c00e805b2e724b7c49f801b003a54445dc801500b6590c00b92df2e72085c9ff85d50966152c1cb8023008205ac05d819500dd010649d8ac31b7e503a011c09f00350076021805b002e052c00d8397002a16e400e80230086016c00b801b25be590c00a8bb90302010428197a900925d4c5388a3514ee29ac0b5807080935ea42818b1915962c844fb809d161d010600d8bb90046010c02d92df2c860104559975312665cbc53b40438036005c02d87671b4a020c70c404180362ee400a805b002e052c780839725be00a60149753142900a656089ed014a2c6a00ed0f90b465e5c00e4023802e006c1cb80232f2e01545dc40238ef2016c00b814b00360e5c00a85b900aa2ee487c85a3003b029c1ea83d102da17a484095470402568a00dc05b002e052cb2180150b720074b9c80290082006c01180570a2a402c2d19727014e012405987671c32576cac886cf0e1e0e2405782d0804706b404c97392c86001c01180b31b4a0e746cc81d123aa428cb374041802e0074014805b2e72590c00a804b0086015c0249643000e25a4003804080935c9cb21800715fe014c024805f1146366408940438296590c0038d0f13662bf402180d703a2402cb9384b319fe1304035877318fd012e00b801d0052016cb9c81ad002a146c021809902d6148445b881d2bf603ac0ef4043800e0142014d1c50735007600e80170ba2169c1cd401d803a006c003805b002e052c00a85b9212e00a4532804b00862ee42d197272f0a029c68489bb0be64582014c05b002e448c1cd401d8036001c00b802917725c9c8f397851492001c0de80bb003900a63bc801b002e016c00a804b00b207440149413013100a60038029079602849018c3280b3005402d8017000e006c3bc804b0a36060403b964315fe27a403e850300aa480c038804880ab1de405b404b8a36060403b814b000e425c021874d24064d5c76c83e500ca297200bc3930156001c5e880150732016cb21801703d60154b9c801b0096024c87c85a302f25c9c036874722561952025c05b002e001c1cc801500aa006cb9c81d12c86012c02c8d01136a026caef4059800e5cbc4ce404b80b6005c1cc801500aa146cb9c81eb2c8613f48b6857901e2012caf4853f0eda1d24328955e80ab07ac00391e717720154524802983a2001cad980290142461c1ce83851a1605b45b784fd115901560e880071a26461c52f4017800e01545739739002d015600d800700aa2ee48f38a1100b6001cb218cab00b6001c1cc97272f0a0cac96b900b096600540ce8059066a53c41f18ff5113a450c6348ca7037206f202cc0072f0a021202ac0071492001c5739765002a016200bd6cb00aa13f400b40b78a361d3204cd643000e0264514973912f902ce00381431375015e02b8093800e024a04fc05b25be027a055d0fb00b502969d38ad6810f1d740cb975c81070f442ea870b0f09012e8b6857b0af215d427e805b0b721dcc0cf95b929fa055c367804b081e020c04380b305960b04390408785560adc39040838cba191c1888e9c8097067c0ba80830391005e02d9643002a5b2c0a891c3002e012c2bc9479197a03bc74c823105e6179404382d080ab016cb218857212e5d7c9f0862b00aa04e481a8799287208c417983188143074406c409f802a2aa204ed00b177206040b2807081373ff48f64099800e30dcb978abc8127030c4b640858176267202ccd4f116e20740b1800700b2077a03ecd4f2ea6058c45b80eb2d0501ee1f48e0a80ef146c003816304b501c625a83e50a364f6477386c3224a57b438b406f817612cc2a593ff09d601bcb97968718b501be0e3927d164501b60e18c8880bf02ec409889903be570cae8405197c630d4afd8afc80835cbc655401d9842329c1be81b68037001c5e380158b4a006c93a975b037a001c00d975b28ce2f2400e801b0b4a1734259975b002a1d9c02881d11a8a243c02084c10f0e1e4c0038909196901067f3801b2eb601c200ac007002a006cbad8bd0803b006c2d2975b24ea06f4003801b28ce5d6c6558fe700365d6c2d291c322a6519c00a807d000e17046598051003a0e64009401d81ae0744003839b008200740f88825115201bc066849880831dac0cf8ce2802b006c2d2975b24ea06f400a804100a2001c00d94672eb632ac7f385a52eb61734259800703a21e4c06b8071098201ac3b98b9e8083169400d975b24ea06f40368051002a001c2d2801b28ce5d6c7f38cab01ae074400385cd096601c42aa863500d62f4c2d0804103c6056463487732256351402e888d28c24b72028c007003616948e1975b154900562e080130b4a006c93a975b000e25a403685c11fce169400d92752eb6470c8a9946700a20e640038cb5002a347cad6805e802b001c0e88015196d01be68680151a1501b600d975b22a601f2028c0071282012457f8b03160e05c400987890732) (ReplayFast.packedGroup 6 0x170408b80f709c100ee46591431192205446389d503a2058c0c592872dce5bfa00fd51f170d00765dc8547003a00ec070807702963c04091801f0f5a25ec4c5839d00e9038600e8bb900ee038401d80e3003e26ac0c2897a81c7306c46481d1025e130c0798c3081c3007403b8bb90076045c2e080e1135e25ec093816b0302087475940e180ee2ee400e803b003e0e3400e8bb90076306c464881500ee07442618c31024e159c5134077803a2ee401d8967004e0c04ba080ab00ab0e748e98a0e8077151c08b893f00aa2be40708abb029605ac78090e315a222dc32187df11fe50344f3803b26922bd201dc14b0b7a0c043b38e19263e576c88686af0da61c1438580770075038608b805515f20c040138df715a2038457a94332e82279a070c11700aa43ec57c4055822e007c57b83010a8e21c455d802700aa2bd43ac927f13ce084c8a683d680ab045c00f8af70a8e21c455d80272e8201544f34081843a038a01dc21300e60204a95803b02810206ac68275039901d60cb93b0803b02045dc812b01c201d400e81d1021204943d6839d272a30340c28c76824b2ee409580e1010201d400e812383a204bc2618b88821303840958081248a1d3200ec11715e624fc55d8af502d6007493d8ad109aa049203ac117021249143d6839d025a2aec4f3807515e9042609181d1021204be8808c2e8213130c0848a2681c30204095814b1772045c6d28f01073a0384acb931f219a04bc49f9243131504be1098e6f28be0732070cbb903020384096c1d1025904ae0958da712cd04b68e99395147504ae09580270102045c2e0812d043a24c4a2583da825b04b45dc81d10b8242ec7858005147604d49cd9394825b0eb4a35412b9772045c93f89e680030f6c1ec8135000104a65df8185171102065e18bbd0102047c5df812902562ee42a3951f12ce21945ce412b9772306c46588c50eb23dc45d94129977249fc507412590ca2ba2090c117156d02065dc80810242049409393bd1861049e5dc85472a3e049c109833c824f39f49de8c0c824b02045dc8123822e3db2090c081177206040708c1b119220542b38a0e81c3045c60d88c90c86279c55d816325b22bdc1cb8ee481032ee40408967042653fc10996eb1b3e2f0c2a3811f1836547c46388cb11222ef48848213173a5734432924702422ecc5e08b4100ba45e4070845909aa18e43c486028243084cae68865248e2ecc5a08e03176d047e08b8aa28103015450740799fe2020403c411d87ca076208dc59505b904662649446822f001c0048bb080ff13cc2d483f100fe1cb40d24113804e384a01bc0371351043663d8d7719f9042e7818ef9067e3bca004cd9b001102b63b690808013283c004810b015a058444988cb228623149638bbe815b1cdc056410b97820024bd98a0e8213224c4648643243e30b2083cdff0031040652b8d77147503ee1f1930881df296c3c485952e9e29347fb952127da1314525823d149d00260048b8881d715446cb40e79126232440a88ef19e9030617c85010cb21cb4ba3400980120302071c0271e1501c6b4e83f100e1036e1888eba81b3009c2f38239019b1acca0e4009824237c40044059adb2262a004cbbd001201641d787ad1781002602c83af019a036c50780e305de00245df94331739002611884db2a42232432180270ee6069c1ac831100122efc06c921f0e8e2ee2071ca0f019a036c26d95211196450c2ca8bbf1bea2d0206ec0dd016a571cac040dd8b2a07942b790ca81b7033426d80590e7e2ee49cc88cd11ee009c1d783d905b25d24b5340d98be2443c2a086850cf20b3a066c05907ba259a02fc05f1315030e2009104817f009ca9240bd87fe177a05bc5a3071102ce01389a68157009c1ec40a5802a55ea050c0272751027e00a9414813b009c19c409b85e60a6204cc0271d45024e18d8e7e810f431c6d94085804e409a041c027286101fe0bb815480fb00540ae4017802e01fa03bc51909dd01c617c84ca80df1da48eb406d804e56ba035c0272a1101962d1908080bf51b44ab405980b202f4507405b85be27f202ccbbd1782283c02a8bc31126232c46288c921d2231c88485530b2a4e0c5df405789b613544cf40558e7e02b2029c213060239941de979c80a30934063404b98ee489457a40498e7a4e42021c24b1e9901062c983448077529c16840398a22166445d4037a16e267a017c6d70e3900a646288910999008e0d79157216d006e6a78bb8802b03041cb80c100b6006c3b392df002e00542dc86e5004e052c6d28f01262a0e741e883cf21f2403c2ea87852b2e04ec5dc857509665a3431890cd0ea217bc36f84ed09ca127c8298545030e008c01481cd00ba5a4c01792a1154e00dc6248447139100de01b89c7088e311201bc699171205ac75b402f8c962e3a014c1991e0206fc01b84128047006c2dc80c100b6009c6d283d1201e15d43b385d502964c5400b8785219a43e4acb87510bde1b7c24f8545030e139482984a309da2ee41e7839d1e02005437292df030200a40178413058e11244d68023129600ec494402f801e5c0cb4995a080475d4c505816b25ea24c200dc0c1072e030400d80272f2e1d3200ec75d005d006e0608397004e03040d0805b01824b7c00b80150b72006c28a900b21f2168c1e8802702961f143e3853f0eda)) (q (ReplayFast.packedGroup 6 0x4d248d09335131626bc0ac83ad029d015e2d48179213a149c4cf805701f500f62a895bf1196224446288c9102a0074038803d01062e249a49335175231ac0ac84d50311020e10985512cca56fa038c2130aa256fc46389d5003a014e0bc96f526da0bd47ae402f803a00940118551022e165449f8af7007a2ba40388af309f60c040298abb01062b44075875d06ca2be49ee8357097a1a340178aec810755b4ae68af92cb62a42038c117003a00f457485950b8618d426a88c9119623144488d852675014e013974080472f040128a0f028e008c4b3802700e20072011cbc10112074401288d7119623140298a0f25e6008c027897b0106303406e85130075020e0e8804f0296235c46389d5250e03448e9839d1196224446488150b2a150404180a10075020e3bc8fef2c19008e5078089004a235c46588c5003a008c04189a913163c44289899e8107235c4658891119220542ca80dd010650cc0508ba881bb235c46389d5250e03440c588cb2286232440a8551003a3c4484e84f517520564a5281b5121602d402e8b4105f604fa041d43318d5008e0448a0f004a235c4658891119220542ca80231352020c050899e81070074b29909c8047474c1ce818b004a235c46591430aa2007401180831765008e46b88cb1122232440a93350b2a008c5de4089804a045c46b88cb118a014c00e8af313ce24fc57b808915a23c442898ae88113045c9798abb15e600741d680dd213a0fc427a8159065e242c8cd80891521037608b92f315761654574880b1522235c46490e9102a0372041d09d07e213d40ac808281434cd4011c4d50c6a426c2a8802280a7009408b859511ae231c46488cb221243a4462805301c626b467a8a5919fa39348e9818b16c60e749d680a1185d038e2ca8117004a235c4639109119243a446588c500a6259c00080ab828e468452d40018b82009c50791d3073a0002029c55115f22bcc9c18af6804b007408b8053004a077405589ab15ea13ec109956d007a3c5463b8cc3097a065c2a78cdb250603448bd40ab822e0074029802503ba28b467c8a5715ea474c01c839d073e30b2012c053004a2efa041c1b5065e017492a40258b7a007428a81170ece1cfc0a58da5262a3c041ce8083263e5a3486693e5004a02a410989668153042c7818ef9181a01ce18f8436804b05dc39d85a9127e084c7378073007a3fec01281cd20a602a409e4083803a1cfc6d2839d02963c042ca807503a2474c0278a3b249e10dc4ea8159118e42742e18a4a80eb045c4f38abb27562b42029c075177e045c04180ab00a626ba055c0830242074467e89af14b60c048e98039073a02ac6184083803a045c041864500a626b43c4807f0196267a041c01d010603844d68a5909f6062c53d8b630e7e520461740e183a216543c4913f22320e74070830112cd038605580e1181a00e451d40e181564f04065803a8107007408b8af713ce1cfcbd98aba80eb2efc5e1808300ea2f040e88595227e1e2488c839d12ce0bd41098e7b0172035e63580cb8a9e010205cc2131d8a41f486340759782020c0e880c3009e01d4498803912f501d600e81d10b52032c05c803b07e2060c27a80748173165405c403b8076308a061c73f0039020e00e81170b2a24fc57b8af3010600f457480b98222170a041c0cb022e2bcc00e85a901061cfc55d4083822e279c44988c921d21e242ca8039260a15b434692ef134a2bb203ac72d07e5013e52a80e7185500ee5258cc500735cf4449401d803a2ee403a8128803b047c00e81d11772151c01c804f0105007600e8039248a2f0a00ec5951772151c00e85c7007200ec05c802711a61ffc46588c5118e442407b8117023e07440618bb509a202ec6488bb701ae3a5cac48ccf023a0e745d983e7272d035e5da8e9309ce4d5c6398bb281871d6488280c30f0e2edc94d84c501ae0e743bf877b2aa64e745a040b980ea2efa01dcbb921c22ef45dc801d0072047c0e8804f007601d405c8bc2809f49143d6839d009d02e60ac85470b2a171c46388a313aa1ecc8558047177e2edc0cf80b9168257940b740b989b605642a385950b8e233447b88d30ffe232c44888c505be417405c86c31766328c0e4892b176902e626b918c80772ee42a38595003a171c08f803b141d01d65dc910100e9020e2ca804680ef00445b040759d3600e65dc9101171200e45e0404b809633ea01ccbb9023e00e42a3859503a201d4023804f05ee0e7406c816c80eb2ee401c8dad05ee37dc5e1403980722ee42a385950b8e232c462807500ee151c5df8bbd173a5dec3ae85cf02b23dc45a08083176501de01c811f00ea2ee46d68bc300ee2ef45dc801d05de0b642a385950b8e232440a81d10172233447b88cb1122231426d8547177e2d048f88637231a1dec381875b0eae1a6434a868f117d01de0cf83ad01b6160c0138eb10e922734aa240498a762f0a01cc11f00ea00e40e885951772151c023931f009e0e74024404fa72a2e72023cee1178500e65dc8d6f00720bbc02383d32c69011e0cf876b1d8a0d7483e819f008e072201cc19f0ed607442ca85470b8e232432190e9118e44244ea85b117861e2429d8039073a3b141ae907d1d8a0c3c0cf80270392013c196858f0f42117c3468bb505ae044ca704075823e00745dc8547183600ec5138027003a) (q (ReplayFast.packedGroup 6 0x11e4670402f932603b2013c2df12c900961fb86108047028c19940198cf20b4a002c3851b7100065e08117154600640008005004600945df963b004e23244658815118a2e246bb933502b200bc08d898a805f03d463596392e0a2d02012c019000200140118db1177e58ec464881523424cd4669802502b2084c8634019800207440028019171200e40804019800a074400080191b6202aa013cc251aee31b2012c11b135d0066616803914ad00060128005000207445df963b118e275405a8df080030094000801d02f200142ca8019177e58ec46388c913aa009c01784d101762ef434c90e911364ce2017c9a900be262c118875d017e0664af18036804f00741098052804b00740008027242a084c0e88005004600945da8bbf2c76231c4ea910905ee0364024839d033e036cb1d88d30ffe231c88481792256017428a89671786134405d84bb2556043c5db86c301a205cc0b4906b0be2322422b8adf0af215ec29f868b02ae0d7415280792125009e0bc912b033e14542de8773075a372484f80db2132093ca85874700e100960028bbf2c76232c46288c921d2231c88485510b2a2ef49c18bc2800301546f88055004e045c2e083db0002087200cc023176900165e08005003a1cfc0a58f010ece36940118515022e00645758ad1263e5a340ee90cd0dca2bcc9f286991f4e3e3419f8f608033007400281dd003a001439f814b262a1b0c6d2839d1e021d9c011851500324c7cb468631219a4f940548213176a011c26786fd1c66548200cc1d12296013c51d803d099e447c9274005978200740118117000a030c00c80250c8a00bc5758af915a21e243b0811b127e0c04bce839d01821edc5748925225e0462017c023000a030c00c80252d1a020c0178cd3023626bc18082132f3a3c0c77c839d00e500be0e881170b2a1e249f99118804b045c551802519a60a5c67b4025a44a31b40208ba8803301d40e88083007200ba002c5c10ed6030c012819f00324f04bb786451cca084c01d8ec506b642441e88004807741f48188077039100660128023023e00646698cf7099e046ca9089af1192084cb31401983a21dac01185950f1244641ce8bb5007602e45b99521119243a400c8047823626a201dc19f03a2007428a8865245a00ec25b8591089e54844d48c17118d00ee08d89a2804b030c08f80472ede00ec52d8c31004a2d9201dc01d008e1cb4322976f2782030c08f81d10ed6045c2e0805501c200ecab980f70b7e424410e8e30808f030c08f81d1008e296c01c8c30808f008c08f81d1018600f40278041899e041a01ecc2500722932012c55314c1008e5e0801d0b52010401e814b004a047c01180471e022e245df88d7219635dc46388c91af244c46378159015a1aba023c11f03a200f4011801d171200e4023804b11ae35dc46488cb1af22ea4462889102b2136c84e818918d5012e0128bbe808f00f40208025003a16a41d68a0f029e41f42c140419782009408f8023003a16a4023804103a2165467d88d72196231c4649131102a337c35c823b03c9011e012811700ae011c02591a10219011e08f81d1004a008c02b8039003a010467d8cf714b6235c26d88c9119635e4462889102b20624afb928c808300948d08bbe804b008c08f803d004a052c98a86c317b236941ce8f01003a1d9c39d8515263e5a3439690cd27ca02a41e88041086e3e5c0ac85fe80831b6c61340259782020400e811f03a200f40118595004a020c01c80ef0c8a0104023807f198d011e2a780468107064461840258102007408f81d1007a008c07b85a90b824f04bb7872d0ac6015c01c804114b62d940bb8025000a552493b404183a216543c491cd02a6010448789170a5a2754897935103d902065e08057023e008c00e8081010642740ac93351af2207446489191ce2473467b408383a216540418cf7198e31ec26d8e710a9e065c46488cb25062054874889101aa034c99a81e502b2059c0ad80f92f3e0f8c02087a308621e2c3c686950c65020e3c4922501ad020608f801d0102020c84e815920fa10dc1ce8ec481072f0c3c480cb1765020608f81d100ae008c01c803d0b2a013c52d8e710f123fda02bcb89007b2f0402b801d004602043a385950106074404488d7118e2754050803d02da02d61ce924f17390286011808100ae007404488d71196224446288c921d2231c884808303a215442d481790a4e0f8c0d6831b08ba1654003833b2256017405084d7231a10a499b853128321dfc1c3886710d221bc46a83a90f124aac2d787a08143015c00e8179213a2eca044c01d0e7e2efa041c01d02f216a429383e3213a045c39f802715ea2ba446b84d711964cdc318863b15220bf411886b905ae0b3c062847b0dc61c6a040c023003a015c39f8bbf177a235c465801d02f216a484e852707c6136c9848bb280e316f41d6877329fa3724895909f0c5e59ac20a40578b82045c01180f7010100f62a88046805f296c9128a3a804b067c3b5976f1cca0f44762957320fa55240e44023978200940178023007a259c2a895bf1196231446490e9102a074400e87790b521654109807109f60c0402b8b892692468499a81e50f4631ec0ac80b50d1a5c1429383311b25015e1099654807b00942a8802f2b7e232c46288c9102a008c3bc801d0b5200f44d4805712f6) (ReplayFast.packedGroup 6 0x454c01684430e221592005c73f046214542dc804b00163f9c3a392f72b060084acd81a9254d008628a909d2b064bdc04781a92b35006600282ef00e60044015800f0b46145400a85b907b2544400c976f28561cb43b597110b5a1e14010820120fa14942f887810cfa008c005823305061012011c76b0b72519c2298351091600c42024021803201cc00780110ed61e142d680052e221cb4a15976f20160bbc00a83d929e200d42f8805d002a53c43b585a30a2a16e4a3383f90ca611d41a882d3054a1a1c0e78404803301cc007900b2a220014177801507b200446d8802b0b4614542dc801922a645b42758047040255e49a6878127f900662d1900b0a2a00542dc8019046a08cc011820125723ffc01285b91fce519c01040238466402c28a80650bda17bc3b787250aee091c6e580230b723f9ca3383512051006600a800b003200dca78402b802a08444d340259f8e0ccc16981bb054d0086966959b0041008e01184e50ab900861a882988033002c02c92cd00660a6a007c01100e6005400282ef00ea08c400780a51d125dbc10b8eb101b200ec0358f5f054e5a02007c00505de01cc0088075004208c400a8fa107b2085c1d680192856449c397800f013a3d7c3c080250cfe194cb404025842e001411880150b720bbcac082cf02fe3f1c0d184732f61003e00282ef00e60054008807504623e8410b83d900321cbc01083ad2856449cb8885b904aa0efc1a6830f2a5a003c0ed9595004a5604167941f0dc6068c23985a50b1637ec6fe8d7b1b8636dc37696a8804b19fc0274019800a0bbc7d0821704623ac41a9806d2ad2270c7f38018804308440594019a54e560a008c073000a006411880110042402c015817b005a1cfc012402da016168c118801505de454c8b684430e225552012c17b000a0bbc7d082110a2a08c42dc800b1fce1d1c012402b8b4608c400a82ef017e53c43a3800d006e496c05e94f6804b08c417795552b365274ac14021802a085c0164011800a00641188073002a0bbc7d083d9042e0844012801113860ef41778767277e4dfc953401185de3e841088217002a0f6411880bf077a003400882ef0ece00849df402580e6006400282311b9a0bbc7d082172a8602144e193bf254e00ac32e8fe7000a0bbcab48098803301cc00a800505de0f841ec8211004a01d41de800505de00541f082170b4650ac10885b902961d9c98a932526fe1e14a3b801906e653c200cd00b002a00d400c806880eb2ee4002807305de00541f0821703021f247724047802a0194a7885e92072011ca48402580e60014177801507c208441ec83bd00e60014177814b0e9a168c8058025015a0194a7887c30bd217b42f780692e4e454c385949080d3402c36f946709ca017681c800a804b168c28a814b002a001417783e10422085c2dc82010e524fd43c0858b004a590c8a9957908b5009680585150b724d64abc82531b960a4ca20829901224faa011c5a30a2a00542dc80650bde1c94a2e80af014e0b4a005c5a3002a008c005802480b3145400a85b9213a0804abc934d0f020a9c23b941c8047168c00a85b90886008c3084051aaee24e2027c2cd0ca6507a021c62b0c5202c414c402d82f2021a002cb41000a009e00a8072800b013c0398211000a259c013802d00862ee48838aa2808716b43b58785042e16e428a85a30e7e1cb4046856314a20bdc1e980452ae500b60278073004e00b41088ce9156500b60278073000a259c013802d03a2010caae839d00ba2efa021cbc3177e00e60208bbc805b018c10b8e89075a3c0463a83d90af21b0c16c85cd096657145de8bbf176e0e1431b925300d1009e0278073042e283a002c04f00e6084410b800505ee0f4c01380752db22ebc9f98fb0804f00141e9938d042e01dc0138ce91755009e10b96d900ed00161088217000a010c01c8059005a01440138aa103ba17ac5dc405185be018c1b680a1177900e63b38785125a00b401c91530d6a5b2450a8095289e284a002c211000a0ef41ec40058422085c02880810112020c00280268113018c1b68f7501420b7c5de408181123e5a028c3d9125a278477f8f7b0072590c50f80f1142e0dbc9db404387b20e7403a804322a61ad43228095049a014405b861317720204031802d0142097c72240818102264472f898e8103063c1b68097110a075c4a24043810200b416f80271562301c9128c04805b16e47ba8dc30496010c063978304ce392c7c180952d2e565401684411fce3a840678f8101fa3a0a040c08112e901de5068a2100ee287c50e863700d23e947f38145247a2852002c063000a028672b80952d2e565427e8ea502063e8a044c38506da265a041c08317560e147ba408386da3dd2040c965127248944bb4075944201d4506407f8ed24cb203cc00917f9010e6e28042804f009c5d4407786de287a034c09500d219a47294075944648944f0404f809e01ce0008bba80e3371c1f0405f8bce08d4066405d8316472c7f081ee80b733ec63b8cf3135633b426d81170b2a4cc457a4057a4061adc8a980b7088501562a8863723fa172a029ce270f2616f41cb85150b56029cab281d501bd013e00a8f0a809708dc00580150b460ca40124049a7e62f0a023c711088501063ac9218807b00744b7403b9fce13dc35c85a5056100e602d8a1c806f)))) (q (q (ReplayFast.packedGroup 5 0x5400d938b06fa2e2200ac00500120e5c1ec839d00064914a328015002e008c507940310460094603802917bd00960028003248a00241cb83d928ca005400b8023141e169c7f39253180e2fa44558bf0802f16e404f9203002e017c2c0879504621d3caee915306a201f42f986490135008e00c8009042224e40118559000a0e5c1ec839d28062084321802506fa006c4b14025abae59d45dc874512c5008e002800928ca24b200ac005072e002400c821128ca283c4b380150d6e027c90180570f2e02545dc941d2b1a058c88380671c5100860319770802b259c0028019001251941088a0f0b4e2d0403183851cae3dd404a96972b2a0b7c9298dab1d4900260048bba802749140094011a40e50fa004c009177e006410e8bbb0006067c0029245003a235c28a85ab0e8a231c8848011199e5c341ce87870e824a6c4bb8af928022fc40b9943c8023001400e92451786259c551875911ae231c45189d50e8a15440cf81d117122ef401290ab16822edc0088bb3011655840e4958502b200844788bb480231654b61400380060054008801904222a82008c015002200245d340118022008a00dc7450035005600a80030022006401582111566001400c82110b4e00c401689391562084455b8371271e2a9c92986e11f522aaa016c01904222782015c0110032087403c8019002208740158015000a0dc40168033006a00141cb8bfb211e2d1c79c83d8806b0bdc6678f7503f63a9407f929c806700640088009043900b600c8011043a00244b7402b8032004410e8009143500560018011003200141cb921d0f5a389c1e989e1002a2acc1b8929d1eea041407f8e8b1d4a3a5cac440158fda2532001c01503d60044002839700060ef46678ba907b20bbc506896517562ebc0208b54800700540f58011003200141cb85bd0f5a1e4c71383d326fa169cab286bb0d5628344b2910717721cc43a280a7000645bc790800f009a372a00acbbf03d6004400a83bd141e0dc40248f9c8047087400c4015802200143d6839d032e4db441188c51906283a008c0112eea0012008c01904120014a328011005a0074018802b1541004600c8209000a519401680310022008c00a4031877a333a016c019000a0e5c2de87ad0f260f4c00e85150b561d1439887410f62014c355916f0be2000c866804280572bcc49f805b1ce2232c46287450aa24d2455d402586f60152011ce71118e27546c14015980600545d4402189ba032200cd6bf000900569ea8c06802325944b7897327aa25da007d5ef00f603fc0828e6c8017278c6418ab8800b00141778073002a004400785a3003208c4a88900b0016) (ReplayFast.packedGroup 4 0x641cb80150b7200343b587390b5a1e14395800905ee0f4c00b4009800a000c1cb83d9002a0034395873728ca1ce40c0876b0f0a16b400c82110b4e16e400480130f7e004403f942b0c4e02541ad81a9005e003cacf8a511679004e1a7853d00de0042006c00500061ce400180150032084400d82f7000a0f4c3d682ef0b4e519400483970e6e0604b468bb90e561cd400680110ed201fc3c2809520a6189400980230f620abc15f82c500424fcc2718e5d1e823f047b38cad1d21008e2c2969109625f1c01f401380424fcc0094021959e441c51c400d8126192c0069442803700142d3839707b20ef498b9565270a4c7a00ac00500061cdc00e8bba802704547e040098012001400180150e721704009401787b255cc17780450a7a08b200ac019001208440028003072e4e4c1de83d905de005c39b94650e72005200bc05112ed00562718f9d2d1a06043df822b1f15002600280030e6e00f2001cbbf000a002400c9465002a0bbc4b38a0f000608445a08021070a0254b4b8fe7283e3a2c05d8aa8800700140049465002a0bdc1778967141e000c01c8b408007001400192450012519400a82ef12ce283c2d38b410ab2018c01083851fc6018404a4015801200641088aa3000a0e5c004946507b20e745078559280620844118643118a)) (q (ReplayFast.packedGroup 2 0xbd49cd400b801600043a2801c8017154400680050016045c55d88d7003e0044465400b800a0004006921d0f5a0e7446b88c711962754462800b03a2474c9278a24802328e4a248c1e801b0034007c001003a1cdc5df400d823e00146ed4009a3a6288a002c0032d320006013807100020394001c0050006) (q (ReplayFast.packedGroup 1 0x3c0018001072e0bd400580e91546003400480050ac2283a004c00305ea00041cb800b248a03a457c800d0002002c9228005001100360018001072e) (ReplayFast.packedGroup 0 0x38bb10002000c0028bba8007000c10c94fe800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32272 : (runProg 6 (evenMask 217) (s32272,get4 s32272 0) p32272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h78 h86 h87 h92 h93 h108 h122 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u17 := (R (R (R (R Z4377 u23 23) u29 29) u87 87) u93 93)
  have u81 := (R (R (R (R Z4378 u23 23) u29 29) u87 87) u93 93)
  have u33 := (R (R (R (R Z4379 u23 23) u29 29) u87 87) u93 93)
  have u97 := (R (R (R (R Z4380 u23 23) u29 29) u87 87) u93 93)
  have u14 := (R (R (R (R (R Z5104 u23 23) u29 29) u78 78) u87 87) u93 93)
  have good : Claims4 f s32272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3403,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,(R (R Z4941 u29 29) u93 93),Z774,Z774⟩,⟨(R Z1781 u97 97),(R (R Z5580 u23 23) u87 87),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2549 113),(R Z6715 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,Z3620,Z181,Z181⟩,⟨Z1018,Z5048,Z1018,Z1018⟩,⟨Z1989,Z5665,Z1989,Z1989⟩,⟨(R u113 Z2718 113),(R Z6973 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z360,Z3860,Z360,Z360⟩,⟨Z1247,Z5271,Z1247,Z1247⟩,⟨Z2094,Z5754,Z2094,Z2094⟩,⟨(R Z2865 u64 64),(R (R Z7358 u16 16) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4830,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1431,Z5406,Z1431,Z1431⟩,⟨(R u109 Z2323 109),(R Z6198 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z827 u78 78),(R (R Z4977 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1851,(R (R Z5598 u29 29) u93 93),Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z6755 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R Z5223 u23 23) u87 87),(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨(R Z2757 u22 22),(R (R Z7117 u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z385,Z3883,Z385,Z385⟩,⟨Z1315,Z5295,Z1315,Z1315⟩,⟨(R Z2178 u58 58),Z5777,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R Z2892 u128 128),Z7405,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4851 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1579,(R (R Z5524 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6330,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3179 u58 58) u64 64),(R Z7754 u92 92),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z958 u17 17) u23 23),Z4994,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1882,Z5619,Z1882,Z1882⟩,⟨Z2653,(R Z6797 u30 30),Z2653,Z2653⟩⟩,⟨⟨(R u86 Z276 86),Z3733,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1135 86),Z5239,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2056,(R (R Z5721 u29 29) u93 93),Z2056,Z2056⟩,⟨Z2781,Z7212,Z2781,Z2781⟩⟩,⟨⟨Z403,Z4774,Z403,Z403⟩,⟨Z1365,(R (R (R (R Z5329 u23 23) u29 29) u87 87) u93 93),Z1365,Z1365⟩,⟨(R u107 Z2239 107),Z5805,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u122 Z2989 122),(R (R Z7467 u64 64) u128 128),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z596,Z4868,Z596,Z596⟩,⟨Z1630,(R (R (R (R Z5540 u23 23) u29 29) u87 87) u93 93),Z1630,Z1630⟩,⟨Z2435,Z6476,Z2435,Z2435⟩,⟨Z3255,(R (R Z7816 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z150,Z3572,Z150,Z150⟩,⟨Z995,Z5015,Z995,Z995⟩,⟨Z1950,Z5646,Z1950,Z1950⟩,⟨Z2675,(R (R Z6873 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z330,Z3799,Z330,Z330⟩,⟨Z1221,Z5255,Z1221,Z1221⟩,⟨Z2078,(R (R Z5738 u29 29) u93 93),Z2078,Z2078⟩,⟨(R Z2837 u87 87),(R Z7257 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u14 Z471 14),Z4798,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1415,(R (R Z5369 u29 29) u93 93),Z1415,Z1415⟩,⟨(R u45 Z2301 45),Z5984,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3018 43),(R (R Z7563 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4923 u23 23) u87 87),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5559 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2499 49),(R Z6582 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,Z4950,Z809,Z809⟩,⟨(R u43 Z1801 43),(R (R Z5584 u23 23) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6722 u30 30),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z186,Z3639,Z186,Z186⟩,⟨Z1025,Z5053,Z1025,Z1025⟩,⟨Z1993,Z5676,Z1993,Z1993⟩,⟨(R u113 Z2726 113),(R Z6998 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z369,Z3864,Z369,Z369⟩,⟨(R (R Z1275 u17 17) u29 29),Z5277,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨Z2098,Z5758,Z2098,Z2098⟩,⟨Z2870,(R (R Z7367 u16 16) u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z516 43),Z4836,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1435,(R (R (R (R Z5510 u23 23) u29 29) u87 87) u93 93),Z1435,Z1435⟩,⟨(R u109 Z2327 109),Z6222,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z905 u17 17) u22 22),Z4981,(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,⟨Z1859,(R (R Z5603 u29 29) u93 93),Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3684,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1122 86),(R (R Z5227 u23 23) u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2043,(R (R Z5709 u29 29) u93 93),Z2043,Z2043⟩,⟨(R u86 Z2764 86),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨Z389,Z4734,Z389,Z389⟩,⟨Z1338,Z5300,Z1338,Z1338⟩,⟨(R u43 Z2212 43),Z5784,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R Z7424 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4855 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z5528 u23 23) u87 87),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u109 Z2360 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3183 u30 30) u58 58),(R (R (R Z7767 u64 64) u92 92) u128 128),(R (R Z3183 u30 30) u58 58),(R (R Z3183 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3524,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z971,(R (R Z5002 u29 29) u93 93),Z971,Z971⟩,⟨(R Z1888 u108 108),Z5623,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2661,Z6824,Z2661,Z2661⟩⟩,⟨⟨Z286,Z3759,Z286,Z286⟩,⟨(R u86 Z1140 86),Z5243,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2060,(R (R Z5726 u29 29) u93 93),Z2060,Z2060⟩,⟨Z2804,(R Z7228 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z429,Z4779,Z429,Z429⟩,⟨Z1374,(R (R Z5336 u23 23) u87 87),Z1374,Z1374⟩,⟨(R u43 Z2244 43),Z5819,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u122 Z2993 122),Z7506,(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4874,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5544 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6510,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z161,Z3582,Z161,Z161⟩,⟨Z999,Z5024,Z999,Z999⟩,⟨Z1962,(R (R Z5653 u29 29) u93 93),Z1962,Z1962⟩,⟨Z2679,(R Z6891 u92 92),Z2679,Z2679⟩⟩,⟨⟨Z341,Z3813,Z341,Z341⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5259 u29 29) u93 93),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2082,(R (R Z5742 u29 29) u93 93),Z2082,Z2082⟩,⟨Z2841,Z7280,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4816 u23 23) u87 87),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1419,Z5375,Z1419,Z1419⟩,⟨(R u45 Z2308 45),(R Z5994 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3033 107),(R (R Z7622 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4927,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1746,(R (R Z5565 u23 23) u87 87),Z1746,Z1746⟩,⟨(R u113 Z2508 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z813,(R (R Z4969 u23 23) u87 87),Z813,Z813⟩,⟨(R u107 Z1827 107),Z5589,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6736,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z190,Z3654,Z190,Z190⟩,⟨Z1034,(R (R Z5197 u29 29) u93 93),Z1034,Z1034⟩,⟨Z2006,Z5682,Z2006,Z2006⟩,⟨Z2737,(R (R Z7015 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R Z377 u16 16),Z3874,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1284,Z5283,Z1284,Z1284⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5764,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z525 43),Z4841,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1439,(R (R Z5514 u23 23) u87 87),Z1439,Z1439⟩,⟨(R u45 Z2331 45),Z6296,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3119 45),(R (R Z7734 u30 30) u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z920 86),Z4986,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1863,(R (R Z5607 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2628,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1126 86),(R (R Z5231 u23 23) u87 87),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2048,(R (R Z5713 u29 29) u93 93),Z2048,Z2048⟩,⟨Z2772,(R Z7184 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z394,(R (R Z4740 u29 29) u93 93),Z394,Z394⟩,⟨Z1350,Z5306,Z1350,Z1350⟩,⟨(R u43 Z2222 43),Z5792,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u122 Z2978 122),(R (R Z7433 u64 64) u128 128),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z585,Z4859,Z585,Z585⟩,⟨Z1617,(R (R (R (R Z5532 u23 23) u29 29) u87 87) u93 93),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6366 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3208 u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3547,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u81 81),(R (R Z5006 u29 29) u93 93),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u109 Z1918 109),Z5629,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,(R Z6841 u92 92),Z2666,Z2666⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R u86 Z1144 86),(R (R Z5247 u29 29) u93 93),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2064,(R (R Z5730 u29 29) u93 93),Z2064,Z2064⟩,⟨Z2816,(R (R Z7237 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z443 65),Z4783,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1403,Z5343,Z1403,Z1403⟩,⟨(R u43 Z2248 43),Z5835,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u122 Z2997 122),(R Z7525 u92 92),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4879,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1654,(R (R Z5548 u23 23) u87 87),Z1654,Z1654⟩,⟨(R (R Z2484 u108 108) u128 128),(R (R Z6534 u30 30) u92 92),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3319⟩⟩,⟨⟨⟨Z167,Z3608,Z167,Z167⟩,⟨Z1003,Z5033,Z1003,Z1003⟩,⟨Z1967,(R (R Z5657 u29 29) u93 93),Z1967,Z1967⟩,⟨(R u49 Z2686 49),Z6905,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3823,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u86 Z1239 86),(R (R Z5263 u29 29) u93 93),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z2086,(R (R Z5746 u29 29) u93 93),Z2086,Z2086⟩,⟨Z2847,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z489,(R (R Z4822 u23 23) u87 87),Z489,Z489⟩,⟨Z1423,Z5382,Z1423,Z1423⟩,⟨(R u45 Z2312 45),Z6126,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3042 107),(R Z7646 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z748 u16 16),Z4931,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1768,(R (R Z5571 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6642,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z823,(R (R Z4973 u23 23) u87 87),Z823,Z823⟩,⟨Z1840,Z5594,Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z6750,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3671,Z194,Z194⟩,⟨(R Z1040 u92 92),Z5204,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2021,Z5691,Z2021,Z2021⟩,⟨Z2748,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z381,Z3879,Z381,Z381⟩,⟨(R (R Z1306 u81 81) u93 93),Z5289,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5770,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2888 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4847,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u86 Z1563 86),(R (R Z5519 u23 23) u87 87),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 Z2335 45),(R Z6312 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),(R Z7741 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z927 86),Z4990,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1873,Z5613,Z1873,Z1873⟩,⟨Z2647,(R Z6784 u30 30),Z2647,Z2647⟩⟩,⟨⟨(R u14 Z258 14),Z3716,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u86 Z1131 86),Z5235,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2052,(R (R Z5717 u29 29) u93 93),Z2052,Z2052⟩,⟨(R u86 Z2776 86),(R (R Z7201 u64 64) u128 128),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨Z398,(R (R Z4770 u23 23) u87 87),Z398,Z398⟩,⟨(R Z1354 u92 92),Z5311,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2232 107),Z5798,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u122 Z2985 122),(R Z7448 u92 92),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z590 u16 16),Z4864,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (R (R Z5536 u23 23) u29 29) u87 87) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3235 u64 64),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,(R (R Z5010 u29 29) u93 93),Z991,Z991⟩,⟨(R u109 Z1931 109),Z5635,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2671,(R Z6850 u30 30),Z2671,Z2671⟩⟩,⟨⟨Z315,Z3773,Z315,Z315⟩,⟨Z1201,Z5251,Z1201,Z1201⟩,⟨Z2068,(R (R Z5734 u29 29) u93 93),Z2068,Z2068⟩,⟨Z2827,(R Z7250 u92 92),Z2827,Z2827⟩⟩,⟨⟨Z459,Z4789,Z459,Z459⟩,⟨(R Z1409 u92 92),(R (R Z5364 u29 29) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2252 43),Z5868,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4894,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5554 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2491 49),(R Z6554 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3324⟩⟩,⟨⟨⟨Z175,Z3616,Z175,Z175⟩,⟨Z1007,Z5040,Z1007,Z1007⟩,⟨Z1981,(R (R Z5661 u29 29) u93 93),Z1981,Z1981⟩,⟨(R u113 Z2708 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨(R u86 Z1243 86),(R (R Z5267 u29 29) u93 93),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨Z2090,(R (R Z5750 u29 29) u93 93),Z2090,Z2090⟩,⟨Z2856,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z501,Z4826,Z501,Z501⟩,⟨Z1427,Z5395,Z1427,Z1427⟩,⟨(R u109 Z2316 109),Z6158,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R Z7656 u30 30),Z3052,Z3052⟩⟩,⟨⟨Z756,Z4935,Z756,Z756⟩,⟨Z1775,(R (R Z5576 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2526 49),(R (R Z6686 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3410,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z775,Z4944,Z775,Z775⟩,⟨(R Z1782 u97 97),(R (R Z5581 u23 23) u87 87),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6717,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z182,Z3632,Z182,Z182⟩,⟨Z1019,Z5049,Z1019,Z1019⟩,⟨Z1990,Z5669,Z1990,Z1990⟩,⟨(R u113 Z2719 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,Z3861,Z363,Z363⟩,⟨(R Z1252 u87 87),Z5273,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2095,Z5755,Z2095,Z2095⟩,⟨(R Z2866 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4831,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1432,Z5407,Z1432,Z1432⟩,⟨(R u109 Z2324 109),Z6206,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7681 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),(R (R Z4978 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1853,(R (R Z5599 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z6757,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3680,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1067 u17 17) u22 22) u29 29),(R (R (R (R Z5224 u23 23) u29 29) u87 87) u93 93),(R (R (R Z1067 u17 17) u22 22) u29 29),(R (R (R Z1067 u17 17) u22 22) u29 29)⟩,⟨Z2032,Z5704,Z2032,Z2032⟩,⟨(R Z2760 u22 22),(R Z7134 u92 92),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,⟨Z1321,Z5296,Z1321,Z1321⟩,⟨(R Z2180 u58 58),Z5778,(R Z2180 u58 58),(R Z2180 u58 58)⟩,⟨(R u122 (R u113 Z2921 113) 122),Z7406,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4852 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1582,(R (R Z5525 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2356 109),Z6332,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z7758 u64 64) u92 92) u128 128),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3519,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z959 u17 17) u23 23),Z4997,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R Z1884 u108 108),Z5620,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2654,Z6801,Z2654,Z2654⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨(R u86 Z1136 86),Z5240,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2057,(R (R Z5722 u29 29) u93 93),Z2057,Z2057⟩,⟨Z2787,(R Z7217 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z404,Z4775,Z404,Z404⟩,⟨Z1366,(R (R Z5330 u23 23) u87 87),Z1366,Z1366⟩,⟨(R u107 Z2240 107),Z5806,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u122 Z2990 122),(R (R Z7478 u64 64) u128 128),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z602,Z4869,Z602,Z602⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R (R Z5541 u23 23) u29 29) u87 87) u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2456 u64 64),(R (R Z6490 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3258 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3575,Z158,Z158⟩,⟨Z996,Z5017,Z996,Z996⟩,⟨Z1955,Z5648,Z1955,Z1955⟩,⟨Z2676,(R (R Z6882 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z331,Z3800,Z331,Z331⟩,⟨(R (R Z1222 u22 22) u23 23),Z5256,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2079,(R (R Z5739 u29 29) u93 93),Z2079,Z2079⟩,⟨(R Z2838 u87 87),(R Z7259 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4813 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1416,(R (R Z5371 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u45 Z2305 45),(R Z5989 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u43 Z3019 43),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4924,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1731,(R (R Z5560 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6590 u30 30),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,(R (R Z4966 u23 23) u87 87),Z810,Z810⟩,⟨(R u107 Z1815 107),(R (R Z5586 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z187,Z3641,Z187,Z187⟩,⟨Z1027,(R (R Z5194 u23 23) u87 87),Z1027,Z1027⟩,⟨Z1994,Z5678,Z1994,Z1994⟩,⟨Z2731,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z372,Z3866,Z372,Z372⟩,⟨(R Z1278 u17 17),Z5278,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2099,Z5759,Z2099,Z2099⟩,⟨Z2872,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4838 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1436,(R (R Z5511 u23 23) u87 87),Z1436,Z1436⟩,⟨(R u109 Z2328 109),(R (R Z6230 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3111 45),(R (R Z7711 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z906 u17 17) u22 22),Z4982,(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,⟨Z1860,(R (R Z5604 u29 29) u93 93),Z1860,Z1860⟩,⟨(R u113 Z2614 113),(R Z6767 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1123 86),(R (R Z5228 u23 23) u87 87),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2044,(R (R Z5710 u29 29) u93 93),Z2044,Z2044⟩,⟨(R u86 Z2769 86),(R (R Z7151 u64 64) u128 128),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z391,Z4735,Z391,Z391⟩,⟨(R u122 Z1340 122),Z5301,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u43 Z2213 43),Z5787,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u122 Z2973 122),(R Z7425 u30 30),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z559,(R (R Z4856 u29 29) u93 93),Z559,Z559⟩,⟨Z1604,(R (R Z5529 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u109 Z2361 109),Z6356,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z7771 u30 30),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5003 u29 29) u93 93),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1889 u108 108),Z5624,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2662,(R (R Z6828 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u86 Z289 86),Z3760,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1141 86),Z5244,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2061,(R (R Z5727 u29 29) u93 93),Z2061,Z2061⟩,⟨(R Z2809 u23 23),(R Z7229 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z434 65),Z4780,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R Z5338 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u43 Z2245 43),Z5821,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u122 Z2994 122),Z7507,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4875,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5545 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6514,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3263⟩⟩,⟨⟨⟨Z162,Z3583,Z162,Z162⟩,⟨Z1000,Z5026,Z1000,Z1000⟩,⟨Z1964,(R (R Z5654 u29 29) u93 93),Z1964,Z1964⟩,⟨Z2680,(R Z6892 u30 30),Z2680,Z2680⟩⟩,⟨⟨Z344,Z3816,Z344,Z344⟩,⟨(R Z1226 u23 23),(R (R Z5260 u29 29) u93 93),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2083,(R (R Z5743 u29 29) u93 93),Z2083,Z2083⟩,⟨Z2843,(R (R Z7289 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4817 u23 23) u87 87),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1420,Z5377,Z1420,Z1420⟩,⟨(R u45 Z2309 45),Z6102,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3035 107),(R Z7633 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z724,Z4928,Z724,Z724⟩,⟨(R Z1754 u33 33),(R (R Z5566 u23 23) u87 87),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2511 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z820,(R (R Z4970 u23 23) u87 87),Z820,Z820⟩,⟨(R u107 Z1828 107),Z5590,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z6738 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,Z3656,Z191,Z191⟩,⟨(R Z1036 u92 92),Z5199,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2017,Z5685,Z2017,Z2017⟩,⟨Z2742,(R (R Z7026 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R Z378 u16 16),Z3875,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1301 u81 81) u93 93),Z5284,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5766,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2879,(R Z7385 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z528 43),Z4843,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u86 Z1556 86),(R (R Z5515 u23 23) u87 87),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2332 45),Z6304,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3134 109),(R (R Z7736 u30 30) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z921 86),Z4987,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1867,Z5608,Z1867,Z1867⟩,⟨Z2634,Z6779,Z2634,Z2634⟩⟩,⟨⟨Z244,Z3712,Z244,Z244⟩,⟨(R u86 Z1127 86),(R (R Z5232 u23 23) u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2049,(R (R Z5714 u29 29) u93 93),Z2049,Z2049⟩,⟨(R u86 Z2773 86),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z395,Z4748,Z395,Z395⟩,⟨(R u122 Z1351 122),Z5307,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u43 Z2223 43),Z5793,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u122 Z2979 122),(R (R Z7443 u64 64) u128 128),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R Z586 u16 16),Z4860,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R (R Z5533 u23 23) u29 29) u87 87) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6374,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3550,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5007 u29 29) u93 93),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u109 Z1924 109),Z5630,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2667,(R Z6843 u92 92),Z2667,Z2667⟩⟩,⟨⟨Z302,Z3764,Z302,Z302⟩,⟨(R u86 Z1145 86),Z5248,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2065,(R (R Z5731 u29 29) u93 93),Z2065,Z2065⟩,⟨Z2818,Z7244,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4785 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z5347,Z1404,Z1404⟩,⟨(R u43 Z2249 43),Z5852,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u122 Z2998 122),(R Z7526 u92 92),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4881,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1659,(R (R Z5549 u23 23) u87 87),Z1659,Z1659⟩,⟨(R Z2485 u128 128),(R Z6542 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3321⟩⟩,⟨⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z1004,Z5034,Z1004,Z1004⟩,⟨Z1969,(R (R Z5658 u29 29) u93 93),Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z6914,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3825,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u86 Z1240 86),(R (R Z5264 u29 29) u93 93),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2087,(R (R Z5747 u29 29) u93 93),Z2087,Z2087⟩,⟨Z2850,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z495,(R (R Z4823 u23 23) u87 87),Z495,Z495⟩,⟨Z1424,Z5383,Z1424,Z1424⟩,⟨(R u109 Z2313 109),Z6142,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3044 107),(R Z7647 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z749 u16 16),Z4932,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1769,(R (R Z5572 u23 23) u87 87),Z1769,Z1769⟩,⟨Z2522,(R (R Z6650 u64 64) u128 128),Z2522,Z2522⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z824 u78 78),(R (R Z4974 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1847,Z5595,Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6751,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1041 u92 92),Z5206,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2022,Z5692,Z2022,Z2022⟩,⟨Z2751,Z7083,Z2751,Z2751⟩⟩,⟨⟨Z382,Z3880,Z382,Z382⟩,⟨Z1307,Z5290,Z1307,Z1307⟩,⟨Z2155,Z5771,Z2155,Z2155⟩,⟨Z2889,Z7399,Z2889,Z2889⟩⟩,⟨⟨(R u107 Z545 107),Z4848,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5520 u23 23) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6314 u30 30),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 Z3145 109),(R Z7744 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z933 u81 81),(R (R Z4991 u29 29) u93 93),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1875,Z5614,Z1875,Z1875⟩,⟨Z2648,Z6788,Z2648,Z2648⟩⟩,⟨⟨(R u14 Z262 14),Z3718,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u86 Z1132 86),(R (R Z5236 u29 29) u93 93),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2053,(R (R Z5718 u29 29) u93 93),Z2053,Z2053⟩,⟨(R u86 Z2778 86),(R Z7205 u92 92),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨Z399,Z4771,Z399,Z399⟩,⟨Z1360,Z5312,Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z5799,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u122 Z2986 122),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R Z591 u16 16),Z4865,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1623 u87 87),(R (R (R (R Z5537 u23 23) u29 29) u87 87) u93 93),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6456 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3236 u64 64),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R (R Z5011 u29 29) u93 93),Z992,Z992⟩,⟨(R Z1939 u97 97),Z5636,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2672,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R Z321 u23 23),Z3793,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1218,Z5252,Z1218,Z1218⟩,⟨Z2069,(R (R Z5735 u29 29) u93 93),Z2069,Z2069⟩,⟨Z2830,(R Z7253 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u14 Z465 14),Z4794,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1410 u92 92),(R (R Z5365 u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2298 45),Z5962,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3007 43),(R (R Z7545 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4900,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5555 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2492 49),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3325⟩⟩,⟨⟨⟨Z176,Z3617,Z176,Z176⟩,⟨Z1008,Z5042,Z1008,Z1008⟩,⟨Z1982,(R (R Z5662 u29 29) u93 93),Z1982,Z1982⟩,⟨(R u113 Z2712 113),Z6947,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z356,Z3854,Z356,Z356⟩,⟨Z1244,Z5268,Z1244,Z1244⟩,⟨Z2091,(R (R Z5751 u29 29) u93 93),Z2091,Z2091⟩,⟨Z2859,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2859,Z2859⟩⟩,⟨⟨Z505,(R (R Z4827 u29 29) u93 93),Z505,Z505⟩,⟨Z1428,Z5396,Z1428,Z1428⟩,⟨(R u109 Z2317 109),(R (R Z6166 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R (R Z7659 u30 30) u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z758,Z4936,Z758,Z758⟩,⟨(R Z1778 u97 97),(R (R Z5577 u23 23) u87 87),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2528 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z776,Z4948,Z776,Z776⟩,⟨Z1784,(R (R Z5582 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z6719,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z184,Z3633,Z184,Z184⟩,⟨Z1021,Z5050,Z1021,Z1021⟩,⟨Z1991,Z5670,Z1991,Z1991⟩,⟨(R u113 Z2720 113),(R Z6983 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,Z3862,Z365,Z365⟩,⟨Z1254,Z5275,Z1254,Z1254⟩,⟨Z2096,Z5756,Z2096,Z2096⟩,⟨Z2867,(R (R Z7362 u16 16) u30 30),Z2867,Z2867⟩⟩,⟨⟨(R Z511 u78 78),Z4833,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1433,Z5408,Z1433,Z1433⟩,⟨(R u109 Z2325 109),Z6214,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4979,Z883,Z883⟩,⟨Z1856,(R (R Z5600 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z6760,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1078 86),(R (R Z5225 u23 23) u87 87),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2035,Z5707,Z2035,Z2035⟩,⟨Z2762,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z387,Z3885,Z387,Z387⟩,⟨(R (R Z1330 u30 30) u58 58),Z5297,(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,⟨(R u122 Z2201 122),Z5779,(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z7410 u64 64) u128 128),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4853 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1591,(R (R Z5526 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u109 Z2357 109),Z6334,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3521,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z960 u17 17),Z4999,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1885 u108 108),Z5621,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2659,(R (R Z6805 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u86 Z283 86),Z3756,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1137 86),Z5241,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2058,(R (R Z5723 u29 29) u93 93),Z2058,Z2058⟩,⟨Z2795,(R (R Z7226 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z405,Z4776,Z405,Z405⟩,⟨Z1367,(R (R Z5331 u23 23) u87 87),Z1367,Z1367⟩,⟨(R (R u107 Z2241 107) u108 108),Z5813,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u122 Z2991 122),(R Z7502 u92 92),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z613 u108 108),Z4871,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5542 u23 23) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6492 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3260 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3578,Z159,Z159⟩,⟨Z997,Z5018,Z997,Z997⟩,⟨Z1956,Z5649,Z1956,Z1956⟩,⟨Z2677,Z6884,Z2677,Z2677⟩⟩,⟨⟨Z333,Z3810,Z333,Z333⟩,⟨(R (R Z1223 u22 22) u23 23),Z5257,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2080,(R (R Z5740 u29 29) u93 93),Z2080,Z2080⟩,⟨(R Z2839 u87 87),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z475,(R (R Z4814 u23 23) u87 87),Z475,Z475⟩,⟨Z1417,(R (R Z5372 u29 29) u93 93),Z1417,Z1417⟩,⟨(R u45 Z2306 45),(R Z5990 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3028 107),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4925,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1742,(R (R Z5562 u23 23) u87 87),Z1742,Z1742⟩,⟨(R u113 Z2506 113),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R Z4967 u23 23) u87 87),Z811,Z811⟩,⟨(R u107 Z1818 107),(R (R Z5587 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z6732 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z188,Z3652,Z188,Z188⟩,⟨Z1028,Z5195,Z1028,Z1028⟩,⟨Z1995,Z5679,Z1995,Z1995⟩,⟨Z2734,(R Z7003 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R Z374 u16 16),Z3868,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1279 u17 17) u29 29),Z5281,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨Z2100,Z5760,Z2100,Z2100⟩,⟨Z2873,(R Z7372 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z521 43),Z4839,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1437,(R (R Z5512 u23 23) u87 87),Z1437,Z1437⟩,⟨Z2329,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2329,Z2329⟩,⟨(R u45 Z3113 45),(R (R Z7729 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z907 u17 17),Z4983,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1861,(R (R Z5605 u29 29) u93 93),Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1124 86),(R (R Z5229 u23 23) u87 87),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2046,(R (R Z5711 u29 29) u93 93),Z2046,Z2046⟩,⟨(R u86 Z2770 86),(R (R Z7162 u64 64) u128 128),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨Z392,(R (R Z4737 u23 23) u87 87),Z392,Z392⟩,⟨(R u122 Z1342 122),Z5302,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u43 Z2214 43),Z5788,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u122 Z2975 122),Z7428,(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z565,(R (R Z4857 u29 29) u93 93),Z565,Z565⟩,⟨Z1605,(R (R Z5530 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u109 Z2363 109),Z6358,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u122 Z3201 122),(R Z7772 u30 30),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3545,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5004 u29 29) u93 93),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1890,Z5625,Z1890,Z1890⟩,⟨Z2663,(R Z6830 u30 30),Z2663,Z2663⟩⟩,⟨⟨(R u86 Z292 86),Z3761,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1142 86),Z5245,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2062,(R (R Z5728 u29 29) u93 93),Z2062,Z2062⟩,⟨(R Z2810 u23 23),Z7231,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z437 65),Z4781,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,(R (R Z5339 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2246 43),Z5825,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u122 Z2995 122),(R (R Z7511 u64 64) u128 128),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4876,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5546 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6518,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3317⟩⟩,⟨⟨⟨Z164,Z3585,Z164,Z164⟩,⟨Z1001,Z5027,Z1001,Z1001⟩,⟨Z1965,(R (R Z5655 u29 29) u93 93),Z1965,Z1965⟩,⟨Z2681,(R (R Z6900 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z347 u87 87),Z3817,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1227 u22 22),(R (R Z5261 u29 29) u93 93),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2084,(R (R Z5744 u29 29) u93 93),Z2084,Z2084⟩,⟨Z2844,(R (R Z7291 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z483,(R (R Z4820 u23 23) u87 87),Z483,Z483⟩,⟨Z1421,Z5378,Z1421,Z1421⟩,⟨(R u45 Z2310 45),Z6110,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3037 107),(R Z7634 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4929,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1755 u33 33),(R (R Z5568 u23 23) u87 87),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2512 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3452,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z821,(R (R Z4971 u23 23) u87 87),Z821,Z821⟩,⟨(R Z1833 u97 97),Z5591,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2575,(R Z6739 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z192,Z3658,Z192,Z192⟩,⟨(R Z1037 u92 92),Z5200,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2018,Z5686,Z2018,Z2018⟩,⟨Z2745,(R Z7043 u92 92),Z2745,Z2745⟩⟩,⟨⟨(R Z379 u16 16),Z3876,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5285,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5767,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z530 43),Z4844,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1558,(R (R Z5516 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6306,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7737 u30 30) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z922 86),Z4988,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1869,Z5609,Z1869,Z1869⟩,⟨Z2645,Z6781,Z2645,Z2645⟩⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨(R u86 Z1128 86),(R (R Z5233 u23 23) u87 87),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2050,(R (R Z5715 u29 29) u93 93),Z2050,Z2050⟩,⟨Z2774,Z7190,Z2774,Z2774⟩⟩,⟨⟨Z396,Z4749,Z396,Z396⟩,⟨(R u122 Z1352 122),Z5308,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u43 Z2224 43),Z5795,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u122 Z2983 122),(R (R Z7444 u30 30) u92 92),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨(R Z587 u16 16),Z4861,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R (R Z5534 u23 23) u29 29) u87 87) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6386,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3551,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R (R Z5008 u29 29) u93 93),Z989,Z989⟩,⟨(R u109 Z1925 109),Z5631,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2668,(R Z6844 u92 92),Z2668,Z2668⟩⟩,⟨⟨Z305,Z3765,Z305,Z305⟩,⟨(R u86 Z1146 86),Z5249,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2066,(R (R Z5732 u29 29) u93 93),Z2066,Z2066⟩,⟨Z2819,(R (R Z7247 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z449 65),Z4786,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1407 u92 92),(R (R Z5352 u29 29) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2250 43),Z5854,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4885,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1665,(R (R Z5550 u23 23) u87 87),Z1665,Z1665⟩,⟨(R (R Z2486 u108 108) u128 128),(R Z6550 u92 92),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3322⟩⟩,⟨⟨⟨Z173,Z3614,Z173,Z173⟩,⟨Z1005,Z5035,Z1005,Z1005⟩,⟨Z1970,(R (R Z5659 u29 29) u93 93),Z1970,Z1970⟩,⟨(R u49 Z2688 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3826,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u86 Z1241 86),(R (R Z5265 u29 29) u93 93),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2088,(R (R Z5748 u29 29) u93 93),Z2088,Z2088⟩,⟨Z2852,(R (R Z7334 u16 16) u30 30),Z2852,Z2852⟩⟩,⟨⟨Z499,(R (R Z4824 u23 23) u87 87),Z499,Z499⟩,⟨Z1425,Z5386,Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z6150,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z752,Z4933,Z752,Z752⟩,⟨Z1770,(R (R Z5573 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R (R Z6670 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z825 u78 78),(R (R Z4975 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1849,Z5596,Z1849,Z1849⟩,⟨(R u49 Z2590 49),Z6752,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3674,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),Z5207,(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29)⟩,⟨Z2025,Z5694,Z2025,Z2025⟩,⟨Z2755,(R Z7085 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨Z1309,Z5291,Z1309,Z1309⟩,⟨(R Z2176 u58 58),Z5772,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z2890 u128 128),(R Z7401 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4849 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,(R (R (R (R Z5521 u23 23) u29 29) u87 87) u93 93),Z1572,Z1572⟩,⟨(R u45 Z2337 45),Z6322,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨Z936,Z4992,Z936,Z936⟩,⟨Z1876,Z5616,Z1876,Z1876⟩,⟨Z2650,(R (R Z6792 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u14 Z265 14),Z3719,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u86 Z1133 86),Z5237,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2054,(R (R Z5719 u29 29) u93 93),Z2054,Z2054⟩,⟨(R u86 Z2779 86),Z7208,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z400,Z4772,Z400,Z400⟩,⟨Z1361,(R (R Z5327 u23 23) u87 87),Z1361,Z1361⟩,⟨(R u107 Z2234 107),Z5801,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u122 Z2987 122),(R Z7453 u30 30),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z592,Z4866,Z592,Z592⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R (R Z5538 u23 23) u29 29) u87 87) u93 93),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6458 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3237,(R (R Z7802 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z993,Z5012,Z993,Z993⟩,⟨Z1943,Z5642,Z1943,Z1943⟩,⟨Z2673,(R (R Z6862 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R Z323 u23 23),Z3794,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1219,Z5253,Z1219,Z1219⟩,⟨Z2076,(R (R Z5736 u29 29) u93 93),Z2076,Z2076⟩,⟨(R Z2835 u87 87),(R Z7254 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u14 Z466 14),Z4795,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1411 u92 92),(R (R Z5367 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2299 45),Z5970,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),Z7552,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u14 Z676 14),Z4903,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1675 u128 128),(R (R Z5557 u23 23) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2495 49),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3328⟩⟩,⟨⟨⟨Z177,Z3618,Z177,Z177⟩,⟨Z1009,Z5044,Z1009,Z1009⟩,⟨Z1985,Z5663,Z1985,Z1985⟩,⟨(R u113 Z2713 113),(R Z6949 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3858,Z357,Z357⟩,⟨Z1245,Z5269,Z1245,Z1245⟩,⟨Z2092,(R (R Z5752 u29 29) u93 93),Z2092,Z2092⟩,⟨(R Z2861 u64 64),(R (R Z7354 u16 16) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4828,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1429,Z5397,Z1429,Z1429⟩,⟨(R u109 Z2320 109),Z6174,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3074 u58 58) u64 64),Z7667,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨Z772,(R (R Z4938 u23 23) u87 87),Z772,Z772⟩,⟨(R Z1779 u97 97),(R (R Z5578 u23 23) u87 87),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2529 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3432,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z808,Z4949,Z808,Z808⟩,⟨(R u43 Z1789 43),(R (R Z5583 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z6721 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z185,Z3635,Z185,Z185⟩,⟨Z1022,Z5052,Z1022,Z1022⟩,⟨Z1992,Z5672,Z1992,Z1992⟩,⟨(R u113 Z2725 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z366,Z3863,Z366,Z366⟩,⟨Z1257,Z5276,Z1257,Z1257⟩,⟨Z2097,Z5757,Z2097,Z2097⟩,⟨Z2869,(R (R Z7364 u16 16) u30 30),Z2869,Z2869⟩⟩,⟨⟨Z512,Z4835,Z512,Z512⟩,⟨Z1434,(R (R Z5509 u23 23) u87 87),Z1434,Z1434⟩,⟨(R u109 Z2326 109),Z6218,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R Z7697 u30 30),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z904 u17 17) u22 22),(R (R Z4980 u29 29) u93 93),(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,⟨Z1858,(R (R Z5601 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z6761,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z5226 u23 23) u87 87),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2041,(R (R Z5708 u29 29) u93 93),Z2041,Z2041⟩,⟨Z2763,(R Z7139 u30 30),Z2763,Z2763⟩⟩,⟨⟨Z388,Z3886,Z388,Z388⟩,⟨(R (R Z1333 u30 30) u58 58),Z5299,(R (R Z1333 u30 30) u58 58),(R (R Z1333 u30 30) u58 58)⟩,⟨(R Z2203 u108 108),Z5783,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u122 (R u113 Z2928 113) 122),Z7423,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4854 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5527 u23 23) u87 87),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u109 Z2358 109),Z6338,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7765 u64 64) u92 92) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3522,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z970,Z5001,Z970,Z970⟩,⟨(R Z1887 u108 108),Z5622,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2660,(R Z6820 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u86 Z285 86),Z3758,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1138 86),Z5242,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2059,(R (R Z5724 u29 29) u93 93),Z2059,Z2059⟩,⟨Z2801,Z7227,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z414 1),Z4777,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,(R (R Z5335 u23 23) u87 87),Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z5816,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u122 Z2992 122),(R Z7503 u30 30),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4872,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5543 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6506,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z160,Z3581,Z160,Z160⟩,⟨Z998,Z5021,Z998,Z998⟩,⟨Z1959,Z5652,Z1959,Z1959⟩,⟨Z2678,(R Z6885 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z335,Z3811,Z335,Z335⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5258 u29 29) u93 93),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2081,(R (R Z5741 u29 29) u93 93),Z2081,Z2081⟩,⟨Z2840,Z7272,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z476 14),(R (R (R (R Z4815 u23 23) u29 29) u87 87) u93 93),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1418,Z5374,Z1418,Z1418⟩,⟨(R u45 Z2307 45),(R Z5992 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3031 107),(R (R Z7611 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z4926 u29 29) u93 93),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1745,(R (R Z5564 u23 23) u87 87),Z1745,Z1745⟩,⟨(R u113 Z2507 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3437,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z812,(R (R (R (R Z4968 u23 23) u29 29) u87 87) u93 93),Z812,Z812⟩,⟨(R u107 Z1819 107),Z5588,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6734,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z189,Z3653,Z189,Z189⟩,⟨Z1031,Z5196,Z1031,Z1031⟩,⟨Z1996,Z5681,Z1996,Z1996⟩,⟨Z2736,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z375 u16 16),Z3873,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1283,Z5282,Z1283,Z1283⟩,⟨Z2101,Z5761,Z2101,Z2101⟩,⟨Z2876,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u43 Z522 43),Z4840,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1438,(R (R Z5513 u23 23) u87 87),Z1438,Z1438⟩,⟨(R u45 Z2330 45),Z6294,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3117 45),(R (R Z7733 u30 30) u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z908 u17 17) u22 22),Z4984,(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,⟨Z1862,(R (R Z5606 u29 29) u93 93),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z6775 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3708,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1125 86),(R (R Z5230 u23 23) u87 87),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2047,(R (R Z5712 u29 29) u93 93),Z2047,Z2047⟩,⟨Z2771,(R (R Z7178 u16 16) u92 92),Z2771,Z2771⟩⟩,⟨⟨Z393,Z4739,Z393,Z393⟩,⟨(R u122 Z1343 122),Z5305,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u43 Z2221 43),Z5789,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u122 Z2976 122),Z7429,(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨Z579,(R (R Z4858 u29 29) u93 93),Z579,Z579⟩,⟨Z1608,(R (R Z5531 u23 23) u87 87),Z1608,Z1608⟩,⟨(R Z2381 u78 78),(R Z6364 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u122 Z3202 122),(R Z7773 u30 30),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5005 u29 29) u93 93),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u45 Z1892 45),Z5627,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2665,(R (R Z6839 u30 30) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R Z295 u78 78),Z3762,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1143 86),Z5246,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2063,(R (R Z5729 u29 29) u93 93),Z2063,Z2063⟩,⟨Z2815,Z7234,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),Z4782,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R (R Z5341 u29 29) u93 93),Z1398,Z1398⟩,⟨(R u43 Z2247 43),Z5830,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u122 Z2996 122),(R (R Z7522 u30 30) u92 92),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨Z618,Z4878,Z618,Z618⟩,⟨Z1653,(R (R Z5547 u23 23) u87 87),Z1653,Z1653⟩,⟨(R Z2483 u108 108),(R (R Z6530 u64 64) u128 128),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3318⟩⟩,⟨⟨⟨Z166,Z3606,Z166,Z166⟩,⟨Z1002,Z5028,Z1002,Z1002⟩,⟨Z1966,(R (R Z5656 u29 29) u93 93),Z1966,Z1966⟩,⟨(R u49 Z2682 49),Z6903,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3818,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u86 Z1238 86),(R (R Z5262 u29 29) u93 93),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2085,(R (R Z5745 u29 29) u93 93),Z2085,Z2085⟩,⟨Z2846,(R Z7299 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z488,(R (R Z4821 u23 23) u87 87),Z488,Z488⟩,⟨Z1422,Z5380,Z1422,Z1422⟩,⟨(R u45 Z2311 45),Z6114,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3041 107),(R (R Z7643 u30 30) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4930,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1756 u33 33),(R (R Z5570 u23 23) u87 87),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2515 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z822,(R (R Z4972 u23 23) u87 87),Z822,Z822⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z193,Z3660,Z193,Z193⟩,⟨(R Z1039 u92 92),Z5202,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2020,Z5687,Z2020,Z2020⟩,⟨Z2746,(R Z7056 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨(R (R Z1305 u81 81) u93 93),Z5288,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5768,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2887 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4846,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u86 Z1560 86),(R (R Z5517 u23 23) u87 87),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u45 Z2334 45),(R Z6310 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3139 109),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z926 86),Z4989,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1870,Z5610,Z1870,Z1870⟩,⟨Z2646,(R Z6783 u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u14 Z249 14),Z3715,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u86 Z1130 86),(R (R Z5234 u23 23) u87 87),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z2051,(R (R Z5716 u29 29) u93 93),Z2051,Z2051⟩,⟨(R u86 Z2775 86),Z7198,(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨Z397,Z4768,Z397,Z397⟩,⟨(R u122 Z1353 122),Z5309,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u43 Z2225 43),Z5796,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u122 Z2984 122),(R Z7447 u92 92),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z588 u16 16),Z4863,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1621 u93 93),(R (R (R (R Z5535 u23 23) u29 29) u87 87) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6398 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,(R (R Z5009 u29 29) u93 93),Z990,Z990⟩,⟨(R u109 Z1930 109),Z5632,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2669,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2669,Z2669⟩⟩,⟨⟨Z309,Z3767,Z309,Z309⟩,⟨(R u86 Z1147 86),Z5250,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2067,(R (R Z5733 u29 29) u93 93),Z2067,Z2067⟩,⟨Z2821,(R (R Z7248 u30 30) u92 92),Z2821,Z2821⟩⟩,⟨⟨Z455,(R (R Z4788 u29 29) u93 93),Z455,Z455⟩,⟨(R Z1408 u92 92),Z5362,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),Z5859,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3002 43),(R Z7532 u30 30),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4892,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1672 u92 92),(R (R Z5551 u23 23) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2490 49),(R Z6552 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3323⟩⟩,⟨⟨⟨Z174,Z3615,Z174,Z174⟩,⟨Z1006,Z5039,Z1006,Z1006⟩,⟨Z1979,(R (R Z5660 u29 29) u93 93),Z1979,Z1979⟩,⟨(R u49 Z2694 49),(R Z6920 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨(R u86 Z1242 86),(R (R Z5266 u29 29) u93 93),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2089,(R (R Z5749 u29 29) u93 93),Z2089,Z2089⟩,⟨Z2853,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z500,(R (R Z4825 u23 23) u87 87),Z500,Z500⟩,⟨Z1426,Z5389,Z1426,Z1426⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,(R Z7654 u30 30),Z3047,Z3047⟩⟩,⟨⟨Z753,Z4934,Z753,Z753⟩,⟨Z1772,(R (R Z5575 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6678,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3460,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z826 u78 78),(R (R Z4976 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1850,Z5597,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R Z6754 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3675,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),(R (R Z5222 u23 23) u87 87),(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29)⟩,⟨Z2028,Z5697,Z2028,Z2028⟩,⟨(R Z2756 u22 22),(R Z7108 u92 92),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z384,Z3882,Z384,Z384⟩,⟨Z1310,Z5294,Z1310,Z1310⟩,⟨Z2177,Z5773,Z2177,Z2177⟩,⟨(R Z2891 u128 128),(R Z7402 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4850 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1578,(R (R Z5522 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6326,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3158,(R Z7748 u92 92),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨(R (R Z957 u17 17) u23 23),Z4993,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1879,Z5617,Z1879,Z1879⟩,⟨Z2651,Z6794,Z2651,Z2651⟩⟩,⟨⟨(R Z270 u22 22),Z3722,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1134 86),Z5238,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2055,(R (R Z5720 u29 29) u93 93),Z2055,Z2055⟩,⟨(R u86 Z2780 86),Z7211,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z402,(R (R Z4773 u29 29) u93 93),Z402,Z402⟩,⟨Z1362,(R (R Z5328 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z5803,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u122 Z2988 122),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z593,Z4867,Z593,Z593⟩,⟨Z1625,(R (R (R (R Z5539 u23 23) u29 29) u87 87) u93 93),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6470,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3252,(R (R Z7811 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z149,Z3570,Z149,Z149⟩,⟨Z994,Z5013,Z994,Z994⟩,⟨Z1949,Z5645,Z1949,Z1949⟩,⟨Z2674,(R (R Z6868 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z328,Z3795,Z328,Z328⟩,⟨Z1220,Z5254,Z1220,Z1220⟩,⟨Z2077,(R (R Z5737 u29 29) u93 93),Z2077,Z2077⟩,⟨(R Z2836 u87 87),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u14 Z470 14),Z4796,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1414,(R (R Z5368 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u45 Z2300 45),Z5972,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3015 43),(R (R Z7556 u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4921,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5558 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2496 49),(R Z6578 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3339⟩⟩,⟨⟨⟨Z178,Z3619,Z178,Z178⟩,⟨Z1016,Z5045,Z1016,Z1016⟩,⟨Z1988,Z5664,Z1988,Z1988⟩,⟨(R u113 Z2714 113),(R Z6972 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z3859,Z359,Z359⟩,⟨Z1246,Z5270,Z1246,Z1246⟩,⟨Z2093,Z5753,Z2093,Z2093⟩,⟨(R Z2864 u64 64),(R (R Z7357 u16 16) u92 92),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4829,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1430,Z5399,Z1430,Z1430⟩,⟨(R u109 Z2322 109),(R Z6194 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3075 u58 58) u64 64),Z7673,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z773,Z4940,Z773,Z773⟩,⟨(R Z1780 u97 97),(R (R Z5579 u23 23) u87 87),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2532 49),Z6714,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32272 ok32272)
