import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s22441 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961363914776) (lf 155653) (lf 155653)) (node (lf 103365704237220) (lf 864793391492759610) (lf 103365704237220) (lf 103365704237220)) (node (lf 5973385289) (lf 1153049059901898802) (lf 5973385289) (lf 5973385289)) (lf 3227941)) (node (node (lf 5167489029) (lf 105563719991326) (lf 5167489029) (lf 5167489029)) (node (lf 105016045559979) (lf 954876379156611150) (lf 105016045559979) (lf 105016045559979)) (lf 15906709733) (lf 3309923)) (node (node (lf 1269907) (lf 11543167020) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151776) (lf 87970459795468) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 130307497500845) (lf 918841536971112478)) (node (node (lf 92370185240710) (lf 116561655005256) (lf 92370185240710) (lf 92370185240710)) (node (lf 100949364644900102929465358) (lf 1153024868632461332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140753864818872) (lf 900827140340645946))) (node (node (node (lf 7158066364012550996100) (lf 7379535382582227583000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130854635782310) (lf 8855392020763685584954) (lf 130854635782310) (lf 130854635782310)) (node (lf 1663131) (lf 1153035866567475262) (lf 1663131) (lf 1663131)) (lf 3227955)) (node (node (lf 122889) (lf 8855274911780210950174) (lf 122889) (lf 122889)) (node (lf 68723839311917) (lf 140753326932051) (lf 68723839311917) (lf 68723839311917)) (lf 62129453998121) (lf 3457393)) (node (node (lf 10551960965571011592206) (lf 1135001672419295276) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 855774093314916364) (lf 117111478853765) (lf 117111478853765)) (lf 13503584177088541540430) (lf 107213926875180)) (node (node (lf 101716168335497) (lf 123159530176596) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192783) (lf 936853186835775550) (lf 62128917192783) (lf 62128917192783)) (lf 141304224653501) (lf 918844288233209928))) (node (node (node (lf 2617319431) (lf 7822320290746845429784) (lf 2617319431) (lf 2617319431)) (node (lf 11289920815357025861650) (lf 927847084810944576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1585320401457348696) (lf 3227973)) (node (node (lf 1243039678052057092) (lf 9298167906335885885470) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564735) (lf 1044923083607834632) (lf 1564735) (lf 1564735)) (lf 1925227) (lf 3408255)) (node (node (lf 12953329817) (lf 8855446056262632734764) (lf 12953329817) (lf 12953329817)) (node (lf 128107132035209) (lf 1062963868517138444) (lf 128107132035209) (lf 128107132035209)) (lf 141303419363565) (lf 12885450816)) (node (node (lf 12550774955) (lf 1080966172666970166) (lf 12550774955) (lf 12550774955)) (node (lf 123709085573321) (lf 6567806592340562624548) (lf 123709085573321) (lf 123709085573321)) (lf 17248821441) (lf 116561319805012))) (node (node (node (lf 110512261111941) (lf 1134990677437808664) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339772715033) (lf 9298086864632337252424) (lf 31339772715033) (lf 31339772715033)) (lf 1876131) (lf 3473749)) (node (node (lf 10330573028832560988168) (lf 837761893560401960) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 7674692286165279014920) (lf 1581121) (lf 1581121)) (lf 62129722466349) (lf 1080953530968047640)) (node (node (lf 88255274378863047984037892) (lf 113262180548666) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551661581) (lf 140748226936846) (lf 59928551661581) (lf 59928551661581)) (lf 68727329300565) (lf 1032227)) (node (node (lf 59927477723179) (lf 954876376337989686) (lf 59927477723179) (lf 59927477723179)) (node (lf 102762089264516544363790356) (lf 1153051257985663012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3178773) (lf 92369177608216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123155503644696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129754989961380) (lf 8855337977568157040698) (lf 129754989961380) (lf 129754989961380)) (node (lf 5973286937) (lf 8707800052675719594040) (lf 5973286937) (lf 5973286937)) (lf 3211559)) (node (node (lf 2080497675) (lf 123155906297886) (lf 2080497675) (lf 2080497675)) (node (lf 105015911276715) (lf 1080977168723214414) (lf 105015911276715) (lf 105015911276715)) (lf 16443613413) (lf 3342697)) (node (node (lf 12550660251) (lf 112161729380396) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 91270202834956) (lf 1614019) (lf 1614019)) (lf 8855504637150434525356) (lf 1080971123556745246)) (node (node (lf 2751782921) (lf 13422805064) (lf 2751782921) (lf 2751782921)) (node (lf 130855844045002) (lf 140748495519780) (lf 130855844045002) (lf 130855844045002)) (lf 8523833403) (lf 1080971125435793466))) (node (node (node (lf 2483134469) (lf 8855274908481676066840) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176328683662) (lf 9298239979323086733370) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6510321741) (lf 1153052359644790852) (lf 6510321741) (lf 6510321741)) (lf 3178809)) (node (node (lf 663565) (lf 7600923336363444011038) (lf 663565) (lf 663565)) (node (lf 1423205656265465900) (lf 720654014831771656) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 13282128667113555558440) (lf 3309941)) (node (node (lf 86441664369572064459407374) (lf 837764097147093036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 846770192460890124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175194319) (lf 927848737165393964)) (node (node (lf 128104447385737) (lf 131956428636256) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843418185) (lf 1044949473497514064) (lf 62127843418185) (lf 62127843418185)) (lf 1153060609204256956) (lf 1135017070347386952))) (node (node (node (lf 11208302727) (lf 7600977376260437671960) (lf 11208302727) (lf 11208302727)) (node (lf 102266595197074) (lf 954868682575216704) (lf 102266595197074) (lf 102266595197074)) (lf 17181712592) (lf 3375433)) (node (node (lf 10268876933) (lf 94569274638376) (lf 10268876933) (lf 10268876933)) (node (lf 35738356211743) (lf 6125057697579801018376) (lf 35738356211743) (lf 35738356211743)) (lf 7449960491) (lf 3539327)) (node (node (lf 1008911880453079192) (lf 12885426230) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127557309112456) (lf 140753461166092) (lf 127557309112456) (lf 127557309112456)) (lf 141303419347177) (lf 13691543628)) (node (node (lf 12550758539) (lf 927847081589604406) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579145) (lf 8707628904894762926116) (lf 132505178579145) (lf 132505178579145)) (lf 3219847) (lf 131954482593904))) (node (node (node (lf 900812293645844612) (lf 7084306415907579953182) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953526441) (lf 954873080621727816) (lf 12953526441) (lf 12953526441)) (lf 128658162860194) (lf 3490135)) (node (node (lf 101715094446217) (lf 837761898123837480) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702584) (lf 1153025967338799112) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104396091627) (lf 107212585287704)) (node (node (lf 125905692598437) (lf 138550948364346) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724082885) (lf 7010591488410552565774) (lf 114912724082885) (lf 114912724082885)) (lf 16980549845) (lf 107214866432054)) (node (node (lf 7315234853) (lf 1080980466318344246) (lf 7315234853) (lf 7315234853)) (node (lf 14295793812) (lf 1153049059096592422) (lf 14295793812) (lf 14295793812)) (lf 3408153) (lf 6862963498122637312024)))) (node (node (node (node (lf 1597573) (lf 837753097467379736) (lf 1597573) (lf 1597573)) (node (lf 12819193999) (lf 8855355991966666555450) (lf 12819193999) (lf 12819193999)) (node (lf 680011) (lf 1153035866433257532) (lf 680011) (lf 680011)) (lf 3195179)) (node (node (lf 113810124955787) (lf 837756396002263070) (lf 113810124955787) (lf 113810124955787)) (node (lf 138001260109995) (lf 1135023662786642004) (lf 138001260109995) (lf 138001260109995)) (lf 16443547813) (lf 3342701)) (node (node (lf 12684894357) (lf 138550008840236) (lf 12684894357) (lf 12684894357)) (node (lf 46734412128261) (lf 104464342564876) (lf 46734412128261) (lf 46734412128261)) (lf 1957999) (lf 11275624488)) (node (node (lf 2751766537) (lf 131955086458956) (lf 2751766537) (lf 2751766537)) (node (lf 130855776895118) (lf 1062942981286101034) (lf 130855776895118) (lf 130855776895118)) (lf 138555311341754) (lf 918841539252813888))) (node (node (node (lf 4630814725) (lf 7527136356769936703512) (lf 4630814725) (lf 4630814725)) (node (lf 532521) (lf 9298059838636526469184) (lf 532521) (lf 532521)) (node (lf 8389369933) (lf 1153051260938453072) (lf 8389369933) (lf 8389369933)) (lf 3178813)) (node (node (lf 1812111379) (lf 9298023791147809767454) (lf 1812111379) (lf 1812111379)) (node (lf 12685107373) (lf 747685508200841224) (lf 12685107373) (lf 12685107373)) (lf 132506789388457) (lf 3219847)) (node (node (lf 855771900802187406) (lf 900814491930394668) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 6912811079) (lf 140749434142732) (lf 6912811079) (lf 6912811079)) (lf 7584211053) (lf 442403)) (node (node (lf 1044928033423917192) (lf 16107159664) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7583965261) (lf 140751448309840) (lf 7583965261) (lf 7583965261)) (lf 14093884496544365527102) (lf 1080976073842098252))) (node (node (node (lf 1677795333) (lf 7822347312344609701912) (lf 1677795333) (lf 1677795333)) (node (lf 34638441930791) (lf 9298239982621621616704) (lf 34638441930791) (lf 34638441930791)) (lf 876645) (lf 3457357)) (node (node (lf 2080579607) (lf 109962437656616) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705591) (lf 7674593206973476683784) (lf 69823216705591) (lf 69823216705591)) (lf 15906726059) (lf 13087473688)) (node (node (lf 417827) (lf 14227767350) (lf 417827) (lf 417827)) (node (lf 13893214411) (lf 801728704132038670) (lf 13893214411) (lf 13893214411)) (lf 1153054011731837160) (lf 14228414548)) (node (node (lf 3020251173) (lf 1135012667535654966) (lf 3020251173) (lf 3020251173)) (node (lf 1080978823360118984) (lf 8707691955289546227748) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3350935) (lf 711652307632373784))) (node (node (node (lf 1006739467) (lf 94568603549726) (lf 1006739467) (lf 1006739467)) (node (lf 1531963) (lf 1135017065716875336) (lf 1531963) (lf 1531963)) (lf 7047258181) (lf 3318163)) (node (node (lf 101165338624136) (lf 8265006128515753967656) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691389089) (lf 8707800026287440527368) (lf 106115691389089) (lf 106115691389089)) (lf 130307900154029) (lf 10940039198)) (node (node (lf 1026913085091496068) (lf 113262583201856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062963875027697860) (lf 1153029266276384782) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2007225) (lf 123158389325878)) (node (node (lf 33538124849165) (lf 1135039055815114806) (lf 33538124849165) (lf 33538124849165)) (node (lf 729159) (lf 8707709972986590625834) (lf 729159) (lf 729159)) (lf 3359007) (lf 7822194189957278826520)))) (node (node (node (node (lf 1597575) (lf 1008889885857595416) (lf 1597575) (lf 1597575)) (node (lf 16040583335) (lf 8265069188806141919290) (lf 16040583335) (lf 16040583335)) (node (lf 614427) (lf 1153055657642852412) (lf 614427) (lf 614427)) (lf 3211569)) (node (node (lf 13892706439) (lf 86869874753566) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 140746615840776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7047274535) (lf 3285391)) (node (node (lf 12617777306) (lf 918828887084285996) (lf 12617777306) (lf 12617777306)) (node (lf 117111747322053) (lf 130852622024716) (lf 117111747322053) (lf 117111747322053)) (lf 69826572574799) (lf 1135014319756378152)) (node (node (lf 7046766601) (lf 123159127523406) (lf 7046766601) (lf 7046766601)) (node (lf 62127843434573) (lf 140749837697080) (lf 62127843434573) (lf 62127843434573)) (lf 14020088513050675216444) (lf 1080971125838446656))) (node (node (node (lf 11074183301) (lf 9298023787849274884120) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 9298077853035035983936) (lf 1466419) (lf 1466419)) (node (lf 778271) (lf 1153052362060709992) (lf 778271) (lf 778271)) (lf 3375425)) (node (node (lf 46730922074131) (lf 918821193858514974) (lf 46730922074131) (lf 46730922074131)) (node (lf 139101174472877) (lf 846764700003172360) (lf 139101174472877) (lf 139101174472877)) (lf 16175145129) (lf 3473789)) (node (node (lf 12953329823) (lf 8855364991469339918380) (lf 12953329823) (lf 12953329823)) (node (lf 99135164195684672269221896) (lf 936853181466918924) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7584194641) (lf 12483584058)) (node (node (lf 10994520700901422022666) (lf 918836583665713206) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7584096337) (lf 140753327358060) (lf 7584096337) (lf 7584096337)) (lf 141304224686305) (lf 1008922877850550356))) (node (node (node (lf 92919001325703) (lf 8855446045267516456984) (lf 92919001325703) (lf 92919001325703)) (node (lf 11437260579116744491030) (lf 8855355999663247949896) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 942187) (lf 3457359)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 1153019370268934152) (lf 106115691405471) (lf 106115691405471)) (lf 15772246187) (lf 900827138058944536)) (node (node (lf 1466531) (lf 1032246) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 936836692953399310) (lf 1679437) (lf 1679437)) (lf 8255348851) (lf 16107462768)) (node (node (lf 33538124898341) (lf 927853678659469366) (lf 33538124898341) (lf 33538124898341)) (node (lf 696403) (lf 8707718976887310499876) (lf 696403) (lf 696403)) (lf 3293453) (lf 7822131139562495524888))) (node (node (node (lf 11476787339) (lf 8264916051025648255006) (lf 11476787339) (lf 11476787339)) (node (lf 34638576115755) (lf 9298167931624653324364) (lf 34638576115755) (lf 34638576115755)) (lf 7315693605) (lf 3490145)) (node (node (lf 2080595987) (lf 918826691416653864) (lf 2080595987) (lf 2080595987)) (node (lf 141300197728417) (lf 1153049057083326472) (lf 141300197728417) (lf 141300197728417)) (lf 139104396091597) (lf 878304192522305566)) (node (node (lf 10847144912192706764834) (lf 138551351017536) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 129756332400836) (lf 1153049057485979662) (lf 129756332400836) (lf 129756332400836)) (lf 17248985321) (lf 138551552344118)) (node (node (lf 103915460059301) (lf 7822284280641524072506) (lf 103915460059301) (lf 103915460059301)) (node (lf 778263) (lf 1153035865225297962) (lf 778263) (lf 778263)) (lf 3490079) (lf 774702707247513624))))) (node (node (node (node (node (lf 90119) (lf 112160387203096) (lf 90119) (lf 90119)) (node (lf 1062952877763674276) (lf 7600959380553625829434) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5973385241) (lf 1153052358436831282) (lf 5973385241) (lf 5973385241)) (lf 3309861)) (node (node (lf 5167751181) (lf 109961766567966) (lf 5167751181) (lf 5167751181)) (node (lf 138001528627387) (lf 8855446074954330406990) (lf 138001528627387) (lf 138001528627387)) (lf 16443580645) (lf 3342691)) (node (node (lf 1269899) (lf 102266124582956) (lf 1269899) (lf 1269899)) (node (lf 1153027620231119008) (lf 1062927584632881164) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 139104127393965) (lf 954870333990141982)) (node (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 765702107344224292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056315) (lf 918841538850160698))) (node (node (node (lf 1089541) (lf 7527109335172172431384) (lf 1089541) (lf 1089541)) (node (lf 130853293572238) (lf 954865384040333370) (lf 130853293572238) (lf 130853293572238)) (node (lf 2056347) (lf 1153049060707205182) (lf 2056347) (lf 2056347)) (lf 3359031)) (node (node (lf 663567) (lf 9297996769550045495326) (lf 663567) (lf 663567)) (node (lf 1423172670715281452) (lf 87970057125896) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 13282160193960349040712) (lf 3482023)) (node (node (lf 10551960982613777399830) (lf 94566456148012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 1062939679260966924) (lf 125908377247941) (lf 125908377247941)) (lf 13503584176538450182222) (lf 878304193461829676)) (node (node (lf 128104447402121) (lf 131955623329876) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223439) (lf 1044939577892864062) (lf 6510223439) (lf 6510223439)) (lf 1153060609606975676) (lf 927851487487967304))) (node (node (node (lf 2617368583) (lf 8265042148516679974936) (lf 2617368583) (lf 2617368583)) (node (lf 102266595197074) (lf 8265096213702441074752) (lf 102266595197074) (lf 102266595197074)) (lf 1585320401457348688) (lf 3260741)) (node (node (lf 1243039678253408260) (lf 1008893186406088734) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35738356244535) (lf 1062937482117349384) (lf 35738356244535) (lf 35738356244535)) (lf 7449976939) (lf 3441023)) (node (node (lf 15100813465) (lf 9298239971626505338924) (lf 15100813465) (lf 15100813465)) (node (lf 127557309112516) (lf 140751447654412) (lf 127557309112516) (lf 127557309112516)) (lf 132507192107217) (lf 13087801408)) (node (node (lf 11611234443) (lf 1135009369000722486) (lf 11611234443) (lf 11611234443)) (node (lf 132505178595529) (lf 6789167521225479897124) (lf 132505178595529) (lf 132505178595529)) (lf 1157563658807279808) (lf 1080987068958376032))) (node (node (node (lf 110512261243017) (lf 92369580261406) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737953443865) (lf 927851482857455688) (lf 35737953443865) (lf 35737953443865)) (lf 1925315) (lf 3359063)) (node (node (lf 10330573028832560971784) (lf 1008898681950617640) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592317) (lf 1153024867827154952) (lf 4362592317) (lf 4362592317)) (lf 68726792233005) (lf 1080971123154092056)) (node (node (lf 10773348921001831055364) (lf 116560715481146) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827939109294114947140) (lf 1153011674090078222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13724936101522781798484) (lf 1335422)) (node (node (lf 59926403964941) (lf 1008919572671742006) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632852) (lf 8560118003799113007142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227925) (lf 8264898033328603856920)))) (node (node (node (node (lf 1106053) (lf 131951596797976) (lf 1106053) (lf 1106053)) (node (lf 12819194023) (lf 9298059835337991585850) (lf 12819194023) (lf 12819194023)) (node (lf 761931) (lf 1153025970828460092) (lf 761931) (lf 761931)) (lf 3227943)) (node (node (lf 2080497671) (lf 131951999451166) (lf 2080497671) (lf 2080497671)) (node (lf 105015911211163) (lf 1135020364251758670) (lf 105015911211163) (lf 105015911211163)) (lf 15906676933) (lf 3178861)) (node (node (lf 10805797013) (lf 116559775957036) (lf 10805797013) (lf 10805797013)) (node (lf 1663171) (lf 93469226123276) (lf 1663171) (lf 1663171)) (lf 9298240007368015970476) (lf 1134996726899245086)) (node (node (lf 7046766631) (lf 113263388508236) (lf 7046766631) (lf 7046766631)) (node (lf 114363102478478) (lf 936839992696242214) (lf 114363102478478) (lf 114363102478478)) (lf 16980599019) (lf 1135014320964337722))) (node (node (node (lf 4630618117) (lf 9297996766251510611992) (lf 4630618117) (lf 4630618117)) (node (lf 368681) (lf 1080966173606936634) (lf 368681) (lf 368681)) (node (lf 8389402717) (lf 8707908152260916215888) (lf 8389402717) (lf 8389402717)) (lf 3211577)) (node (node (lf 663561) (lf 7822284265248361283614) (lf 663561) (lf 663561)) (node (lf 106115557187757) (lf 7674485120582419595272) (lf 106115557187757) (lf 106115557187757)) (lf 13282160193960348811304) (lf 3252619)) (node (node (lf 105014166282383) (lf 7527172396562072010796) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670170696942895236) (lf 855777391849848844) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131957436268750) (lf 1008913530458210348)) (node (node (lf 128105521160329) (lf 138553498501216) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436448841) (lf 1062963872007028816) (lf 5436448841) (lf 5436448841)) (lf 1720444884832075870) (lf 109964250038344))) (node (node (node (lf 11208351879) (lf 8265060162915189489688) (lf 11208351879) (lf 11208351879)) (node (lf 34638441930803) (lf 8855446067257749012544) (lf 34638441930803) (lf 34638441930803)) (lf 15101198496) (lf 3424585)) (node (node (lf 14295441557) (lf 11274731560) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956087) (lf 7674584199774221926408) (lf 69823350956087) (lf 69823350956087)) (lf 16040960235) (lf 734173610880778264)) (node (node (lf 303139) (lf 13422362678) (lf 303139) (lf 303139)) (node (lf 1044949476249731208) (lf 140753863868428) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507057856721) (lf 13691805772)) (node (node (lf 15772115115) (lf 954868679756480566) (lf 15772115115) (lf 15772115115)) (node (lf 132506252353741) (lf 1153014974101405732) (lf 132506252353741) (lf 132506252353741)) (lf 3252619) (lf 138551552360572))) (node (node (node (lf 900812294652502150) (lf 7822176178857304195102) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12953526425) (lf 1008916276150272072) (lf 12953526425) (lf 12953526425)) (lf 1876069) (lf 3359067)) (node (node (lf 101715631349897) (lf 7527136365566029725736) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691421881) (lf 7674728314962298044424) (lf 106115691421881) (lf 106115691421881)) (lf 132507057873101) (lf 756694358199435294)) (node (node (lf 774711505958748292) (lf 12483280954) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306155323595) (lf 1153024868229808142) (lf 130306155323595) (lf 130306155323595)) (lf 16443547861) (lf 107215269134390)) (node (node (lf 4094009357) (lf 1135023662652096566) (lf 4094009357) (lf 4094009357)) (node (lf 16376307860) (lf 8707664936990316838954) (lf 16376307860) (lf 16376307860)) (lf 3424537) (lf 7379472332187444281368)))) (node (node (node (node (lf 1138823) (lf 900803493190090776) (lf 1138823) (lf 1138823)) (node (lf 16040583339) (lf 9298077849736501100602) (lf 16040583339) (lf 16040583339)) (node (lf 1007699) (lf 1153049060572987452) (lf 1007699) (lf 1007699)) (lf 3244331)) (node (node (lf 13892706443) (lf 864777994169139230) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 9298240000213807661152) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15369543845) (lf 3162479)) (node (node (lf 103364831690900) (lf 11543756844) (lf 103364831690900) (lf 103364831690900)) (node (lf 97926681079912863791333380) (lf 114359947362316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826572574827) (lf 107213658439720)) (node (node (lf 7046766629) (lf 138552156323916) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 140748898172970) (lf 1712209) (lf 1712209)) (lf 2072701) (lf 954870336271843392))) (node (node (node (lf 10000343173) (lf 7600923333064909127704) (lf 10000343173) (lf 10000343173)) (node (lf 925737) (lf 900825487046672448) (lf 925737) (lf 925737)) (node (lf 794719) (lf 1153052360450097232) (lf 794719) (lf 794719)) (lf 3195197)) (node (node (lf 3422724115) (lf 864777998329970718) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021037) (lf 765699906710355976) (lf 139100906021037) (lf 139100906021037)) (lf 15638241481) (lf 3375485)) (node (node (lf 104464343359630) (lf 7600977387255553949740) (lf 104464343359630) (lf 104464343359630)) (node (lf 1646665) (lf 855785088431357964) (lf 1646665) (lf 1646665)) (lf 7584211049) (lf 1335350)) (node (node (lf 1044936279962468488) (lf 16912466044) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192777) (lf 1062977066146562152) (lf 62128917192777) (lf 62128917192777)) (lf 17249050865) (lf 1135019269370642508))) (node (node (node (lf 2751668233) (lf 9298086838244058185752) (lf 2751668233) (lf 2751668233)) (node (lf 34638307680295) (lf 1080969472141819968) (lf 34638307680295) (lf 34638307680295)) (lf 942181) (lf 3359055)) (node (node (lf 3691192343) (lf 112161460944936) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705567) (lf 8560036922513145774088) (lf 69823216705567) (lf 69823216705567)) (lf 16846282987) (lf 107212584697880)) (node (node (lf 1351843) (lf 15033172022) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 828750301896310798) (lf 15772262603) (lf 15772262603)) (lf 1085498367919587536) (lf 14228676692)) (node (node (lf 4094009387) (lf 105561572507702) (lf 4094009387) (lf 4094009387)) (node (lf 1080987069898670284) (lf 1153022670682914852) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3547567) (lf 6862900447727854010392))) (node (node (node (lf 2885787659) (lf 774706000950558750) (lf 2885787659) (lf 2885787659)) (node (lf 34638710399027) (lf 8265069198701746569292) (lf 34638710399027) (lf 34638710399027)) (lf 7047258149) (lf 3375457)) (node (node (lf 101165808427144) (lf 8855301938875533361192) (lf 101165808427144) (lf 101165808427144)) (node (lf 141300197744801) (lf 8781587002582412951560) (lf 141300197744801) (lf 141300197744801)) (lf 139104396091621) (lf 13087522846)) (node (node (lf 1026915284114751620) (lf 116561118134336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362968260804) (lf 8707800029585975410702) (lf 114362968260804) (lf 114362968260804)) (lf 2105577) (lf 131952334995510)) (node (node (lf 59927477723173) (lf 138546921832502) (lf 59927477723173) (lf 59927477723173)) (node (lf 729111) (lf 1153024870108856362) (lf 729111) (lf 729111)) (lf 3408159) (lf 8264916047727113371672)))) (node (node (node (node (lf 1204363) (lf 1134990677303017496) (lf 1204363) (lf 1204363)) (node (lf 16040386703) (lf 8855364999165921312826) (lf 16040386703) (lf 16040386703)) (node (lf 1007643) (lf 1153029269497610302) (lf 1007643) (lf 1007643)) (lf 3326257)) (node (node (lf 13892837519) (lf 7084387480700872769566) (lf 13892837519) (lf 13892837519)) (node (lf 9224218816401005428890) (lf 87970460360718) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7449927751) (lf 3342703)) (node (node (lf 12617728148) (lf 927836086473244716) (lf 12617728148) (lf 12617728148)) (node (lf 125907840344261) (lf 17181179916) (lf 125907840344261) (lf 125907840344261)) (lf 13503584177088541573222) (lf 92369916510248)) (node (node (lf 101716168335525) (lf 131955220676686) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436465229) (lf 936852087324147772) (lf 5436465229) (lf 5436465229)) (lf 14020088513050138345532) (lf 1135012670153392192))) (node (node (node (lf 13221666949) (lf 864774699795087384) (lf 13221666949) (lf 13221666949)) (node (lf 11289668611578869858322) (lf 918839885556187200) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1843297) (lf 1153055660595642472) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 46730922074117) (lf 9298113863140357341214) (lf 46730922074117) (lf 46730922074117)) (node (lf 16980123837) (lf 855771899257929736) (lf 16980123837) (lf 16980123837)) (lf 132506789159081) (lf 3506557)) (node (node (lf 15100813471) (lf 8265096202707324796972) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877768) (lf 1062953972912341004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7584161873) (lf 13087752250)) (node (node (lf 10994736881380184383522) (lf 927843783054671926) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912858317001) (lf 6789149506826970382372) (lf 114912858317001) (lf 114912858317001)) (lf 141304224686273) (lf 1080980471888609364))) (node (node (node (lf 110511187370119) (lf 1008889887871205400) (lf 110511187370119) (lf 110511187370119)) (node (lf 1515577) (lf 9298077857433082495048) (lf 1515577) (lf 1515577)) (lf 106994141370981130044981282) (lf 3539279)) (node (node (lf 10330428896601853558792) (lf 131952670539816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575583) (lf 7010591485112017682440) (lf 12953575583) (lf 12953575583)) (lf 1941613) (lf 918841536568459288)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1044923084010487822) (lf 42336231399437) (lf 42336231399437)) (lf 7852679219) (lf 16107724912)) (node (node (lf 24741897609229) (lf 1008918473160097846) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1153025969217847332) (lf 1744981) (lf 1744981)) (lf 3326221) (lf 8855148807692109463576))) (node (node (node (lf 11476885643) (lf 8855211861385427648542) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665754) (lf 1008918475173527628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852564549) (lf 3514795)) (node (node (lf 2080595979) (lf 8855392010868080934952) (lf 2080595979) (lf 2080595979)) (node (lf 141300197695649) (lf 1153051256106614792) (lf 141300197695649) (lf 141300197695649)) (lf 139104396091565) (lf 878307491057238046)) (node (node (lf 10847144904496058220550) (lf 12885934144) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695823) (lf 1153051256509267982) (lf 1695823) (lf 1695823)) (lf 17248985273) (lf 10939777078)) (node (node (lf 130303739125925) (lf 8265006138411358617658) (lf 130303739125925) (lf 130303739125925)) (node (lf 581655) (lf 1153024870645727282) (lf 581655) (lf 581655)) (lf 3522847) (lf 10200989720))))) (node (node (node (node (node (lf 155655) (lf 113259898847256) (lf 155655) (lf 155655)) (node (lf 129754989961386) (lf 7822320309438543102010) (lf 129754989961386) (lf 129754989961386)) (node (lf 6510288969) (lf 1153024871048380472) (lf 6510288969) (lf 6510288969)) (lf 3326245)) (node (node (lf 9887797121270128132100) (lf 112160789856286) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916399648939) (lf 1008919574685155406) (lf 103916399648939) (lf 103916399648939)) (lf 15638241477) (lf 3178857)) (node (node (lf 1532059) (lf 105564659515436) (lf 1532059) (lf 1532059)) (node (lf 1153027620096901280) (lf 140747017928716) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 9298240007368016167116) (lf 1008895937332641822)) (node (node (lf 2751782949) (lf 131954818023496) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644899552838074382) (lf 846766900637040676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523849851) (lf 954870335869190202))) (node (node (node (lf 2483101701) (lf 7600896311467144855576) (lf 2483101701) (lf 2483101701)) (node (lf 130854635782286) (lf 9298167921729048674362) (lf 130854635782286) (lf 130854635782286)) (node (lf 16778870938) (lf 1153052359242137662) (lf 16778870938) (lf 16778870938)) (lf 3424567)) (node (node (lf 106505) (lf 837756400565698590) (lf 106505) (lf 106505)) (node (lf 11658900736126696767532) (lf 936823494652559368) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 13282160193960349040680) (lf 3228021)) (node (node (lf 10551960982613777399822) (lf 7600896322462261133356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 140748494503948) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507192090831) (lf 918828892922937388)) (node (node (lf 101716168319113) (lf 138552693194836) (lf 101716168319113) (lf 101716168319113)) (node (lf 7583965263) (lf 1071961175657136190) (lf 7583965263) (lf 7583965263)) (lf 1153060609606910140) (lf 954873085252239432))) (node (node (node (lf 2617434119) (lf 9298059816646293913624) (lf 2617434119) (lf 2617434119)) (node (lf 12483715234) (lf 8855392024062220468288) (lf 12483715234) (lf 12483715234)) (lf 1585320401457315920) (lf 3293509)) (node (node (lf 10268876947) (lf 9298239963929923944478) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244511) (lf 1071944681372106760) (lf 35738356244511) (lf 35738356244511)) (lf 7315742763) (lf 3473791)) (node (node (lf 15101075617) (lf 1080958477025542188) (lf 15101075617) (lf 15101075617)) (node (lf 114362699776136) (lf 140753058463756) (lf 114362699776136) (lf 114362699776136)) (lf 132507192074449) (lf 13423108168)) (node (node (lf 15772000427) (lf 102263037575222) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353743) (lf 6936741473815424745508) (lf 132506252353743) (lf 132506252353743)) (lf 3162371) (lf 123158389571680))) (node (node (node (lf 756688309476966532) (lf 756691602441043998) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1405158271937331240) (lf 8855392028460266979400) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1925283) (lf 3424599)) (node (node (lf 88520954912905) (lf 92367432892456) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362592313) (lf 7674701293364533772296) (lf 4362592313) (lf 4362592313)) (lf 110016824881924623630630956) (lf 1135014318682636312)) (node (node (lf 10773348923200854310916) (lf 123157785346106) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344237589254090412032012) (lf 7010510423617259749390) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1675407238955302996) (lf 1032259)) (node (node (lf 4094009381) (lf 1135020364117164086) (lf 4094009381) (lf 4094009381)) (node (lf 134704470204565) (lf 1153022670817132582) (lf 134704470204565) (lf 134704470204565)) (lf 3293461) (lf 94568200896536)))) (node (node (node (node (lf 1138821) (lf 138548666662936) (lf 1138821) (lf 1138821)) (node (lf 11476983951) (lf 900822188511789114) (lf 11476983951) (lf 11476983951)) (node (lf 1007709) (lf 1153029269363392572) (lf 1007709) (lf 1007709)) (lf 3326247)) (node (node (lf 5301854223) (lf 138549069316126) (lf 5301854223) (lf 5301854223)) (node (lf 138001528610987) (lf 1008922873220038740) (lf 138001528610987) (lf 138001528610987)) (lf 15906676901) (lf 3244397)) (node (node (lf 12684894363) (lf 123156845821996) (lf 12684894363) (lf 12684894363)) (node (lf 1613893) (lf 101165807632396) (lf 1613893) (lf 1613893)) (lf 9298226494919463764140) (lf 1135014319085289502)) (node (node (lf 57727112241161) (lf 116561923440716) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071971074416656526) (lf 846770199171924010) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16980598971) (lf 107214866989114))) (node (node (node (lf 2483200005) (lf 837753102030815256) (lf 2483200005) (lf 2483200005)) (node (lf 532525) (lf 7600959383852160712768) (lf 532525) (lf 532525)) (node (lf 6241820749) (lf 8781695128555888640080) (lf 6241820749) (lf 6241820749)) (lf 3359035)) (node (node (lf 1225023080049508360) (lf 8265006123018195828766) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12953559227) (lf 1152999579059339272) (lf 12953559227) (lf 12953559227)) (lf 13282160193960214593576) (lf 3449251)) (node (node (lf 87971601793166) (lf 8855337969871575646252) (lf 87971601793166) (lf 87971601793166)) (node (lf 8412670172895966150788) (lf 1062942977795899404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974385) (lf 1080971124496269356)) (node (node (lf 828755251310133384) (lf 15033417824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192781) (lf 1071971071261786192) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884831944766) (lf 927853686511222860))) (node (node (node (lf 1122313) (lf 8855355973274968883224) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 9298167925027583557696) (lf 31339772796967) (lf 31339772796967)) (lf 17181712544) (lf 3375437)) (node (node (lf 14295408773) (lf 102265856147496) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 8560027915313891016712) (lf 69823350956063) (lf 69823350956063)) (lf 16846266603) (lf 878288798956634136)) (node (node (lf 319523) (lf 13690830902) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 738678309348737038) (lf 1663051) (lf 1663051)) (lf 141303419347153) (lf 13825761358)) (node (node (lf 8633913990596238000266) (lf 1008911876090232886) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353737) (lf 8707664933691781955620) (lf 132506252353737) (lf 132506252353737)) (lf 3293443) (lf 6346391613663047041048))) (node (node (node (lf 900812294652502148) (lf 8264898036627138740254) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12416524441) (lf 9298239987019668127816) (lf 12416524441) (lf 12416524441)) (lf 7315726437) (lf 3391835)) (node (node (lf 87971199090824) (lf 7600923341861002149928) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691421857) (lf 1153029265873731592) (lf 106115691421857) (lf 106115691421857)) (lf 132507057873069) (lf 878294296917508126)) (node (node (lf 1026915284316102818) (lf 109964048269376) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 130305886871749) (lf 1153025967741452302) (lf 130305886871749) (lf 130305886871749)) (lf 138554908639444) (lf 109964249595958)) (node (node (lf 7315365933) (lf 116556688949302) (lf 7315365933) (lf 7315365933)) (node (lf 134154714382484) (lf 1153019372550635562) (lf 134154714382484) (lf 134154714382484)) (lf 3490073) (lf 7527046284777389129752)))) (node (node (node (node (lf 1204359) (lf 918817891968008216) (lf 1204359) (lf 1204359)) (node (lf 16040419471) (lf 918836587021303866) (lf 16040419471) (lf 16040419471)) (node (lf 679963) (lf 1153051259596275772) (lf 679963) (lf 679963)) (lf 3326251)) (node (node (lf 10671480967) (lf 927828389891850270) (lf 10671480967) (lf 10671480967)) (node (lf 9224227824150620029098) (lf 936823494854443016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9003074085041038983332) (lf 3211631)) (node (node (lf 10738679956) (lf 837764092583657516) (lf 10738679956) (lf 10738679956)) (node (lf 97926681115941660810297348) (lf 127554087092236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856929871) (lf 878304193193394216)) (node (node (lf 3825541129) (lf 13691240524) (lf 3825541129) (lf 3825541129)) (node (lf 44535523156041) (lf 855785095008075832) (lf 44535523156041) (lf 44535523156041)) (lf 68727329366077) (lf 1008913531800387648))) (node (node (node (lf 11074084997) (lf 8265006119719660945432) (lf 11074084997) (lf 11074084997)) (node (lf 925761) (lf 7600977398250670227520) (lf 925761) (lf 925761)) (node (lf 778319) (lf 8781713156148537688168) (lf 778319) (lf 778319)) (lf 3244349)) (node (node (lf 12013707411) (lf 900806795349000222) (lf 12013707411) (lf 12013707411)) (node (lf 16980091067) (lf 801728703729385480) (lf 16980091067) (lf 16980091067)) (lf 15638241449) (lf 3391869)) (node (node (lf 104464276209806) (lf 8265060173910305767468) (lf 104464276209806) (lf 104464276209806)) (node (lf 57729259987013) (lf 1062952873400696844) (lf 57729259987013) (lf 57729259987013)) (lf 7584211025) (lf 548918)) (node (node (lf 1044936279962452104) (lf 864793387331960886) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6510223433) (lf 1071984265401319528) (lf 6510223433) (lf 6510223433)) (lf 17249050849) (lf 112161125810252))) (node (node (node (lf 4899151881) (lf 927825094578389016) (lf 4899151881) (lf 4899151881)) (node (lf 11437260579666835947542) (lf 1135012667670364224) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 876647) (lf 3408207)) (node (node (lf 2080563219) (lf 113260972589096) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 7674611221371986198536) (lf 69823216672799) (lf 69823216672799)) (lf 16040943819) (lf 878304192119652376)) (node (node (lf 1368227) (lf 16107044918) (lf 1368227) (lf 1368227)) (node (lf 15772278987) (lf 846764700405825550) (lf 15772278987) (lf 15772278987)) (lf 1153054011731804368) (lf 15033720928)) (node (node (lf 3020251149) (lf 1008916274136809526) (lf 3020251149) (lf 3020251149)) (node (lf 1080987069898670280) (lf 8707709969688055742500) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3178765) (lf 7084261376612771282968))) (node (node (node (lf 2885804043) (lf 6862963501421172195358) (lf 2885804043) (lf 2885804043)) (node (lf 34638710399019) (lf 8855365009061525962828) (lf 34638710399019) (lf 34638710399019)) (lf 7852630117) (lf 3408225)) (node (node (lf 828750302635262088) (lf 9298023796645367906344) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115557171361) (lf 9002947931467330224136) (lf 106115557171361) (lf 106115557171361)) (lf 132507057823949) (lf 89620801306654)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 129756332400842) (lf 8781587005880947834894) (lf 129756332400842) (lf 129756332400842)) (lf 2105529) (lf 131954482479158)) (node (node (lf 59926403915789) (lf 7379562422871689527354) (lf 59926403915789) (lf 59926403915789)) (node (lf 680007) (lf 8707718980185845383210) (lf 680007) (lf 680007)) (lf 3440927) (lf 8855211858086892765208)))) (node (node (node (node (lf 1597579) (lf 83571339870232) (lf 1597579) (lf 1597579)) (node (lf 16040583311) (lf 9298086856935755857978) (lf 16040583311) (lf 16040583311)) (node (lf 104576584825608356753915930) (lf 8560226103384309628990) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162419)) (node (node (lf 927828394254614662) (lf 7527109338470707314718) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1548349) (lf 140750105501756) (lf 1548349) (lf 1548349)) (lf 7449927719) (lf 3375473)) (node (node (lf 12617777300) (lf 954857684640120876) (lf 12617777300) (lf 12617777300)) (node (lf 112713432342661) (lf 765702099425329164) (lf 112713432342661) (lf 112713432342661)) (lf 13503521126143666995278) (lf 107213659029544)) (node (node (lf 92919941079177) (lf 138552290541646) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412361) (lf 1062952876890751036) (lf 53331750412361) (lf 53331750412361)) (lf 141304224768237) (lf 1135014321366990912))) (node (node (node (lf 13221798021) (lf 7527172385566955733016) (lf 13221798021) (lf 13221798021)) (node (lf 11289920815357227327522) (lf 7822347334334842257472) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12986944728738600517712) (lf 1153052362329145452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 1243006692703223812) (lf 954849990877544478) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16980091053) (lf 882793497022201864) (lf 16980091053) (lf 16980091053)) (lf 15638012073) (lf 3359103)) (node (node (lf 106113677910169) (lf 9298113870836938735660) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 140750239547404) (lf 128107132035269) (lf 128107132035269)) (lf 13577312605488510992464) (lf 12885426211)) (node (node (lf 10994736873683535806474) (lf 954865381221548086) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123709085573325) (lf 8560036937906308562980) (lf 123709085573325) (lf 123709085573325)) (lf 17248952545) (lf 1135023665269669972))) (node (node (node (lf 110512261111943) (lf 9298239960631389061144) (lf 110512261111943) (lf 110512261111943)) (node (lf 35737953558569) (lf 7822347338732888768584) (lf 35737953558569) (lf 35737953558569)) (lf 1925349) (lf 3391829)) (node (node (lf 10330573011789929414664) (lf 138549740404776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819325087) (lf 7674674271766769500168) (lf 12819325087) (lf 12819325087)) (lf 68727060930637) (lf 954870333587488792)) (node (node (lf 10773096719422698307588) (lf 109963645616186) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59928820162573) (lf 1062937482520002574) (lf 59928820162573) (lf 59928820162573)) (lf 2007157) (lf 16912769148)) (node (node (lf 59926403964965) (lf 1135019264605519926) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 8707800041680603316260) (lf 64327135043605) (lf 64327135043605)) (lf 3375377) (lf 9297870665461944008728))) (node (node (node (lf 13624500363) (lf 10603642910) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 8855392031758801862734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852564517) (lf 3539297)) (node (node (lf 3959676955) (lf 8855446054063609479208) (lf 3959676955) (lf 3959676955)) (node (lf 869299194305118368) (lf 1153052355618258952) (lf 869299194305118368) (lf 869299194305118368)) (lf 132507057627309) (lf 900827138461597726)) (node (node (lf 88859811120682653817520134) (lf 112163608428616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465414) (lf 1153052356020912142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443580601) (lf 13087260726)) (node (node (lf 130304812884139) (lf 8855301948771138011194) (lf 130304812884139) (lf 130304812884139)) (node (lf 12617996333166321254422) (lf 1153025970157371442) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3178789) (lf 102264782405656))))) (node (node (node (node (node (lf 155659) (lf 116558433779736) (lf 155659) (lf 155659)) (node (lf 1062952877763674276) (lf 8265042167208377647162) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510288921) (lf 7674701319752812838968) (lf 6510288921) (lf 6510288921)) (lf 3162407)) (node (node (lf 1171471) (lf 116558836432926) (lf 1171471) (lf 1171471)) (node (lf 138001394393259) (lf 9298239990318203011150) (lf 138001394393259) (lf 138001394393259)) (lf 15638241445) (lf 3228009)) (node (node (lf 10671579283) (lf 109962706092076) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 90170691190796) (lf 565315) (lf 565315)) (lf 9298240007368016167084) (lf 1008913529518686238)) (node (node (lf 3825541159) (lf 138551887888456) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967695) (lf 936838893184614436) (lf 131405666967695) (lf 131405666967695)) (lf 8389615675) (lf 1008913531397734458))) (node (node (node (lf 1409392645) (lf 7822257240352062128152) (lf 1409392645) (lf 1409392645)) (node (lf 130854635749518) (lf 1008908579568877626) (lf 130854635749518) (lf 130854635749518)) (node (lf 6510321749) (lf 1153049061109858372) (lf 6510321749) (lf 6510321749)) (lf 3506487)) (node (node (lf 5435924489) (lf 7527136360068471586846) (lf 5435924489) (lf 5435924489)) (node (lf 1423205656064114732) (lf 140746615259144) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 108807456308923179341512744) (lf 3277173)) (node (node (lf 10551960982613777367054) (lf 8855274919476792344620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7822338331541218279556) (lf 140748628738060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175194347) (lf 918841537910636588)) (node (node (lf 128105521160357) (lf 14228111444) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750395977) (lf 140750240350270) (lf 53331750395977) (lf 53331750395977)) (lf 1139548161054703804) (lf 1135017068199903304))) (node (node (node (lf 9597689991) (lf 900803496814116888) (lf 9597689991) (lf 9597689991)) (node (lf 12013813906) (lf 9298113881832055013440) (lf 12013813906) (lf 12013813906)) (lf 141302345375905) (lf 3342661)) (node (node (lf 14295408787) (lf 1080950780444147742) (lf 14295408787) (lf 14295408787)) (node (lf 69823350956091) (lf 140748226887688) (lf 69823350956091) (lf 69823350956091)) (lf 8255299691) (lf 3506559)) (node (node (lf 123708011454617) (lf 12482723894) (lf 123708011454617) (lf 123708011454617)) (node (lf 127556839309448) (lf 140753326931980) (lf 127556839309448) (lf 127556839309448)) (lf 141303419363537) (lf 13423370312)) (node (node (lf 102815948431499) (lf 918839882200645686) (lf 102815948431499) (lf 102815948431499)) (node (lf 123709085556937) (lf 7010528450110397169700) (lf 123709085556937) (lf 123709085556937)) (lf 3187075) (lf 1135039060579942512))) (node (node (node (lf 900803497552822404) (lf 6862945487022662680606) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1405158271937216536) (lf 9298113886230101524552) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 1597603) (lf 3473751)) (node (node (lf 101715631349909) (lf 7527109343968265453608) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362575929) (lf 8560145008904202862600) (lf 4362575929) (lf 4362575929)) (lf 110016382146554406048989228) (lf 89620399243288)) (node (node (lf 95119098552453) (lf 131953878499386) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114947084) (lf 1153012773601722382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980549861) (lf 1597566)) (node (node (lf 3020201997) (lf 1008922871206674486) (lf 3020201997) (lf 3020201997)) (node (lf 16376307908) (lf 1153024869840420902) (lf 16376307908) (lf 16376307908)) (lf 3375385) (lf 774702702415675416)))) (node (node (node (node (lf 1204357) (lf 10201579544) (lf 1204357) (lf 1204357)) (node (lf 16040419495) (lf 8265060181606887161914) (lf 16040419495) (lf 16040419495)) (node (lf 761883) (lf 8707800054874742849596) (lf 761883) (lf 761883)) (lf 3162411)) (node (node (lf 10671480971) (lf 10604232734) (lf 10671480971) (lf 10671480971)) (node (lf 102816351084699) (lf 1080980467258097748) (lf 102816351084699) (lf 102816351084699)) (lf 16443547845) (lf 3309933)) (node (node (lf 12684845205) (lf 131952938975276) (lf 12684845205) (lf 12684845205)) (node (lf 46734412161093) (lf 103364830920716) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007367613317292) (lf 107212987940894)) (node (node (lf 3825541157) (lf 123158993305676) (lf 3825541157) (lf 3825541157)) (node (lf 130855844044942) (lf 936842191719497770) (lf 130855844044942) (lf 130855844044942)) (lf 16846250171) (lf 900827140743299136))) (node (node (node (lf 4630683653) (lf 7379562404179991855128) (lf 4630683653) (lf 4630683653)) (node (lf 925741) (lf 8855337980866691924032) (lf 925741) (lf 925741)) (node (lf 8389369941) (lf 8781713142954398154832) (lf 8389369941) (lf 8389369941)) (lf 3391803)) (node (node (lf 1543675923) (lf 8855301933377975222302) (lf 1543675923) (lf 1543675923)) (node (lf 139101174472891) (lf 7674512142180183867400) (lf 139101174472891) (lf 139101174472891)) (lf 16175145189) (lf 3187075)) (node (node (lf 104464343359642) (lf 9298059827641410191404) (lf 104464343359642) (lf 104464343359642)) (node (lf 5302198343) (lf 140748897206284) (lf 5302198343) (lf 5302198343)) (lf 62129856946281) (lf 107213927465004)) (node (node (lf 1044936279962468516) (lf 138554572243056) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223437) (lf 1098992669026058320) (lf 6510223437) (lf 6510223437)) (lf 1720444884026638398) (lf 954875284275494988))) (node (node (node (lf 1677795335) (lf 9298077831044803428376) (lf 1677795335) (lf 1677795335)) (node (lf 31339772796951) (lf 1008911878103760960) (lf 31339772796951) (lf 31339772796951)) (lf 843877) (lf 3391821)) (node (node (lf 954846693886673028) (lf 105564391079976) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148511) (lf 1153011673687425032) (lf 34638576148511) (lf 34638576148511)) (lf 15906726091) (lf 10939990040)) (node (node (lf 352291) (lf 13825065014) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 747685508603494414) (lf 5302231115) (lf 5302231115)) (lf 141303419314385) (lf 13826023502)) (node (node (lf 1417261) (lf 1080969471201902646) (lf 1417261) (lf 1417261)) (node (lf 1008921229322191048) (lf 8560118002699601379364) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3318163) (lf 86871619387416))) (node (node (node (lf 1138699) (lf 756691607272882206) (lf 1138699) (lf 1138699)) (node (lf 105565532782744) (lf 1080973870188331080) (lf 105565532782744) (lf 105565532782744)) (lf 7852597349) (lf 3539291)) (node (node (lf 101165808427156) (lf 7822284270745919422504) (lf 101165808427156) (lf 101165808427156)) (node (lf 141300197744829) (lf 8560226073697495678984) (lf 141300197744829) (lf 141300197744829)) (lf 139104127639725) (lf 878296495940796446)) (node (node (lf 8412490009117514285188) (lf 112163071557696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323589) (lf 7674728318260832927758) (lf 130306155323589) (lf 130306155323589)) (lf 2105589) (lf 112163272884278)) (node (node (lf 7315234829) (lf 123153758814262) (lf 7315234829) (lf 7315234829)) (node (lf 729171) (lf 8707691958588081111082) (lf 729171) (lf 729171)) (lf 3522841) (lf 7600833261072361553944)))) (node (node (node (node (lf 1335431) (lf 954846689523843096) (lf 1335431) (lf 1335431)) (node (lf 12819161231) (lf 7822347331036307374138) (lf 12819161231) (lf 12819161231)) (node (lf 1007691) (lf 1153052359107919932) (lf 1007691) (lf 1007691)) (lf 3178801)) (node (node (lf 113810124955783) (lf 1008893184392478750) (lf 113810124955783) (lf 113810124955783)) (node (lf 9224227824150620029082) (lf 936823495659749384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7449944167) (lf 3244399)) (node (node (lf 103364831690900) (lf 900814488306368556) (lf 103364831690900) (lf 103364831690900)) (node (lf 97926681115943859833552900) (lf 129753110380556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129856897103) (lf 864783498371137576)) (node (node (lf 7046897705) (lf 116562057658446) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412365) (lf 936849888300892216) (lf 53331750412365) (lf 53331750412365)) (lf 14020088513050675347548) (lf 1080969474624847936))) (node (node (node (lf 13221568645) (lf 8855301930079440338968) (lf 13221568645) (lf 13221568645)) (node (lf 1369155863667114024) (lf 8855355995265201438784) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1040479) (lf 1153051262549065832) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 1220629) (lf 8265060166213724373022) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 828750301493657608) (lf 12953559213) (lf 12953559213)) (lf 16175145161) (lf 3416479)) (node (node (lf 10805829785) (lf 8855355984270085161004) (lf 10805829785) (lf 10805829785)) (node (lf 57729259970569) (lf 140750105313292) (lf 57729259970569) (lf 57729259970569)) (lf 7584194665) (lf 1597494)) (node (node (lf 1400875) (lf 900822184887795766) (lf 1400875) (lf 1400875)) (node (lf 7583965257) (lf 1071986464424575084) (lf 7583965257) (lf 7583965257)) (lf 17249050817) (lf 112163273293900))) (node (node (node (lf 4899282953) (lf 954846692342661144) (lf 4899282953) (lf 4899282953)) (node (lf 11437260579666835849238) (lf 7600977402648716738632) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 942183) (lf 3440975)) (node (node (lf 3691241495) (lf 116559507521576) (lf 3691241495) (lf 3691241495)) (node (lf 12953575611) (lf 7674647250169005228040) (lf 12953575611) (lf 12953575611)) (lf 16846250155) (lf 878307490654584856)) (node (node (lf 1400995) (lf 16912449590) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 882793497424855054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1153054011597586640) (lf 15033983072)) (node (node (lf 7315234859) (lf 1135017065582231606) (lf 7315234859) (lf 7315234859)) (node (lf 1080987069898653896) (lf 1153024869706203172) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3244301) (lf 7526983234382605828120))) (node (node (node (lf 5033517067) (lf 7379472335485979164702) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487979) (lf 8855446073854818779212) (lf 33539064487979) (lf 33539064487979)) (lf 7315693637) (lf 3440993)) (node (node (lf 1269787) (lf 8265042157312772997160) (lf 1269787) (lf 1269787)) (node (lf 141300197728441) (lf 1153035862943596552) (lf 141300197728441) (lf 141300197728441)) (lf 132507057823917) (lf 107212987351070)) (node (node (lf 10846928731713944436742) (lf 131954281152576) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 129756131049668) (lf 1153035863346249742) (lf 129756131049668) (lf 129756131049668)) (lf 1908921) (lf 138549404860470)) (node (node (lf 59927477723149) (lf 7600923351756606799930) (lf 59927477723149) (lf 59927477723149)) (node (lf 679959) (lf 1153025969620500522) (lf 679959) (lf 679959)) (lf 3473695) (lf 9297933715856727310360)))) (node (node (node (node (lf 1597587) (lf 7084387477402337886232) (lf 1597587) (lf 1597587)) (node (lf 104465014505614) (lf 927843786276061242) (lf 104465014505614) (lf 104465014505614)) (node (lf 2056395) (lf 8781587032269226901566) (lf 2056395) (lf 2056395)) (lf 3195187)) (node (node (lf 122893) (lf 8264979101420431556638) (lf 122893) (lf 122893)) (node (lf 68723839311931) (lf 140750105600060) (lf 68723839311931) (lf 68723839311931)) (lf 1908841) (lf 3408241)) (node (node (lf 1302559) (lf 1080958476085542956) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 846766893925957644) (lf 125908377215173) (lf 125908377215173)) (lf 13503584177088541573198) (lf 11544059948)) (node (node (lf 128104447402149) (lf 13825458254) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465225) (lf 140750106132540) (lf 5436465225) (lf 5436465225)) (lf 139105067245805) (lf 107215269642304))) (node (node (node (lf 1105927) (lf 7600959361861928157208) (lf 1105927) (lf 1105927)) (node (lf 11289920813158002606098) (lf 9298086860234290741312) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 12986944728738600517712) (lf 3178821)) (node (node (lf 10182981044251920580612) (lf 8855446048566051340318) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1135012671898730668) (lf 936836692550746120) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1080992018976014504) (lf 3383707)) (node (node (lf 123705863954585) (lf 954857687458938924) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 140750642249740) (lf 114912455598217) (lf 114912455598217)) (lf 132507192107241) (lf 12886237248)) (node (node (lf 90068884532266470469812234) (lf 1008908577555300406) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 132505178595533) (lf 1153012775078117412) (lf 132505178595533) (lf 132505178595533)) (lf 17248952513) (lf 1135023667417153620))) (node (node (node (lf 110511187370117) (lf 1080947481909264408) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737953558553) (lf 8855365006862502707272) (lf 35737953558553) (lf 35737953558553)) (lf 1876163) (lf 3424597)) (node (node (lf 10330573028832560988180) (lf 11275321384) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565935583390) (lf 1153022668803866632) (lf 105565935583390) (lf 105565935583390)) (lf 68727060930605) (lf 1008913529116033048)) (node (node (lf 10773348923201055662114) (lf 112162668904506) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 51132458639373) (lf 1071944681774759950) (lf 51132458639373) (lf 51132458639373)) (lf 68727329415253) (lf 16913031292)) (node (node (lf 33538124898317) (lf 112158642372662) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762974726248130400632900) (lf 1153049058962374692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3522833) (lf 711652312464211992))) (node (node (node (lf 5167489035) (lf 102265185058846) (lf 5167489035) (lf 5167489035)) (node (lf 105016045559987) (lf 9298113889528636407886) (lf 105016045559987) (lf 105016045559987)) (lf 6778560549) (lf 3228003)) (node (node (lf 1302683) (lf 1008898683964227624) (lf 1302683) (lf 1302683)) (node (lf 1153027620231151800) (lf 1153055654153191432) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104127590573) (lf 918823944785068062)) (node (node (lf 11342766215) (lf 113263120072776) (lf 11342766215) (lf 11342766215)) (node (lf 100948774286038799349235726) (lf 1153055654555844622) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17248886969) (lf 878307492936286266)) (node (node (lf 130304812884133) (lf 9298023806540972556346) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510288981) (lf 1153035865762168882) (lf 6510288981) (lf 6510288981)) (lf 3195173) (lf 105563317338136))))))
set_option maxRecDepth 524288 in
private def p22441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f41298c9115c905f618a8023034e2bbc0cd8ad109320534017818302a608f465c823b08a611642ad8aaf000a2bd401c817d092205cc30381fb0b8e2bc4552868b0a6e334218ac0230306066c56881a715de126430f85c90c120aa60a6817902f6094c0218ae504222aaa017ccd3005e2b840f58aa4850312743544249829a09440bc8177093a010c5798215155505b629984a48187164c2838af70a5a15042a48af319162bba017c02f154a073c0608aaf0046060c0a981d515aa13440b98cd51956073456b8271050205440598ae5013e2aac10a820d15e62b4424e8253196503060a98c4281630db4212402382a6008c0e7816d19a6008a017caf103de2a92011c24915ea15e457082a9005e003c011803d00722a945758aaf01621654578848d04922bd4017800f018615e4570824915ea0aa4017800f00462a9401e8aeb00722abc058859515e20f740a9816d03f62b540a7831515ae02cc13b80c10482178418bc6af0c390c561248af50af22b84154802f001e008c552803d15d600e455780b10b2a2bc40fd8ad507ba054c121827119ce0fb2058c3dd08f6054c54b8a9501620a9c13880c30b9e02cc1218ad68187054c2ad824715ad02c61ee847b060e18d42e585e30c821a9406080c3062a0c5c2b180af016210241af835b0ab21074337817181c2174c2f7402f84922bd42bc8ae112be2bc42ca847519362abc0a9802f08b233640b88aeb090e0f74577853709ca1a342e586a50ac900be1248af50af22b844af8af10b2a11d464d8aaf19b22bac1ee802f0c860d8455246a984262bca2e7c5630182173c3544ceb8c421aac3094ce582a6121c0b84c9b8af22b841248af502a605c4243848d15de2bc42ca8c9b0aae154c2d988dd03162b442df897905c6339264dc24915ea15e45708af10b2a14dc4d78c9b0b6e16a264dc2a915ba2afc073826e8553092457a82a900722abc01e8aeb07ba326c577857315ed326e01c803d032e0fb61f688d685530aa44afc48d0d4f054c0b84699842e2aaa196c30906590aa666c857915c20b9c1248af515e216544af8aa502a62bac1548aaf007205c2321c307062e158c32186990d4d0aa61b0802b060e165423a83dd05520c5c64d863499cb0864572495f95e2121c5778537032e236c46788dd0b76155a2bcc24915ea3364575847b0af2121c2468aef15e214dc552837906c224240fc8ad50c7f13140a78ce48af3092457a8cd915d611ec183815302da05c40fc81ff004600e456a8aa515e22abc0a78073098a0d841ee81bd062e183c357863e8493054c248857904922b840fc816c849315e466f81fb049207045528af119b22bac1bc836112bd09262bc8aa50922054c1388171001e0924674cad704e62b94108850e99bf1244661c15302d915e6248815302da2b546618af1098a15e40a78cd9154a2bac039836108ee337a661cad50922054c0ff8ae1198609c413b8ad70492003c0b84cc3954a07fc5708ad5029e32dc1738cc315b9339e55281ff15c2053c1188cb699cb01cc1b08cde99c7054c1224ce1816a092266fc4e70d16171c30781bc99bb2bcc66dc21d15551a4656a81830336069c5688aef093205e465e81bc8ba317443484c8f8d5e181a0dfc07306c2323c0df4cd982a600f424981708af32bc429b8aef0af22bda66bc54115ed182e2e5860a8d07116c2e8868299ab073c0a9800d02e6334e552848d03de2bc2668c4e706b20d8463b8aea9927324c56a4ccf898a06ea666c505099b1334665c4cf0849332611b8cc78c0e1abc30b4cab954a00340a981eb03de2b845788285195533160a9849102e6003c1234cc38af62bda660caa5197f01cc0ea81b8997b182465dc6b10c2132e6059823a996f01cc0ef82a30372329c3184cb582a605ca659c23b0c3e172430481789963329c2ea4c8d82a63232657c309007a124c1944cad861200f4249832a995713440e645e5829a05e22e7c5cf0bc932a60a9848702d9329e357860e994b2bc4246817299471824358861e9943001411f4c9f98ea046a2ecc6710bb132762eb8c9b8d5619020b5c15302d532663468c978d56180264ac4d900fa0732649c28515c119fe2e5867f08b532461088c88991f139c30786af0d15323613f82449917125c2524c89954a143e04f8aaa8a17142c22e850e990f053c021817a94bf1afc2f84a5987fa17d4356866494af321c52b8a590736297a52bc3b1074a295a643c3b707560e7c53a4c85808212640bd4acd831606145664c838b7a1132640c3bd06a20e2a63fc0ff025931f6269852a98f70a6c63cc58f08d131de18483e5091e0cb226ac153092605ca269c4d509a6109263ac10102060082639c675095b1adc32e44ab895a113c2554c718d6e19d21b2c34f06c90fe61fc85ac98df0d441dd838a98db07041124c6b8b1a0704159829898d30f1c2244c678b1a169a632c35106e1318e55b8ab1049a2ad2630c2bd0239317e0708c5d8be21afc2f34c5b887203f42c4812518b316b414ac5f90cf61b1a149c29508460a4a083c107026913be27784ff08d104be084812e98af018c1a34c55826e313a629c2c91899314621983ff084e1102627c0ff025d313606b8122989710a41d7836498932bcc2988af0988f10cc1dc8407088931162148433075e10f6203843c988700e40b94c41816a091a61fc14b02c1) (ReplayFast.packedGroup 6 0x52c0e881b881670564122406f8afe2bda017c03b18ed008e0118183005e044c56a814f00de066c0cf8add15de02cc57082e702e62b9413a8cc10c1e171c30b82370a660932059c023016601bc0cf8aef03362b740898ad5029e00bc0c181ff15e22a94262853700e606f430785c70c2e08dc172809f0d322b92059c06f02262b5405984c9049b2bcc10d8c888167008c037819b15ba05cc57282e501662b8401782f9120905ce03782171911030e35586868167008c037819b15ba0b9c14e811315aa00bc48280b315ae09dc48182d7052502ce011806f03362b74173819f15de044c56a814f005e060c13f8ae504ea06ec3078cc50b8e2bd430b86310d0a11bc11b82a50a6614dc5798af1091a132c061406f82e62b8418a8abf05c62b940118183005e044c56a8ad10166069c5778499049a01bc0a78aa500e606f430885c90c121a540bd8c87007e2aac095835b15e614cc28e837b01390d6e56880230166069c57784990306044c56a814f005e09345528073037a18442e48609190e2aac0b98ae1062a0b8c272431582e62b840118183005e044c56a8ad10166069c5778499049a17142e38617046e14cc5798aa5013e0c541af4173805e02cc1ad817308a624121adc023030600bc0898ad515a202cc0d38aef093209342e285c70d161a140ff8af1154a14dc236863f094e139c575833306b232ba0b9c173191a02cc089802f049a2b540a7802315ca0d6c287869086b70b2c489428f846a243a126c11315aa130426284c915e22bcc246835b051e2a94572824d15c22bdc2d084578a82141a229c2f715ed0d6e0898ad509922bcc2628af115a2008c05981a715de12640c181ff15c22a94039831515ca08745558475190d0c560898ad5049b053c13a82e3196d05ce56880230166069c577849902262b540a7818315ae05cc30885c90c1205e4643825315562b941268ad715a2008c0c1811315aa053c05981a715de12640b986110b9218240bc825315ca321c555817b007e1a54037821d15e614cc28e837b062a02720b9cad1004602cc0d38aef0932044c56a814f005e060c0b9827915ca1594147c11315aa13242ac424d843a0d6a0b9c14f037606e422c8003000e05ec65182408167044c5688ad5029e008c0c18add0366121c22b817315ae09340bc86090b92184430f828f02262b540a7802f01822abc059823f08b21592147c11315aa143c23d41738046060c56e8ad102e62b9412882e502262b540a7845702f2114c30341738a9205ca13fc02f04fe24120b9c523004606cc2438add005e05cc14789048b8b053c303860f02f615e600181bc84ff0b5c671417382262b54017815305c20b9c5708af704fe05cc15f803d0b422a945758af1189211dc31f452388ae2b740898ad115aa053c01780230306152457984c90af205ec6438003007e2aac0de860f0c22171c2e486170d2a148c17082e715c22afc13f812b05bd148e555811315aa2bcc2648023058201bc0a7802f030608dc62481ff15ee2b845528abf02560bcc04e888106f6148c62d8cb68af3044c56a8af30992053c01786090b9218442b2c50f0379158e17382368ab32bcc2a4c21d1911143e0398aa489cb0874572445795a21274579845500462b740898ad5029e00bc0c18aa5191201cc10e81bd15ca183c172825108a7171c314826486bf336c572406f80de0d7c56b406f88a601bc006811315aa053c017815308ae18242e48611037a1314652445780de115c229800d02262b4456a814f005e008c0c1815302f205ec643824d04a600145558add15ca023c0d3821d15de2bcc29984c9037a183c30985c70b96185c310823705c20b7c13882410ab605cc2488af488af044c5688ad5029e00bc011818308aa115c24c81bd15de184430981a70b92172c56e86090c421392229c06f02262b4456a814f0046060c1af8ad708f6184430985c90b961824310845308ae126457781a715ba13961268ca102ed114e089806f06be2b5c23d86130b96188430885c90c12183c2e386850c2e2b4456a814f005e008c0c1817902f6321c1268253000a2aac56e8ae5011e069c10e8aef15e614cc11b82e105be09c41208453094911ee0898ad5029e00bc66081bd04ee131457081ff15e111d60898ad5029e00bc30485c90c2233040de827509922b94579821d0a1d0fb626d820486bf006c0a9824686b7132457942f9957e0be457b428f86be2afa140c5c50011044e1ad811315ba00bc011818302a60fb40cf848715a205cc644821504222b94172824905022414303852d1892171c26886310a0e0a3c2c9802f04e20abc1528ae08503008c1f6819f15a2044c56e802f03060b9414043ed86b6044c56e802f00462bbc0d9820b041e2b9457982e50a66241448785bf0aa90d7e1798af686b7044c56e81f915c20b9c0fd802f0046060c6448215041a08446248ad115ca0a0611b8cc7049105f6124804315ca0a040bd411386b6008c0d38aef15e614cc0898271005e054c0be890f0aa612342688173051f00340e6417d822607e45708aa519d209c4671411380460d6c64481a715de2bcc299821115ca044c0fd81c10aa6259a089c023034e2bbc1ad8af30a6605f456b802f02a6240c4878285051e154c2aa8ae1091a0b8c0b9890500720bec089435b842a322218ac12b157d05f6011819b15a2)) (q (ReplayFast.packedGroup 6 0x5c46284ad186a20dd20b8c1710cf901b6068806c959718bc2f94aaf878e112a25fc487097d11062198440955710e40688122954b162c2344a978846169a325c6ad0c9514fe2d9853f0b012a5630380da8d7b13cc27484688b9b14a42e646b58b1210dc16885ac8b8f171c338c3f30cf1192632986488b9b026c1c743e187b20f82004c0090ce21732152c43905491aae06880de8a7f14fc2d4463d88720b5462645df8c7a177a329c6bf0ca5038e02980570fd5036e07183f301b51aa62dc86428d431a8c35046a5895e13cc2a846998ad20faa227c5b3089d1a561e1838e805b10e4016469185a619e621b8678850b10dc142468d8b760bfa343c35108491686219842b0b0a168233ccc59024519be14f82e88cc731d408a462f8d6e18ba32fc3d9061e0f7a311c6bf0c45197635f866307f9196611c82548c8b106c1544643879a1122320c6c50c7f1a8c32c463980aa038214ac43905aa0a5231ac3b500aa0002315c3dd01b918962c282a887970f2c224462180aa037214ac585052a313230fc405076a10fa097c2d9025d187635f86bd06bd0a9615280d10cfa048c2fdc63d0bf5184612a860f8d5a1892303c6770bd71ab42f545798d7e15e214ac295055118062c682b50b4500b601681228bf31afc31182548be30b2c13fc27f06bd17be16e8c548bdb0b7409745c58b8a17c2036c407086603f403681228bc70c641f345d381ae08ea2e7c4810a0d172e33d867880db317406f406b80d6002c03645c98b0e0a7c2cc45c7886e16822e2c6bf0ce515e621b85788b43110433986bf0af31af42d6456598a20ba433c867b0c7515660a180308a47161462882a90a1f19cc23ac6bf0d79116625b8556889f13e42d2435f886e0b2c2d6435b8ce6314218ac3010af60bf217cc0cb022d0aa621b82d50b5905f60a2817c854b101c22042858b5a09fe35e86bf0c720ba20b9c2cd085605ca129c2cb02e5093606480c5004109260af8598848b1adc35a423b88720b1407e812282fb170422641798d5a197a0b9c4370b0a008c2d681658d6a1adc36041618cba1adc2f4415f98e21ad2089c56708d101be33d85f8806316d4226402d85d217c435f8638804716142cc400780620582002c31907d100060118acb06b605e40168ad700462b2c0a5800515a20004577819305f217f4357860f0c3a01bc12080070226057a037c02315960004577819305f217f4357860f000a2b440bc814b08b206ec0af4001847605f456e817900de00020afc2a515a900060168ad700462b2c0a5815f048200040b2415f805a2b5c2ad850e80df057c572806f15c20b8c0bc81730c4105960b2847d0a1d08ee0af8ae500de2b841718179049905f60af8ae500de2b84171802d15ae008c565824b031e0be42ff86b10c5609920bbc67b0bd901be0bc815f15ca00b456b80231596052c0378add0496063c17c85fd0d5e187465c8474800b008c5658185005a2b5c0af8ae504a605e40a582f90bfa1abc303861d02ee001411d417982be2b940168ad704f22b54152815f15ca00b456b827915aa008c565814b15a2094c0c2817d15560854579849d02f2181c35785fd154a008c565818503ce0be20bec02315962b440c2802d15ae057c57282530296010c0bb86070d5e17f41af82f882bf057c0118acb031e064c1428adc82bf008c565814b02be2b441058219042e2b545798aab03a2113c30986ab0c020be20afc24502fa2b540118acb05f2057c2fe8aab0d5e087413f424582fa2b540118315159505f60168ad700462b2c1098af3093a0aa430386af0bfa0d6c17c402d80462b2c0a5802d15ba063c1af85590bfa1abc303852315a20924572824515aa08440be8aaa848b0924572852315a20d7c2ac85fd0d5e00b456e80231596063c122815f19b909262918ad106be15642fe86af0c1e181c0168add00462b2c0c7814b04a209240bc817715aa11542bc452386be15642fe86af0c1e008c565814b154a027c555821b041a2bcc56a84c90a4515660168add00462b2c0c782f88a4701cc0de445182b23382227c4c90a45057e021814b08a205ec227845502be139429144518296181c30486af0d6217f4308815f08a2148a2a4c5ff0d6218aa291c0750379143e2be8af489cb329c2fe424782b2091a260c6710c8912a60a5816488eb2abc0888abe88a71264254431583b62a920b1c95b05a62202016c023159600b40c28ad10306056423a8180805b058c059827108a62b5418a802c88f7052c0af402d80462b2c0e881590296310423d8aaf15e600b410d8161155617f403a86af0c1e06e223dc15900462b2c0a581d1099206ec30986ab0c0205840168c41155d11d600a824688df0b14161887c88a7058c152c20d1911058e0118acb0296058c35785fd06be0c541528160862b008c565847d062a2bd21afc02315960d6e0f38aa4862b008c56584730afa2bba17cc0231596052c0ae802315960a960148aa48513052c23e815e84ff2bcc122c49d099217120b1c159048e183c0ac80b502c609fc122428580de2bba13fc023159609fc0f281d1192509fe138802315962abc016814b03762b54144828515ca2b84171824d02b9058e0118acb016a2abc016860f0c0e2b440a5845108aa05ec00180b304e2044c56a8289050a2b9457081e505c6058c126c60102e71aac31a82a28227) (q (ReplayFast.packedGroup 6 0x167e04d839081c724140a280e282c30f14294855481c724c448281611a42243409c80e30fe21f343f3853f0ff1038e071890a8a7f31441c6c6450ce5038e09c88710fee16dc15d88770a7e0b04178869b083e038c2ae859f0d1a109c1c685f314be12b433983df1a720c341c98370871b034409386ad010e14a41df838c81c716a42c084f9097212dc2a588c900d6038c49080008d37113c346c68d155603f4481468d94be19cc4848d388a7f1fdc43b85b7084e0aec491853f0b3e1a3435f857d0726155a29fc5b70b5213e429f82ff0d7e0e4c1d783b50aaa12dc495453f8b6e16a427984f90a7e1afc1d787250e4e1a6a491c2bb089e1a3421386bf12130ebc4844921875e0ed44954877884e0f642198945123e249c2c482d519e203f42f98a5f00de199c33986c7069a34e42d88393074614441c489388fef0aec2c681050fe60b5c14b47f395de046a356c0d11556049c07e808d12490586482813902c21fc43f987f70f9a1fe429187e682c324c46908161120a04e443886ad121a03444828139084e250c43b85bf076a187c35f86731a7a31c44918d2d122924761568d3a82c3241409c88711a420584356c93d1276247449f82d50b410586690890d01a224c44828427128616fc25b89210726058469b85810aba0d0c1868c7282c312dc2df82ad020a1ab42c0855d0692013469881608d5b12dc2df82690aaa155c26586ad0a1a0d0c1a48309063a11a400b8064924312dc48285bf084e034435f8d390b0219cc33a867d0aba12b412285df07be0c341a38343009a0f0c1e4892118e234f648282ad1a7924864908923123624642c2808d0b2e0d840564d3d920a34ee16b82fe928725144a18523123d34e6213843e9a6f2404068825b04d2232402980e10bce297c67e89029a5717146284931920a0514695492f820a046a43bc877122e24bc291893098e311d452f863d125203f46384d3580aa34ce06e8d31816e046a695cd2b1219189e313860f00de34be361863c9a5734ac3f24d2d81fa0b4c2c485c69a5724146238139120219cc23a8a5f122618f443846bf84b61afc13488c899ef023467b83809a53048407b811a8d7f014c21e86bf01a204e44394d2783960a62692c08d0159348e046812099e303f46784d219a421fc4203893a9a43100c1ff87f29a3f014c068843c9a3b014c56a4d1b80a61afa62cc0d718b134660468ca29a0334040904d178b96110268ac08d16b1344e2e584429a0701646814d11811a0492643c42707fe0e9c1878c869a1f12e413685809a1b0cac24583749a1704d4047c08f012a0082684c0871a0f0efc1a88c8c99b70cbc66d4c65877e3192682c4b508d1340e13680f0865b124c1964d0187f60dfa67fc30d068d33f616780fd186133ee28c8cf987060e041fd8cf78832048267ac4750b0a33ce28c85aa99e30b4c5554669886e034c33486c70b5533be1be86410b5533b6068808d01ba32de2f58cb6812f025c63f4ce9879a112a0b0c16107c5339e325833895af02240458ad6863f15ac18f83e699c712f425a832899a3041415a858d19a1316607e8c5899c3011c0334cdd81a2336e04686a299ab1b0c069866499a718fc2fb4cd18b4a168c2128489099e1422667c5850b55331e20b85aa9983179c322ca5f08ea18f6322863c8a4b0d542928388997f042409a4cb98066019a65bc5f50cae1a8a64ac2d5192a0aa2659c6990ad202dc1f380dd061a32ae1fd8338994b2a942d14ca3865e0dfa650c037064d326e1a98424992b1b1c0378126992716f42244c918b6a1122646c529071931ce6288c7307bd322628784408cc30d8c3288660990f0f842568675087d32162c285ac98ef101c11f4c71859e048a62ec48f0651316e1a8838898b31624167867898a710641bf416182c20372626c2810bc1312662480e089ab00f426a4c498bd619dc11f4c4394be19cc11f4c4180760ca256ec34d09b60dd256bc2810c512b3628c837c8d7f098456b46b78aba165a358c033006e0fa2357c32307cd1ab624583428d4b0e6426e836306fa194c32646a3886a2b7234dc4cb08d106fe23b81be8d27053c65b461f8866187a344c5b30d49001e23f80068d030624566418d831a321233dc14f197d11160a78cce824b10e4092423f886611120a8c151047d08f60a8823c84830544120417b829a05ea0dec14f037906e60a781b88377053c0dd4313860e0c4a1bfc43506fd0f8e1ec83e287bf0f641ef44438866110a2d6c4370b5904a621c8128824310e409041278872049a2d5c4370b5516c621b85b0870b10d41c24383886a0e0a1bec43506f90e0621a838082bb052c0ae46698cf619a2319c6b10c6517fe35885fe8ca31a8c32846658d5a1992333c6b70ccd193e35b864e883b1afc20e462d8d7e18b231bc6370d3519b631b86888c8f18dc32342818d5e0a02335c6af0d25116e340845a883b19ac20e46678cda10721fec66707f9199633283fc8cd319a41fe46918b1203f43484c3181ae048e21c812295eb101c21fc433087d16be21b85ae95e710e462945cd87861732192c30906490cae184832a82df054c0b7418182aa06021abc30b06ad0c9e184832686530c2419441cd82ae0732121c15904852bbe0ac8c4095d7055c64a4ae1875a13746184add824210641bf4ad781a610f6203843301c2181c21e4ad5880e) (ReplayFast.packedGroup 6 0x394626885049c9f165461b4e4d811a0dfa032c04700c9392e2c3858511d1348e0688d229c93123465a4e4785a626b2722c4910d4d34be2fa8d2e9c870704110409981320082713c0870786389a276c4ed08d138b6271808306cd1dd61e18e2c8ee71dcc3ba80209c830ebc6c94e3f8aba38a2694c0d1016e34a26eec10505620462452c0d10d2111be6ee846f114938f61e08348980f2e542238c069c7708c411688c89c730d3c046812119a60dfa49dc2bd020a163449d402d859a00b420d8284981f303c5ce4e37818e03340104c0f982a111c607493d820a0ac449e4e3582060462719c1cd08ba32d26a7c01b1a9d38c66d18c5d1c512fe65fc8bff04ee3042717c3d9085a199a716c529071138ae28c85af0c82359237bc6f50dee0082385c70b0e1a0082076c05b01d938a606583ea9ad70b746b54e278a520e3a712c3c108950f8621683e09c4705540ab84650a56088264cc1f5193135562188d54992b035c64a4e0d84d2383244dc2cb113536ee0ea8dba87cb123c1f2414b8b0a0d7a003c14b000d38860a1844c9b0b14646c285b09c3f161416685c6825f04f4097437d873a0cbc1be441d94be10e42c3823b01fa0fdc20e4e1d826e03ba352c34f08621a923d1c1090f45386e1a78db69c3316246d443a787b60e9a3dcc40708061ee2396c5bf06091c9e39384dd09c61cb2393c7b109be1c9a70bc2c105f91ca6394872f0a321cb270ac5910849384e2c485850f1530b6184830b06ed2b4e615853118591a062138c72833306643408bbd03222b4a708c309068d383e16985ac9c1b12e40d94e0b80a610f20adc15b178a07cc6d0428b851610925f7c1d103d22fba688c3090976315a3d6c30b020a1e8e2c684248f430b4c68843a7861236c43a9439787261ab435f87a1072e0e9c3d147a18f5a0e743d046bf86120c2c35f4e09861603fc2124e0786120c2c27c83768d5b0c24356472584d603ba091c725024538163c8830f0f25380e3db87ab061e1f02700c3c306850f961f2832a9bff15a4300450f8a1e1ad26fec40d08360a926fdc5fb0d9216c2071c14101c5149e29384689bf305640ab829a831b05340c64df782ae073423180209beb0ffc6c84df3899206ea6f8c0fd155537be24381a9006a05ba0d1c1a31bcd37b61a785851b5137ae0248047044537a66ea88b2936b0b4c4da4de7809206026f2c4c50379378e26184e69bc314cc11b4ddf885634b26eec2cd05960b1c4484ddb8b0a171a6ecc4271a59226e16a82d11135375e0208dce9bab0b3c5004dd384a217926e8c4c90379129e2998497094d010e0218dcf893a05ea6e6c52d1b65372e27884689b93010c6e3c49902f534e61ff8d389b8b0e8c11f4dc38cda18326e0c047013936fe014815c89cb13940de425981ae0b543138258993311e46de8c9909cd36f60148c3e9b7701cc0de4db9828204726dbc32f073a0dfa6dac2b51b0d36ce26585049b6315a41f34daf86a20efc27a832306e134961cd8d249b5b10141ce843e9b1710146c54dab880a08fa2e2c3f107f610fc2e281229b530e8428c8da78b561b14363863f0b960df41f8843e9b4b032c08a4bb7880a0ecc6394bb5976e14dc5da4da381960fa2564c48b091e16a20ccc193031606645644beb97d62f5c0f38b3697d707940f58b2483b307645e58b2f03e22fca0eccbeb03be07645924beb97d62f5a5e2cda3178a2ca40ee8b1e978b078c5e24da3966a2f540ed8bf09b4336840ef81f11791368659681d91645367e13b8bf68e4b0ffc3924d9d877a11225f5cb3703b62fca5e2c1f517892f8659281ef17c12f365fb81d516792f065e081d703a22f325e0cbeb03d22f026cdc48d198521361d783b91099366609c8d7a9b2f0e046cac40b087d248625d89209b2710a421f45578aae0e1c2a84d91871a11026c7c42b0852264a6c6c4e11221362e215843e9b1317dc31f85f508720234197866508220dfa6c3c1050231361620b837c9b0713bc2d24d8195c602845b54d7f899e0d5a6bec0cd023935ee07f81189af32bbc1494d7798ea04626bac0ff022935ce2c3859899db0ed46764d71880e11026b7c2ad060135b62c48c729ad704240984d2b9a5630c208bc139057603fc08b4d698a0616926b3c38707a535961a783809ac713ec2d24d6183820a4a6afc58d052d357606980d110f92b361d4834f065e2b326adc0a101b5356616b83009aaf0b6c099493f855624fa6aac4dd0b0e166a6a9c09b0261354602683449a9f04041ab84249a9b041415681168d1b0cbc3464d4b89c6166a69fcd4b1a7e25626a5cd4912d60b3c4474d4985a20b5443f4d3f9a7e251a6a3cd4703a2079c0f28b289a8f351c58e81eb1789351e0ea81d3163d351601c8d43892232d26a0c00d0036033a69fc2d310f934f61e785549a6f0f0c2aa4ced80aa10f2346c05519d90f8e21383e28907120c3464d21829e07440034c738af210fa06fc0d301bd22ee4f58c73117532ee446895705aa26ca639c2d5152131c6303844087c30c3c1f0407580ea06e24a1c40f081a19e249fc2d7127b070414c493b83820a6a308c6110d8524e665d861892630a7408b492396020294554492187860d22484c3b908850c8619080cd07d121de2e884e68fe313e463245798af219ca392c5c51a711afe27c83708d5b12dc1a1469b801a019a346c4810b51)))) (q (q (ReplayFast.packedGroup 6 0x297c23a864513a23a14166879b824a049c20d83f88c7b047c154867318a227ac45d863c855319144e883a3059a3b32140c1051b463a0418482a90f360a0432286731cea1ddc3d34e7594c21dde1da8daa85031ddc14089e48f371e6c1668d350ce634ee689840d011a0e8c64a8dab13ad34d61d18ecc8f372744518879b0c8a3a72694c2cd1a270e8c2218ecd0ce5316e1ff8e748d4710ac62d83bb13121a8c4ac4c5b92f63b3c4a444178012050420b8d1318b616646808d291cea0ffc4cb4d298b0a39d41ff8ecf12a1344e27e81c105620812680c22d122516664bd89490a4625ca20bc10518b600240658141082e25c41dd899e882f10ac20b83a30885105e714855d019604146808675048a19cc21584170b311e9e3d387a905012c7e28885548d47035c1d1808d080a187c19786731b2a194c3514ad78c3e0e8c53147f7892215b239ac1ef163d1cc616a863d811a0e8c64a8ecd081a145e33984428a2b16dc6ff44b58c0e037222dc5850b350aa615489b287bf172c73b43bb82360fac14e855d02e50026004811f08760b840a440b98bce17ac52f867701710aa62c682b5089d072618683de81f7014c69440bb8b9601bc05ccd71081e2aaa028c40701a20b546c88dfd081e19e2004c009023e10ec3fb814880130aa4004880d101e1fec405842b0c4a0ee4027cd130d8d002608f843b02920b5c15482ad020a034420380bb0ce619d433b80b914be194c25685eb136625644d8842b0772346c46f82691a6625641dc842b1a36237c3b387610eca01340288055009e262425e81b302fe07244d38009133e31bc10d8eaa8013101c068808d1d5e048428b851501f603e41a38009061a116c1ef41c99d22001471b81c91af102ee2038c471cee26ba05cc40701a2047c21d8149055a0414339867714be194c23a85eb0c7a25541dc8099129e02e446580531a6502e639b87350e6219dc2f580d105ae0ab40828183096a34d44a883bb01c2037468f8265017602e456b43bb809a01541dd894a9a6b33ec69a894a896b3a4425a8c791a4e11a21ddc3bb069134a613080e088b7157c2b0845a9a3f034433b85eb0ce6297c69442a9823e10ec0a482ad18b616fc69d825b04d20aa43398d1f0746267476488049a3f08fc221840708562032154c475055226744a78625133d0aa623a8a5f0746023420b8d1f01ae0aa4090880f11be103c7054d1f92ae1fec465842b1a3d3b3e0468c949d9b194c52f808d18a7049c09283fb18a53b2e068812698b714a462d4ec9880e39da62dc3bf18b53b1e213898c9d8b138c1b34a2187722882761c0e503653b0673b8c5115213afe1dc823e94db0ee45364daf857a36ba75eca47076a3aee6d18319146128be1da83b9145d3ae61dc8a509d6f0e8c51e4d4b820a352a750ce771d42275a75ac587085639dc759c15f0b350f7e21383de923f08d4116891e9d0b021c0468d0713c9340614e811a8f371e6c5188281073a28fa140c3510501105e1d1808d0ca6297c20d84171a011dd61a8877499f70d441dd8e8498930ed402a8c488133023467d409381260262758c503152e046a757c3a319ed18ce319860899f3023467c4d299a520372756c5010412124c1bb4eab86a20eec1c44daf86a2140c2d285a906ea0eec6d74ea989f20d441df83749b2b17dc52f863f0ce636541bf4ea5824203444074ea3883e0dd41e48daf8846107c751811a98cb0e8c214843f0ce6297c3298ea4850336bc14044f5877e149423484f506363192753c40f087d3a961a7808d1a0132360438c8c9d3f048467b840f0ca619cc57a4d978bee297c31f86731b2d339e1ce8ce71b59195e24f853c87530ea45668519069e0cbc32b8cef082619926fcc1051bf137564da8dd513a52e6674f8b989d470ddc1f2c03b07c93a861d9823e9d3f0b9c5cf4e9d8ce636aa74dc6370c19345e66c82088c77345c31d4e9981ae0b240934e978312375a74aca5f04753a4e0438c6e9d2305640ab82929d1f0824746c0391c890ce6197839506713a2e245848907cd196e32d85fb02413a2616782a49d0f108408c4e8586320dca152c42b05492b2e565827c9a1b034406b881a8bc334341b940bd8bc202f2741c0fd0f41399e1b18e670b2d3a0618c8da29cff0ef462d4e7d877a112a73dc1ab1751339e67386769cf313f41ba4e778856110273ac2cd0b4139ce16282c9128d39c619784d8936b0b544da49e7861e279a737c0cb023539b6031892089b302341a784d891fb08c447e4d4b8562046a150c4310542352a633c2b518cd1fe61e0844889b3049c6698d1886af13641ab428198f21092045c08b050110e641682b10ff10fde046834f086210e407e82c50b0e04941fa85f307ee199a68cc39b06fd0eae1d5834f1a31358e2dc8d6299bb0cbc66e4e6b81062d1a734c3b1010613841b343f588720d3c046839b1c7204841fa86670be5399e186855d07cd399625d85529c5f16142c38a009c2b0d3c71749fb859a0b244f745f9846223fa2a3c2390bf1121624289fb059a289a242c2c505a6293a196c46306163852193c3910a8e0e2a192c03d065906d61938325195e00dc24281b49cc701545634e6195920c9272fc62705aa095272ec0391c91396e08181cc98bb0fac62e83e89cb30cfc35883289caf13440e64e479c8e259272ac26905f9394e24584cf0a09) (q (ReplayFast.packedGroup 6 0x4941fd841908360e1432085b0921319cc4da48418276313a3cdc1fb1c911cc613483048cdf0b0c337444f8a322d7a1adc2cd0f35022e1ad808b028200243bb8c51089e1cc46968c590856210435189ca9083314475e88408e6328cc7408a48889f27d474089f886b719cc1ad808b028219e44bd435b8012022c0a0895a8553242462880090116113c1d183b507720d6c4a180fd12c20aa43518a8114fa3164398496198a20e8c21585c515ae3a0454049438746250c7408c51142d242622783a31212278433949098012113c1d1896086b7050400489f7145a3a0475b835b14be33f44e448419a72110c3bb842b1d76291a227c08b028200244208909138234e44f4867115021a8c7408a8b089e298a338c0fd0b1219c411f49e9942e3a043bb8a029383210433989c113c319e44cf49c1801221044b0479b88ea297c3cd490992120b4c1628a40921327dc1668a1e9177280428c89fc9083022c0a08909108222ec16982c5059e274a420c909011605040048841117526d6093812507e63a9a484c08b028219cc52f8ecd121233f474182c513a524263398ecd011605040048840908f194c52f8cf8908339cc4da8a00905317dc6cb863f07e20e0a31ec443047e102c31e48278856110a412c2cd0f430e8c3bacecd0ce622ea357c0d901151a1e2b586ae8bc3310c6f8446f9ce611ba1f1c3ff07c50db61b68e5287c310041f045c58856387a28bc39f1b1106fe6be8d76829f053c0df444f8856187a20bc06b0001072616980fd011a0e8c3d085c51b290266202809882430c6400280b71aa2037204cc3b5011a105a045c1c901160264227880f0392022c04c844f01fa034428b85e1188e19cc52f8121011a021c637899e8bc32a3c628867314be0484043808d18de2a2228bc0d101fa33ec4d88c470ce6297c343444f9a5a162416986790856109c33988bb089e201c67d83191b62214a227c0bb188e1b1c2d885111d5629f454385690bc50266227808b0132203a227c1c90116026422783b9076a29ba227c407047e19cc52f8cfd12b1026662c86790ce61ddc452881281170724004844f12d600240458099104e0ffc2138d9110210266004805101320ee44e04099880e034411f867314be11d404c8c6f1d56021c2888121083616aa04cc407047e19cc02880090131022e0048cfb063236c42f0808b10522094415842b19ea145a2f0c3b90746286a045c051080e08fc04c867281130224045444f801207244b58009089e27b433984eb8c8a251a227c3b9076a282204cc65314be270404c89ba839307243398c51089e1784275877507e6101c34888568eeb314473b823f07461cc462c8ec11d522a02398c9eb1d5227822f0c44f039219cc3bb8c51023e10ec0a485e1108229a420382d31cee22ec5338ea914b917863bb89f1108e34b42158986889f07243398c51023e10ec0a48009089e13ac511882700a226f2227c777121220844f884071cee282a0e4ca5f13d2113c00485e10eea07246288827142e101c6e241c98792047c21d81490e6212dc3298a5f0b7e03440e48645143e0e8c58f8cf68393101c33b85eb0cea12b40e4825b04d2038402988e0839312dc2df85810aba0d0c0e489bc921331443bb8a048bc300242f08731921220b22f0c009023e10ec0a4844f0e620efc1a885bf12ba0dcc2f083b500aa00dc57b444f94be13ac22789e981fa19e44f48d07010e3a92423c777108e3b2453849e994be19e440780fd01a21a1e090808d133d13ae1e484b706320d0a227c11f087605244f8800913d20d441df84eb0d0e113c3bb4687941a19144db44eb877e0d44086868706ea13ac2c8444f8ffa101c4b58645136e015422749f18b7e0aec27c85690b5127b63bb823f080e20824f4c0090e63250c398865314be20b45068cdd143d1cc64a187311211250e1d183b51405242632288108e6319144b080d10ca6297c66d89b68cf311d42c48e0e889f323468f428181ae19e2004c28100121cc435182b50b1a113c082868713d231444f688bb1502278453e80d7128624224f6c2c9059a27b24f4c67313d2253c322899e93d319cc69a89cf85920b344ac48bb811a0e8c689823f081e102c1f8812519a63932398c2810b1a00240a081050d0e1a8c15a858d089e1cc231ec3f30c791cc645d8c51149228f439889ca917719cc45d89cf148219144e449cf8772194c52f809912f522ee5298645139d1a8e06586988cb7103c221463d811a196c1c042a99cea3a0453f42818012050414082a9001205044bd8599846a26c21c6c22f12090aa615485990c7a0e344ab86450ce631444d2438d820a3a041c686870b060b3435188bb01ae19e420784430c3e29b245dc9f113ae101475046a38ce619144ab438d93ca0e3473a463d8c7a19cc32289d08c7b31443518e81148d16662cc81050776316c2c2842b0c7a22ec484861f13d229947498c94917719cc32289508c7b10ac53e863d13c10eee06583ba8b3316642158e81145e1efe22187bd8ce61e9e32289488c7b0ee427ac6450a2d0aa627a82a90c7a19cc74086a3059a34ea351ceb91b5628c227ac42b1a5204142c2859901963a043514417865e3652140c0090282105c14084f514aa2a444f9842718a2035c16486731a26297c5458d09024d13d631e87a70ce631443de87bf14fe13d43bb8a668f4f) (ReplayFast.packedGroup 6 0x1d9c14f85870be2004400f801d0032229437b43cb8b7a0f2a57bc27108c61ee43e2c5930f811ee61388463196e1ee438687c18b2238223dcccb70de61f041848db114e21ee43ab83091b620b1c2c4874f0f8a2bdc36385cb18a208fc1d087ba95ef1ad466389548f8b0e5c2bc823e8f8332dc184870f0f961f042018a710f8a314433b85eb046a1f242d9839715ee12dc1a3804d0efa034c12f80e095ef0c2c07f84250f5603640088019045a0154033872f15ee0af427d83cf1d4616a2663c5890a3216c265bc8a50ecd28ae1848db10ebd1f0618487c11b621f2a4f0c0fd1a550dc6184830b06e124ce11a89549253041416f45218352278218ac2d902720c5228fc2ad0525115628f84550a41241e1628a2a89db13dc27646a5865e0c3c3524749898a36ea324c09f16d50dfe04f8aa286730cbc187834f067219241bf43a7874e331a341c14d093a1a0a2f4c519151116e61d085190e910d9e4888a7106cd13e604d83d0837312640dc436799f605144388cfb122224140a18cb712020b2406b83670fea1aa43f584f90fda32441e28e710fdd13e62dc83ca86cf24142da8367121e1aa4483436781ae097c67389090c72179c2f48a5f0c9e33f474c8af3013e028c20784191252136c1b3893309f22512499c933192124a64b0892899f700c44884ce781a2191412f8ce699f3026c6834cf7827621c267ac5eb0c71339e2f386388c4f035c313825699b70e9466d4cdd82fa241266dc2cd0249286e54486b2824b146450d808d0249334e04d8d6a996f08d44824129811a04a2310c4090c41315e1978bc4921302341cf832f01a232dc31c40f185ae0c0a04cc08d013234d4484402f98ae018c01780f097c7064c5f14ccb880e03ee06980fa998f36c42b48ac9194932fe09c8d6e997b04e416d8c4e8f9b1f9c06b87cc926f0ebc68d46078c0e037a499c937078a24ca629c66b0a392e460e784d4971b136c5c8417b806a05aa020c499008205ea251cc5309452e0e24c817a83bf077c5c181f11719077e0ef81db170932e665c8b0b03a22c1a65cc1e703aa2e0a64ecc9d03d607545c64c9d961e074c5854c6f8666019a629c0c30c252e4662981ef03aa2e42629cb1703ae2c2a52ec4fb14b9307e0a1844a943717ec36485f70c7e023428c838087f31b042f9858907f208ea505c6550be6314a4f4ccb9022904a606b82d5025103be09b8c7f012203bc06480c50e8a1d5c3aa808e933b0cbc1cf838291ab05942d847458e8a03bc06280c9026e31fc3b38763011d1d361a78e2c8e9327a469c47458e9a0e8c07780cb018a032409b8c7f0e9203bc06280c9026e31fc62a8d390ce611d416082dd14161d1435a873a8e8b109c1ff8745011e162439c474d81de03140648c8d026e31fc3a7874d011d1d263a98751011d1d160478c730ec51c46213842b13490f8611888de850708c446a40ef826e35d204bc23111b1024604880ef136604dc018409181de04dc22583931c4231fc0438c55058216f4018875d0ebe26bc14189870122267428c832f070618fc36285ae812304dc63f80ff012e024460f4283955e38944c98a1b133903be09b8c831c420a0c3b180ef0ea238a42bd8c6e850704dc63f83e11c3a0314064859318aa03fc08c808f01fe3824141832c87c315d471040ef82fa04dc2258c7f010e3154160873f0eb20f8405b80ef04da08c438843e18726321436086c5095a18fc1f0874d143614643a48383155e0cbc3a243e1877a0f043a483e10e89323609b809b18fd31be065814301dd0df6663837c989b021c6264c5f80ce000262dc4bd0691313616e8cbe988700d407a4c3d820a332c4b0448f9c5215ec2474c1f849a0452152c0fd05492f567438376837b127426481bc979f04dc63f417b82f6370c2524bc5859a034426c4ba589021412545c06301e513962628a8b00e61392094c517025123ce71d8905045608bc4794b5f993a021258fc0a101c12b5e029840318be37c2548ce4f18752a2e23c81f51b792a2623a85aa950f101c2d043df87be1aea540c2db060129fe16d813905f9057e0af8d92860b16dc1824a7d878a324a538c5b514d129b62de8a6982761132337c42b080e18ec3374a67843a15524f4c9e90ce5299616d8c5494c7016c07945f184be17c2338c6710cf219ca52ec58d0566169252cc405065e339a524c4810b0128ce16b81cc83c32f146d081f703c22c7230ac5311bc505462ad81508c1b183430a81bd82f6000c0de4a31983e2e942238c248cdf097c33740df84be037a31cc4090c7128be15b8d98945b0b6c6a9413581fe04d20a3c1470899288e0ba8226891f38a46d1848f0196050c07a8e590895287e06581411a99286e1cc8e2a86ab0d541c84a178a6614dc61e465b85ae196a0dcc1b9197a1792506c95f040a05aa505c7370e66023a504c2db0605280e09e8d5693eb0d441df8e7893e303fc09c82bb023126d61d188268e6b26d439a49ed830e374a4f5c4d7039927a632984750701278601a8ce49397064c6de49c1979e062c5dd413181fe04c24dac1e903ca079c59a4735936a07b439a49b5964607ac5ea49618b1a0ad42d249438a4e154232dc2ab05f902fe62680be8c7b10a41d784428703331c1c0441b883616b436186c70cca01bc20a81288837106c2098a5902510e161d188470ce6196c31e4125824e))) (q (ReplayFast.packedGroup 6 0x1dfc3e0867308ea1da40a5878c87df02641f787830b7e10ac04c8a650ed21b543c68937150e1c5416083fd84d21b6a1f7c2ad06fb04e40f94337844e16fc00c891d062b09a40c0424f885237b20f9c5bf150103c63dc81f301e2002418a86f281e30c543a783a30f72004400f801d0032093c04686f707fa1bf41f7840506fa1c2435f870d085610fc33984750e1e0cdc0a580f10df50df62028ebf0ce6194c23a837d0e1d0ff63a7824f011a0c543e2813d0e1208cc37643ef8e9e093c04683150f7210ec37e83d50e1e101400f80110032007437b833701e21bec16585a11c0e1c32078c5bf01e10cde135826d0df608c4376424f8032007418a809d0e9e093c19b877d07461dd45b08385059a14643b585bf12a90cde1278019003a0c5404e874f07462d6421d833707aa04f40c08b4f0eea0b5416482510f3e09ac5a9433796c20e8c2df877505aa0b243cf424f8032007418a809d06122d5c008801f0dee113c1fe87c507de1bf45ad8337155201a41368b53049e091c5a843fd8032007404e8a9b0e9e10d422787c50dfa0cbc20283fd0cba18fc3398db70816187a227c70f0e9e118c384852b089d17be20285a0862b17bc3dc41f38da21d3c1d187b90612101c0f986e91c12160c3c983e707d202dc18a823f0ce61e8c23a87ab0eda0d7c3c74315855a0c523d1c6770bd6188406987368f271d1c3a7832f0f7207cc21a8777080e1ca439b86770bd619cc06986390f46097c1ec87928f47034c32e472982120ab409c81188dd31ee40f987c50e520c2c3d184070e9e0e8c231845f1c1204e42c1823f0ce619dc23a85eb0f5e352c37447af816e1ebc679895501be1e623d7c77d01be1e7a394c1f30f8a0c2c3dc87a308c6117c6ee86e98a0e30b20f9c019003a02743a783a30f7210ec00881f300ce1ca46ee87af07aa345437447af880e1ebc0468aa90f5a01543d487ab085636443b647af8dfa1bbc02a8ac70b7e08b437d47298f72002437941f38f72101c3a787c503e600243848ebf0ce611d4004870f020a0c2c212858319e507ce23187b90f8a041400c801d013a1d3c008830b08be3774374808d0f5e1ca43d684250a0e2d745c6828716aa07cc65a8b4c8dd31c2411786ee870710ec04c87890e9e0ccc1ea88290daa0e0c339877687070cbc1d186530dd21eec1c146e988ea194c043808d0df2280c3c687690dd21dfa414c3330746004400c80d900aa317a3e0c3a3061226d43e047c587921ab23e0cd390f1636c43c247bb8a321e321bec51906f91ee604c873a8dd30b2c6c246d98dca1b6436986e90ce611d40a547af81a202341d188291d3d048e16780d7024505960b2859a8ee316241688c728e27034456b470b89f61542371c75b0a321d9a36ec13915011b6e09c83028daf0b0c4f046cd97e6075c60a467187d235141f3457781fa034471c43978dca01543d442a98e9e118c29685190a560f4c61941c98b1219c204cc74f0db61d9c04c8757074610ac027873681331b6c3ab87670ebe1d3c04c83970612004400f8db1019e0aa436b86dd07fe109c0e481170d990aa62038099003e00441848db1019e1d3c1d18589072e15dc3c981170e0603f41698e8301a2319476686710ce60aa22bbc407084e07243a181170de5078607e8d2282b7056c0f040998aee1d3c36d809914ca1b8c3ab87a10de51b8e16782d10e1d1a06185810f084915de04c86db072e1d3c184879507461e7c2c482d11b461e4c1ff868087df004400c8577097212dc03480f2809f013c35a4099872e02643b5413d80c612f4708409987de09ac36d874f0022007c00e80190ee20e8c09e85bf1a221c1c3be876d0dee0b4c04c413d8e9e1b6c1f78771074609ac0088463003e007400c89550e161bdc09e877d0a562a2c28c83d517590fbe13587af0b7e0fbc38380190e2606043714707827a2822371c74f0022007c00e8019013a1bdc383808d16d2061c5b243ef8f5e1b6c3b882c10e9e004400f801d00321df42c487b900d21ab41e4876f0dc610a41a783a3086a03f40468a0b18ca0fbc33347b9874609ac008801f003a0064079813d0dee02643b684b71c211ebe4aa82330e251c2e3ba870785a61df2371c2db0ded1b7e1848011003e007400c87031b621c2a36dc39702fa1d0a1fac0d107e919c62fd86c90a320b4c2d843978f721b4433886db072e15643bc46718db60e5c36f86710f721b8c2ac8c590f951b8e62c86e88db70e5c36f86710f721d3c38383f70db60f2c11a86e28e0f0e5c3838e210b7a24ca383c3970dbe19c407e8e21046a0a542de87c8872f0e5c3ab46df872e1ee413887070dbe03fc538832c8e0f0e5c3ab827108c604fc01887c08ce31d3c1cb87070f721b341ce870900320074008801f0dee0b0c170827108c6307c1c9870f0a560b7c1d0c51914610e762de8e20872f0e743798767058a1d3c1ce87bb0ce234b41d08397084e1eba3ddc58708561bcc16280fd0b8e1d9a36ccdad08861b641c983a10d5a1b8a1cec27108c61f1413884630f821ee41848db10e8a1ba436e8589058e0ffc2138c730e9e0e8437183978e9e0e741c983970d5a1ea23d7c3090f7636c43e347a5879a1ab2154c3091b620aa43d887a50f5d0aa61848db105511e961cb812285531d3c00e80190746023404c82a9013a34e45ac87a507921eea3dcc7b915ee) (q (ReplayFast.packedGroup 6 0x37bc6a1858089ab1354338472383a2079c597472197de2f0c0eb8bd08e3b2c940ea8bca8e3303f45658cfc8e2b159c25c89428e1b2f840f481e7168d1c2e74685210b011c26123829283c711d464241db83b61c245e381e316411c260fa81dd1655076e59d8bd903b62fd2269c4d308d11c1e1f38c4107d514be2978de28df311dc01583128def2afc0528b128ddf161464a46ed891a07fc060427998162fec13c8bf282bf0eb40af8d548dd303f4744413f827e1132372c56b07d51b8e16e8d0a850b1624163828489cf14c4261836109cd1b6e0c58dc888fb11f425446d9893a179236ac1971bc11b4e0d38ce48d7f3a3408d46b9866601aa021c49d00863a6c28e46ad83a62cd2355c6ab03ce07bc0ea8bc88d571a3459181d116591a360eb81e91639197e74683e68ca7100432f435b86b619ca146c06306910a2e146828a8ca301545764641881231220fcc1f905b10ace21882b2874f16cc1d3413d881204f22a0c429126d11662df873086af079c4e5414f83c6053a03ec07d06ad113e2048cb2875310dc1d4440b873638e21fec4311d890fee06b8e5e829f13140a743ef880e1aaa1d0c2bd1d610e7e2d5864113390e161e485bf08b10e0e23c8c3e866f0cdc0c2818713810cde19b818f17c50cde5dd819717790c7642688590762212a18ac07902650b66661816b08ba00340e642b387361d32157cbb50a6214cc5d942a986ea0f5418e8376827b0e7c34640f18b1a0acc6b14099813204f4379409981321d0c0be80f0813303c43a78011003e007400c809905521dcc66d877c824b0e9409242a98efa0f2c3b787a50eda16f41978bc51c421b4a04cc2e101e204f404c874f01ae0b2415482df055e1e2c648839305b20f2c3d287831ce21e0216cc0990f1a1d3c23187890a560e82157c78d0592164c0a586c700de0cb407b8c30855303c43a782a9055e15643af42af8f5a1b9412f823512121f1c3d287a885531d9c0a586c700de0b2406b874f011a049a078c0f10ead04f6078813d0ead0a860418b40827b04ec09e823519061d6a09ec13d02fa29b404c877f0f3204ec1178ddd120904f60788795027203c404c8787027a0264078878705b2118c29585bf197d04f616c813d0e5608bc3e182ad03e504f600c865b062a390a08bc42909e903c607880990e9e007400c8117013a04f415482a10a221d3c1d183850e021c34387858507dd0a861d182a10e1a1e2c3e58383066e1e74166877485430a8438787b708560e8c3d088270cea193c157438387460b043ba42af85821d34112878d03821cba150c42b05420e8c2c282af0eea209c64a82c10cea193c3b78383044a07043b443838e9a1c82157c46308be1c0437c83830dde1434271808316050a861d1808d0e021be438684290e1e161415783ef0a220e0c377874d09c6020c3288b470d7216fc15086fa87df10a41a78da6855f023438683a308c6117c28682af0707070411282c1190a1b1c2e589b4855f150c2a0809f16850aa609e8019003a027421d80990e9e0c2415783cf096e0d1c02682a90b660c246d887ad07461e0c3c28d390ce619f442385df0a223494041870b0e450abe1848db107461ab4154808d16de1eb43c18785061e1e02154c7ad0df104f63a782a9055e04f421d83d30032007404e874f0746026423183830a562dd428c87ad0f190e0e3d68788827b0aa409e42af811a1c2411a86fa827b117c231850508760f4c00c801d013a1d3c1d183fb027a170c5708b77011a1c22154c43b07a6006400e809d0e9e118c154852b055e023438087090e1e093c38642af88be118c28283a316e62dd429887090f921f1c2c28c9512a90aa62db843b07a6006400e809d0e9e0e8c157808d0e120aa438742af87462dda08bc0f10e9e0fbc08b810907060ff415787cb0f661f1c1a784291b5208bc2c1893f12210ff608b83ef055e1ecc08b812f07de0abc37285bf05b210a43bc893707fa1c62157c2d90212007c2c682af048e0a5a1c1c0f1022e0fbc1c187ad0f390e0e07881170f5a03c408b83ef0e9e0e8c3e587b30852110c33984750ef20d7c2c182dd045a24f4488413d8f96170c15487c6822f0fbc04c878b061236c4008801f027a0e0c3bf80cf022d0e0e04c878308521d3c1d1813d0daa2bd433984750f1a1da41af85831c1104f604c878d07de1e2c1c185b308761d3c3b4840b0efe1f04165867308ea16bc11885110e2a12e409e8d3c881709ac38343838876026418483d30f120e0c3c08343097a08cc38a43ef81321d3c1f7840b0f061e24127878c8817164c22f846307de141421d83d30e9e0e8c2058bab0e4e113c2e18bb0889f0aac5cd85950cb62ec42bd8bae881704e420583ef0e9e1e443cc824f0f3d102e2c9846307de10ec1e9874f07460b8429585c30dc630ca1fdc7b10b860aa43db43ef87de1d0c2c9874f01320fbc205842b0746110c33986530cee17ac33a864f08ea0c2436d874d089e1b6420383fb0efa034c12f89370c72038438e87ab009a12e41a343fb874610ac22186750c9e1d341a7867308ea194c18480190b0a052c54487210a22070416e82250442021c0c08e1b1a3212e43b683fb150e0d1c02682e50879113e3a783a30032313470d8d650a220b7435f814b0e42113c3b646db8f6e052c3b746bf80321cbc3d5844f838234440c082208817) (ReplayFast.packedGroup 6 0x80c2228ca70c2e08dc29885390f6e305c608819f043e31f20cac1c104e2065460a818d020a1fcc49d419597e6073c0c184db088a080c6538617046e14dc2988c13182e06a410e8d80830f3344482850b109a30520bcc179181608b43c48187123e08d41658944830f041413881c118d6061c0ca4179830609c40bc83330ff219a45f984bd1826167c668850b182a1b340da459f97e6060c0828271039e06d460a84cd031a163449d84ab9a9e091a0dac4450a6e184c06184aa82f322d40c18e21126e0dec0bc8cd10a16305402186cd123e08d44a2887b0fea339c49640438422084c5b58c170a62010a0bcc271038205e40c381950ae218020cacc15031b041466681690401061e5f981cf09b6111410186130336069c0d2860b17ce304c0c68ae282f3070408281790b1a1eb44b087c109fe37e4234417987da30542668ba5199a12242c040438426082c60b8be70986010a0b5cb6b037608742648c1680af0514398402d805a121436e897505ba302c4a982cb135900b6242802d02d500be404825f12a500b62cf805712460414016826d1a1e00bc73781b5181a061c0bc89db13ce27520bccd2f02f2263c687826d005e15744d0842d1305061e45e8a7a805b015c2cf85f9005a30140c3878311e1061e0c3819517ce379c571402d84b6189c47888e301ae00b2313c2310dc6189c4e645f98bf2293a2cfc057124622dc45688c3045a08c443c886d14ba2304218859f04a6225a2cfc55d1a1d015e16b891d1ab2302c444814104d2015c25b8c130b3e2dac3d282d5103218dc47147a590b623fc31bc05303262b8c5eb803500c9167e04680a318220f0c54282d513c505ae2428843124622fc0b587e3181505ae3d28183090a05ac0e08bf311260dec0e7827111ee2dac10e8217182e2f9c2648df3093a183430986370c161c7c74b85350b3d23de3d280a30142167a45fc8bf046a22b23d2c7a5149608cc478484382d6070416b851f8a3e04143f947e393f6293c16a89cc8b3f3044571806307ad05ae668816a890b121445a84851086167c60587e316d6027c59b4843973e04e44ba405780ae01ac571805310851f8e0958b9e80af01ac3f1805715c522d609d8b9e8b3f167c51382c313dd224e1e98c11112629dc1cd8a8291270f4c60883b1127d121624287af8f5e22d444948bd951a0c3c53546e3831606140c48c130dc62f5a421c05511ed015e02b8842916b0b7c6ea8c0a913708d4445489391660b7c449889b1815121649984848ed322e445e830f116912162428768918f31644aa4769911226b44b28c59114a2062242ce210ed21214456889f11860b1c4634485890a231a0b5c50b02d6305249fc3d314e60e94608493794ae0f4460849358862116a483c8a709ba22c2463c2df181522be4578935120e294a457c8af118e0b1c4504935859a0b4c4fe4933828a2e7a0b5c16b1526363453c492382922e7a47ec211181522ee6588dd082d705ac4a084dd1269135e26b859083ab16240ea86c10e9920a602a84090c9617ac4144859886e199c36085aa82f7122c0bd450983ce2e120bdc0b10a1105ae26f84e314ed03d60bd816b007203d2426c84d09be138451c484d94a2138c51b4509899a1422140c2d50501212e62c8968908f22ec4fb482999561882208c40908211d3e1cc874e88231464197841082670b6c04d8132904f2524168895a843f0e1c10f47c98b7e0bfa371c52115c5042608486e28f8f039c7614395872a17da3e2cc23183a111c5d147c3888e0002313c2d50c4d1c7e24e851c8a5f054c38f44e588da14ba0eec1dd09c91a360f7868c8df30d8437c435788e60d5a292c3c30a49106e21b841a8aef0e6c2bb47c18b1e30f21fcc2d307f10dfe49180a106fd0e5631f83948f77027c55647b980a600023dbcc0f0a6e304a1cac34f072910d622f84348ee70c2c3b947b398b225923d8c3af09e90e561ca8ca28f5f0b7c2378c0a84c7014c13180e08f4b08d447e47a388d231e464d47759d16333219cc401072a0ce2017c4b90eea00ba3ccc8cb0d6a23323c1c78312a5167e16582c7137d10d621a830b0b3e02621eec3dd14b11e5625b8e008f27321c4c4461d8b0618723c6c9ad0d6a254a174c25f05d1143e2878c508f1714046e5478998160b946024787877a2b423c2c0d319d909261248e768f07097446c43f387e63a52078c59301e20d9a3c0c53717511df62f580fa8adb15b42c0439f8a320e7a348c6790ce63afc1f986908ef30b1c54343378772013a0c7c18f066d1dd61e4806318b51dce1c880988edf0f24732463b89e2071410242e98596101c174863b0be11db6203835f04be034c36186c70bd6172c07080ab047d18ee206863a8ed7325412c808702ea087a3b4c141173d0d9667f83648cd301f4145441199de1044334474f8a32161421884dd069e2a2432686b31ccd1d361698cc68e5f01f4212445788ca118422b471f82ae351c100871e8d5b044c2d441d38b1a0a6a0c8c1d317e607ac597418f8d5a06440d1818f030a2f92356cbd3032a061c56781a3177d06460c8818f15bd194e1858389013106ae0d58550885b10b4329452782ae10d629480990a4d075621a8e1483a707540e98b3683af075c39781d50d591cbe0eb8bf103d62cb20ebc1ed03de075c594472b80a2237a393c913120631644384671806a))))) (q (q (q (ReplayFast.packedGroup 6 0x6d4053817d02da25ec09d88271729072e55b80a5161902c63ba84f10b2202c2053c17d02da06d40be816d12f6058c6038adb014e2cca0dec1631bd2274a0ddc16d036b0ac41c641ab903e0b4c3ea41a3839233c20cec3d9085e05820b6c16d0b7a16620cac083162d064e143872e831b137449a418b8562062a0b6c16d056216f40c5c23502f308b4487416d846a16f40b6895501de222c62c896682db05b42de8585053a05e4405418794be0616405888b19e2259a0b6c5b502d906060e782be82f317c44aa416d846a16f44d7416b87621384150416181fa0b4c21b8585053a2aac33c85f30d66199c56e845a829f10dc66a814a829b10c44c64147916222944ff413f806a1a9a095c0ff1251004e009869a81d704646da8e5a80d312e425b80688187030c08e40cf89122922061c11b01fe0522022c531008902fe01c811c815f0b7c11440858a2e0234765407f8202033a03ac12b0291015e65381bc808b332474b402d86660f42014c3330651000e0a78075000600a401a807f0052000c03a8035005a2cdc1b78c0d00560d6402b8c170a8601146098471017e2fcc03980850186175c2ea83330c16329c33d8271015e2f9c36d8b6b070e33841ea813f028e1eba05fc057182e058459b40578052000c2468075006a00b459b836f181a00ac1ac804317e607ec0b781a5017e0844324404380e622ec0424003805200b459b836f181a2fac00185d7192e05b2001c003182e00a40168beb166e0dbc606802b06b2027c0428b6b00e6010a001c029005a2fac5eb8b3706de3034015835902da17f43018c8f0bb2027c0428b6b000601cc5f9820d17ce06146e740298052053a021c21517e500a660a80eb182611b429b802900ea00b41ac8b3703de015c60b814d17ce062c24c804317e6058610a8648829b01240ce818080af30540168075005203ac59b805703de304c29b83590986125c272868b0ba2323c653866b0c3602bc5f3818b0db606f436c851b046e2dac5f982cb11f902be01a8049033a01a202bc075015e015a075c0290a4201d2022c3410089010e26288770c1900a660a8bd7005a0d6459b802917ce03ac60985370326326426184c5182e083c5f94029805207a423c802d06b206141c185fd0c0a329c2e88749008503ae0d180748087027c30a8042817f1e2417f890480e30cf465740458a8a03aa016c02d181a011459b8075067e02fa016c045166e01d40388035015e305403f804500ea0ccc0388b37015e30540a78341182611c4016843b02c22fcc039809f16d6053460b8533092e128c6e84161806a1e6a0a7c0bf166d02be199814f08ee1be40f784c10152030c04f868f182201cc5b580af17e5010e60b804317e501c603a8b37008a0ccc016843b17ae11fc0388c15015230441a08c1306ae064c302866d013e129c5b58c17029b150c6b340c380562d7c189407197ae00ac199814f0df207d426086470d1e176c042807300e22fcc5b580af017f02a460840af8682085460984e5182d011659b8075008a303465080371c62027c6708b6a808b01d459b816102d605e401a804500ff073c72440458a5a02a4608854b0a86304c60b8471008a175c0618c13092e00d404f8b6b008e01a40c184a4808b00d4016843b013e2dac0238ce100d20f3c0c1819d034a0dec5f38c0501b200ac238802d153a2a7c5cf80e51702061c03f863d0ce611d402284a70d0a19b4647866b0c361b6438f84550daa131c1af4045829a0c1c2028335061e197402280af017d061e0428003170505e60b5852d02c22cdc5eb8beb08fe05b4302866d015230442a585431826305c0c98c8a82db2f5c23f802b0951058659b807502c230440b5816d005a10ec1e78649006a011c2ab81a900d105b60b58161166e01d4026802d041230541b081ef125610142968c1108ee10ec1e7809f0eee0dec5b58677070e155c3258c17093e130c273833b0d160cc4629416b82c23044016843b07ad05860548b3681d706a425f40e981d603a408e414f86ba0d846088057867e3032021c21516d500b601684850086015c710864300d601d657180a5166d015e02b893311e5015e0e0805700ea041430086bf040101d60828ccd091a080202bc1c10409010e016848502f2015c0b68043120a064402b8905020a072c03a8c1502362fac6a2848d0c02143203ac1ef166d010e242802d02f205b40c1810504e2010c2668075029e2fcc14c858d0a1a122c2468c0d17ae34840c385fc829f060c03a8789020a13340a7848d034e14340b0858d0e5d053e0c180751816041445a8beb17ae1334321818304e20d9c2c9850d09621224245816118320f9c606807d000e10942fe8291062e2fec2ad823d05920b2c3b44075820a1334138814f00ea12342868601198a074a03acbf317ae07641b385930a1a122c60680070bfa329c03a816a829f08441098669078a0e3a021c02d090a05e4321852d030609c460a814f00861e2413881830a5a053c59b809f16d6029410a81ab15c5053e60a8bf3031a2f5c6578c0d029e2cda0c6c1dd166d010e334837b0085061e653867b166d05b60e08bf3039e190c0c18271089212e460983ed182a150c60b8497099206ec30980c302da11cc2388bd7195e30320bcc02d090a05e40a28d5882f305e40c1810504e2061c0e781c117e60654635818d182a) (q (ReplayFast.packedGroup 6 0xac415989048253001422483c50c8638841168129059a051c1588805059a0fdc0588820828f1fac05887ee825300145348e210f9d043e3ee8839108a214c166832f1a1a1362057c2df1835009e02a832f011a15dc19c89f880470454011800514d2005c14e802700860ac44bc8431110225dc26e810e80872414285884d1cd5009e011859900460014534818b04c1008e011800508920f145348017004e29540578286804f0014224852d14d2010c4d9888f12d60fdc013404385623402011c043000a11241e28643089a0444534829d015e051c218812907d6157401186b314be07844b8412982522202057c00508920f14321844d021a005c15889050106064c59780af09aa074459240af92da02bc4b94043800a11243218a6902c2010a0b6c7bb154d05ae11888dc80870f1406c800505be11bc59e809f014a2db40218ae882c72bb4553836115f50586158829d029a16142f8822d120105361168366822b04542c98017057a0d9c116896e822b005c00281151c42200a08ac29d002e264c4b789950b0a17c44a64027804e26c2058c3ab0c7e1b1464240af920a020c02a830f154e328459f4027878a267a00bc0051c4205f400b87ff046a005c1e5880a802f02bc0138017057a0e3200bc005004e02bc00b8449077a06d411440af846a009a053c09f16fd010e0098dc0804f0f2c4d8800508920ef41c983cb002e31a41ac80a7115e25dc14e81870bba08b444589851336259c487818500aa023409e83f901fa0af410f80ad004e18bc02181fc814f0f2c158817912ed01be23781bc80932cf40548c20802f29a4002c005015e123c0578c1f000a05b42e0829d0b7a16d4024822512f625bc4bc888112ee06343598475002d01262da85bd016202bc0a18c1f000a05b42e080a7053a017c7128341009225ec4b781bd00de38bc4bb818d04062352037c9ff14a2291c51f81631161012604c8bcf18aa0a6410e808f08c211943cb8505055d005e3128948800b16f42e085b50092047c0a68005183e050c0658da5077a041408a82be800b053400280a70d62012408f801702da170410b806f19c232040e9414d809205b42e080af183e0f1c1de80b1025225ea058c5c102da16f40da8976815f005c0b685c10ffd01be2e0801702da06d410b4049814e17040b68017009203bc440404986261f5200bc1ff0b820a842de80a700921ac403780d1002e05b414e814d086213740578e2f0b361acc35d817702c202c47128c5d016e18844b640b19c5e047c14386790161058602481110ade0faa057c1ff0542053426e80490b82164c2de801702da04141588775015e24120a6c01702da17044b7404980de005c2de82a10b2605b42e0829d009225bc4bb84dd021e0ac4482850b015f02bc0ca410f9c5e25ec2cd86b30cf2256a057c16d0b822414285816a80df01bc0b685c103fe22042e082a1014e005c06c816d027608f4712897b12de1d3c4b8406f8542005c02485bd01b205b42e080a7053a22044b7813b047a38944bb84dd045e24141588e2f12f6166c1018a1a809310bc0a640178542164c06c85c1014e0c4c03786b10d0e00140338ce1002e006402484690ade0d4c1f5810f084a134c3d184d7015d01be05380d9062616f40b685c112e617040b682a111020f64217897712f606ec037895b077a05820ddc5c1037500160028111155d05ae223816a854316d4150431382762abc11e42a18b8205b44bc422787e61aca112c4f9179d07f62c4827c822b050c2e080a7022a0b7c0818dc103fa15bc71441fd822a10845578099014e388c0fe8377006e0cac331845d009214ac11341fd83fa13c42958224853303142ba8e1c84db08d4405426184c2229444d4261846a259a11ec0ff13d2011c63f42178b7a20da0eac9c704c223aa0cecdf70d55058e07e81d4816328044238a88814f07fc2da80a7027605f40b6829d01620674158897b02c60a644bc41d9903e20ec10b8838833b02c40be85bd014e111c0b6850b120a05ac4b740b183b20ac40be85bd014e043409d8143088e05b43ff826d06a21e1c1b980b112f225ec4ad8881033a25ca114c97b02c601bc11440a782fa05b42de897702da05f4053823d053a0af4158897912f6209c14cc96f031a0a460f186b2842f085c3ea42879c5e28ec4598a01148210c407e83f484db25ec4bc806f0ffd029e0be80a702da16f42da823d12ee0ac473e844b07262abc12d80f312f225ec71787ff12e225b4208894880df38bc10181630b621b1c03781e1115233c44fb41e192b60784440423d82fa05b42de81d912ed08a652a88b1024a28fa0e9c83b103e16240e942178cf220c4359818c814f029c0ffc16d0b7a07a60be8976814f05f40dd80a703d203fc09d81150afe16d40be816d057e0cb4114823d03fe25ec1bf826f0362085c41381dc847b029c0f4857f0276313c157821d06fd08a662a8bcf04da0324062808f042e054c0cc8716843f17ec36485f70c7e16c41c085850b122872101c51912e107a60ec82b1014e05f42bf816d03d2111c4bd816305be080c572853b15cd080e05280ab167107a60ec82b102fa05b416f81bd03bb2c440528aba825325cc4ad894912da25c420080fd025107660b6817d0719029e053813b0395029e0b6817d036a029c0be82de83a71f544178833011a0e7a053c17d02da) (ReplayFast.packedGroup 6 0x28bc076895701da254c07682b700da045c0b6840703121f2416085a08313062443e4203816e20a20c4c9550d2208f44a3416d88560adc036816d12aa16fc396814502821f44696881082db21f4348894700da196c0a087fa822f2564076c0ed135628bc07681171112161415b87b305ae07046b082390ed5045e4d680ed945e03b408b888c81db045c0b680ed145e101c21581bc81db045c15b806d01da1cb40a081390f9d03b6517818902da10ac08b80ed02821f4c19b880a81db161421582b700da0bf41608c850d8e172c3e786f10de6222c1dc8bb71a72220c44380ed05f1062608b888f0e8a203a0b6c20303120adc54382c102d9080e08b82b700da29fc4474189822e0adc0368a7f0cb605043e741178312045c02889b28313045c11e80510dd225aa0b6c1c11af2352a08bc16d022e080a0b6c117056e01b417081890e5a05040b64189822e0adc03682e1042e06240b68e170661062621582b700da050417e82c1031208946968523144213d2112c9a713c225aa10bc42b056e01b4170808b02320bf407b842105820a546188d2b14be19cc30f844307260ee41b98a8f063229ba08bc06d03fe196c0a281410b7e0c7410b8861022e213a10bc42b09ea203a101c84b136505b61ab832c814305b405080a51609064e4d9895700a222320c4c2b7019636e202cc05901e505c624d8664828b064c036c2b71b32062415b806d0b7613ec2d4857d0ace0a1a091c4291d8d01b613581890b260adc11e826902fa16dc0a2806d02460f6c2b486df0b5213bc38286cb0dd61bfc2a086f482472224155812302e221f4203814704c2109c43541718fa61f5c18e87db0fb20a8421483ff0ee1048e44c87df044a21ba036c269028a06242db817d04d60adc11e825b024615a46d886990b520c2405b84ef0eaa05c4101869105a601b437042038e361b9c3bd85410f6905c610b83ef0bd619dc62288e7137205c450841238246391c4b2880913421c4c46c41238406048c34889551322202c2a088da8247080c09180d10492239411389de8493101c67e85f514be17ac3398ccb1c8223e2091c0fd063a217c42b81230541080e10b820300a20a62101c8e90406271210bc31d1022208c08b882c828b085c0a28189056e140c10b82fb1ad236bc124841f0551085e0c48503056e046410b8c608557219c19a87d2842f3a3c54b4189856e0aac1be8188840720b450a80d3044d062615f82ab056e08f412d826b02fa080c0c4888d135634344068053080e03842f38a5f19e233f44f94189830628944e18189055e0c4a101c17d05560c04101888904d61f3c19d842b03060adc27e820919b20de41c98d1b10f9080e2df817d04d6060c11e825b05c2085c2c3835700a6034417882031c8e37c42fa85fb131e26b42f586c906ba18e42d88999130614441bd420381a2089c10182d313290bc617885bf02fa09ac11e84fd0d5e0e14723806b03190d5e404880f01160b4c198421785e216fc0be826b047a096c170832d00a603441ab82171c8e283c4df835d143214a41b285e70c72281c1bdc4b71a6d0d9652f8623024e095c0438a2286bb03441cd8ecd09b2179c1f880e086af05f411e825b13ea13f4357838514322424503432d9012022c1964301855605f41358183056e08f418983010f9e222419dc87d0a82221219ac89f1122150444e43018b7e0c04160817d04d6096c101880901a225942c380fd1be217d42fd898f135a17ac364843107ea18e42d889991306144425b86950786299a101c42b04060cc6215832d0b0e03f42e3880e865b10ac41688110f62208a076c0cb064203b2194ccc101f50c4e27e8d1717a90aae15b8d9905560afe11e826911ba09a40be88d904d609a43f088cd11961ba443141899386062441542ab945e0aaa157c82b114628942a086af14250aae0be826b047a096c1198955055e202c4d4842b0556080c45042af918a2a4c514885d059e02e466542ab8dd2222a0b8c0d302e10a8640c87d1103a1a444084171880e014c0b88c468533204447089bd1122034468e40ed81da31d2143c2050a4e1542136cd9f17f9098635a877d0d8509262d48e450411063657480a51679006e00d818c847b0b5c15581c10a3d08a65a385951695089e21483af1c1508962a088b8843f035c16a86110c49085e215820380a607f20ffc0091bb907f620380d102e235c20f0c40701a212d46b841d9905219da0e9c4cb0a55071e33c84ea837b21fc43e8147111d06ee4d8864512a906d64808d911225064e16b8192835717344b84195958e029458d419385560bfa0c6c1c70e1106262a08a12808b0624022418b800a358a0c3c467086905e61cd836482ef16cc38a408f8136026404741618b1e349a0a6cd471cae1cd20a3cc890d6904a6391871c822b15742e482270045043e16787188087109c26f8eb318a1009e2158248804710ac1ef8d72802f01541ee8620800b05f400b82bd0062044415a800514d2388408a8023004e164c1178366804f1a6464889770d520f143ff888112da009c4b84023802e0af42c9814c802f008c08a810f025200145348e21002e0a7441b804305620762094c0051c4209b2087c00508920f145348e21021e20ec43088550fbe08b41fb8438821f001422483c50c8629a4710810f025220bc3ea8833075602c432a81ab0c9e))) (q (ReplayFast.packedGroup 6 0x2ee0978977136202ec44580ff02b6202c20382dd12aa0b2c17480d30eda097c14e840d0b06110414b85470ce504be0ad812f111605c44f889ae82e304bc44589550272202c2038e770ce619dc23a85eb1996236c4d88c850d6a0b044b382ad1ca9056e077888b025f26c405dc0bb118e259a05dc9b112aa014440580bb135e26c4077888b0a7e1a8c4d140bb901610ac0978977136203bc165888b0b4202ec29f8405075e268c4c28e81132104be097888b1362148c50f89a2817713d44d840ad856208b406d40a780220014112811d019231d204cc2b101b501a600885a9019e3292033c0d104be2c7c74c401f8eee015454a401d814e2d2a00cc0ff02760892008c0110eae007c53e80988023007c0c3801f033a0074056878f076a05c402a817b085610ec03480110032019c04c830902921bec55e8abf03c20efc05b83e91c0902b60da801d087601a40088019003e06740338171017602b40c381491cc61bf2056c171080e05ec0da8e77017619f42ef801f033a0074034818701320c2c19380870876004400c80670612052437e8055076a056c31a80ad157a1c042a68361158506d60bd801d0856007c0ce817101320c2c3d5879f00aa0ed46c5867314be06d41938087030e1c3c0fe82e51d9506d600e801f033a1eac0b8843b00d2004400c806703b2398a0bdc17b003e06d4034801100320674033817106121f2c6d885b31c0619443d541b581320c243f887ca82f701a40088019003e06740338099061205ec3f883bf0f520e5c3298371076a335a0bdca2b0e9605ec00f81b5030e1c0a0dac171087601a40088019003e0674033801d061206d402a830f157a07660c38148836b007c3a3819d81320c243ca417b82e2101c00f801d01761e7470387911c8219cc52f8cf10f5a1dfa05dc407059a02ec6fe86c70b62144432987730726021c1ad823e82e301a436840eb8b0a37ea00fc01d0e8608d43ad401d80da004400f801d08be006407581711bee0ab465a820482e301b406d801108be32d435540eb81d601b4231845f0a1a056c28340eb8f5a0aec03680db0022007422f8cb5029901a6008846308be07640bd806d01b632d403485b7057603ac0b8406988be05ec036801103b232d41848da304d6118c00c823d033a15b403485cf036a1c920cec06d01b60044231801f003a117c00c85bf0a0e0814156819c847b09ac07941b5840a0ab42c8868082f71d9c1848da3036a07640bd823d000a08946c380f71c261cdc14086f2847b1d5c3af87370ea6148c3794225800a04620dac17b03b236d401883091b6206d20ecc13703b106d60da8742840f0af406d41d982860c246d181d8840b1cd406d41d783ae081406d41d98e6e1d4c37987570a7e1d9a0dac7370ea61bcc3ab86d70e7505ee008801f08ce023c5e7415b81320efc2948652826710841e3837281c7081c0ad80db9226036c0da813301c6242c3f28901143e1c9a06dc17b01b6014448041b582f6036c48282cd036a37f405d86c70b5906d648287e502f606d4071890b01b638a406586a30aba24442e2817301ee24c20dac13310e206d4488813301c6242c06d843b0d46052428a8727120106d60ec89050282036c21587e5080e06d20ecc0db0266038c485843b05c217140a480f7077505ee4388133826603fc071890b0fca04dc6d24133997a04cc071890b03b2244448185691b6203fc6ff8c670b1a16cc0bd41d9920a036c2038e770ce611d40a589008267162448280db0eda2402098c3b503b21dda071c249026208f4071890501b60ffc21384410ce611d411287e7029604ca11ec0ef04ae21c2098c23d01b6038c48282610fd204c448a426184ae03bc43a425781b60ffc2138d9112010926124813701b60ffc21381b510e109263f2822581b6038c482890102630ffc21384410cee17ac33984750c460b2c0fa85ae81c70f6c17080e3026104ce6da89108263240406d83ff084e364443887290262036c480823d124e14fc43a822502662492112c0db0746036c213853f10ea29943f48d1b044a232211ec9010a1e036a098c0db047a2454348887301fe0b6c098423d849224442c2823d01b60ffc21383b90a7e10fc43a867301fe11d45168cf31249092611e80db057614fc6cc8874847b036c1ff842705a20ee46b64131826228b404385b9123508962df82691411036e48680db19b9085e0028d8681b724344898217051e0e742de83cb19260f1432182cd023e036c3e687ed0fde39c43f540db81b6246448d8c57122d036e1b3858504be0a043228c9501ee179c04380a1000a013469880da842f243467b8871121a00146bd41f5880e1684069825f05d2095c35a80e1054e18cc74b41df83be079656985350a7230d20efc5330a7630ba0e8cb8903a22e4a0b8c1df1635051658781e5160d048e5c48bb903ea2c6a076c3990bd2146434e853c80db03b42db82b900da0bfc16d817d02e215a40a280990e6e1bcc3ab87670ea636bc0918df4828b01b407685b705720bfc0a2817105b605f42b482250ace085a0b8c171028203b42db82b900da0bfc16d81450b02168c241823d0de61d9c36888a50e7508f655287630d9e1ce4113c8a50de108963b187550ea21ce46ec86f0842f2a946c14189881a0a020b8c0ed057201b4182416d81b2060c0298416822f05c466740ed82fa) (q (ReplayFast.packedGroup 6 0x8e03b81e5022206f4170829d04e203f40c080d508560a946ed8023101e269c08a8e2881ab079408881bd136631644ab40778222273c0de40238b0e03f4162842b07fe314436b8eb5004619cc52f862d083a08ec13d827d00ee03540a88ceb1bc9048e10380bb0245044608f801701de094c40780ad0ffa0b1c088842b01fe02ec14e82850522116c26d87fb0b42013c12e8405072614e43f08801010a0c7c25e82610aa5094e0888253015a0a741748779128d094e08880ad12d619bc4ac4111822226cc0f2c22d040d044608f801701de094c05d86990222031c066808f18fd055665e897b017632f40968979040e048e2d98699066204441268122825b32f407787ff080e0a742c280270aba16841608c4f02220faa00bc1bd002e04b40f28cbd12f504b60f2812d12c625cc15d871105862542096c1e501de010c096842703ca03bc021829d0586256c03682bb027231444b486750b420914160845b02aa2e32161c0ef0086051a096c0ff053a25244a3806d057604e44ab8eb5171a0554108812c83cb0a740f282c305d2251c4a88589058e15e462842c383ca269c4ac829d04be1594161896a83cb03bc3fd87fd100e109c0218147101d045e11887e080870ffc2038806802f06f404c81e5045a0ab44bd82b5055a03bc4bc858512921ffc069873d0e82109c1ff83d908660a746288043004e19cc33a8677010a157c2b08475048a17ac667811708b603ec28884c30cfe136c27188cf0d2e25bc28e876f002e25b2129c29d101a0ba44ab41e5853a254415680ef12e6201c17489a6837b21f414e8005111207943e781bd11020ba444741bd800a222415d81e5111a10ac3e78407037907961298881045a0792117c22f0109094e43e82bb111a223c1298005111210ac14e82ad1c5221fc6a4855d052235ca129c00511120aec446842b110e0ffc0dec2ad0379079643e8005111201b444082070132223443f866f0f9e223c002888908560a740a582530d8e15742e58e2918a2221a0aec22d12f10096012815c83bf077c29b81e483ff001401789748327064c40641cf847e07fc2d341b5839e06d20a6c1cf02990cc60e784d481b7358406d401b8036036a07ac1cf01e901b603680da865b297406d4297852e036a147c28f01b50c9e31d80da863b073c3384315839e395a16cc1cf05b10c4e0e78ca88617073c66f4309839e28ca182c1cf13d50c064fa80da85ff390c06d42fb8742036a17ccead01b5062e0c580da85ef073c72e42f1839e38ca177c1cf1bdd0b960e78d9a8183073c06042bf839e2baa15ecc6d01b507fe0ff80da857313c406d416782ce036a0fdc1fb01b507160e280da8387070c06d416f839e05ba15bc1cf0a1907360e781cc8413082406d42b18a02036a157c4ff01b505a60b480da855713dc06d42018402036a154c50301b50a9e00285691b622b2438342a18196047214cc1ed162d015e64780568127101440040118022024a14bc01109d90a3e008878a850f00443564177802205da130c01109a5095e0088d0a82130044084424d80221af2125c0111c6d09260088d04837f00440df423f80222a9211ec0110499044e0088112844f004464f4221802231d210bc01118f108160088c7a83ff004427741fd802211a2010c0110041063e105818e8383070406d41e992aa274426e89c683b70ab40028965135a0b444a941bb810a01b411780da82ab0ab403680ff062a05520dac6ed188639220adc1b502b60e6c1d18a76836b0e941d883b914e5056e54183af14e9055657589eb084904be27d80da817702ec39f8155025e1ce43b1815b0de203f469685c5084e1d743a881b50d461b3a0dac12f0e721d8c113815b825e056c39c412f8ec60554097875d036a1bc40ab8153059a06ec29741d982ae054c07141bb852210ac14e82b108b61a3406d41b5825e1d740aa80ef0ec61b3c2c284071cee19cc23a835f0e6506160ff80da82f708d4042415b8ec61ccc07786cf0b121db40aa412f856a04ba0aac755000a14ba05dc0bb02b60bbc03682bb02ae05540bd8457044105ee05d815b05ee0bbc03680db02ae054c0ac87211782076c125873282b7054c03680db02ae04a2097c58d1bf102ee03680db02ae054c6a34085810a04bc4454085817626a4042880b02860762042c08502b625dc06c81e9037502160ad897702f6034405d89a913620b3408f81b5135e02144c287f9133602341168ecb01b617d4307895505be24ec12f8658810b02ec4d4815b12ee03444d882cd081206144c88d9d010a266a0c2c055036a26bc05d89a908920e4c06880050eb206142f985f5095a192c2f5844f0c72268c12d842d0aba01a20c2c1b5135e056c4bb80bb135211241c980d913620b3408f8185155618046ff8961081e10642ae89a309b60c3c330842c836b26c40ad81b512ed07a605b81e905c205ec08f82de83d308b40f0cd4b01b506ee05d89a9037616d44d741bb9362202c4bb8585136225540dd825f192a179c6ad41d9817626a40f4817b05c2047c16f80bb042e26a20dac0bb135206d44cd87f9130a339c4aa41b5859a0234765819d8bf61b246424187820a001408d417b9362231c4b3822d01b6352c05d89a9000a07046bc4171927a036a0adc0bb02fa26a2097c0bb003226a205dc9b1025e25dc0ad880b0176259c2c4876d12a9) (ReplayFast.packedGroup 6 0x2dc0f0896a815b025c0178711002e255c2e480ad128d044608684930103005c06040678eca1d8403385d315e63a644b58081030a2652057c4410cee17ac33984750c4602bc6c8814b01de2232087c097005e1c44220810d0ce611d42578495045a05a40b5810f02960f82087c2311195043611682aa815f0b2c2d085af03ea203204bc017017616cc04b845d09e60a1a04bc5b3002e02ec06b402f845a02bc0178889135a005c05d810d1356161404b895318b232541408965010e023407b81c1133214a4111817504b2080411c81690409025e0578096805f02bc0178096821b16cc09785a90b4a162c089402f845a02bc0778809135a005c05d8953005e034c165810d135616140a585f10d860a7c307896504aa0b7411c80da821b16cc09781770b5102f605b80c2815f29b4057888f073a29f4649880f133e0f344c4890904be256204cc07d1afe038a044c09917d5020620c80f9011202041888c4a8113022405e40f3817607f2034c5b500d103c650680d4814f050c05340e1861201b206acd47040102e6110811881630e5476540af815e16f43218a6d110602bc2de8e2114da1f3c05880af0172035206bc24d047e169206aca6d10f902e602a840901a6097c070822d0bce18740c540b1816202bc536888c815f02bc06b80b10b7a190c71083cb14fa206c4f289d718ae2772057c0d7059a16f432180af14fa02e4116832d136e03544dd40b9815e0b3405c85bd0b1233c42fd822d0d9204bc2d8851109721542057c0d70b7a190c710881301ae0b342de864314da388417083cb000a0a9c40a8e61102e08b4187832d015d035e16680b10b7a190c71083cb01ae03c41f88449078a03cc086884f09b2214a086cce714b62f1453040f38b7a03c422483c50c8638841e582a707e2035c16680f3021a10044c684d910a1043641e84d9107d03ce62c8ce7080608b41968a0481e3316406b85bd0c863884079810d14fa03c4673822d065a2572078c10f104208b4078410f865e2012086c0d701e602c42de86431c4229f40868845065e214a086cce7130d03ce079841508260a02079c4370cca34ba05cc0b90b7a388408b40b994da043411882cd14fa0a0c2de864301aa2342058c5bd0c8602e4087811119ce03cc16680b114fa253a088c5bd0c8602e4079810f059a02c453e8e211009043e2de8a6d1c421f3c2de8643017229f4536810f112a0b2c12f8c8501a633d4361410f8b7a388453686430172102402a822d01e6324c1c98585065e043c25c80bb0222144414b855082230cbc1a78cee821f01ac1188a99029e2192086c23110c503ce2de8643017229f471083cb01e629b41e5888481e716140798849011a325440a40f3859a339c4ec80d588120344197808d0835030639a8208817329b42de8e2114fa220c40082cd01a225fc046819d024d02b60e080e281472b8c57f859515f5008e01180a301522c0204cc0c1023501e60a281eb0a1101de18a81fa804f2e6c58981f1170d008e589809f16b1005e00280170046009c444895312ea26b411680990f65009e00b8005004625d4077895303fe26b4165802712ca162400b8005004625d414e827f1359009e00b8005004602b44ba4023837616fc00b802704d20ab4011806d03b62f340fc8154804f0ab4011806d004e0c0c5e6810d057e2cf4212809f060a01e45b64027802e076a011c017000a0b6c44482c10046202415689651be217ec364878c804706ec2df814104d60c0c002801701de22241568005002e259417682eb002e00144a982bb1356161c14e810f004601b40db8cb8804701b418e80f2802f01dc011897b004e25e405c81bd025a005a05cc0770046009c4bc842b0172187c31e8d7118a225b44b787ff1d0225ca05cc02300ee1ef44bd4027856a009a03bc2ad004f008c06a802700ee04444b9802312f602e46ef897881730b4c01186a302461ffc042840701a234b405c80fd08520e4c1d9896f024225b2088c427004601dc4bd80271a5a035207ec4070bc101de0dd85bf00da0aec06a8027004603f417682f500ee1c3409480cf09a2022c15b407780da0c7403b818c81fb06ec2df806d004e035403b80fd0222047c13484b906060c742a882191c19047e03682d906160c4c5e682eb0b01044607e81bb0b7e1c3403640fd81aa009c0dd80770b7e01b415d84db01fa0b94088811f02a205565ed81e716790546175818e823f16fc094806c81fb136c03682bb023e0a7413480fd172206d417b83e90326010c75a4111853a237c46e8e4b0f3210ac0b240fd8b7e01b413484b9035e0c0c10581d080ef0b3c1698958804f06f406a8023053a01dc03680ef040e1ffc4bc84070b0e03f404283b902be005c623802712de19dc2ae83e70bc60fac186820312d903f601181bd02aa005a03bc1bd01aa008c03b818112f603f4042802301de1ffc0918973084e04544a4858905a2044208ac0ef0ffe187c57a896d074606aa088c5b3004602ec339867708ea17ac2d88ccb0a22233c25c86890aa213a40fe40fd804606f407787ff188e19cc23a86b512910356011895b057601dc4b4896b0b0a10ac4a38c95014613d203bccbd0379008e01181e505c201dc4b4815d013101de0118111037a0a7403b86731d92314411680990ffa25ac4b18e3f02e501de0118111037a08b404c81c712d5)))) (q (q (ReplayFast.packedGroup 6 0x160be800480ff047403f8118819308540504051907222c44e88a4d00a2295205cc17f0171030600b8c9c80ef04646c3810300ed02f605e8b9d03d62c5a05ec0bd03ee0a6205ec1ef161d02e66f581b2816313d42078188815b02b466c40af82b61bda056c4bd1959029e00480848127024c5a381ed012f005c59b409383de07ac00b8c148123161426e80ec80df154c0ef8084800b050c0028d87012e024416f806f0286024c0ee40978286320c2ac80bb010a388460f8393000a361c08c8019014e03dc02c8a630ae604ac04b823512f6220414a8948812f261c03787c509422372049c00501d1023605c80c90239022e22e81cc811309bc2c04083832e158a03dc07b046208cc522407b91de08d447d4079802e046a036c0170231019e036804f801208ba021c01701a900d608e81190066088200fc48d007205ba009c4d1091a0ada004c00902fa005c009800900da010c0c8401380260024135801e805f005c03c401f801201b400f8013002e050422c80f4803f004c004806d002e050403c40138012005c00f8269005e030426887c9041603840d681af0976004a017c00900da005c017879b05ee00344978314805f005c004801f04d21f2400b8009003e09a4017806d05e60844109855105de0282017c06d05fa084416b837f006a0bc403d8118803f007c004806d045600ba021c5bf001100be46c88cb10c61cac3f0401f808600260278105005e007c4b783cb12ea005c033888100120462033c04f020a00bc00f896f079625d403389790856005c07781150ffe19dc20385eb1292034c699802f01de1ffc00f896f079625d403389790856045433b85eb1292332c467804d00aa25b41e48c5a809f00bc00f896f079625d403389790856256c041888119f225c41d1897b009e2522041c02f12b6007c4b783cb12ea019c4bc842b0115007e017801f010616f44ba4083805e18f4339867508ea193c04488811292020c4ad86b512f5020e01780ef0ffe25242a088cf075e007c16e808d0a52026c1c882bd0b660d3404183fd12f1023600b82dd01fe05841ac802f017625c4046897905660704100816903f9023607f858d0956357a045cd2d12f5022631e8673005e1e9c4bd40678b66007e01780170176007c4ba83cb14da38844b788810c861ffc4b680d100aa019c4b8808d065e04f419c80b1081615dc05b8973058203dc4ad86e502c207f2033c3c50891007e017897b005e007c440806712f210ac2c2808901160b544a4408b805e25e42158881174e022c4b783af0f7d022601782c10f4225244b884f5192a14a41c98087071d019e0178017017625ec00f8881074e25cc29f8948803f00bc0338979012e022421581150cea091432780ef0ffe10ec00b809309b6152c2cb855d0b02096c0568971015e25b405e801e815f00bc05d83c912de0acc14b40ad805e1ffc2e68949024625b2049c02f00ce25e421581150cee17ac339847501de1ffc203897b0126154425c88cf01f6252204bc02f0b0a25ea044c02f00ce25e421581150ce611d407787ff005e25ec0448555012714446674089805e12e425b88cf12da0ed40b6406781fe005c05d80670ace035a033c5a9025e13cc04440438272005c0f9402f805e025c049804312ae08b44a88959015a02ec03382c1058e251c10b817080cf31440f18672808700bc049804300ce02bc20283ff130208c425b83c9051a235a057c06701de010c017809701261c441168301015e0442033c02f012e0372021c02f012e024c38880670086037c4d9822d015d037e04b802f01261c440338043088219dc2f5867308ea052c4d3880f0242265412f80d301f612dc56a88df009a24844cf804d0cea193c052817880cf00bc04980ef01be269c4ca888f02220ffc628822d0ce619d433b823114be193c2f588df00ce39b43c940df81de00bc04b810d023e045a049c097005e043c04980dd81be02dc06e40df805e04244d9880d0eda101c06f840d18e104260178109101e052c36385cb136a18f411688050602200a084c4070c0e3b22049c10f021202dc0494109805e037621d82e10187005c0614093812e255c017810f0ff63b2433b85eb12b21de44a3840701260c8400b80c702120374131804d11962484116894f104a21f416e81c11af1042605d81088127005c05d81210126255c4a587fb080a1ddc02a87790cee251c2f58127016e031c06680dd021304246ae412788760b8406140938126261c406825f0247034c320412192b226cc4c4880f0856097c3c2410f805e025c00b80ef021e048c4ac8989111e1ddc3398a5f02422bca091c0ef005e005c08b811f12ae1714090c0f71cdd047e62c86450ce618f43bb897d12ba08b40c2411790fa223444182cb0bdd043e07780ad005e025c05d8e81021e0444086887d104a253a088c959111e267c16487a0821f14940fe410d805e363c077810d13261ec4446410d805e052c36385cb136a18f4118898b1cda234a056c02f012e02b418f856b1c520fac1f380b7061a04340878093129604c43fd410f931204c440740938596024a086c98702622032049c5a1150e024a056c02f012e02b420283ff008626044d38951134a03bc1658585110e1e8464a8e27132d02b604b802f0e22110433a84ad048a0434088810f0aba1fdc11680ad015e269c4d983e30b92) (q (ReplayFast.packedGroup 6 0xfe0e08180805f107c06f40258426038a011c16b0a32071a00dc0570046006c012803f00e605440178233001602f40b3852d014a2c5c58480450286153c0204057805e020c011402f804a021402b802f0117013c0fd4057803601cc0a8808b010900be0398151007e0094119800b003603040528235005e2c2c58481a703ee015c0e580550c52099a045c0a50a622c5a020c0411629020e2a6819480e7008c1bf80730a8602aa039c0fb06fd00fe1bf821b032a002c012819f0036008c0a8823b0a9a0214017c0a50a662c52012c37f008608341bf8043046608540a8802f003602945838b09004a375a00dc00b0036022c021401b82362a8c0f5837f007e07ec5598073015e2b0400d8ab10436066c0a881cb0a66374449c8082815f2a8c08d81eb007e07ec5598073004608cc0d3819f03962ac417380af02a212746e886130c161794631811b016609c434940af8a960dfc055c38703a500fe5638ac301ea008c1bf803f042a153c0788150807f2b0c0708ac080372b0408d8aa303d6008c11981fb15662b1c0f5837f0a9a02142998151070e08740ee8275030219ec309860b0036371c01f8c4f0139022e1bf811b154607ac10881c103ba060413980af1569008e01180ab0499019e1dc898e804f008c0548b1a8047008c01380428047013c0058233004e2e3c08680671626008c37b8073043a086c0d481a517422e2c5d48b9704ea09440dc4067975a013c0058027171e043458986f700e606a40d28dd117522e5c65382e70c2e1b52013c02704a6029a013c027170e2c4c086823300461bdc045800b00ce08345d08dbf175a2e2c17185fd0bfe1274647861913da08dc5cb85331cf5094e02781fb0dee2eac00581a90a721e02126caa301522afa11dc1f301e908ce0c1800a846308cc05340e599b2197c1f4408d81ca02320c0c0d30301057e24f815e845f1374053422d893e082a0afc30d02bd08a6114809683df013c0f74013802607ea115c04f05f504860908227809e0aa210cc33307a9085e199832a82cb0d240b2420b86860592104c34502c9081e19e8164840b0cfc0b2420386320592030c06102c9080618d816483ff12cc0b241f98682059202dc05b02c9017e02f816481cb03940934119838204620fbc4bd02c907d61e381648297013c0a541f1807a338c66c419982a6124c192804f0ad2052a0a8cac5014a2c620a7c3c102c9050e0a786d30aa104ce56c80a5166103f60ae817901fa05b2081c0d7014d03c62988084817f0d1c0b2406d8a660212035c3c902c901062368040803f029c11982350325002e005801f03ce01b405f811d00d602ec385808109a2033c0fe40bf80d603a40a840af88a20472045c211008501ae035837f042201b2035cc4f00d501b607880bf008501ae0988d3f03b9007e08e801f017e01b42118e8d12be037a008c0bb06fe00441e980ae803f01b400f806b0101002e112801f02860204005806b855e07c2005c225028602040058005023a00cc225806b0206022c0f6406b800a0dbc099806a82070014674806a801708940a181030032002c0cc804306fe027410a80091cfe00c40f6419982860204240804303e60664069819283e708341bf400b82860204002800b03e6022e244848b011507ce0a181f18086020426880f282df07140fe4143823a02fc74686a7017e0014249808b87ce01fa00fc105020604740a180bf003e05bc04580f483df0aa404041ed8102394402141e99c7a059202ec05d02c9079e004817680cf0854021405180ce014203dc06700f5079603381e88187019c06141d580ce07520f1c067120d01d603380748293019c0a441e180ce27420efc0671475076e03388ea83b3019c51a41d780ce25ba0e8c067114d073e03389c6839b019c51e41c780ce25c20dfc067148106f603388328377019c47641b780ce22a20dac067139106be0338a42835b019c51f41ab80ce29320cec067148d065e0338a388327019c467419180ce21a20c7c06711e9062e03388308313019c41c418580ce20d20c0c06712b505f6033897882f7019c4b9417980ce1ffa0bbc0670b8505d603388aa82e7019c458416d80ce22020b5c06712f505a603389cc82bf0d2c0b2406380c6059204cc15f01310596004817b02c901a605d806881d733c416980ea82cb019c4b64161814a025a0afc1c300850226033808882470414091415d80ce25d20aac06712910546033826e80ef034431c4017802e01da05ec0170179035600b80d480ff005c03f414f802e2e620a6c017054100d600b8034804f005c01340e9802e03a2051c0170145026600b8098817f005c05f414b802e073a0a2c0171c6901a600b80688287005c0a640db802e036a00dc0170035050600b8326827f005c38440f1802e03c209ec01704f104e600b8bd48263005c6c3412f802e0be2096c0171d2104ae00b8bf88253005c0df4127802e089a091c0170409048600b85a4823f005c60b411d802e047208dc0171571046600b829a822f005c1494115802e3042088c0171825043e00b8ae2821b005c5cd4003802e000a046c0170119042600b8d7a81f7085407a40258c1217fc01240f5802e075a071c01701c503be19983e481db005c5f540e18a6e029a06fc0170b4d03760d2813e81af285c61c8531186d035623084650a0a0762069c235014d) (ReplayFast.packedGroup 6 0x1e0278015009e08c404f8b3f000e17f464786db041e2c9a02fc48b00be02ac1c4400d801a029a02bc095014d00b602b80a68007029c001802c8127029c0018092811f029c001808e811b029c001808c80f701ec05340918122029a042c0a70006021206bc1a3014d03562f480a6819b000c0f180a680fb029c001807c81971d3c05340c98e9a029a063c691014d030e12780a680db029c001806c8183072405340bd8d4a029a05cc125014d019e0018067014d02d650b80a681670ea405340af9cd2029a02fc05f014d016e02d80a6815b386405340ab814e000c6e640a9959a029a04ec513014d026629980a6812f1464053403d800600f2045c00303ad020e1d680a680ff0ec405340258a7a029a009c04f014e000c00980a7000601fc04583b102760014069818b03be074404b8003014e0ec40ed8197074a07641c981cf03aa0ca4377829518b20fec201808701ee08e44c6838f0106039403e8024812f000c05383b7074a0ec406981d90116065c03f813b03a2077c1c981f7041600440e786ef18b2021c01f838b00be038a045c3931922029c001801280ff029c001839307720ec4225898e808302dc02040598d6a022a001c0590006013c0088379056201fa02cc04f002a000c027804306f20ac40ab8058812b14b40e9402d8a5a00b2049c52d07a501ce0398180811f14b40f6408d8a5a035203dc52d00f5022e6698180810b14b40f2408381b6060203ec52d0ee901d6098818080e304fc0c0406d8a5a3332035c5ed0301019e2968ba480c70bfc0c0405f8a5a0db202dc52d18f9011e0b88180806b36d40c0402f8b1a0602014c1050301008e16e8180802f2a44088400983520202001c003009e005405d81410012111c02f8138801b06a40458b790a6e2dea004c00303ea0ef400c8005001200340278141079602142958235002e008c5a44017846a027c0118b7c801b011c637800d0139002605d8009009e0a3c0404009809e005400b837706a60024243806c8013005c07a80090006111c1e580850192035a00bc04f02a60a3a004c153009e005414781388007013c05d8003051e03d2001c0bb0012013c00a80030272005c005802f03ee00a2017c05d0069000e02d80c3001201ac0a4810b000601d41098063005e05dc05081f90205018e113836b00f9016e05d800900b6013c00a80bf00c60ddc1a981ff03f9018e027828e80bf0ac40fe405b80b6017c05d808c8013013c00a800904320d441bb82b9056203ca025c15502ba05ac058816c8083061c0c0403d8012141201dc0ff000601e2014c1f3005100e62658354802b00e40e280150916055c0fe40398022010a014c1b100150056008808080270ec403340118076020c01c80410026054c01e8493064a00a40318cd9001200540258071002201740944071811e0522025cdb3044605fc1108ccc807701040f8803b010600f42498041064a00e466c80090026054c6d98ccd0442042c05c857107d500ee0208325092600f40148cd902a60514094811d0896113402e807106fe012c01d4015802a031c093408381ea124c04140418926054c020408382a605ba03fc15300b30164147837480fb109414584d680db054c0fe4063801200f466c8063064a032c0a980ae80c7124c01e8cd902a6018c10b80cb015d018e0a98cd900c600f40578203000a124c01c80e7015a05dc2b64063892600f466c814d042e018c00d405986a603ca020c14103f900e60178198801f048c0c04003826a026c00480bb0006210409a804100720164036802f0b3a162c1e980f5042a003a036c84103ce000a02cc0ff1082000c62a807f1a8200242128059005e05da02cc07d1afe03d2020c0090006210407f8081008205dc027802f01321092020c59d02ed003e037824919c9000e02080330072003c02180ed000607040c08243012d01260528afc8083016462a81350082060405580490166045a024c1c101260bdc07640418156012405482150166047c04a81610106043c0208c6f03f201ac0368110815302ac059813c809302ac054804917ee09dc0598bfc809308546128095031a012463781f900d601b461140a9815609cc05a821501662cc46018095026631bc054804103f201ac0368c00816b09cc13a80ab17da02ce05a808e815705640ab812d030204f4055827504e62fb2055c15902ae04b40c0826d0279016609a809b0012016204bc18d04e604ca020c0410091020e054809680832d0c08a8bff03d609cc020818080b321041e9815b022a308402c8083016a2ffc1398181009e010202cc15902ae04b402c4083811e04d203fc0ff018e033405d825680b304ac0c0403b8176092c02e8575036500be01d822701760dd41a98113005d00ee01d81ef092202cc1b4803d00b2020c0fa820300fe03fc0558424810707bc059803d007612440778699042d016602c804f0386020a02cc0bb03de02cc66c803d00b202be681812680b302ec0f780b319b200ec24880ef047a081c057857b00b205fc3e340b3844e00ec1bb83530176044a057c0ab024101fe0a4807e8077089c0178377017600ec191814a807702bc1158227005e013c1bb803b025e085a057c227005e0ddc05d8201029502ae05d823e8107089c07a407395de046202bc399069e0d8c327869f0cae0592022c1bf0d6a06d2020c2dd01b5))) (q (ReplayFast.packedGroup 5 0xc6027802b807e03d2000c0390016000402a807f0f8600e4005800100aa006c027801515da00ac187822f15f605ec016c3e9021601f2015c03915da0c3c0ce83e907ce15ac06d8162800300e40008027009e00540a7807f009202fc0fb82310375009e00d817c800300e400d807f0002009c0f481f70f72063a013c01b0016008409d8025835a32ec05c40018072006c03f822f004a009c0008053037607dc0b24027807201fc0f4820903ee017c578805303250086010800a804b00e42188097005a057c0484021827605b200dc04f003600a4017801d80e601e200dc00b027605b4648804f002a36c40bd8cf10be617d406084ad0bd6006c0a781c6803700e403b842d04b61574034401980721b04362864f0d420d8c012830d0459002e00d80190015006e00d800b00d6057401c8431080e051c0aa401b807200c40f3800b00fe06ac2038d930ce6009c0f0847500b2024a005c031005600740a2808d023a089400d800b020200cc02e8020803b007401880930085012601c8585086208bc1a7809101aa127c3268363061a02fa021c1e7004d00ae01c801d006200ac0b981ad015218fc36280c900e900ae204802b01a2071c0598038805700e40db8097017a032c0ba401d82da00e401880d10092010c0f380270726006c02681f900a208bc2c28bb90056001c0f3801d010e1bbc0b4402b807210c411784071b2610f433a825b048a1adc015405181b20142024c0d1023a02dc31085e70cf201d2021c14f089500c6084803500620b4c0b640318062057401c80d90062042401a808301f900e6069808a8057079c2c0401f820e01c200ec039019e00f200bc593000f034c00381e7002e00640b6401782d616140458431045e096c0aa821f05aa3214360864f048a116c2cb855b18b20a0420c80f904820c5c31880af0545001e027857101be005c00a80490462034c0218089060e023c23583e7000e30ec5ef8b45003e0a2404f81a102f618145bc8be90abe018c0b5809d0d05001e00b8043013200745928b49000e0854582401d8ae2037c00b8015009202641f3823101a6010c044808f08d600ac04f8063003a2d8c00f847d03421814045817b16ce19b4187845280c7005c02480d30086085400f821103423094031815505a205aa044cc27167e026404f8c29042a2dc2024c0df002e010c053809901420854024401781be15c40448017091a037405340898ae2037c044848d0156037404c804980922d22044c22901120694051408984520224051c0a501450226074808881bf038406f808081c3019c268804301bf069c00f40db821601b2053caf9014a2d1204ac1a90ad9) (q (ReplayFast.packedGroup 4 0x364005814900fe00ec16080230b1216b436385cb18ee0572000c0010036002c06c80110d720064223804f002a000c0168027002e033c04a808e80070364005800100220064223804f003604ec00180cd010a316401540038d7200240018b47020603d4040809f070e003200cc0210072009c2c2804f0022102406880b3114a00642f380410c41006645284750c8a16ac2d681b50a220b041c4841f008d004601881f7002200641054011800200c402e80610022006c005813b088e053c01980cf002e00940b94033807a1194110806c8063006c00884db0002002c0188447029e081402b802d0066071c01c858508620004026800b0276025c5448c29046201ec2f386b30322100c2cb80d10c5500ce00d8231031d00c601380390036004400c820b03fe02ac03384cf0712127c04881c68033013c00a4011804e00c42b9800b0062111c008851100dd004601c80110042002c03f8031088e08bc0758c2f0052016a008c0390042002c03f822f0062111c615800101b2082c01b806f0a22006420c834d052a0e2c032804f0306005c0088c0917ba0994239854908f5006601c8585086208bc00c85aa806300e4000801b001604ec224814f03f200c40b980cd036e10c42c28aa1186e0d3c04b8859016a03dc02d40318892053c01880d7038d) (ReplayFast.packedGroup 3 0xd302d600340028001026e002a000c00102f20534004800502ba00e403f8003018e001c69c867308ea05b40018bcf01360112004c005000606bc063800702ea32340e64007807210a41a780ac8007000c0358007006a05cc01c8003000e003400280350356020c0044007807208bc2c9800d0006001405d81e7000e013c5dc803f023a033c0628247001d0036000817880070004001800502f1000e00980030095002605881e08007002409b80230006013c04d803f003d002e01c815d0106012a004c029005e013c00e4003807200040c48185018606f2000c0390002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22441 : (runProg 6 (evenMask 217) (s22441,get4 s22441 0) p22441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h78 h87 h88 h90 h110 h123 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u123 (R u107 Z2229 107) 123)
  have u105 := (R u123 (R u107 Z2233 107) 123)
  have u111 := (R u123 (R u107 Z2236 107) 123)
  have u99 := (R u123 (R u107 Z2238 107) 123)
  have u75 := (R u123 (R u107 Z2240 107) 123)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have u121 := (R u124 (R u123 (R u107 Z3028 107) 123) 124)
  have u127 := (R u124 (R u123 (R u107 Z3031 107) 123) 124)
  have u115 := (R u124 (R u123 (R u107 Z3033 107) 123) 124)
  have u91 := (R u124 (R u123 (R u107 Z3035 107) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22441 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4982 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z5716 u127 127),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u43 Z2244 43),(R Z7726 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3491⟩,⟨⟨(R u8 Z260 8),(R (R Z5237 u26 26) u90 90),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1494,(R Z5842 u127 127),Z1494,Z1494⟩,(R u113 Z2549 113),Z3773⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z5431 u26 26) u90 90) u91 91),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1675 u88 88),(R (R Z6885 u16 16) u70 70),(R Z1675 u88 88),(R Z1675 u88 88)⟩,Z2779,Z4224⟩,⟨⟨(R (R Z986 u91 91) u115 115),(R (R Z5619 u26 26) u90 90),(R (R Z986 u91 91) u115 115),(R (R Z986 u91 91) u115 115)⟩,⟨Z2020,(R Z7264 u64 64),Z2020,Z2020⟩,(R u124 (R Z3104 u108 108) 124),Z4520⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5003,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5739,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 Z2326 109),(R Z7807 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3557⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5264,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1534,(R Z6697 u64 64),Z1534,Z1534⟩,Z2647,Z3829⟩,⟨⟨(R Z746 u16 16),(R Z5452 u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R Z6938 u70 70),Z1772,Z1772⟩,(R Z2812 u23 23),(R Z4324 u91 91)⟩,⟨⟨Z1023,(R (R Z5638 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2057,(R Z7371 u16 16),Z2057,Z2057⟩,Z3199,Z4592⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5023,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1279 u26 26),(R Z5773 u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R (R Z2458 u16 16) u64 64),Z3635⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5305,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1572,(R Z6774 u16 16),Z1572,Z1572⟩,Z2681,Z3882⟩,⟨⟨(R u78 Z815 78),Z5499,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1882,(R Z7023 u70 70),Z1882,Z1882⟩,Z2868,(R (R Z4431 u26 26) u90 90)⟩,⟨⟨(R u87 Z1070 87),(R Z5659 u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2080,Z7412,Z2080,Z2080⟩,(R u124 Z3309 124),(R Z4692 u127 127)⟩⟩,⟨⟨⟨Z183,(R Z5056 u127 127),Z183,Z183⟩,⟨Z1421,Z5800,Z1421,Z1421⟩,(R u113 Z2510 113),Z3712⟩,⟨⟨(R Z590 u16 16),(R Z5352 u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,Z6850,Z1625,Z1625⟩,Z2750,Z4106⟩,⟨⟨Z906,(R (R Z5601 u26 26) u90 90),Z906,Z906⟩,⟨Z1962,(R (R Z7067 u16 16) u64 64),Z1962,Z1962⟩,Z2963,(R (R (R Z4465 u26 26) u90 90) u127 127)⟩,⟨⟨Z1104,(R Z5687 u91 91),Z1104,Z1104⟩,⟨Z2177,(R Z7485 u64 64),Z2177,Z2177⟩,Z3412,(R (R Z4939 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4986 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5721,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u43 Z2251 43),Z7755,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3500⟩,⟨⟨(R u8 Z302 8),(R (R Z5242 u26 26) u90 90),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1503,(R Z5849 u127 127),Z1503,Z1503⟩,(R u113 Z2553 113),Z3800⟩,⟨⟨(R u109 Z660 109),(R (R Z5435 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6918 u16 16) u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2783,Z4240⟩,⟨⟨(R u24 Z995 24),(R (R (R Z5624 u26 26) u90 90) u127 127),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z2043 u99 99) u111 111),(R (R Z7306 u16 16) u64 64),(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,(R u45 Z3121 45),Z4540⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5008,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1200 87),Z5748,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z2331 45),(R Z7831 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3581⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5270,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z6732 u16 16),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R Z2652 u60 60),Z3848⟩,⟨⟨Z750,(R Z5463 u127 127),Z750,Z750⟩,⟨Z1780,(R Z6962 u70 70),Z1780,Z1780⟩,(R u87 Z2823 87),Z4344⟩,⟨⟨Z1031,(R (R Z5643 u26 26) u90 90),Z1031,Z1031⟩,⟨Z2061,(R Z7383 u16 16),Z2061,Z2061⟩,(R Z3210 u110 110),Z4616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5029,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1305 u90 90) u121 121),(R Z5778 u127 127),(R (R Z1305 u90 90) u121 121),(R (R Z1305 u90 90) u121 121)⟩,(R (R (R Z2482 u108 108) u110 110) u111 111),Z3652⟩,⟨⟨(R u78 Z496 78),(R (R Z5314 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1578,Z6779,Z1578,Z1578⟩,(R u49 Z2694 49),Z3886⟩,⟨⟨(R Z828 u72 72),(R (R (R Z5588 u26 26) u90 90) u91 91),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1888 u99 99) u108 108),(R (R Z7035 u64 64) u70 70),(R (R Z1888 u99 99) u108 108),(R (R Z1888 u99 99) u108 108)⟩,Z2877,(R (R Z4438 u26 26) u90 90)⟩,⟨⟨(R u87 Z1082 87),(R Z5665 u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2087,Z7419,Z2087,Z2087⟩,Z3320,(R Z4720 u127 127)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5198,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u124 Z1457 124),(R Z5806 u127 127),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R (R (R u113 Z2521 113) u115 115) u121 121),Z3722⟩,⟨⟨Z605,(R Z5372 u127 127),Z605,Z605⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6862 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2762,(R Z4120 u127 127)⟩,⟨⟨Z922,(R (R Z5606 u26 26) u90 90),Z922,Z922⟩,⟨Z1970,Z7129,Z1970,Z1970⟩,(R u124 Z2984 124),(R Z4472 u91 91)⟩,⟨⟨(R u24 Z1108 24),(R Z5694 u91 91),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R (R Z2203 u105 105) u108 108) u110 110),(R Z7560 u64 64),(R (R (R Z2203 u105 105) u108 108) u110 110),(R (R (R Z2203 u105 105) u108 108) u110 110)⟩,Z3433,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4991 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1188 87),Z5728,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 Z2306 45),(R Z7786 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3519⟩,⟨⟨Z341,(R Z5247 u91 91),Z341,Z341⟩,⟨Z1510,(R Z5862 u127 127),Z1510,Z1510⟩,(R u113 Z2557 113),Z3817⟩,⟨⟨(R u78 Z709 78),(R (R Z5441 u26 26) u90 90),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1749,(R (R Z6924 u16 16) u70 70),Z1749,Z1749⟩,Z2787,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R u24 Z1001 24),(R (R Z5628 u26 26) u90 90),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z2048 u99 99) u111 111),(R Z7328 u16 16),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,(R (R Z3153 u121 121) u127 127),Z4560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5013,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5759,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u45 Z2337 45),(R Z7839 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3598⟩,⟨⟨(R u1 Z411 1),Z5275,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u78 Z1553 78),(R Z6765 u16 16),(R u78 Z1553 78),(R u78 Z1553 78)⟩,Z2667,Z3868⟩,⟨⟨(R Z774 u111 111),(R Z5480 u127 127),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u43 Z1792 43),(R (R Z6991 u64 64) u70 70),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u24 Z2844 24),(R (R (R Z4421 u26 26) u90 90) u91 91)⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z5649 u26 26) u90 90) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u8 Z2065 8),(R (R Z7387 u16 16) u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R Z3237 u59 59),Z4636⟩⟩,⟨⟨⟨(R u8 Z152 8),Z5036,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1365,Z5784,Z1365,Z1365⟩,(R u49 Z2491 49),Z3675⟩,⟨⟨(R u43 Z519 43),(R (R Z5343 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1585,Z6800,Z1585,Z1585⟩,(R u113 Z2714 113),(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5592 u26 26) u90 90) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1918 109),(R Z7057 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2888 u88 88),(R (R Z4446 u26 26) u90 90)⟩,⟨⟨(R u24 Z1096 24),(R Z5670 u91 91),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2098 u72 72),Z7449,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z3328,(R Z4925 u91 91)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5209 u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1466,(R Z5816 u127 127),Z1466,Z1466⟩,(R u49 Z2525 49),Z3756⟩,⟨⟨(R (R Z615 u75 75) u108 108),Z5377,(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,⟨Z1657,Z6870,Z1657,Z1657⟩,Z2770,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R Z933 u90 90),(R (R Z5610 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z1990 u110 110),(R Z7157 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u124 (R u123 Z3082 123) 124),(R Z4496 u91 91)⟩,⟨⟨Z1112,(R Z5703 u91 91),Z1112,Z1112⟩,⟨(R u43 Z2212 43),Z7601,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3460,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4997 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1192 87),Z5733,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z2310 45),(R Z7796 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3546⟩,⟨⟨(R u87 Z345 87),(R (R Z5257 u91 91) u127 127),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1516,(R Z6025 u64 64),Z1516,Z1516⟩,(R u49 Z2579 49),Z3823⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),(R Z5446 u91 91),(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨Z1768,(R (R Z6929 u16 16) u70 70),Z1768,Z1768⟩,Z2795,Z4308⟩,⟨⟨(R u24 Z1008 24),(R (R Z5633 u26 26) u90 90),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2052,(R (R Z7361 u16 16) u64 64),Z2052,Z2052⟩,(R Z3181 u64 64),Z4576⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5019,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,Z5766,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7847 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3614⟩,⟨⟨Z463,(R Z5291 u127 127),Z463,Z463⟩,⟨Z1560,(R Z6770 u16 16),Z1560,Z1560⟩,(R u124 Z2672 124),Z3877⟩,⟨⟨(R u78 Z806 78),Z5490,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1859,(R Z7010 u70 70),Z1859,Z1859⟩,(R u24 Z2856 24),(R (R Z4426 u26 26) u90 90)⟩,⟨⟨(R Z1063 u23 23),(R Z5655 u91 91),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u8 Z2069 8),(R (R Z7394 u16 16) u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z3304,Z4676⟩⟩,⟨⟨⟨Z175,Z5047,Z175,Z175⟩,⟨(R Z1386 u59 59),Z5792,(R Z1386 u59 59),(R Z1386 u59 59)⟩,(R u49 Z2499 49),Z3684⟩,⟨⟨Z565,(R (R Z5347 u26 26) u90 90),Z565,Z565⟩,⟨Z1601,(R Z6838 u64 64),Z1601,Z1601⟩,(R u113 Z2726 113),Z4088⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5597 u26 26) u90 90) u91 91) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,(R Z7062 u16 16),Z1943,Z1943⟩,(R u49 Z2898 49),(R (R Z4454 u26 26) u90 90)⟩,⟨⟨Z1100,(R Z5680 u91 91),Z1100,Z1100⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7464,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3378,Z4931⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5217,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1477,Z5830,Z1477,Z1477⟩,(R u49 Z2529 49),Z3762⟩,⟨⟨(R u45 Z631 45),(R Z5396 u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1667,(R Z6877 u64 64),Z1667,Z1667⟩,Z2774,Z4212⟩,⟨⟨(R Z958 u23 23),(R (R Z5615 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z7166 u64 64),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,(R u124 Z3089 124),(R Z4508 u91 91)⟩,⟨⟨Z1126,Z5711,Z1126,Z1126⟩,⟨(R u43 Z2221 43),(R Z7622 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3465,(R Z4965 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4983 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1143 u88 88),Z5718,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2246 43),(R Z7731 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3495⟩,⟨⟨(R u8 Z263 8),(R (R Z5238 u26 26) u90 90),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1496,Z5843,Z1496,Z1496⟩,(R u113 Z2550 113),Z3774⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5432 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1676 u88 88),(R Z6897 u70 70),(R Z1676 u88 88),(R Z1676 u88 88)⟩,Z2780,Z4232⟩,⟨⟨Z989,(R (R Z5620 u26 26) u90 90),Z989,Z989⟩,⟨Z2021,(R Z7294 u16 16),Z2021,Z2021⟩,Z3105,Z4524⟩⟩,⟨⟨⟨Z35,Z5004,Z35,Z35⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5742 u127 127),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 Z2327 109),(R Z7811 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3572⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5266,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z6715 u16 16) u70 70),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R Z2649 u60 60),Z3830⟩,⟨⟨(R Z747 u16 16),(R (R Z5453 u91 91) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1774,(R Z6942 u70 70),Z1774,Z1774⟩,(R Z2813 u23 23),Z4328⟩,⟨⟨Z1025,(R (R Z5639 u26 26) u90 90),Z1025,Z1025⟩,⟨(R u8 Z2058 8),(R Z7372 u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z3207 u110 110),Z4596⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5024,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1301 u90 90) u91 91),Z5774,(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,(R (R Z2459 u16 16) u64 64),Z3637⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5306 u127 127),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1573,(R Z6775 u16 16),Z1573,Z1573⟩,(R u49 Z2682 49),Z3883⟩,⟨⟨(R u78 Z816 78),Z5504,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R (R Z1884 u99 99) u108 108),(R (R Z7026 u64 64) u70 70),(R (R Z1884 u99 99) u108 108),(R (R Z1884 u99 99) u108 108)⟩,Z2869,(R (R Z4432 u26 26) u90 90)⟩,⟨⟨(R u87 Z1071 87),(R Z5661 u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2081,Z7413,Z2081,Z2081⟩,(R Z3314 u127 127),Z4696⟩⟩,⟨⟨⟨Z187,(R (R Z5195 u26 26) u90 90),Z187,Z187⟩,⟨Z1430,(R Z5801 u127 127),Z1430,Z1430⟩,(R u113 Z2516 113),Z3716⟩,⟨⟨(R Z591 u16 16),(R Z5358 u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u24 Z1627 24),(R Z6855 u64 64),(R u24 Z1627 24),(R u24 Z1627 24)⟩,Z2754,Z4108⟩,⟨⟨(R Z907 u26 26),(R (R Z5602 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1964,(R Z7081 u64 64),Z1964,Z1964⟩,(R Z2971 u26 26),(R (R (R Z4466 u26 26) u90 90) u127 127)⟩,⟨⟨Z1105,(R Z5688 u91 91),Z1105,Z1105⟩,⟨Z2178,Z7526,Z2178,Z2178⟩,Z3415,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4987 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1185 87),Z5723,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 Z2299 45),(R Z7775 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3501⟩,⟨⟨(R u8 Z305 8),(R (R Z5243 u26 26) u90 90),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1506,(R Z5852 u127 127),Z1506,Z1506⟩,(R u113 Z2554 113),Z3810⟩,⟨⟨(R u78 Z698 78),(R (R Z5437 u26 26) u90 90),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6919 u16 16) u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2784,Z4246⟩,⟨⟨(R u24 Z996 24),(R (R Z5625 u26 26) u90 90),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z2044 u99 99) u111 111),(R Z7314 u16 16),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,(R u109 Z3139 109),Z4548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5010,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5749 u127 127),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u45 Z2332 45),Z7833,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3582⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5271,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1547,Z6742,Z1547,Z1547⟩,(R Z2653 u60 60),Z3854⟩,⟨⟨Z758,Z5473,Z758,Z758⟩,⟨Z1781,(R Z6963 u70 70),Z1781,Z1781⟩,(R (R Z2834 u115 115) u127 127),Z4352⟩,⟨⟨Z1035,(R (R Z5645 u26 26) u90 90),Z1035,Z1035⟩,⟨(R u8 Z2062 8),(R Z7384 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R (R Z3232 u59 59) u64 64),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5031,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1361,Z5779,Z1361,Z1361⟩,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3654⟩,⟨⟨(R u78 Z498 78),(R (R (R Z5340 u26 26) u90 90) u91 91),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1579,Z6787,Z1579,Z1579⟩,(R u113 Z2708 113),Z4054⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5589 u26 26) u90 90) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1889 u108 108),(R (R Z7036 u64 64) u70 70),(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2878,(R (R Z4440 u26 26) u90 90)⟩,⟨⟨(R u87 Z1083 87),(R Z5666 u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2089,(R Z7422 u64 64),Z2089,Z2089⟩,Z3322,(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5202,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u124 Z1458 124),(R Z5810 u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,Z2522,Z3733⟩,⟨⟨Z608,Z5374,Z608,Z608⟩,⟨Z1652,Z6863,Z1652,Z1652⟩,Z2763,Z4190⟩,⟨⟨(R Z930 u90 90),(R (R (R Z5607 u26 26) u90 90) u127 127),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1972,(R Z7144 u64 64),Z1972,Z1972⟩,(R u124 Z2986 124),(R Z4476 u91 91)⟩,⟨⟨(R u24 Z1109 24),(R Z5696 u91 91),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R (R Z2204 u105 105) u108 108) u110 110),Z7584,(R (R (R Z2204 u105 105) u108 108) u110 110),(R (R (R Z2204 u105 105) u108 108) u110 110)⟩,Z3434,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4993 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1189 87),Z5730,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 Z2307 45),(R Z7790 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3521⟩,⟨⟨(R u87 Z342 87),(R Z5248 u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1513,Z5864,Z1513,Z1513⟩,(R u113 Z2558 113),Z3818⟩,⟨⟨(R u78 (R Z718 u70 70) 78),(R (R (R Z5442 u26 26) u90 90) u127 127),(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1754,(R (R Z6926 u16 16) u70 70),Z1754,Z1754⟩,Z2789,(R Z4268 u91 91)⟩,⟨⟨(R u24 Z1002 24),(R (R Z5630 u26 26) u90 90),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2049,(R (R Z7331 u16 16) u64 64),Z2049,Z2049⟩,Z3158,Z4568⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5014,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5760 u127 127),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7841 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3599⟩,⟨⟨(R u1 Z414 1),(R Z5276 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1554,(R Z6766 u16 16),Z1554,Z1554⟩,(R u124 Z2668 124),Z3873⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z5481,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨Z1837,(R Z6993 u70 70),Z1837,Z1837⟩,(R u24 Z2847 24),(R (R (R Z4422 u26 26) u90 90) u91 91)⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z5652 u26 26) u90 90) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2066,(R Z7388 u16 16),Z2066,Z2066⟩,(R u124 Z3301 124),Z4644⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5040,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1371,(R Z5785 u127 127),Z1371,Z1371⟩,(R u49 Z2492 49),Z3680⟩,⟨⟨(R u43 Z522 43),(R (R Z5344 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1588,Z6801,Z1588,Z1588⟩,(R u113 Z2718 113),(R Z4076 u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5593 u26 26) u90 90) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),(R Z7058 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2889 u88 88),(R (R Z4448 u26 26) u90 90)⟩,⟨⟨(R u24 Z1097 24),(R (R Z5671 u91 91) u127 127),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R Z2099 u72 72),(R Z7452 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z3339,Z4926⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5210 u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1467,Z5818,Z1467,Z1467⟩,(R u49 Z2526 49),Z3758⟩,⟨⟨(R (R Z616 u75 75) u108 108),Z5378,(R (R Z616 u75 75) u108 108),(R (R Z616 u75 75) u108 108)⟩,⟨Z1661,Z6871,Z1661,Z1661⟩,Z2771,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨(R Z934 u90 90),(R (R Z5611 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1991 u70 70) u110 110),Z7159,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,(R u124 (R u123 Z3083 123) 124),(R Z4498 u91 91)⟩,⟨⟨Z1113,(R (R Z5707 u91 91) u127 127),Z1113,Z1113⟩,⟨(R u43 Z2214 43),(R Z7604 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3462,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5000 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1193 87),Z5734,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z2311 45),(R Z7802 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3551⟩,⟨⟨(R u87 Z346 87),Z5258,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1517,(R Z6105 u16 16),Z1517,Z1517⟩,(R u49 Z2587 49),Z3825⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z5447 u91 91),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1769,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1769,Z1769⟩,(R Z2809 u23 23),(R Z4310 u127 127)⟩,⟨⟨Z1017,(R (R Z5634 u26 26) u90 90),Z1017,Z1017⟩,⟨(R u8 Z2053 8),(R Z7364 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z3182 u64 64),Z4582⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5020 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1275 u26 26),(R Z5767 u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2435,(R Z7848 u64 64),Z2435,Z2435⟩,Z3618⟩,⟨⟨Z474,Z5301,Z474,Z474⟩,⟨(R u78 Z1561 78),(R Z6771 u16 16),(R u78 Z1561 78),(R u78 Z1561 78)⟩,Z2673,Z3878⟩,⟨⟨(R u78 Z807 78),Z5494,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1862,(R Z7012 u70 70),Z1862,Z1862⟩,(R u24 Z2859 24),(R (R Z4428 u26 26) u90 90)⟩,⟨⟨(R Z1064 u23 23),(R Z5656 u91 91),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2076,Z7401,Z2076,Z2076⟩,Z3305,Z4680⟩⟩,⟨⟨⟨Z176,(R Z5050 u127 127),Z176,Z176⟩,⟨Z1413,Z5794,Z1413,Z1413⟩,(R u49 Z2505 49),Z3688⟩,⟨⟨(R Z586 u16 16),(R (R Z5348 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1606 87),Z6840,(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2734,Z4092⟩,⟨⟨Z883,(R (R Z5598 u26 26) u90 90),Z883,Z883⟩,⟨Z1950,(R Z7063 u16 16),Z1950,Z1950⟩,(R u49 Z2902 49),(R (R Z4456 u26 26) u90 90)⟩,⟨⟨Z1101,(R Z5682 u91 91),Z1101,Z1101⟩,⟨Z2155,(R Z7467 u64 64),Z2155,Z2155⟩,Z3380,Z4933⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5218,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1489,(R Z5831 u127 127),Z1489,Z1489⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨(R u45 Z633 45),Z5404,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1670,(R Z6880 u64 64),Z1670,Z1670⟩,Z2775,Z4216⟩,⟨⟨(R Z959 u23 23),(R (R (R Z5616 u26 26) u90 90) u127 127),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1996,(R Z7169 u64 64),Z1996,Z1996⟩,(R u124 Z3091 124),(R (R Z4510 u91 91) u127 127)⟩,⟨⟨Z1128,Z5712,Z1128,Z1128⟩,⟨(R u43 Z2223 43),(R Z7704 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3467,(R (R (R Z4979 u26 26) u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4984 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5719,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u43 Z2247 43),(R Z7740 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3496⟩,⟨⟨(R Z272 u14 14),(R (R Z5239 u26 26) u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1497,(R Z5846 u127 127),Z1497,Z1497⟩,(R u113 Z2551 113),Z3793⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5433 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1677 u88 88),(R (R Z6900 u64 64) u70 70),(R Z1677 u88 88),(R Z1677 u88 88)⟩,Z2781,Z4234⟩,⟨⟨(R u24 Z990 24),(R (R Z5621 u26 26) u90 90),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2022,(R Z7298 u16 16),Z2022,Z2022⟩,(R u45 Z3108 45),Z4532⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5005,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5745,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R Z7816 u64 64),(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111)⟩,Z3575⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5267 u127 127),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1541 u26 26),(R Z6725 u70 70),(R Z1541 u26 26),(R Z1541 u26 26)⟩,(R Z2650 u60 60),Z3845⟩,⟨⟨(R Z748 u16 16),Z5457,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1778,(R (R Z6945 u64 64) u70 70),Z1778,Z1778⟩,Z2816,Z4338⟩,⟨⟨Z1029,(R (R Z5641 u26 26) u90 90),Z1029,Z1029⟩,⟨(R u8 Z2059 8),(R Z7374 u16 16),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z3208 u110 110),Z4600⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5027,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u121 121),Z5775,(R (R (R Z1302 u90 90) u91 91) u121 121),(R (R (R Z1302 u90 90) u91 91) u121 121)⟩,(R (R Z2460 u16 16) u64 64),Z3639⟩,⟨⟨(R u78 Z486 78),Z5308,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1575,(R Z6776 u16 16),Z1575,Z1575⟩,(R u49 Z2688 49),Z3884⟩,⟨⟨(R u78 Z819 78),(R Z5505 u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1885 u99 99) u108 108),(R (R Z7030 u64 64) u70 70),(R (R Z1885 u99 99) u108 108),(R (R Z1885 u99 99) u108 108)⟩,Z2872,(R (R Z4434 u26 26) u90 90)⟩,⟨⟨(R u87 Z1072 87),(R (R Z5662 u91 91) u127 127),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2083,Z7414,Z2083,Z2083⟩,Z3317,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5196 u91 91),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5803,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,(R u113 Z2517 113),Z3719⟩,⟨⟨Z602,(R (R Z5362 u91 91) u127 127),Z602,Z602⟩,⟨(R u24 Z1630 24),Z6857,(R u24 Z1630 24),(R u24 Z1630 24)⟩,Z2756,Z4116⟩,⟨⟨(R Z908 u26 26),(R (R Z5603 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1965,Z7087,Z1965,Z1965⟩,(R (R Z2972 u26 26) u60 60),(R (R (R Z4467 u26 26) u90 90) u127 127)⟩,⟨⟨(R u24 Z1106 24),(R Z5691 u91 91),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2201,(R Z7530 u64 64),Z2201,Z2201⟩,Z3418,(R (R Z4953 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4989 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1186 87),(R Z5724 u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 Z2300 45),(R Z7781 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3506⟩,⟨⟨(R u8 Z309 8),(R (R Z5245 u26 26) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1507,(R Z5856 u127 127),Z1507,Z1507⟩,(R u113 Z2555 113),Z3813⟩,⟨⟨(R u78 Z700 78),(R (R Z5438 u26 26) u90 90),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1731,(R (R Z6922 u16 16) u70 70),Z1731,Z1731⟩,Z2785,Z4248⟩,⟨⟨Z999,(R (R Z5626 u26 26) u90 90),Z999,Z999⟩,⟨(R Z2046 u111 111),(R Z7323 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u109 Z3141 109),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5011 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5754,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u45 Z2334 45),Z7834,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3589⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5272,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u78 Z1548 78),(R Z6747 u64 64),(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R Z2654 u60 60),Z3861⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5477,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨Z1782,(R Z6967 u70 70),Z1782,Z1782⟩,Z2840,Z4356⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z5646 u26 26) u90 90) u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2063,(R Z7385 u16 16),Z2063,Z2063⟩,(R (R Z3234 u59 59) u64 64),Z4624⟩⟩,⟨⟨⟨Z141,Z5032,Z141,Z141⟩,⟨Z1362,Z5781,Z1362,Z1362⟩,(R (R (R Z2484 u108 108) u110 110) u111 111),Z3671⟩,⟨⟨(R u78 Z503 78),(R (R Z5341 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1582,Z6788,Z1582,Z1582⟩,(R u113 Z2712 113),Z4056⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5590 u26 26) u90 90) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R Z7053 u16 16),Z1890,Z1890⟩,Z2880,(R (R Z4442 u26 26) u90 90)⟩,⟨⟨Z1093,(R Z5667 u91 91),Z1093,Z1093⟩,⟨Z2092,Z7440,Z2092,Z2092⟩,Z3325,Z4922⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5203,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u124 Z1459 124),Z5812,(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u49 Z2523 49),Z3735⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z5375,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,⟨Z1654,(R Z6868 u64 64),Z1654,Z1654⟩,Z2764,Z4192⟩,⟨⟨(R Z931 u90 90),(R (R Z5608 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1975,(R Z7151 u64 64),Z1975,Z1975⟩,(R (R Z2997 u90 90) u121 121),(R Z4480 u91 91)⟩,⟨⟨(R u24 Z1110 24),(R (R Z5697 u91 91) u127 127),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R Z2206 u105 105) u110 110),(R Z7587 u64 64),(R (R Z2206 u105 105) u110 110),(R (R Z2206 u105 105) u110 110)⟩,Z3437,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4994 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1190 87),(R Z5731 u127 127),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 Z2308 45),(R Z7793 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3525⟩,⟨⟨(R u87 Z343 87),(R Z5251 u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1514,Z6005,Z1514,Z1514⟩,Z2574,Z3820⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R Z5443 u91 91),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1755,(R (R Z6927 u16 16) u70 70),Z1755,Z1755⟩,Z2790,Z4272⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z5631 u26 26) u90 90) u127 127),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2050,(R Z7354 u16 16),Z2050,Z2050⟩,Z3176,Z4572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5016,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5761,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7843,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3601⟩,⟨⟨(R u65 Z440 65),(R Z5284 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u78 Z1555 78),(R Z6768 u16 16),(R u78 Z1555 78),(R u78 Z1555 78)⟩,(R u124 Z2669 124),Z3874⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z5483,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨Z1840,(R Z7005 u70 70),Z1840,Z1840⟩,(R u24 Z2850 24),(R (R (R Z4423 u26 26) u90 90) u91 91)⟩,⟨⟨(R Z1041 u88 88),(R Z5653 u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u8 Z2067 8),(R Z7389 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u124 Z3302 124),(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5041 u127 127),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1383 u59 59),(R Z5788 u127 127),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u49 Z2495 49),Z3682⟩,⟨⟨(R u43 Z525 43),(R (R Z5345 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,Z6812,Z1591,Z1591⟩,(R u113 Z2719 113),Z4080⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5594 u26 26) u90 90) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1930 109),(R Z7059 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2891 u88 88),(R (R Z4450 u26 26) u90 90)⟩,⟨⟨(R u24 Z1098 24),(R Z5675 u91 91),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z2100 u72 72),Z7457,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z3372,Z4927⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5211,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1468,Z5819,Z1468,Z1468⟩,(R u49 Z2527 49),Z3759⟩,⟨⟨(R Z617 u108 108),Z5380,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1663,Z6872,Z1663,Z1663⟩,Z2772,(R Z4206 u91 91)⟩,⟨⟨Z936,(R (R Z5612 u26 26) u90 90),Z936,Z936⟩,⟨(R (R Z1993 u70 70) u110 110),Z7160,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,(R u124 (R u123 Z3085 123) 124),(R Z4500 u91 91)⟩,⟨⟨Z1114,Z5708,Z1114,Z1114⟩,⟨(R u43 Z2216 43),Z7608,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3463,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5001 u91 91) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1194 87),Z5736,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z2312 45),Z7803,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3553⟩,⟨⟨(R Z348 u72 72),Z5260,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1519,(R Z6597 u64 64),Z1519,Z1519⟩,(R u49 Z2588 49),Z3826⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),(R Z5448 u91 91),(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨Z1770,(R Z6933 u70 70),Z1770,Z1770⟩,(R Z2810 u23 23),(R Z4312 u127 127)⟩,⟨⟨Z1018,(R (R Z5636 u26 26) u90 90),Z1018,Z1018⟩,⟨Z2054,(R Z7366 u16 16),Z2054,Z2054⟩,Z3186,Z4584⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5021,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1276 u26 26),Z5768,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2456 u64 64),(R Z7850 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3620⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5302 u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u78 Z1565 78),(R Z6772 u16 16),(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u124 Z2674 124),Z3880⟩,⟨⟨Z809,Z5497,Z809,Z809⟩,⟨Z1875,(R (R Z7015 u64 64) u70 70),Z1875,Z1875⟩,(R Z2861 u64 64),(R (R Z4429 u26 26) u90 90)⟩,⟨⟨(R Z1065 u23 23),(R Z5657 u91 91),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2077,Z7406,Z2077,Z2077⟩,(R u124 Z3307 124),Z4686⟩⟩,⟨⟨⟨Z177,Z5052,Z177,Z177⟩,⟨Z1418,Z5796,Z1418,Z1418⟩,(R u113 Z2507 113),Z3708⟩,⟨⟨(R Z587 u16 16),(R (R Z5350 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1612 87),Z6842,(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2748,Z4100⟩,⟨⟨(R Z904 u26 26),(R (R Z5599 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1959,(R Z7064 u16 16),Z1959,Z1959⟩,Z2946,(R (R Z4462 u26 26) u90 90)⟩,⟨⟨Z1102,(R Z5685 u91 91),Z1102,Z1102⟩,⟨Z2175,Z7475,Z2175,Z2175⟩,Z3392,Z4935⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5235 u26 26) u90 90) u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1490,Z5839,Z1490,Z1490⟩,(R u49 Z2531 49),Z3764⟩,⟨⟨(R u45 Z634 45),Z5408,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1672 u88 88),(R Z6882 u64 64),(R Z1672 u88 88),(R Z1672 u88 88)⟩,Z2776,Z4220⟩,⟨⟨Z960,(R (R Z5617 u26 26) u90 90),Z960,Z960⟩,⟨Z2017,(R Z7171 u64 64),Z2017,Z2017⟩,(R u124 Z3093 124),(R (R Z4512 u91 91) u127 127)⟩,⟨⟨Z1130,Z5713,Z1130,Z1130⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z7711 u64 64),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3488,(R (R Z4980 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4985 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1146 u70 70),Z5720,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u43 Z2249 43),Z7742,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3498⟩,⟨⟨Z300,(R (R Z5241 u26 26) u90 90),Z300,Z300⟩,⟨Z1501,Z5848,Z1501,Z1501⟩,(R u113 Z2552 113),Z3795⟩,⟨⟨(R u109 Z657 109),(R (R Z5434 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6917 u16 16) u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2782,Z4236⟩,⟨⟨(R u24 Z994 24),(R (R Z5623 u26 26) u90 90),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2032,(R Z7301 u16 16),Z2032,Z2032⟩,(R u45 Z3115 45),Z4536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5746 u127 127),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 Z2330 45),(R Z7826 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3578⟩,⟨⟨(R u8 Z366 8),Z5269,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z6730 u64 64) u70 70),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,Z2651,Z3847⟩,⟨⟨(R Z749 u16 16),Z5460,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1779,(R (R Z6958 u64 64) u70 70),Z1779,Z1779⟩,(R u87 Z2817 87),Z4340⟩,⟨⟨Z1030,(R (R (R Z5642 u26 26) u90 90) u127 127),Z1030,Z1030⟩,⟨Z2060,(R (R Z7376 u16 16) u64 64),Z2060,Z2060⟩,(R Z3209 u110 110),Z4614⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5028 u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1304 u90 90) u91 91) u121 121),Z5777,(R (R (R Z1304 u90 90) u91 91) u121 121),(R (R (R Z1304 u90 90) u91 91) u121 121)⟩,Z2481,Z3641⟩,⟨⟨(R u78 Z492 78),(R Z5309 u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1576,(R (R Z6778 u16 16) u64 64),Z1576,Z1576⟩,(R u49 Z2692 49),Z3885⟩,⟨⟨Z822,(R (R (R Z5587 u26 26) u90 90) u91 91),Z822,Z822⟩,⟨(R (R Z1887 u99 99) u108 108),(R (R Z7033 u64 64) u70 70),(R (R Z1887 u99 99) u108 108),(R (R Z1887 u99 99) u108 108)⟩,Z2874,(R (R Z4436 u26 26) u90 90)⟩,⟨⟨Z1076,(R Z5664 u91 91),Z1076,Z1076⟩,⟨Z2086,Z7415,Z2086,Z2086⟩,Z3318,Z4716⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5197,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5805,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,(R u113 Z2520 113),Z3721⟩,⟨⟨Z603,Z5365,Z603,Z603⟩,⟨(R u24 Z1636 24),Z6858,(R u24 Z1636 24),(R u24 Z1636 24)⟩,Z2757,(R Z4118 u127 127)⟩,⟨⟨Z921,(R (R Z5604 u26 26) u90 90),Z921,Z921⟩,⟨Z1967,(R Z7094 u64 64),Z1967,Z1967⟩,(R u124 Z2983 124),(R (R (R Z4468 u26 26) u90 90) u127 127)⟩,⟨⟨(R u24 Z1107 24),(R Z5693 u91 91),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2202 u105 105) u108 108) u110 110),(R Z7538 u64 64),(R (R (R Z2202 u105 105) u108 108) u110 110),(R (R (R Z2202 u105 105) u108 108) u110 110)⟩,Z3432,(R Z4954 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4990 u26 26) u90 90) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1187 87),Z5727,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z2301 45),Z7783,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3517⟩,⟨⟨(R u87 Z340 87),(R (R (R Z5246 u26 26) u90 90) u127 127),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1509,(R Z5859 u127 127),Z1509,Z1509⟩,(R u113 Z2556 113),Z3816⟩,⟨⟨(R u78 Z703 78),(R (R Z5439 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1742,(R (R Z6923 u16 16) u70 70),Z1742,Z1742⟩,Z2786,(R Z4252 u127 127)⟩,⟨⟨(R u24 Z1000 24),(R (R Z5627 u26 26) u90 90),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z2047 u99 99) u111 111),(R Z7326 u16 16),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,(R u109 Z3151 109),Z4556⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5012,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5757,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u45 Z2335 45),Z7837,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3591⟩,⟨⟨(R u1 Z408 1),Z5273,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1549,Z6758,Z1549,Z1549⟩,(R u124 Z2665 124),Z3866⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5479,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u43 Z1789 43),(R (R Z6970 u64 64) u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2841,(R Z4368 u127 127)⟩,⟨⟨(R Z1037 u88 88),(R (R Z5648 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u8 Z2064 8),(R Z7386 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R (R Z3236 u59 59) u64 64),Z4628⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5034,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1363,(R Z5782 u127 127),Z1363,Z1363⟩,(R u49 Z2490 49),Z3672⟩,⟨⟨(R Z509 u90 90),(R (R Z5342 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1584,(R Z6792 u64 64),Z1584,Z1584⟩,(R u113 Z2713 113),(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5591 u26 26) u90 90) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),(R Z7054 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2883,(R (R Z4444 u26 26) u90 90)⟩,⟨⟨Z1095,(R Z5668 u91 91),Z1095,Z1095⟩,⟨(R Z2097 u72 72),Z7448,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z3326,(R (R Z4924 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5207 u127 127),Z194,Z194⟩,⟨(R (R Z1460 u90 90) u91 91),(R Z5813 u127 127),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,(R u49 Z2524 49),Z3741⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z5376,(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,⟨Z1655,Z6869,Z1655,Z1655⟩,Z2769,Z4196⟩,⟨⟨Z932,(R (R Z5609 u26 26) u90 90),Z932,Z932⟩,⟨Z1981,Z7152,Z1981,Z1981⟩,(R u124 (R u123 Z3079 123) 124),(R Z4484 u91 91)⟩,⟨⟨(R u24 Z1111 24),(R (R Z5701 u91 91) u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u43 Z2210 43),Z7593,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3439,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4996 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1191 87),Z5732,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 Z2309 45),(R Z7795 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3545⟩,⟨⟨Z344,(R Z5253 u91 91),Z344,Z344⟩,⟨Z1515,Z6007,Z1515,Z1515⟩,(R u49 Z2576 49),Z3821⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R Z5445 u91 91),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1756,(R (R Z6928 u16 16) u70 70),Z1756,Z1756⟩,Z2793,Z4274⟩,⟨⟨(R u24 Z1007 24),(R (R Z5632 u26 26) u90 90),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2051,(R Z7356 u16 16),Z2051,Z2051⟩,(R Z3179 u64 64),Z4574⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5017,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z5764,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7845 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3613⟩,⟨⟨Z459,Z5287,Z459,Z459⟩,⟨(R u78 Z1559 78),(R Z6769 u16 16),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u124 Z2671 124),Z3875⟩,⟨⟨(R u78 Z804 78),Z5484,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1853,(R (R Z7008 u64 64) u70 70),Z1853,Z1853⟩,(R u24 Z2853 24),(R (R (R Z4424 u26 26) u90 90) u91 91)⟩,⟨⟨Z1042,(R Z5654 u91 91),Z1042,Z1042⟩,⟨(R u8 Z2068 8),(R Z7392 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u124 Z3303 124),(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5046 u127 127),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1385 u59 59),Z5789,(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u49 Z2496 49),Z3683⟩,⟨⟨(R u43 Z531 43),(R (R Z5346 u26 26) u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1600 87),Z6833,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2725 113),Z4084⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5596 u26 26) u90 90) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1939,(R Z7061 u16 16),Z1939,Z1939⟩,(R Z2892 u88 88),(R (R Z4452 u26 26) u90 90)⟩,⟨⟨(R u24 Z1099 24),(R Z5678 u91 91),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2101 u72 72),(R Z7460 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z3375,Z4929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5213,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1471,Z5828,Z1471,Z1471⟩,(R u49 Z2528 49),Z3760⟩,⟨⟨Z618,Z5385,Z618,Z618⟩,⟨Z1664,(R Z6873 u64 64),Z1664,Z1664⟩,Z2773,(R Z4208 u91 91)⟩,⟨⟨(R Z957 u23 23),(R (R Z5613 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z7162 u64 64),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,(R u124 (R u123 Z3087 123) 124),(R Z4506 u91 91)⟩,⟨⟨Z1115,Z5710,Z1115,Z1115⟩,⟨(R u43 Z2218 43),(R Z7611 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3464,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5002,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5737 u127 127),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 Z2325 109),Z7805,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3555⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5263,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1523,(R Z6599 u64 64),Z1523,Z1523⟩,Z2628,Z3827⟩,⟨⟨Z724,(R Z5450 u91 91),Z724,Z724⟩,⟨Z1771,(R Z6937 u70 70),Z1771,Z1771⟩,(R Z2811 u23 23),(R (R Z4318 u26 26) u90 90)⟩,⟨⟨Z1019,(R (R (R Z5637 u26 26) u90 90) u127 127),Z1019,Z1019⟩,⟨(R u8 Z2056 8),(R (R Z7369 u16 16) u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z3189,(R Z4588 u127 127)⟩⟩,⟨⟨⟨Z88,Z5022,Z88,Z88⟩,⟨(R Z1278 u26 26),Z5772,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R Z2457 u16 16),Z3632⟩,⟨⟨(R Z481 u14 14),Z5303,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1567 u90 90),(R Z6773 u16 16),(R Z1567 u90 90),(R Z1567 u90 90)⟩,(R Z2677 u115 115),Z3881⟩,⟨⟨Z810,(R Z5498 u127 127),Z810,Z810⟩,⟨Z1876,(R (R Z7021 u64 64) u70 70),Z1876,Z1876⟩,Z2867,(R (R Z4430 u26 26) u90 90)⟩,⟨⟨Z1067,(R Z5658 u91 91),Z1067,Z1067⟩,⟨Z2078,(R Z7410 u64 64),Z2078,Z2078⟩,(R u124 Z3308 124),Z4688⟩⟩,⟨⟨⟨Z182,(R Z5053 u127 127),Z182,Z182⟩,⟨Z1419,Z5798,Z1419,Z1419⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5351 u26 26) u90 90) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1621 u91 91) u127 127),(R Z6847 u64 64),(R (R Z1621 u91 91) u127 127),(R (R Z1621 u91 91) u127 127)⟩,Z2749,Z4104⟩,⟨⟨(R Z905 u26 26),(R (R Z5600 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1961,(R Z7065 u16 16),Z1961,Z1961⟩,Z2952,(R (R Z4464 u26 26) u90 90)⟩,⟨⟨Z1103,(R (R Z5686 u91 91) u127 127),Z1103,Z1103⟩,⟨Z2176,(R Z7482 u64 64),Z2176,Z2176⟩,Z3399,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R Z5236 u26 26) u90 90),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1493,Z5841,Z1493,Z1493⟩,(R u49 Z2532 49),Z3769⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5411 u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1673 u88 88),(R Z6883 u64 64),(R Z1673 u88 88),(R Z1673 u88 88)⟩,Z2778,Z4222⟩,⟨⟨(R u87 Z968 87),(R (R Z5618 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2018,(R Z7172 u64 64),Z2018,Z2018⟩,(R u124 Z3096 124),Z4516⟩,⟨⟨Z1139,Z5715,Z1139,Z1139⟩,⟨(R u43 Z2243 43),(R Z7722 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3489,(R (R Z4981 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22441 ok22441)
