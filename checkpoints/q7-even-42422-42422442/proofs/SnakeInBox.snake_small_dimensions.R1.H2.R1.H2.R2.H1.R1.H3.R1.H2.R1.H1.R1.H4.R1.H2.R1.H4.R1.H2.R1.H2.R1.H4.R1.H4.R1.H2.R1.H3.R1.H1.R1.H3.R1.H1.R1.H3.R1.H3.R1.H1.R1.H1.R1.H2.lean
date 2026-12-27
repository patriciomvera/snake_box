import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 1008911876090232860) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947084) (lf 1004396185324437524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68726792478797)) (node (node (lf 92918464454791) (lf 123158389325852) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040583339) (lf 116558836432926) (lf 16040583339) (lf 16040583339)) (node (lf 696403) (lf 828753600028393480) (lf 696403) (lf 696403)) (lf 25233883240)) (node (node (lf 113810124972175) (lf 12885450816) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416614568) (lf 7084387492795500675124) (lf 12416614568) (lf 12416614568)) (node (lf 1810525) (lf 101167016443954) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 2080612379) (lf 1135001673762045968) (lf 2080612379) (lf 2080612379)) (node (lf 117111747322053) (lf 7600977398250670227520) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1044949475108126800) (lf 7852597349) (lf 7852597349)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 1144030862041055260) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 17181696160) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1957999)) (node (node (lf 5033287691) (lf 900827139132686376) (lf 5033287691) (lf 5033287691)) (node (lf 1369129474381381648) (lf 7822257249148155150376) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9003002018649834406084) (lf 855771899526365196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846315707)) (node (node (lf 44533509398541) (lf 14227767331) (lf 44533509398541) (lf 44533509398541)) (node (lf 1126004372998013082) (lf 9298059832039456702516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353229) (lf 828753601907441700) (lf 16980353229) (lf 16980353229)) (lf 3293455)) (node (node (lf 1279072873654468620) (lf 113259361976336) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13490512007) (lf 139650862661696) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 1153049061915164752) (lf 16443547845) (lf 16443547845)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 107212047613968) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 810742501530304542) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297862) (lf 12751462462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16846348531)) (node (node (lf 81000833945388945089052676) (lf 837768497676632116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1089973376418857106) (lf 9298113868637915480104) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1630359) (lf 10738630676) (lf 1630359) (lf 1630359)) (lf 1153060609606910172)) (node (node (lf 936836693155233932) (lf 17047249022) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 140200686117051) (lf 9371954894725486215220) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345474209) (lf 140748628820006) (lf 141302345474209) (lf 141302345474209)) (lf 3522845)) (node (node (lf 8191210140077751713934) (lf 10603446300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 138552156323916) (lf 114912455598217) (lf 114912455598217)) (lf 16577781927) (lf 3375445))) (node (node (node (lf 13355786375) (lf 98966985670684) (lf 13355786375) (lf 13355786375)) (node (lf 12550758539) (lf 7822257243650597011486) (lf 12550758539) (lf 12550758539)) (node (lf 114912858317001) (lf 7674476113383164837896) (lf 114912858317001) (lf 114912858317001)) (lf 139104664576181)) (node (node (lf 918828891447050372) (lf 12482723875) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 12886310976) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007643) (lf 9002866873271107174420) (lf 1007643) (lf 1007643)) (lf 9445881518900173848766)) (node (node (lf 83418980840616371454885892) (lf 6862900443329807499280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 141300197695649) (lf 9371873833230728282170) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990885) (lf 140751447654448) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 1368227) (lf 900818886352863260) (lf 1368227) (lf 1368227)) (node (lf 13893214411) (lf 9372081019704308629600) (lf 13893214411) (lf 13893214411)) (lf 7449976939) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 918844280247222300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 122606687879206) (lf 114912724082829) (lf 114912724082829)) (lf 139104127639725)) (node (node (lf 110512261111941) (lf 1597468) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040386703) (lf 9298167906335885885470) (lf 16040386703) (lf 16040386703)) (node (lf 1728707) (lf 1044909887320358920) (lf 1728707) (lf 1728707)) (lf 8389615731)) (node (node (lf 13892706439) (lf 918844288233209928) (lf 13892706439) (lf 13892706439)) (node (lf 67624193450035) (lf 8264979113515059462196) (lf 67624193450035) (lf 67624193450035)) (node (lf 6510321693) (lf 104465953980478) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 2080595979) (lf 98965710602256) (lf 2080595979) (lf 2080595979)) (node (lf 125908377247941) (lf 9298077853035035983936) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 127556100358206) (lf 7315693637) (lf 7315693637)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 16912449564) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854109071898083468) (lf 140752454991910) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1648378493627318350)) (node (node (lf 10403029131) (lf 1008913530189774888) (lf 10403029131) (lf 10403029131)) (node (lf 3557187603) (lf 9371783751342576058408) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 17181016076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727732084845)) (node (node (lf 88520417992845) (lf 1144030866671910996) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362592315) (lf 9298077846437966217268) (lf 4362592315) (lf 4362592315)) (node (lf 1040479) (lf 855774093315014692) (lf 1040479) (lf 1040479)) (lf 3293461)) (node (node (lf 1288081174635470874) (lf 9298167898639304491024) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 57729259987013) (lf 116561655005256) (lf 57729259987013) (lf 57729259987013)) (lf 7449944167) (lf 3342661))) (node (node (node (lf 11074183301) (lf 837759150552727568) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 11544018974) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092016033906830) (lf 15839518828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007157)) (node (node (lf 9887797112474236461060) (lf 12080021539) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64324987412501) (lf 9371954888128416448552) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368585) (lf 90169885884436) (lf 14564368585) (lf 14564368585)) (lf 1720444884832075870)) (node (node (lf 10134659219) (lf 94567663894544) (lf 10134659219) (lf 10134659219)) (node (lf 12819325087) (lf 7379562422871689527354) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005191888) (lf 17181229094) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3473695)) (node (node (lf 123708011454609) (lf 927833887449874460) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107132035209) (lf 123159127523406) (lf 128107132035209) (lf 128107132035209)) (lf 7047258185) (lf 3539285))) (node (node (node (lf 11208417415) (lf 107214866432028) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 9371783745845017919518) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858284177) (lf 6051198663690790535176) (lf 114912858284177) (lf 114912858284177)) (lf 139104664330421)) (node (node (lf 43432789811215) (lf 1144016568389754938) (lf 43432789811215) (lf 43432789811215)) (node (lf 828761849185206420) (lf 954875282731991116) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2056413) (lf 9003056024455457079316) (lf 2056413) (lf 2056413)) (lf 141304358772929)) (node (node (lf 116558232961156) (lf 6862945479326081286160) (lf 116558232961156) (lf 116558232961156)) (node (lf 140750441873568) (lf 9371900854828492554298) (lf 140750441873568) (lf 140750441873568)) (node (lf 1990887) (lf 104465550524466) (lf 1990887) (lf 1990887)) (lf 3309867)) (node (node (lf 10773132748219717271556) (lf 12080021532) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8634004080183119200394) (lf 122604673695752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7181262891) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 954875276826345500) (lf 11342766215) (lf 11342766215)) (node (lf 130306155323589) (lf 12349341779) (lf 130306155323589) (lf 130306155323589)) (lf 130307497500845)) (node (node (lf 7379454313395251101828) (lf 94568940027934) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130853293572238) (lf 9372080983420424912926) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327135043605) (lf 114358336749576) (lf 64327135043605) (lf 64327135043605)) (lf 8523833403)) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104749883086422042) (lf 7379562419573154644020) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369933) (lf 15570567272) (lf 8389369933) (lf 8389369933)) (lf 3293449)) (node (node (lf 12550660251) (lf 102264245534736) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 8265096213702441074752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 17181573200) (lf 6778560549) (lf 6778560549)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 6862945487022662680606) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465414) (lf 679984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718439)) (node (node (lf 11476787339) (lf 98967590559796) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 8265060171711282511912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1827033) (lf 140748226936846) (lf 1827033) (lf 1827033)) (lf 1711436586065690716)) (node (node (lf 114909770817679) (lf 1144037459110920227) (lf 114909770817679) (lf 114909770817679)) (node (lf 8523358271) (lf 9298086853637220974644) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 12349374500) (lf 2089183) (lf 2089183)) (lf 3473689)) (node (node (lf 88521357582479) (lf 756691601501437980) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535120437257) (lf 138551887888456) (lf 44535120437257) (lf 44535120437257)) (lf 6912794663) (lf 3375437))) (node (node (node (lf 1006706695) (lf 918841536031588368) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965346338) (lf 7379508364282998194206) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535523155985) (lf 2097375) (lf 44535523155985) (lf 44535523155985)) (lf 8389566565)) (node (node (lf 95117487743109) (lf 1135006073083625524) (lf 95117487743109) (lf 95117487743109)) (node (lf 1387172460461703188) (lf 954862088592457780) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 761939) (lf 97866467393556) (lf 761939) (lf 761939)) (lf 141304358985967)) (node (node (lf 7748434236364146507923) (lf 918813493921284112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 105565599039546) (lf 1581121) (lf 1581121)) (node (lf 9445746397715736690848) (lf 1153035865225297962) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195173)) (node (node (lf 1008911880453079184) (lf 1144006672784883740) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560226109437932765320) (lf 123159530176596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108474212521) (lf 3490135))) (node (node (node (lf 1140924423) (lf 109964249595932) (lf 1140924423) (lf 1140924423)) (node (lf 129753983303844) (lf 109961766567966) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085556881) (lf 855771899257929736) (lf 123709085556881) (lf 123709085556881)) (lf 1135041812513849524)) (node (node (lf 9961593097067841052678) (lf 954868679756480547) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1098979476296204436) (lf 1144027566593523790) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826971) (lf 1098968479770247204) (lf 1826971) (lf 1826971)) (lf 1157564759124213952)) (node (node (lf 10671546503) (lf 9371702673355143708688) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 138550948364346) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 9002866889763781591090) (lf 1925315) (lf 1925315)) (lf 3244337)) (node (node (lf 10773348927598900822020) (lf 954865381221548060) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 14966423564) (lf 59928551710733) (lf 59928551710733)) (lf 15906726059) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 13825064988) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 127558315409512) (lf 130306960629957) (lf 130306960629957)) (lf 1067481769849749676)) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 1369129474381381648) (lf 9297969753449839362088) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12544308434414017740820) (lf 1152999579327774732) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980598971)) (node (node (lf 44531361898505) (lf 13691805772) (lf 44531361898505) (lf 44531361898505)) (node (lf 138001260109995) (lf 9298023803242437673012) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305037) (lf 1044949473497514064) (lf 15101305037) (lf 15101305037)) (lf 3293453)) (node (node (lf 51129237020685) (lf 7822320286348798918672) (lf 51129237020685) (lf 51129237020685)) (node (lf 5302198343) (lf 123158187999296) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 17181868148) (lf 15638241445) (lf 15638241445)) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 8264898036627138740254) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 17180549168) (lf 131405666967755) (lf 131405666967755)) (lf 13651140117478999998514)) (node (node (lf 1155085) (lf 123156846370912) (lf 1155085) (lf 1155085)) (node (lf 837768498751226002) (lf 113260972589096) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 2023635) (lf 1153035863346249742) (lf 2023635) (lf 2023635)) (lf 139104664527069)) (node (node (lf 114909770817673) (lf 16912449571) (lf 114909770817673) (lf 114909770817673)) (node (lf 69823216705567) (lf 9298113875234985246772) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348688) (lf 17181212708) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)) (node (node (lf 8191075032088930599054) (lf 900806791724777500) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12101424440460528091144) (lf 116561923440716) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 15638257831) (lf 3359055))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 98966650126366) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 140753059438696) (lf 53331750395977) (lf 53331750395977)) (lf 7852433461)) (node (node (lf 774698310208405636) (lf 1144013269854871604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025331) (lf 1008908582655885370) (lf 134702591025331) (lf 134702591025331)) (node (lf 680011) (lf 104463537258516) (lf 680011) (lf 680011)) (lf 140204578824383)) (node (node (lf 3557007381) (lf 1143993478645252112) (lf 3557007381) (lf 3557007381)) (node (lf 21475369008) (lf 112162668904506) (lf 21475369008) (lf 21475369008)) (node (lf 843843) (lf 12751192112) (lf 843843) (lf 843843)) (lf 3162407)) (node (node (lf 319523) (lf 116559775957020) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 139652204838996) (lf 1663051) (lf 1663051)) (lf 1049465172316979368) (lf 3318163))) (node (node (node (lf 2751602697) (lf 116553870237724) (lf 2751602697) (lf 2751602697)) (node (lf 12819194023) (lf 112160789856286) (lf 12819194023) (lf 12819194023)) (node (lf 941365585509941392) (lf 738665108900970504) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783975)) (node (node (lf 87420906365063) (lf 1008911880586788928) (lf 87420906365063) (lf 87420906365063)) (node (lf 20804255782) (lf 15033794656) (lf 20804255782) (lf 20804255782)) (node (lf 2056395) (lf 1310768) (lf 2056395) (lf 2056395)) (lf 3187075)) (node (node (lf 18790645768) (lf 927836090902626320) (lf 18790645768) (lf 18790645768)) (node (lf 46734412161093) (lf 7822320312737077985344) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 15570763880) (lf 1597603) (lf 1597603)) (lf 3195187)) (node (node (lf 99517145063557) (lf 1144016568389681180) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162573) (lf 1004410478573158414) (lf 59928820162573) (lf 59928820162573)) (lf 16846250155) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 12885426204) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939107644646129676) (lf 1062972117538930708) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1639378441399517284)) (node (node (lf 110512261111943) (lf 286748) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419471) (lf 9298113863140357341214) (lf 16040419471) (lf 16040419471)) (node (lf 942163) (lf 8560036922513145774088) (lf 942163) (lf 942163)) (lf 3080296)) (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (node (lf 12886417576) (lf 7379535397975390371892) (lf 12886417576) (lf 12886417576)) (node (lf 6510321749) (lf 11946688562) (lf 6510321749) (lf 6510321749)) (lf 3293443)) (node (node (lf 1946378251) (lf 1144008873016803344) (lf 1946378251) (lf 1946378251)) (node (lf 112713432342661) (lf 7822338327135587500096) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 140753059119208) (lf 7047258181) (lf 7047258181)) (lf 3506485))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 15033171996) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 14966620196) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826438324303)) (node (node (lf 2885902347) (lf 954870334661230632) (lf 2885902347) (lf 2885902347)) (node (lf 1369129474381381648) (lf 8264979106917989695528) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8117540287063797563540) (lf 140748226920460) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846250171)) (node (node (lf 44533509398537) (lf 14227767363) (lf 44533509398537) (lf 44533509398537)) (node (lf 1126002723126591642) (lf 9371846808334429126708) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 8560036937906308562980) (lf 1826911) (lf 1826911)) (lf 3375377)) (node (node (lf 1279072873654419468) (lf 116557896908816) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13893165191) (lf 9372081002112122585152) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 1153055658985029712) (lf 16443547813) (lf 16443547813)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 878294295977984016) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 837764099294576670) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8191291231262545068174) (lf 14966833214) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577880243)) (node (node (lf 9887797105876965343236) (lf 864790095440904244) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 9371900844932887904296) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 855771900063236116) (lf 2023575) (lf 2023575)) (lf 1139548161054703836)) (node (node (lf 936836693155233928) (lf 1144052856904466556) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953575583) (lf 138550545711156) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 12349390886) (lf 123709622460577) (lf 123709622460577)) (lf 3359007)) (node (node (lf 106113677910161) (lf 1134993975837704220) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107668906181) (lf 139651667968076) (lf 128107668906181) (lf 128107668906181)) (lf 15503777959) (lf 3391829))) (node (node (node (lf 10134610055) (lf 98960543219740) (lf 10134610055) (lf 10134610055)) (node (lf 15772115115) (lf 8264979101420431556638) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573325) (lf 1152998479547695112) (lf 123709085573325) (lf 123709085573325)) (lf 134706483601589)) (node (node (lf 918828891648401540) (lf 12483584058) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025317) (lf 954873083708735560) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608356753915930) (lf 1153025968144105492) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9408965512754617893054)) (node (node (lf 117110136283283) (lf 86871082516496) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115624272032) (lf 8265096210403906191418) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876163) (lf 140753863868464) (lf 1876163) (lf 1876163)) (lf 3162411)) (node (node (lf 1400995) (lf 918833285130780700) (lf 1400995) (lf 1400995)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (lf 7315742763) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 13422362652) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871749) (lf 10738098224) (lf 130305886871749) (lf 130305886871749)) (lf 130307900154029)) (node (node (lf 110512261177481) (lf 138546787147804) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583311) (lf 9371954882630858309662) (lf 16040583311) (lf 16040583311)) (node (lf 1990867) (lf 140746615554056) (lf 1990867) (lf 1990867)) (lf 8389615675)) (node (node (lf 13892837519) (lf 927851487487967304) (lf 13892837519) (lf 13892837519)) (node (lf 34638576050203) (lf 102266661453876) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 17181376672) (lf 6241820749) (lf 6241820749)) (lf 3178761)) (node (node (lf 3959676955) (lf 9297969740255699828752) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 9371864829330008408128) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 134153170223166) (lf 7315693605) (lf 7315693605)) (lf 3506487))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 17046683676) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 14966669354) (lf 1695823) (lf 1695823)) (lf 140203773485263)) (node (node (lf 11476770955) (lf 11274838056) (lf 11476770955) (lf 11476770955)) (node (lf 7717953587) (lf 105564391079976) (lf 7717953587) (lf 7717953587)) (node (lf 680007) (lf 1153035863212032012) (lf 680007) (lf 680007)) (lf 14020088513050675347548)) (node (node (lf 114908697059469) (lf 15033720928) (lf 114908697059469) (lf 114908697059469)) (node (lf 35738356244511) (lf 9371864822732938641460) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 1044925280483147812) (lf 778271) (lf 778271)) (lf 3375385)) (node (node (lf 10551960982613777399822) (lf 9371954874934276915216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 123158724870216) (lf 40136939708425) (lf 40136939708425)) (lf 7047274567) (lf 3293511))) (node (node (node (lf 13221666949) (lf 878304191582781456) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962452104) (lf 1135001674701570078) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1712209) (lf 2097235) (lf 1712209) (lf 1712209)) (lf 8389566579)) (node (node (lf 95117487743115) (lf 12080930868) (lf 95117487743115) (lf 95117487743115)) (node (lf 64324987297813) (lf 138549740404776) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 9932505108) (lf 15101272265) (lf 15101272265)) (lf 1720444884831944766)) (node (node (lf 10403094675) (lf 810727101253779472) (lf 10403094675) (lf 10403094675)) (node (lf 17114325179) (lf 7527136375461634375738) (lf 17114325179) (lf 17114325179)) (node (lf 8302034753247350751392) (lf 127554758180906) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490079)) (node (node (lf 105563922088080) (lf 1008898681950502940) (lf 105563922088080) (lf 105563922088080)) (node (lf 128107668906121) (lf 9298167932724164952142) (lf 128107668906121) (lf 128107668906121)) (lf 7047028777) (lf 3359063))) (node (node (node (lf 13356032135) (lf 105557411520540) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125901) (lf 7822284265248361283614) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573265) (lf 666607514862911496) (lf 123709085573265) (lf 123709085573265)) (lf 134705544077493)) (node (node (lf 43432789794827) (lf 900825489529700416) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098979476296319140) (lf 13691617356) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810587) (lf 90170691289124) (lf 1810587) (lf 1810587)) (lf 141304224555201)) (node (node (lf 116560313360530) (lf 7822176171160722800656) (lf 116560313360530) (lf 116560313360530)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 107764085456946) (lf 1892547) (lf 1892547)) (lf 3326251)) (node (node (lf 10773348927599102173218) (lf 1135006070465789980) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1679437) (lf 14966390792) (lf 1679437) (lf 1679437)) (lf 16040960235) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 13690830876) (lf 15503532199) (lf 15503532199)) (node (lf 114912724033677) (lf 1310803) (lf 114912724033677) (lf 114912724033677)) (lf 139104127393965)) (node (node (lf 900812293645844612) (lf 1008913529518686238) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130854635782286) (lf 11544100904) (lf 130854635782286) (lf 130854635782286)) (node (lf 12544308438262509879364) (lf 127552476479496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114833147)) (node (node (lf 26939175854093) (lf 1135017070347386952) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015911211163) (lf 7822284277342989189172) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241755165) (lf 2097312) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 12550627475) (lf 9297996761853464100880) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 116561118134336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 17181769832) (lf 15906709733) (lf 15906709733)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 7379454321087469649950) (lf 128104447402149) (lf 128104447402149)) (node (lf 100948774286038799349235726) (lf 1826864) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718415)) (node (node (lf 13624270987) (lf 102266125443130) (lf 13624270987) (lf 13624270987)) (node (lf 102816485367955) (lf 112161460944936) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777863) (lf 140747018207246) (lf 1777863) (lf 1777863)) (lf 1711436585663037532)) (node (node (lf 88520417976457) (lf 1144037461594194016) (lf 88520417976457) (lf 88520417976457)) (node (lf 69823350956063) (lf 9371873829932193398836) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826975) (lf 1044936279626416164) (lf 1826975) (lf 1826975)) (lf 3490073)) (node (node (lf 105014166282391) (lf 94568603435036) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729259970569) (lf 139651399532616) (lf 57729259970569) (lf 57729259970569)) (lf 16040927463) (lf 3391821))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 2617319431) (lf 2617319431)) (node (lf 1342130965958639626) (lf 7527082316872943042590) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 53331750412361) (lf 140752455188542) (lf 53331750412361) (lf 53331750412361)) (lf 8389566549)) (node (node (lf 112709673787525) (lf 1135014320561684532) (lf 112709673787525) (lf 112709673787525)) (node (lf 1387172460461588500) (lf 1008905284121002036) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 761931) (lf 12349243412) (lf 761931) (lf 761931)) (lf 141304358985919)) (node (node (lf 1220629) (lf 1008885487810871312) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 9298023806540972556346) (lf 175926223028272) (lf 175926223028272)) (node (lf 843877) (lf 1507376) (lf 843877) (lf 843877)) (lf 3227941)) (node (node (lf 1008911880453079184) (lf 102266124582940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262138234951729288) (lf 9298167936022699835476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108541542600) (lf 3539287))) (node (node (node (lf 2751537159) (lf 112163272884252) (lf 2751537159) (lf 2751537159)) (node (lf 1062944631225090188) (lf 9298059819944828796958) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085524113) (lf 1044923083607834632) (lf 123709085524113) (lf 123709085524113)) (lf 1103514964915290292)) (node (node (lf 87420906365067) (lf 954868685058244672) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228276263) (lf 14228488276) (lf 4228276263) (lf 4228276263)) (node (lf 1728715) (lf 140748495519780) (lf 1728715) (lf 1728715)) (lf 141304291655872)) (node (node (lf 86871553228934) (lf 810742500590780432) (lf 86871553228934) (lf 86871553228934)) (node (lf 1630403) (lf 139650460008506) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 12752191550) (lf 1925283) (lf 1925283)) (lf 3309873)) (node (node (lf 99517413531813) (lf 1008908577555300380) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162629) (lf 140751649472524) (lf 59928820162629) (lf 59928820162629)) (lf 16846282987) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 1008922871206674460) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 129753110380627) (lf 130305886822541) (lf 130305886822541)) (lf 1135037413930401964)) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 167130062790696) (lf 7084387486198430908456) (lf 167130062790696) (lf 167130062790696)) (node (lf 134705007206597) (lf 87970325856268) (lf 134705007206597) (lf 134705007206597)) (lf 17114816755)) (node (node (lf 44533509398543) (lf 1144026468625399884) (lf 44533509398543) (lf 44533509398543)) (node (lf 855786745484361882) (lf 9371810779537410097204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980386013) (lf 140751448309840) (lf 16980386013) (lf 16980386013)) (lf 3326221)) (node (node (lf 1279038238836817932) (lf 109960827043856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 9298167925027583557696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 1153035866567475262) (lf 16443613413) (lf 16443613413)) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 92369580261406) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300559) (lf 17181696048) (lf 114912858300559) (lf 114912858300559)) (lf 16577896691)) (node (node (lf 42333143932939) (lf 123158389948512) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376486105250) (lf 9298086847040151207976) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1728663) (lf 1153055654555844622) (lf 1728663) (lf 1728663)) (lf 9445872513900345131228)) (node (node (lf 720655664502898824) (lf 16912449603) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8523341855) (lf 9371900851529957670964) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818524) (lf 93469628776486) (lf 193520556818524) (lf 193520556818524)) (lf 3440925)) (node (node (lf 8191210140627843104918) (lf 918821190502694940) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532530700077023240) (lf 123158993305676) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16577847527) (lf 3440975))) (node (node (node (lf 9597689991) (lf 107213658325020) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 9297969747952281223198) (lf 15772000427) (lf 15772000427)) (node (lf 44535388905489) (lf 1099008066416705644) (lf 44535388905489) (lf 44535388905489)) (lf 68727329169461)) (node (node (lf 918813498284261508) (lf 1144021519816441908) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 12483657786) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007699) (lf 114359142055956) (lf 1007699) (lf 1007699)) (lf 9445881521099734106334)) (node (node (lf 5704491029) (lf 6198817656675055681552) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389089) (lf 9371864826031473524794) (lf 106115691389089) (lf 106115691389089)) (node (lf 106994141370981130044981282) (lf 15570108464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 352291) (lf 1409052) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 9372081013107238862932) (lf 5302231115) (lf 5302231115)) (lf 128108541313192) (lf 3375457))) (node (node (node (lf 4899086345) (lf 116561319460892) (lf 4899086345) (lf 4899086345)) (node (lf 11476983951) (lf 9298077834343338311710) (lf 11476983951) (lf 11476983951)) (node (lf 1008921229322190992) (lf 90169080578056) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 139654554599654)) (node (node (lf 9731956871) (lf 1008913531800387648) (lf 9731956871) (lf 9731956871)) (node (lf 170428463464486) (lf 1144037462198173792) (lf 170428463464486) (lf 170428463464486)) (node (lf 1663131) (lf 104464342564912) (lf 1663131) (lf 1663131)) (lf 3227907)) (node (node (lf 2293768) (lf 954857688666898448) (lf 2293768) (lf 2293768)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 16376070260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227955)) (node (node (lf 125906229469349) (lf 900825483422728220) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551661581) (lf 1004417075643023374) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187) (lf 3342697))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 1135012667535654940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082885) (lf 1098959680724262932) (lf 114912724082885) (lf 114912724082885)) (lf 1639370194860933196)) (node (node (lf 92918464454789) (lf 1335324) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819161231) (lf 9371900839435329765406) (lf 12819161231) (lf 12819161231)) (node (lf 679955) (lf 101164196954120) (lf 679955) (lf 679955)) (lf 2056315)) (node (node (lf 10671480971) (lf 1135014321366990912) (lf 10671480971) (lf 10671480971)) (node (lf 1531963) (lf 7527109350565335220276) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 140749435043890) (lf 6510321741) (lf 6510321741)) (lf 3318163)) (node (node (lf 3959660571) (lf 6862999522521609830416) (lf 3959660571) (lf 3959660571)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 140753864425588) (lf 7047258149) (lf 7047258149)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 1135030259721961500) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 140752454975524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826438291535)) (node (node (lf 5033517067) (lf 1008898681950502947) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 102265856147496) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 140746883989516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9372081034555501134010)) (node (node (lf 10035389073414974177288) (lf 14228676692) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9224227823600260169882) (lf 7822338320538517733428) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 101166076002340) (lf 794719) (lf 794719)) (lf 3178773)) (node (node (lf 1302559) (lf 9298113855443775946768) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 112163608428616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15369543845) (lf 3227973))) (node (node (node (lf 11074117765) (lf 107213927612432) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 918828892587393054) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092566125297806) (lf 13154017348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16846315699)) (node (node (lf 9887797112474236461066) (lf 954870335466537012) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 29140480991253) (lf 123156577386536) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002143725928598) (lf 1098966279941685268) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1153060609204256988)) (node (node (lf 936836693155217544) (lf 711647907975233552) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 17114341567) (lf 139650057355316) (lf 17114341567) (lf 17114341567)) (node (lf 141302345441441) (lf 1044936279760633894) (lf 141302345441441) (lf 141302345441441)) (lf 3408159)) (node (node (lf 123705863954577) (lf 1144001175226662940) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595131529) (lf 116562057658446) (lf 128106595131529) (lf 128106595131529)) (lf 1908841) (lf 3424597))) (node (node (node (lf 11208351879) (lf 107214463729692) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 102265185058846) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858316945) (lf 720654014831771656) (lf 114912858316945) (lf 114912858316945)) (lf 139104664461525)) (node (node (lf 1171471) (lf 12482797626) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 1008916279237279816) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827037) (lf 9002893894868871446548) (lf 1827037) (lf 1827037)) (lf 141304359002337)) (node (node (lf 117110136283269) (lf 9297870661063897497616) (lf 117110136283269) (lf 117110136283269)) (node (lf 140750441922744) (lf 116560715481146) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 12349489202) (lf 1876131) (lf 1876131)) (lf 3195179)) (node (node (lf 1466531) (lf 954862082686615580) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 122605076635662) (lf 13758980235) (lf 13758980235)) (lf 7449960491) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1135017065582231580) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 14966587440) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590605)) (node (node (lf 756683911430455428) (lf 138551552344092) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 104465014505614) (lf 138549069316126) (lf 104465014505614) (lf 104465014505614)) (node (lf 1728659) (lf 12349145096) (lf 1728659) (lf 1728659)) (lf 8523833459)) (node (node (lf 7600770206283894702214) (lf 954873085252239432) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11585104751532957909018) (lf 9297996781644673400884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369941) (lf 12751994942) (lf 8389369941) (lf 8389369941)) (lf 3211529)) (node (node (lf 10671579283) (lf 9371756716550672252944) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 7822347334334842257472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 17181425726) (lf 7852564549) (lf 7852564549)) (lf 3522871))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 1144052852273938460) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028331806735) (lf 1004410480452206634) (lf 61028331806735) (lf 61028331806735)) (lf 17114718443)) (node (node (lf 13624254603) (lf 13087604776) (lf 13624254603) (lf 13624254603)) (node (lf 3959840787) (lf 7822320299542938452008) (lf 3959840787) (lf 3959840787)) (node (lf 188022797254726) (lf 87970460073998) (lf 188022797254726) (lf 188022797254726)) (lf 1711436586065756268)) (node (node (lf 88520417992841) (lf 15033983072) (lf 88520417992841) (lf 88520417992841)) (node (lf 69823350956091) (lf 7822347327737772490804) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 140748494602276) (lf 1843423) (lf 1843423)) (lf 3408153)) (node (node (lf 1288081174635470862) (lf 138548129792016) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57729259986953) (lf 9298167929425630068808) (lf 57729259986953) (lf 57729259986953)) (lf 7047274535) (lf 3408201))) (node (node (node (lf 13221798021) (lf 878307490117713936) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 6862999530218191224862) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 2097363) (lf 44535523156041) (lf 44535523156041)) (lf 7852679253)) (node (node (lf 112709673787531) (lf 12080144436) (lf 112709673787531) (lf 112709673787531)) (node (lf 1387137825643986964) (lf 139649252048936) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159866671304) (lf 140747420860436) (lf 123159866671304) (lf 123159866671304)) (lf 1720444884026638398)) (node (node (lf 12013707411) (lf 837748699420655632) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866527) (lf 7822284280641524072506) (lf 140200551866527) (lf 140200551866527)) (node (lf 9445746397716005191840) (lf 134151828045866) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3522847)) (node (node (lf 123156108132496) (lf 11274616860) (lf 123156108132496) (lf 123156108132496)) (node (lf 8560262142083443769540) (lf 138552290541646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13282128667113555558440) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 105557613084700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 105563719991326) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 87970057420808) (lf 123709085556937) (lf 123709085556937)) (lf 1135041812513980628)) (node (node (lf 9961376916589078724614) (lf 900827140743299136) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1098979476296319124) (lf 1135019267827138636) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827019) (lf 11007164452) (lf 1827019) (lf 1827019)) (lf 141304291885280)) (node (node (lf 116560313360516) (lf 8264898028930557345808) (lf 116560313360516) (lf 116560313360516)) (node (lf 565315) (lf 9298167921729048674362) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 134152364916786) (lf 1892515) (lf 1892515)) (lf 3178801)) (node (node (lf 10773348921001831055364) (lf 1144013269854748700) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162635) (lf 1062972116733624328) (lf 59928820162635) (lf 59928820162635)) (lf 16846266603) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 15503515783) (lf 1135019264605519900) (lf 15503515783) (lf 15503515783)) (node (lf 121510062301325) (lf 1826976) (lf 121510062301325) (lf 121510062301325)) (lf 1135037413930598604)) (node (node (lf 900812294115631238) (lf 10603487262) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130854635749518) (lf 8264952085320225423400) (lf 130854635749518) (lf 130854635749518)) (node (lf 12544200348022960848916) (lf 17180983304) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16980599027)) (node (node (lf 44531361898509) (lf 1144024269602144328) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001528610987) (lf 8265006135112823734324) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369885) (lf 936853186835775550) (lf 8389369885) (lf 8389369885)) (lf 3195149)) (node (node (lf 12550627467) (lf 9371783738148436525072) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 9298113881832055013440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 17181802604) (lf 16443580645) (lf 16443580645)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 7527028273677414498334) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 122609505796144) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144045712696983758)) (node (node (lf 13624500363) (lf 109964250415176) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 9371864816135868874792) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023641) (lf 12349194254) (lf 2023641) (lf 2023641)) (lf 141304224719085)) (node (node (lf 114908697043081) (lf 1144037459110920259) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341791) (lf 8265096207105371308084) (lf 4228341791) (lf 4228341791)) (node (lf 1843297) (lf 127554355527716) (lf 1843297) (lf 1843297)) (lf 3522841)) (node (node (lf 105014166282383) (lf 810734797835190300) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874249) (lf 113263388508236) (lf 57729796874249) (lf 57729796874249)) (lf 16577798375) (lf 3440973))) (node (node (node (lf 4764803079) (lf 9663963152) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 7822230222052832739358) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523123217) (lf 1062972120760156228) (lf 44535523123217) (lf 44535523123217)) (lf 8389566517)) (node (node (lf 112711552868493) (lf 1144013269854748707) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 12081004596) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007709) (lf 1098979474081218580) (lf 1007709) (lf 1007709)) (lf 141304358953199)) (node (node (lf 1946329107) (lf 9663905808) (lf 1946329107) (lf 1946329107)) (node (lf 21475369022) (lf 9371810782835944980538) (lf 21475369022) (lf 21475369022)) (node (lf 876645) (lf 104465953177648) (lf 876645) (lf 876645)) (lf 3309861)) (node (node (lf 123158188531856) (lf 109962706092060) (lf 123158188531856) (lf 123158188531856)) (node (lf 8560262142083443769480) (lf 9371954912317672259668) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 128108541542568) (lf 3359067))) (node (node (node (lf 4899020807) (lf 116553869975580) (lf 4899020807) (lf 4899020807)) (node (lf 129753983303820) (lf 9371846796239801221150) (lf 129753983303820) (lf 129753983303820)) (node (lf 1008921229322191048) (lf 140748226887688) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1135041811574325428)) (node (node (lf 9731956875) (lf 954868679756505152) (lf 9731956875) (lf 9731956875)) (node (lf 20804255794) (lf 1135023665873649748) (lf 20804255794) (lf 20804255794)) (node (lf 2056403) (lf 91270202916902) (lf 2056403) (lf 2056403)) (lf 141304157438144)) (node (node (lf 18790645768) (lf 837764098355052560) (lf 18790645768) (lf 18790645768)) (node (lf 1663171) (lf 9372080998813587701818) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 13154844740) (lf 1990851) (lf 1990851)) (lf 3326257)) (node (node (lf 95119098552453) (lf 12482723868) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388872717) (lf 122606285078542) (lf 44535388872717) (lf 44535388872717)) (lf 16040943819) (lf 3211625)))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 14227767324) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629901) (lf 130856850292846) (lf 130306960629901) (lf 130306960629901)) (lf 9298226494919463764140)) (node (node (lf 2885787659) (lf 1134996726899245086) (lf 2885787659) (lf 2885787659)) (node (lf 167129056083984) (lf 7379535391378320605224) (lf 167129056083984) (lf 167129056083984)) (node (lf 121510330671253) (lf 101165808320524) (lf 121510330671253) (lf 121510330671253)) (lf 17114816747)) (node (node (lf 26939175837705) (lf 13826023502) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126004372998078634) (lf 7822320306140008218676) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14832804045) (lf 140753864228980) (lf 14832804045) (lf 14832804045)) (lf 3162383)) (node (node (lf 10478164980977407000588) (lf 112159850332176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 9371954901322555981888) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 1153055657777070142) (lf 15906676933) (lf 15906676933)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 9297915704756752678942) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967695) (lf 1827000) (lf 131405666967695) (lf 131405666967695)) (lf 16846332147)) (node (node (lf 42333143965709) (lf 1409187) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089970077883973778) (lf 9371873823335123632168) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1826967) (lf 738678309751390228) (lf 1826967) (lf 1826967)) (lf 1153060609606975724)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953575611) (lf 123157382692916) (lf 12953575611) (lf 12953575611)) (node (lf 193520556818512) (lf 101166210220070) (lf 193520556818512) (lf 193520556818512)) (lf 3473693)) (node (node (lf 8191210140627843104910) (lf 954849988058529820) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12101532530700077006856) (lf 9298167931624653324364) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16040911047) (lf 3457359))) (node (node (node (lf 10134560903) (lf 11544059932) (lf 10134560903) (lf 10134560903)) (node (lf 102815948431499) (lf 9371756724247253647390) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750395921) (lf 140753462091886) (lf 53331750395921) (lf 53331750395921)) (lf 112434676543674628493180980)) (node (node (lf 7527046280383705464964) (lf 900827140340645946) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322573477) (lf 1135009372222488634) (lf 134702322573477) (lf 134702322573477)) (node (lf 679963) (lf 134150351650836) (lf 679963) (lf 679963)) (lf 9445881521099733975230)) (node (node (lf 5704687637) (lf 774706006990241808) (lf 5704687637) (lf 5704687637)) (node (lf 141300197744825) (lf 113262180548666) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 2097200) (lf 1892581) (lf 1892581)) (lf 3227943)) (node (node (lf 417827) (lf 837768490630152220) (lf 417827) (lf 417827)) (node (lf 7181279307) (lf 138553498501216) (lf 7181279307) (lf 7181279307)) (lf 128108407095464) (lf 3408225))) (node (node (node (lf 4899282953) (lf 123151745048604) (lf 4899282953) (lf 4899282953)) (node (lf 16040419495) (lf 9371864810638310735902) (lf 16040419495) (lf 16040419495)) (node (lf 1008921229322158224) (lf 8560027915313891016712) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 25233883240)) (node (node (lf 113809185431687) (lf 12885426211) (lf 113809185431687) (lf 113809185431687)) (node (lf 106115288703145) (lf 16912842876) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056347) (lf 127554087092272) (lf 2056347) (lf 2056347)) (lf 3252619)) (node (node (lf 18790645768) (lf 1008900884195442704) (lf 18790645768) (lf 18790645768)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 2097336) (lf 1876069) (lf 1876069)) (lf 3277107)) (node (node (lf 99517413499013) (lf 918839882200645660) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114947140) (lf 1062972117136277518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224444023324234301610) (lf 3178861))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1144019866924613660) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323595) (lf 122606553661476) (lf 130306155323595) (lf 130306155323595)) (lf 139104127639757)) (node (node (lf 110510650499205) (lf 548892) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583335) (lf 123155906297886) (lf 16040583335) (lf 16040583335)) (node (lf 1745107) (lf 9127198728) (lf 1745107) (lf 1745107)) (lf 8523849851)) (node (node (lf 10671480967) (lf 1144021520621748288) (lf 10671480967) (lf 10671480967)) (node (lf 34638576115755) (lf 7822257255745224917044) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 1507488) (lf 8389402717) (lf 8389402717)) (lf 3350935)) (node (node (lf 2080595987) (lf 7822230214356251344912) (lf 2080595987) (lf 2080595987)) (node (lf 117111478853765) (lf 112163071557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 107764890763326) (lf 7852630117) (lf 7852630117)) (lf 3408183))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1144037459110920220) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 14966636582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1648386740300103782)) (node (node (lf 9597722763) (lf 1008898681950724136) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 9297996775047603634216) (lf 3959857203) (lf 3959857203)) (node (lf 9002984002601856041108) (lf 12349177868) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2072701)) (node (node (lf 79724190736521) (lf 1135023667417153620) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 112162266251316) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 11006246948) (lf 778319) (lf 778319)) (lf 3227925)) (node (node (lf 1288081172555055118) (lf 123154966773776) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1646665) (lf 113263120072776) (lf 1646665) (lf 1646665)) (lf 9003074085041038983332) (lf 3293509))) (node (node (node (lf 13221601413) (lf 878300893047848976) (lf 13221601413) (lf 13221601413)) (node (lf 1044928033423917192) (lf 954857689606422558) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8781650092566125265038) (lf 15571083368) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9224480056519836713138)) (node (node (lf 9887797112474035109892) (lf 1008905279020490804) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987412517) (lf 9298167911833444024360) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101272277) (lf 140748226986004) (lf 15101272277) (lf 15101272277)) (lf 2089087)) (node (node (lf 3422724115) (lf 756683904920027152) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117023) (lf 9372080995515052818484) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345375905) (lf 104464745218086) (lf 141302345375905) (lf 141302345375905)) (lf 3440927)) (node (node (lf 123708011454623) (lf 918826688060915740) (lf 123708011454623) (lf 123708011454623)) (node (lf 119311039013001) (lf 9298113889528636407886) (lf 119311039013001) (lf 119311039013001)) (lf 7047274569) (lf 3490133))) (node (node (node (lf 13355835527) (lf 102258473984028) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 9297996769550045495326) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 1152999579059339272) (lf 123709085573321) (lf 123709085573321)) (lf 139104664461493)) (node (node (lf 17043571204107) (lf 13087752250) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322458773) (lf 13423181896) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 8560226080294565445652) (lf 1810635) (lf 1810635)) (lf 141304359002305)) (node (node (lf 98966046916740) (lf 9371657637358869921808) (lf 98966046916740) (lf 98966046916740)) (node (lf 140750441922720) (lf 9298113878533520130106) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925351) (lf 1098979476094484530) (lf 1925351) (lf 1925351)) (lf 3244331)) (node (node (lf 1351717) (lf 1008905279020367900) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 1004380791356112904) (lf 13893197963) (lf 13893197963)) (lf 8255266859) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 1144024264971190300) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871693) (lf 97867272970290) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573)) (node (node (lf 900799099506311300) (lf 139651063988252) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130854635782310) (lf 139648580960286) (lf 130854635782310) (lf 130854635782310)) (node (lf 1744981) (lf 1044936277747367944) (lf 1744981) (lf 1744981)) (lf 8523833451)) (node (node (lf 1187857) (lf 1008916280780783688) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957843482) (lf 9371783757939645825076) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 13959954512) (lf 6241820701) (lf 6241820701)) (lf 3227913)) (node (node (lf 10671579275) (lf 7379535378184181071888) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 113262583201856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 17181474884) (lf 7852564517) (lf 7852564517)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 6641584558137745408030) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028197523471) (lf 1099000916034355242) (lf 61028197523471) (lf 61028197523471)) (lf 140203773452495)) (node (node (lf 10403045515) (lf 1135014319756378152) (lf 10403045515) (lf 10403045515)) (node (lf 7718002739) (lf 109962437656616) (lf 7718002739) (lf 7718002739)) (node (lf 1777875) (lf 855771899660582926) (lf 1777875) (lf 1777875)) (lf 1711436586065756252)) (node (node (lf 114908697059465) (lf 1135030264486920288) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 113261777895476) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 97867541135396) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 88521357615247) (lf 139647641436176) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874309) (lf 9371954905720602493000) (lf 57729796874309) (lf 57729796874309)) (lf 7449927719) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 900827137522073616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342104577679573002) (lf 7084360459103108497438) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 53331750412365) (lf 2097247) (lf 53331750412365) (lf 53331750412365)) (lf 7852679221)) (node (node (lf 112711552835723) (lf 13087703092) (lf 112711552835723) (lf 112711552835723)) (node (lf 1387172460461703204) (lf 9372080988917983051816) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 778333) (lf 828760197903564820) (lf 778333) (lf 778333)) (lf 141304358985975)) (node (node (lf 12013723795) (lf 900799095143366672) (lf 12013723795) (lf 12013723795)) (node (lf 17114325151) (lf 8265006138411358617658) (lf 17114325151) (lf 17114325151)) (node (lf 9445746397716005126304) (lf 17181261866) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178789)) (node (node (lf 123158188531870) (lf 1134999473395925020) (lf 123158188531870) (lf 123158188531870)) (node (lf 7969930299079227113608) (lf 139651802185806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108608430249) (lf 3473751))) (node (node (node (lf 1122313) (lf 107215269134364) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 9298023791147809767454) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912724066449) (lf 10738532360) (lf 114912724066449) (lf 114912724066449)) (lf 1135041812513980596)) (node (node (lf 9961593089371192508422) (lf 918841539252813888) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1098977826827436180) (lf 13825835086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 882795697656070180) (lf 2056415) (lf 2056415)) (lf 141304291885248)) (node (node (lf 10671546515) (lf 92368640737296) (lf 10671546515) (lf 10671546515)) (node (lf 581699) (lf 9371954898024021098554) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 17181327410) (lf 1990891) (lf 1990891)) (lf 3211569)) (node (node (lf 88255274414891845003001860) (lf 864793387331960860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 87970326142988) (lf 42336231399437) (lf 42336231399437)) (lf 15906726091) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 1144026463994478620) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 122608298491966) (lf 130306155323533) (lf 130306155323533)) (lf 1135037413930598572)) (node (node (lf 900812294115631236) (lf 10940039198) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 35737416572945) (lf 98967321215016) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544308438262509879316) (lf 720654015100207116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980599019)) (node (node (lf 26939175854089) (lf 927853686511222860) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816351084699) (lf 105565196386356) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 140750643003460) (lf 15101305045) (lf 15101305045)) (lf 3244301)) (node (node (lf 837756402512576650) (lf 105562780467216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 9371900858127027437632) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 17181818990) (lf 15638241477) (lf 15638241477)) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 7600815249972386922526) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 130856849883184) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852679219)) (node (node (lf 7453250302387237781643) (lf 116561320181844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 8265069178910537269288) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777815) (lf 17181032462) (lf 1777815) (lf 1777815)) (lf 141304224653533)) (node (node (lf 114909770817677) (lf 1144037463741677664) (lf 114909770817677) (lf 114909770817677)) (node (lf 8523341883) (lf 116560312827956) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457348688) (lf 134151425392676) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375389)) (node (node (lf 105014032031887) (lf 837756396002066460) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101532530700077023300) (lf 9298086866831360507980) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 15638257863) (lf 3457357))) (node (node (node (lf 2617368583) (lf 9664225296) (lf 2617368583) (lf 2617368583)) (node (lf 12550774955) (lf 8264952079822667284510) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412305) (lf 1062977070374420584) (lf 53331750412305) (lf 53331750412305)) (lf 7852564565)) (node (node (lf 112711552835717) (lf 1144013272338382900) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740181) (lf 1144013272942362676) (lf 101716973740181) (lf 101716973740181)) (node (lf 761883) (lf 140749837598740) (lf 761883) (lf 761883)) (lf 140204578889967)) (node (node (lf 1946329093) (lf 1134986279256293392) (lf 1946329093) (lf 1946329093)) (node (lf 175926223028272) (lf 109963645616186) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 127555697705008) (lf 876647) (lf 876647)) (lf 3326245)) (node (node (lf 303139) (lf 112161729380380) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 138552693194836) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1049465172316979368) (lf 3391835))) (node (node (node (lf 1140924421) (lf 116559171977244) (lf 1140924421) (lf 1140924421)) (node (lf 129753983254668) (lf 7600977379558972555294) (lf 129753983254668) (lf 129753983254668)) (node (lf 8265082710607389065360) (lf 6125057697579801018376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114783987)) (node (node (lf 113809185431691) (lf 954870336271843392) (lf 113809185431691) (lf 113809185431691)) (node (lf 20804157478) (lf 1144030865128407124) (lf 20804157478) (lf 20804157478)) (node (lf 1728667) (lf 11141382182) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 2293780) (lf 900814493138354192) (lf 2293780) (lf 2293780)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 13960151120) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 125905692598437) (lf 1135009369000722460) (lf 125905692598437) (lf 125905692598437)) (node (lf 59929625501773) (lf 122605076348942) (lf 59929625501773) (lf 59929625501773)) (lf 16040943787) (lf 3228009)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 1135023662652096540) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 17181179987) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413527748780)) (node (node (lf 2885804043) (lf 1135014319085289502) (lf 2885804043) (lf 2885804043)) (node (lf 167130062790672) (lf 7600896320263237877800) (lf 167130062790672) (lf 167130062790672)) (node (lf 134704470204565) (lf 10738565132) (lf 134704470204565) (lf 134704470204565)) (lf 17114816699)) (node (node (lf 44531361882121) (lf 1008922877850550356) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004372998078618) (lf 109963242962996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980353237) (lf 747687701318516772) (lf 16980353237) (lf 16980353237)) (lf 3244303)) (node (node (lf 1279072873654468628) (lf 9298077826646756917264) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503794375) (lf 138551351017536) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1153035866970128452) (lf 15906676901) (lf 15906676901)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 139651063988259) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 9371702681051725103134) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717199) (lf 12751364158) (lf 131405532717199) (lf 131405532717199)) (lf 16443662515)) (node (node (lf 9887580933094851559428) (lf 1597612) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061900174174208146) (lf 116559507521576) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023623) (lf 101165808386068) (lf 2023623) (lf 2023623)) (lf 1153060609606975708)) (node (node (lf 936828446616682632) (lf 17046986878) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115691405471) (lf 9298167918430513791028) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890896033) (lf 1044926379994775590) (lf 123709890896033) (lf 123709890896033)) (lf 3490077)) (node (node (lf 8191210140627843072142) (lf 1008893184392282140) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035269) (lf 9371954907919625748556) (lf 128107132035269) (lf 128107132035269)) (lf 16040911015) (lf 3539279))) (node (node (node (lf 11208302727) (lf 98959536447516) (lf 11208302727) (lf 11208302727)) (node (lf 129205167038635) (lf 7527109338470707314718) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750363153) (lf 720652915320127496) (lf 53331750363153) (lf 53331750363153)) (lf 139104664576213)) (node (node (lf 918828891648401546) (lf 954870335869190202) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573461) (lf 1144016571477246010) (lf 134702322573461) (lf 134702322573461)) (node (lf 614427) (lf 17181081620) (lf 614427) (lf 614427)) (lf 9445881521099197104318)) (node (node (lf 46732801187861) (lf 6641539514444890226704) (lf 46732801187861) (lf 46732801187861)) (node (lf 141300197744801) (lf 9298086856935755857978) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925349) (lf 140750642249776) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 1351843) (lf 864790088797028380) (lf 1351843) (lf 1351843)) (node (lf 5167996939) (lf 139653010145376) (lf 5167996939) (lf 5167996939)) (lf 1925227) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 123151745310748) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819193999) (lf 9298086841542593069086) (lf 12819193999) (lf 12819193999)) (node (lf 1008921229187940496) (lf 747672308155727880) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3080308)) (node (node (lf 10671497359) (lf 12886237248) (lf 10671497359) (lf 10671497359)) (node (lf 12886417588) (lf 17047060606) (lf 12886417588) (lf 12886417588)) (node (lf 9224371956932425629850) (lf 17181179952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260675)) (node (node (lf 1269787) (lf 11543904272) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 9371846814931498893376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 936856486981271620) (lf 7315726437) (lf 7315726437)) (lf 3309875)) (node (node (lf 125906229502117) (lf 954868679756480540) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344237589254090412032012) (lf 140752454795278) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1941613) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p31464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc79a4f378d0e3c8679081a89e6b0cfc6dc4f338a1214ea798c0ff03a93cbe31082929cc7121c7314ed79dae14ea3a6c7a10e993cb628c84710a953cae17a878990361e22794c5090a763c9e0bb8f258fbe3c8e40d872e9d9f20cc7674f219b8e3afa78fc6911e293c7628d8f1b8d321afa78cc7970f3a20cc3f187430fc206a426b853a9e2f3a1c0d44f1586623ae675c8ec29d073a0c4184f138a660d246dc4f118a620d1c0dd84fd0db93b4e76987429e1f1a7434d857a9e1b122c34d86469e1714c434f834d0dc53c2608084429e0f121c28e84a49e0b121c2524f0387021282780c5930c2d3bfe05c81a09dfb039477dc1a11df302e409d4ef7890e128277ac7e30fc139ae2f58e6a9de7053415c4ecb9d9614ea778c185033d3bbe0cf8eed9d221cb273fc1811cfe06a204bcdc902ed025604a8009012d3bae298834f0db93ba628d86be9dcf16cc2c985d69dcb18b42bd4ee38c5a18c42bd4ee182b63a6e2408e9a9dbf1a2c3574edd854e35a276dc2a71a053b662928dad1daf1f6c419874303513b562948ed09da720cc3ed4ecf8a523b3a768c53b0fb620cc767c8310d953aee28a8eba9d9b0a9c18e4ea389023a8a3c6c7a10f193b2e1aa87e10fc61e723e1c48102ba05dc395872d106620a43a187c30352135c24b4ec9906620c2763c11103393b163438ec38a520cc43654ec1832214cc6dc831f02de0af275fc52906761b2a75ec2630af53aee1998e9e9d7320c44198eb78f2e0d5275ac18b0d163ace29582a7066a0c343c888290e8a06a2758c39d07a93abe41488269d5b14ac195818b03511f1641587c5092d3aae3e387e3105a1aba754c0bd00f6317a1dec3bd0f5b1f0c41487ac9d4f1abc6f18dac8f8b206c3e24ea58902125c6f98dac9d47125c0bb8ea18f8620a43964e9f8a521a1c7408827105220d43654e9d86961b7274dc4970f8a206c39d819e9d3316cc36d4e978d5e14ec6f1cde3104d3a562f9857a9d271924357474b8fc61d2a748c8290e713a3e33f8e8d8fc21f8c40e4e8b865e3a266de8e8786aa3a163a18e8390661e5a740c6870d5d39fe0cf874310661cda30fc52d0c3d39f61cc83b883db00e40f647598a3a0e0425145c380fe1d64410870a8b83170c2e084c480d707842e1806a9cf7010c0704e7984b615ea73bc81d1ceb1f8c3994e738b42127c33a4e718ee20a7a737c5b91ca939b63b7829c9cd7164c30c47638be202ac135826481c70a643b1875081bf037c00580e29cd316843374e678bca399604f82529cc7145c252440d89fe02b420680e09cc3079416c863f05791e9e3ec87a69cbf15842b786189cbb0db4248837c9cb71d443b1829a9b5307946d44e598136044c05f4e578992131272ac5930ba9394e10c85d480d701ac10b45f5809617d23fbc8130fed39460ca81930045393e19e831a8e2b208c38a4e4d8a421afa37bc6f7000d392e08982989c93064c18f4e478eda0a62722c59f0c2d390e40988009c8338ac150439586e2106c1ca481186da1634248837e8e4f1c9c409871688331324252440b8832102c27f477790421dda39ac17b0e131c2439a46c58cba058438288108c0717842d486030ab61ff441087e68d7b1af427486c480cf019c2624e3f86e20e5271ec06b098938ee301829b1c731d8c3ff46f98bc6076c37c48058e2a1d8e411876e8df302741fd86050ffa1be43b182528e0f1c1c4024e3790421d6271ac1df009a1694104475d8b66175237ec6fd0eb91fc62ad87070fe138ce3b186f90eda0a6a718c6151c5f17b42f784fe9c5b0a6c715c75910421db2714c76d0539389e31f866e8efb0274127476590461d92380c7010ef9389671087129c470dc402685a507211ca61b8804d0b4a0e4a382c7050e51388641087628ef31d6c214c8230ef1108e21484e70845387e40187198fb21c6270ec7171c37204c3d24e1983be01342d282069c2f20043a9c8130ea507c62c5803503e11fae37e87eb0ab53856302876310421ff230fc517098e152a30dc61b0abe187a709c1db00ae083a708c8330e85383e2cb85d29c1b167435d4e0b8c7e0b7433949a19c1a382c4ce844d134138364cd8ba508a22e9a705c45b08aa2ed2704c0530b5a083a703cacb0ca62afa702c249048616642e94e03816a13fa700c63f0b2a19b22eec5dd14e11ebe40587ae9bff14b426584730a9517762e58a3a8bb717742ae85da9bfb14b424384c7098931f6111821b18f937ee296846307c2110a6fcc52f1bad37de2f986349beb1a8c350857a87af063c01143d187ae12cc1e845f586e2127c2d083948be717d42f984fe9be71f746f8c8290f8537be28784951bdb06746f5c7c51bd3206c39d4de78a12067429c8de58e72378e41487dc9bc30f6c1ff4ddf8a5e0e741f084610885377612b82929bb71a646ecc2570641375e1ce84469bab1a7c36f4dd38a2e146c5414dd18a5a11b428c85489b9f1a643614dcd85060c826e5c17b1b931d0c419872a9b8f1d2c3f1883a863b0614186431b863a13f418d4dc58b5217943144dc382de06340e04dc18b2a174a6dfc6070c1a15ea6dec52b030236c26ddc6090c1e15ea6dcc191037536de1948db5854e0bd26d9c2a705a136c619781a89b5f120426784969b5b1494281853a9b57141422e83fe815b02a405684fe9b53053415e4da783ae07b26d2c04301b5) (ReplayFast.packedGroup 6 0x83e0ec820e84a7076c129424f83b6093a128c1db04a109560ed825486f70db41bd437d86da0df21bfc36d06fd1266240849883d7075c0f544338a4e10ca24bc481092d124e24084928d9714a436541a78a56069a0d6c52b03591b2629486c8886f149c21b44318a4e10c221ac527086907be0eb81ee83d3075c0f446ff8fc61bfa37dc8130df51c3e409870e8fa3208c3e847a390461e8a3a8c8230ea11fa641187fe8f6f202c3db47ab90361eaa3f3c81b10311f3e41487ce8f6720a43d9478190521e0231cc8330c71138e41984e28f1f20cc3c747958f2a20223ecc7950ff51ea63ca87a887371f641cd47218fb21c82388c7d90e211f5641087d48def208437b47d79042201a38ec8210e3918e640686388ab71fb42ad47d58fce156a3e9c7ef0ab51f463f4855a89c71f5427147cf8fae138a256c7cf09591f363e984ac8f571f3425646ff8fa212b21cdc7ab0735001e37f80068df71bec0034f9f8d22062c7cf45398a4a14e2805c2d90c7e053c15e4f038992147478146cd8a521b326d8c52b1b613ed628f8fb49d3314c474c4f2d8a5a3cb2779c1e51de53d162988f449e9314b47a44811806e2042733c1db1ccd382e2d18e0a9bab14c46ea420b83be082a104c1df04110e361b8838c87270dc41c946478916191a0a8c48d02a1081e0ef8206840b077c102421783c2085a2a7c52d0a9d1536296854c8a9714b42a545498a5a1522254c4870951128e24384a2894f121c25343e986ea0fa21c7c371071d0e461b88390888714bc22145518a5a15421d2c373074909960f18264888b14bc22244418a5e1102223c52f088d112629784488dc714c437146db8a621b6a36fc5310dbd0afe0f282be8583079416042bd83ca0af215cc1e505710aee0f282ba837f14cc0df41b98a6606e26dcc5331b7106ee29981ba837b14cc0de46dd8a621b72370c5310dc1390e2658e429e1b19dc786476383c61d8a6e8c4cb1ba1370e2998dc2838314cc0e05009834e137c2195007873a11a41ea45378a4a05ec7928536a00b1cd46d6500387c2109239ac7350fc940067b6867e9fff00ec0464ffd8d6a108a7dac4870cca3ed274cc6791d313fee1658d309ff301bc1bb83ce8f8b196c3e24e438a5a1464236854a8f4b181472187a49fef14547784e9b8cb63a6a7fac1811e6d1f1624085150f8920b63e3882c9e6706040cf4e9d8b32175a3f0c6870a2a1aba3e2c6af02be1f123d6c5310d3e3a721dbc7ad076d14ee292853b0fc21f8c40e8fe281f3149479940f381e603e40114f7f8a2a3dfa7f9c3d1079e16542db85d49d37145474d4ff18a4a14ea7f7c68b1d2d3fb6777817c9fd701f42e587338e6605ea7f4c6870a2a195433f8817104f20a441386ae8cfb205c33e41a98a5606a27f3c50f02b63bc27f2c15b15e53a0e0a98f0486a73a0c1a94fe38b961a0a7f0c6970d2a15ea6f5c4eb09fa1b0a24ac48102b63bc46f584948f431e6c1aa47418f421d027efc50f02b605f47768ef09fbb06047e24f438a5a3d0a3bdc8130ef53f6e3958831906620c479cc6911e713b56284869106723b52766c691066e3b32784c533073a11a47844fb39f661f826ebc5331bad034e06980229fb314247a84dd78216375a7ebc481092912862508f03070a18627eac1590a1e19647514fd38a1e056c7514e858a563a127e8c5eb1ed13f3e2e58ae68e673ecc399474390661d0c7e24f938a263e4a7e6c1df05d53a6e0af8e9a9f971e2417c4703800e1f643814fc98a12060476bc52b1dad3f1e03c817a9f8b14ac19d81a88e731f74414873903413f0e0a980b903391f1e3f187c69f831cac3dcc8330f713efe27084d5033d3ef6164819e9f773c8c3cd4fb98902057c32c850f092d3c0e2438f028eb3121c3ac4fb786620d52765c5251d953ed61c284a08833121c28f866908313ece3f1881d0d053ec614b83589f5f1a0c116817a9f5b0bdc112817a9f57056c0cf4f178a563c5a7d4ce811f4f19fc7c4cf89104d3e9628a81591e763e8e77681769f431a447cfc3391e4314a47904f9d82b237a632a8f8c8e5f144c05e872f1bd206727b0c5151ec13dde7bb867e9eff12040ad8f7e9f3705940b180229f33195474b4f97830a3cea7cac51f0d853e4e05e819c9f230f8427f4f8f9b5a19647474ed18a4a141c3438ed09f1b05dc73bce770cfd3e2e0af850f0cb23a6a7c4c829102d1cfe39f87e310593e1e3458f858caa1aba7adc5310dce3d6a7c1c4e909d60c7a7c0c4811eff194c24b44a5890e19a42524f7d8a2a194c7704e8583523a141ab4f7b82a6067a7bcc0bd03413dde6f888169eeb1a2c7554f738cb219fa74bc5250a0e3a5a7b8c2f5061a1e1e3c3879190521e423c2c8330f093dbe3168f689edb3b2440a4f6b87321f2e41987cb09593da633b86790af53a1e1978e871d593d9e2708ebe9ecb192433f4f6386960c7a3cfc7a10f3d20e641c87bd90161ef27b0c15b1ebf194c7514f5d86ee02f46d5cdab09be06827adc6930db93d6603d817a9eaf19a428f86be9eab056c0bb4f378a560cec79b4f5386820d9a79cc5291e713d462928691066e3b427a7c32906a93d3619885291d9714247654f4b8a66064419f80ff03793d263758f429e8f14cc1a68db89e8b1b947a1c51b0a993d0624584fe9e7f16e42eb4f3d8d0e3afa79dc159033d3ce619b86ca9e6b)) (q (ReplayFast.packedGroup 6 0x3dd483947838f0636ca340c6551e5512660a4817282f3120424c87c10f9237c43e58709102e05e41d68680812f025c0d450ef809638fa6d7c07b0a6d12662408daf093245340bc872b0e121f2c40f90eea29b0eac1d987cb102a1a028a5c8371e71452626a8ff08b6f16dc2da84c4a28f076c0f651459b3235bc1638d389d9f3b3c29c51438b3e09b410551419e4a3fc289fc35d1a2544f61bc8fd69d7f1a1c32a8ebea27719fc89cce8d0a71444e2869112a26f027c127513589ae13547905133867a3762898c25704dd44be12f857a8f1b1e3441e47c79e4605da3c1c7c70f0544b619b8db4a257132c2a64d6b99a212446b551298cfe3db67b68f389e573e9c7c34ecd9e5620da3c3c2a7066e3b343c382f48ecb1d943b75127a24a2d1c7edcfdb1ea944968928817201144967578653202d448e0b080bb0e0532b60c28c978a2a0682632cc9718ca047465651218a123cca409c32f10260d5288fc507223b1954747ce8f1fe144368868af2a2373c8c0bd51198e0e181288bc33b1f9144460ac8176a21b2b84888910d13b53e860c08fa09d573dfc34386531d5544360e4897f038e29246f6910d15f93b3e76787da82db01e40be416b82da00340b550499d92412288ac10b1bbd444e32d8ea2a223276c8818af88307060c381510f95d2374457150759b924252763d0171d5e1d1224bc18102b6143c83a84970f821f2470887411d8e069a886c15b0dd6146c28781c7221e443475181850c923c6c521510f830244360ad850f1dde3d52885cf55206f37247ee4ded830237b47bf9015022240da884c159103143868708736a20f02241e95105808a0362881d0831b5939162f88e44a2033fdc6f2cde501f143fe0ad850f01f21f747488f32a1fb11746af50fb8c92429a87cd0590fb543de3c2872aa1eb017c7ff50f386ea13fa878c2fd049143be1d48680a1db0c9c1b250eb867a0d92874c5030a71371e6e386cca1cf0d1436f50e58ca639da871c3450c661b82870ce112129437e26181c08e8705740bb8ea30e56135c3a150dd8f161e243a58f67906e3d9a86dc5cf0ba215ea86cc2110485435e2cd8672a1ab1a7c18f50d39c3a0dea848c0e9212210d2092c0e90249434607481a6a1971f7c79187db0f0a05dc0bd815300de432a867ceaf0a1a1aba866cdad0fbe1f9c80450cb85da092415290c9841a0bda863c6550cfd357e03c85368f531ea43ab462f9abe1244666462b8c5e18ac2bd50c58b3a0e42861c181035143061d284c4a17f057c66f50bd8ce2196c0af8cdca1771bfc40e50b98f5620da084c3a3021237ea85bc6551b3142d62ca8dc1216715a433750b18e9a207a857cde51fe142b677a8ff0a15718f433750a9814e0362853c7e70cfd429634f86e288830e7422050a387b6138a1c7c047071d42861cc8ea4a13f0e4c2ce8424a13b0704083c105020e008a413c687104d426e2d28e3e9c030ba470082f0a133113c752509786ee0f4a84ac3352127062c0d4509189be069a847c39d08f542362f58618a117017c122508980f64052843c4bf0891421605e905ca1071f7c7918f54a10313e436143bd86f2142c1de8fd6a0ff011c1c8507d8c8a36a241cc43110721b2283dc83304951eee79187baa0f330443e55077898606ea83ad013092d41ce286815d0cb6125a838c0b9084d41be7b28f04a0db1f043e48ec90e821b24270819c9dd71a4c775506b80b6023a834c08f20cf00540b35065869e418e34f86dc90771a1c41d50618d821afc27f859b0bde186282fc0410076108a82ec5131d221ecc0ce84df07fd416e1308320a0b338447648f679ece3f121ddc4ad0f5e0eea82bc65902ba3e32411c4c71045415634385150ca63aac7bf50538bc215fc2e686050fd21fd2800c6870d913afe8008ebea0a306440e0504f807a023a826c01902cd412e2ca8dc1104315a433647bb8e8e1eec4104e779cee05ea41dc33b10763afa824c6910d953a0e3248e82887f17cc21f83e8a08f0e742215045872e10da821c3791be51f463e887f4a08301041c7503f814e038241dc83b0e9606b281bd0370f813ff678183811ff937b628a815b1bda3dfa81ec181034d37ce28186531b5a37cc249503b8a123fc40c090398fb640de70881a6a06b1f7429c43b78a160de41db8fd6a06705bc01150318d0e1b2a817c4fb089140b63d583ab1fad19d62d083908ce319d42b08670a057194c814c50d1d45409e24086530a1a19fc40a88170f9637c41d58492a04b038c6d3502382de0542810c4a91c460bc26f3c51302b63d541bc8de6a03f1c0c3e9501d875a1f2a80dc597072140663f38682a02f145476f501582b63dfc809cea102e940463b98298a01f1bdc392500d8bee0992804c6530cfd3ca60bd8f231e513cee34986dc9e531f7c29e4f199c223b863ed853c9d4f1a4c36d4ea587b610c273fc5090a71399677b8f0502ca0e42704c04b072137be1f084429bcf3a847eb4c7d8eaa1c640644833807a010425148298c92054c25348238a2e1522410c5272011128624384a09037141c75348198a4a3ca2409c5251e3120362958e7e9017143c7704809890237ba403c5251bcd1ffe2818ea48f8714ac3e147fb8a2a3cea0f6c59103d91fbe0ec8e648fdb088463e47e3844a38223bec1db0ef907c60eb81f0835714ac0d5453d8a4a14f2158c1dd0561) (ReplayFast.packedGroup 6 0x2cbc05e85131bc13f167e291a2a33304141b081c9038e0d6c17e9198a35303a41cc87ab234f13642195199a33229640bb872b1c22465c8d1d095034e468c0748988a3472c2c5a28b2f234318cc6ea519994b20cec04b9197830227a2082c2fd020a27a2713c67f1d0605da082c179098e3d2417e8b4305fa05e426385170a9a1ba41ae81051616343419b8b44820b0bf40bc84c71e92145c2a686e906ba04147134f33898e145c8ca863f1b52465a713cf3302a6128c78285a11c4e4662799c51502ee1cb47488f3314b1466628a86490cfe3e3440b81531d5e128c2d090ab063e05fc8cc8e8114b9466679b8b44820b05e426385170a9a0d747a482fd229a3cd40c89199234205c40de831b063e04140f1827b2156158c2d085a30b2a468a8d2c59b0cdd468e01184a3007a091a8d0c4c70a2e464e77b91931e09466626385172331467e6ae8d8d233e35ba322c2bb0c8a190c36e519f85e60c1c6a48d4f046a09ec64a8117196d467634f86dd0cee0af418f919b832207328ccce612329465e33785a1094546567828ef7029a464e0258166a32313a42758320a0df42540c58747012e1f9c0a9906ea31f0cd4686518d84ae09c28c4c1c32311462e17e8b3c9b8f0cec6e38fdca31345dc07951879f3e2c228c2c47d22fe11ea8c1c4c102e2110c1f38022a303111c22284c109f607028bfc4c90eb145f626483d4a2ef0d0c07f9077037a45dc25b84eb22f7010c02384a281e74534079507d864241f418d51798b26091a079c0f307af45340df81bd02e20f5a8bbd14d20ee03fc0b881bd0276063c0428022a2eb3da4370517381ea03ec0115171810a02040115143808a450a891cf0f1b5f1b743e9cf6f0dbd0ffe22f8dae87bb0ac43f182f6873713641ed83dd0f961f4c02a839a80eb116428385250a6e05dc01483ad00ea0ecc3e584d9090a0ffc1fe86010fa61c14891516b8b9a1f643ab5161838641da3a1c33f03220c7a1d1c191037905e617e83a302f21d0c59e5153896e13041e94e8d8cfe3a3407c43a385fa0e8c3a18b3687471d0c17e910313d103f61d180fd08852da600682bc8e872da47c78742a25b0d6c89f478d9e721e348965151850607023a1c74314392a1679c8a84a29b06340b781baa16f1ea41bd5023841a0be26cec18d204535c619f81bc999b05bc79a4bc78cfe3e243594b698e8605e482b8a1a965b095c13a47838a42184c3604743a2a21d0c1b0916a82bf3ee40af8782942b173403f8a0f8e221fe2506c7dd01f126ee0ac8509134b3e8c7cb4743a2a21d0a4c3c43d08f5234601d80da8e87056466f4179a2a20bf4468835b06c2071c4c381790e86269428d917102b24444395872d0f0a37c47dc8a85225a26ec53049a58ce244440ac872d1be23ee48b08a828e8707240c0874322e233848888fa50e561cb47088df1034e3ee44d28b6701d237543198bc693773c6c4dcc6491f191d0e670818106a244440ac8fa5012e1cb419d8df11f722f6c5b4851b1e361a64360859b0ce618fc18d8257221905e64c382fd22a223441ad8361038e28340bc87430d4e195433889b9165a28824dcc33b1b3905e64de89c50cb205742948ea302f2142c4dc8dd113751d0e67087430c92196450f8f1d13e11d0e2958a150a3633346b8815d0e863a8c0bc850b141e374450b4d718a36338451089f10d321b042cd86730c7e0c7c0bf8fc5214e1d1a670d14d22a64252666cf1b0d7e1a5415d8ccd144227c419d82a71ae133360ae874319c20cd44fc4a15945a1d0c50f4a0d930e0bf4468835b06c2071c8b88671216e270c50f852b0cb2057475181790a1628346e88a14965b0574814498785fa261c4f44b2584ae0c6a58ec4f90dbd261e17e88d106b60d840e38ccd14aa07244c38b2d0e8a3a440c087471e463d6458e8dd1164945c628d90d6a2df0c6c8b6c19305792cb60c08fdd212a069c59d8b0701d237543198b2c999b056c28782fd11a2071c0bb8ea30e561cb43298e111d22296417e915111a20d6c1b081c90302069c0ce8ccd13163f7428d90d7131933360898ccca1af3d6c34986770d7e435c360516b82b233028b4c645057940ce0b89032a2cf03fc0de51278a32449a8b2c15b22c7060404b515f88d6153a788c33d06cd331e3748f1091a3457c4688a1c980b1a4c35f48d1a2be0bf48a888d1180a05746634c058dd619c450e865902ba3014751902b0a16285472181791419457e8af88d0a2c3195466e515f82b245446605077868603fc0df4f11a0ee153425a84b71e21457685d8682a2b70d1c7ad507789d613a41a3907722b30d1c36e4f6b8a4e3daa7bbc6531eed154626584730aa1234617e88d113d13d7e2938399077523464688f5f22a2056c663512788e2153a592cb25220f02f428981a09ebf0bf459b48d1a2a20bf44688b369987042c0de48d18dd61ba41ae82fd224e23442868f5f02b627a2468c2fd22b214a42408b0d11a623444f5850f02b63d54661872b0e5a1c2419d87cb1be2207c52d83971fae1a0c0c88f3506ee0ea42e281bd096e05c40b78b21020a441c0115127a2b23ce441b87e70cfe194c89389eaa2b32d1c7b089ec9a2f0de468b4f779eee124a889c15d2225455e1f484fea2ab0a9c19a8d68a2a71d2c3c5515185fa05aa8a7c6551fdd453619a8db4a0e70d141b34f758d3a1b8a795c50d0cb6))) (q (q (ReplayFast.packedGroup 6 0x3a4481a4865a2721a0a3e8c51f0d263da433287d10d75218e1128d1e90bf12d41fe87051ed2005c105485d917222cc4dd885c81b302b48bd80d88fa312d48c98ef70b3a1c12392c43f09fd1c1600f80211ed10ff600780111ed1068e28b84c70a99066e0cd84d703450e6e2da867a8417059c0118371094504162838ff080ef1b7c37086791e1d01563e8837706e20ff4105810523161c140bc848f05fa086402a89b510c2218c42f894b108e21944f087db0fba1f7c26491b1070e1e143f38f231c4e278c33f868302f605dc27585010a3e117403b807113d6192c1cd82f705f2051c1938161229a06f40dd872500c61bdc04c80228fa30ff4082918b02f20bf43e8810f108e21944f087df0992294e3f38f23105319fc41481768fa30ff43e848d98a0a14e246bc34701e5233e26c87aa87fb015417e8989020a462c07c87df1e4605ec03d881902a61f74748820b0e0a05e417e8e8d0c920ff446788d7094e12dc46c43fd9d1a03e43ef8f2302f601ec40c81530fba1ecc7488a51099246c41fe8a5291af04148c580f90fbe3c8c0bd820b11ae04148c58e8d0c9205e440c8153160a12dc78284eb1e0e082c07c87df1e4605ec02a8b2b06ba06f464f8b33808e236a595cca3008e036c67f80a7022e32c2582c2fd02f204148c5820b01f21f7c791817b00f6233c74686491032054c3ee8e9111b23c14275913f0375236e05380da91b33cd42648b211606061464b88d7823a33e2467c0f90fbe142428f8e27096a12dc2648f3516063d448ad8b2291831f743d98e910a1236aa2d5c0ab01b50ff605e85090c92129c1bb8daa84170d6c082918b02f20bf410c820b0fa2043c42385ab10c6217c43289e10fb61f743ef84c923621e143f38f231c4e278c33f817702f6140428f8f8308ba19240a989eb054a129c32582f706ee1a0c1cdc7b30a4a16042d6839b0b9a0ff43f986010fa9211e22f807b1e511f4617e80551295082e1b0835b020a462c0bc82fd04323a3407c881900aa16ac32487df02a6073418281910fce3c8c460868302f61714037820b108e233c4c6869f1baa467483183210bee370c25a8f690512129c2d28246841704148c580f90fbe3c8c7ac85ab06b605e417e820b05fa2c7a3acc7d10b99082e3ef87e70d06171433f86491e4605ec037817702a61f6c3c284c91c4e129c7c19191070e0e1415282f7041a091c12b820a8b570154082918b02f20bf42d589dd130a21942848e8d10321f743ef864902a63a443d98f231eb22c0c2648759094e3d7458245ab80aa04148c5817905fa16ac43287db0fba1f7c7648e910fce3c8c79c867f13da26343248509030a3d645918f031ef22caa432c0f91fe214f44a5850508be278c8d889e08b570bf41ad83610c8a01548cf898880ab1c1417e8055038629621eec0490951015638282fd14b20154082918b02f20bf41a3914d20ee12dc2618f5b10ca12142d583dc91ab012402684a290cb01541a384eb22cd16ae0089176890b1594007857702ce19bc78243dda29a03cc0b3837110ca12a405dc6491d190156082918b0e0a0bf410c80bb090a01540bd8f230fbe03e41ee448582ee206479183dd8b5626d202ac10f119e26d42d587e70d061e2402a84d1090a3d441ee45ab838620dc79c8f4b13b9015601485250fce1eac33f85ab00aa0eb42c08a14919f00a429285091d1a03e40aa8f510fb61f7c3c287e70d0616041ee87ab0b5601541d68a1487bb46ac1a88483119e0a843b8877b0dfa0f72467cc0b06c230e205dc10523161c14292817905fa086452e88db11ae27b40e185091d1a206407c81550c92054c0ab87dd0fbe1ecc3f38f230d0605ec05d87ab183e0d748c440bb80de171446a88d9021e0e5c02a83ad164601fc26491b1200e1c2c25383d516562ccc37b8377089602ec6f04705820a462c17e9199020a462c4678507234614940bc848f05fa3fc43ed87df1c221e147919095235605dc0bd91b3064e3b9471384e90dbe468c0bc848f020a462c29288cf0a0e3fc43ef8f2302f61f6c7088785235605dc8d9832705fa425477287051c4d3b9625a86dd1a5b1a7c585470582f2123c082918b0a4a233c2838ff10fbe3c8c0bd87db1c221e148d5817723660c9c0a987e70d06171433f864b0ca219248d1835109d21b7425a86770cf2129c1b8870503be1694772470580de00a484a8219048e083417b814705621dfc3bb87050e9e1db40b081ef030234b40d381170531233e17e8b43020a462c17e88cf233143e619d8c05a26a43e47f848cfa34604148c58179119e14147f88c050fbd46ce01481a9035a13740c08189030e01443d5816106de403a602c51f0fce19fc3248c04919f05e48d182fd164e147c46588cf0d261b0435f860d0c0e197c7b4857b0c621b6a713c7e71e46389a8d8c4c91e061d648d7c649235b054c7c651ab83b2077417b51a3820a462c17e835d23462d0c2838ff10fb638443c29095161627a40c081a701ca46b417b820d23560a328d6cb0b054a0c6c8d5c25715a9468e3739199968a445c4f451978b8e01d27e2c4d90861041608281c705fa296417e91971f8923060f281e3063623027e2c2fd02f204141b081c90a2e131c8cc815309460ddc411835b1f8a26243a38f230e8a1ecc8d18f59163d46a63a487bd0e8e14ac8d451a3889637442338b2713d2) (ReplayFast.packedGroup 6 0x105c4c34035858606ac6198bf1006a2aec14d83511f9d2af62f282529577043c14e41eb8b0a16a48b581ea956f16a42e64aa182460a7201ac1d70ee21db43a98e2103da07a40f58003005600d42be85550b0a163c2c58aa104d6094c6168c01185e106c24f90ee95432a8462b4ab18a6214b43764aa780ae20ea518c5310a6628c419d8aa895432fb46018c5b18aa127c1c94a9f80ae083a41ec5b30a5e14c42f58634907716bc10747398bca3ca2291c60b0af506ae0d58c22894b015c2d6820e835706ac1338bf087ef16bc6a541ab83562fc219cc1810a1206720d5cc33182a07cc55b81ab06720fdc87c84a487ef14bc2988abd12e204dc06a812907ee2ad2252c52f0a6628dc4ad813701aa04a451a83f7889e2fea19cc1ab156e09b460a81f303fe07f429185310a5a14cc27284b1159228e44b6813701aa04a455889cb17fa2f945fd83f307da0fdc0c08bf91c7e0cec0d487451d221f3c0ce868702a6129456341ab956e07cc39c883b03162a7c19c81ab0e9a20f479c4a9f83160cd4298852d159214bc68f8abc907707cc29784f109de14c429684e5096220ec5648abd1552115c191832105b60b741938f0518562b0a41dc26d03e613c4277852d09ca2a7c551832305ba1b0c41d8ac6953f09b40f9833b0a5e2aec54f845715422a9c28386871d9d2a862978a9f08ae13bc27286c30cd22a842818d1f09c23b3a55dc52f09e213bc27284b106460b6c16e86c31e0a3b4455d8ac108ae30ae8748ed303591ce613681f309e213bc298852d0a66139451f8a390e7228c4191832105ba0c9c3618f6e8e7314cc0f9852d147214bc51b84570e712ade6158c1503e613c427785331ad604cc624811b1f9e44cc7bc8ab70e7326c4299852d1472061428487390a712ade29785310a5a03a455e8ab71daa27227e7cc150a5a14cc0e84f798a5e14cc51880e9153d3dbe7688a3c989309b42968533189207426b5cc1518563d741a8809f04da312408b8bed0bc638cc1294c4986a2027c6b585e318913d762968533039d3d6e3ec87609e97016c0864f29813e35ae6b582989e3300c40f442fb8676437417d40c180660dec70e80c09dcb00ac6d34e178b1636ac70b86049c1b16a47064d87813a361a706c58522d636ae0188da69b17388c1c88041049536261e08e229b0f179414e8d6b8eca094a6a6c0570b5a352e14e8e2b041d351e2a985570c0934ee04e825298f30d0c63c4d1f81d2115c78c81aa98ff0e64229843298f3070c8b34c778c7e0af25dac5691b81236e01d812711b52e9e5d38ba508a62ed25d3c44f08b22e9a61cc5eb0c292cae097847e9167017468f4393878a165c0208392824b114409246038afe180a3e9c0410b2e0f141c847d18be2167c1348618860f099c02280e084171b9c10586bd0fa61f4434986c10a3e32c2105c20b0a421f4c3e885710ac61864105851f0fa61f4401084eb060e3d6c33b88b31bb60b02459c021002205a41b88c971ad62492105c7d30fa20044010801d002e3d6c25a86930dce22cc7ab820a91671a4c37386bf0c921f4c64b87d08fa722f40f181df001e006c3e981e303be0784373836704de04a414647d3916609c23e8c6e716561f4c3e8866718711f463738f5b0cee19e459586bd1b761f422d0c59d0b421af2431c8630452088c1168c7690c7218c115821f18fd218e4318c7896571a4c373851f1eae2caa694cfcf1525347e01e809299b30bc40a682c08fa73d6c37386930fa532c63248c9791123f4c492490f801600640b44725801200540b443078dce1c9418386931eae1f42458c01d002203823e8c351221a0d9a382c59f040d1ae610f82231a510c1e7ad86770cf21b9c34983070d821c941fe85f71a920bcc6c645f783c2085c00b8dba87fb0bf41b243078e4a0a947ad86e70d261b7c65883fd03fe3dbc39283fd0dce0c1c1718364860f1c941fe81f31eb619e400b821703fe148428f81fd1c7e0a947c186e70d7a09a472a836505c2239c3e885f70d720c1c64b46b99a8e356466c8d870446124445145f79b160c1c6a643fd8a3e1c9415286e70d261b7c7ad85f70bd61ae430783fd0e0a22c22fbc7251eb61b9c34986df0d7a199c2fb862d07f917de39286e70d7a199c32482a51962148428d851f0a023d6c25a86930dbe38fc1b3836504e209dc0bc85f701563da406d8133026e3fcc487892d1222116448c490f992244ec454807d121d32c628f81df03c632c435c82709963077c00f800f116305a4177485d82f20d923e8cd89060e352a392ccb10dce1a4c36f90d70d8217ac39281e31eb61b9c3e847259eb61b9c34986df0d8217ac86b87d10e4a3d6c37386930dbe1b042f584b521ae278c1fe801b03be217445888b38c2622ca42ec2a506361b9c34986c110ba184c37390d71eb612d434986df0d8217ac4f183fd054a0c6c42e81df00361c94459c0db04dd217615388b28e4b0a9418d8f5b0dce1a4c36f86c10bd612d486b89e30e0a12e4298885d0c260d9c0e187d103c2006c0cb87250519217637386930dbe1b042f590d71eb60d9c0e487d110ba22c267fc4630a9132c628f86e71871325e1798d3a98730d94605c17906012cae7ad84b50dce1a4c36f90d70d82278c7e84b0580aa0c023e8c4b50d26147c3e889e38a3e19947068ef690bf1cb4748819a8fa31f4400e885e9173)) (q (ReplayFast.packedGroup 6 0x308619d8c20a3bb016c04651db84da186a8ecc55f0ade19b28ded1d1237912c625884fea3af18fc89f51d58b36167425451d3896a1b8a8e8c5610ade18521eac3a107a9473e22788d8a39b3c9c83b51cb84ae41f21f6c3ed09c5472605580dca38f040c0a051c584ba0c828e1c5ff04e947060f38270a37f168c10451bd8b3619b22adc2f505f20ac42d8855a9ecf1d1c7b351bb8fce1e2433f82f52373192415282eca0eb41d47e351b78d261b028dac257051d468e1a08dd4a117422c125519f83fa09da8cec3e703e6422e845808ea3330bf41b1518b8682418a8c4c34506c945de1a08364a2d7113c5c75167820206f2847c3d3211e0f428adc4b520c503de1ce80f6a283347c10e513f8b4619ba7bac59b18723dd430a4e038a621a7c7018320a0433c142649020a27b077c174513988b2266a89ac08903f2090a877c17b0d0601bc2e28248a1b31b0c250c4c90941435e0fd82f0a0ef14147f8506fa28205da7c2c3551e2e1e642708eaf1f09411e26584671d6140d677186e29aef35dc6834eb786663adc7f9ce111d923fca803c32f1cee19fc40a881f1c221e7c0d6811706ad3a160c5832b1d093fce1998fd18d9613840d44fcf8656372c8494d779aee151c6be4f3b8dca3cea7c4cf890d552c6658c86550ca62c4a58ccb190cb22e527dac373091213127bcca0b0b962732065c0cb01a2008a7b7c4911b313db61ea83cf0b2e38fa7aec05b007602427a5c6f50f593d0e41a8791061921ee240850b0f9d21de43b887b0045156e380855a9e1b0bc4174863f05813bae1a483a29da73d0c25a8eea9d9f040c23490469d671a4c36e8daf096a278a74fc67705793a6e3298e9e9caf132c233854a9c5714441bc8f769ad706fc0de84b709d6152a223c1030c66111a6a6c5291d921f2c26d86ca9a9711ac2a584b3096e110c27d81b89a7f142c89e41eb845207aa695c2231a99206e0c58eb28cb7196c40d43e785fa0f9a10ac1e10429348e1138ee48c73120c31c4d1f8b66395267fc51919fd0c1e02e849883db02ac18341d783ae07b256fc4c715bd331e0e38cc6991313247da432d8d220cb43654c838d323d5a62ec2b51e19316e1528311049a09d262cc4871cad10fe2298399086102ce27f80b3087d30a661482f098af3a6c27087c498ab064429986990a4213fa629c6eb034531261a2820a91a70cf41b148c59892231432988d29893196432a8926904f209c41a4c47898e145c77b4c4386ea0dcc2358103088530f61b883750a3211c420f4c3b86e20dcc2b58563099611cc1e683cf01161752431c0e50fdb01bc09d421d90c608743f68d23044e320a189c31309fd245e34c86c092171a6427f49099212113c22c890a9213245c2298908843b218c6448d2b043a34fa1f3c1f3049503de07b83e708852b7e28b84a28d67095c0ff826e8d5b1ab426a86b295bb2b7c79b8adc986f0cd47e44c35866a41ba619cf6d0d0530be3c282f6985b0bc42cd8c2985d218fc3364c27867a1d8a612c2d7063d0e56023859d0729308e04090d898430cd44ca4c1d85b60c7a60bc287049130260f281e30645301e02b8d4a8fc707643f14c0380be0232382c0450e092ff62cc8beb808a081a558c5e504a128c631b82b093631c3c3b3483d8b3208fc01f820689e308e45fe44e58e221d520a8c71d01dd00d66198151006a13940ff8beb045a13c41108c2689e300d410c8c0d188d1396611822717d512f616b8f0482a330cc62881510d4e2ac20a8c03504322fb461e815117fa300c4d884ef09ca12f41ae836109e21b0c41e8c0689e32fb427784f12266307460b44bd97da30f44d884ef09e244cc27286bf183a30841ad8c5282a328c46018035188e088c61e8035043213c425e8c23184e077c0fe82d505c2017c0a882171812096410a4c198b7e085a604c05f042e02342df821501ea0a4a601c03517da30f40f38c0906c230924d8cc3d006a08641718c331362308c5fe8c0298130864603821b045230245fe8c18984b0864612821b045230a45fe8c58907b09a441e828e98570f240484c1d8a6214cc60e8b750676299a60ec5310a660cdc19a8a90842b15ac10a8022982b017c02d8290981b16e42ea4c038452311a600c6f30d7d2ffe3a78e211ccd1be62c486f897fb16e45fdc05f042d2fd62f1825297d30b5418f4be78bc218124d8cc231866086c61343f7a1f226c201aca31006a02e45f683f704de07cc27784f122662fec6214a3197da31441af8c1487ef28c45f68351006a310c13f827905022f9c1af8c0d17ea302460e811300ae0fda5f3cc3b18ba2ffc6148aa71c56392a518cbe70a6214cc5188be9066a28c65f684ef09e244cc5f38a3097f714c42998a31066a2fa619b8a3e97cf0c9c12c8bed03e60bf41b18be917ce308a5f8c3eb08e92fa6297853304f6090c0968f4a97cf0b0c01a8f190ea21dbc3aa871900622fb417e836303e602e413b835117e209f45f3824b17d2392c61b809b0a5e14b42998bfb01860fac0e6808b027230d45d3842d17912fee296853317ef043c0e64be985362fda5f3c2c31e321d443b787550e221c64018823917d22fdc5f38bf9823a0a625f4c52d0a66073404d80b90a5e14b4087813f0532030c5f483eb00a201fc1d3847497e3091441e829497db3d7460a4be58e3202fa560c05310752aee04f82528357) (ReplayFast.packedGroup 6 0x3416149806580ca085a5a5c59d0b363bda503cfd103521cac3e08747205a05d24fec04302d11efe3df874d034d07be1c38b9f070e27f40c081ef140e3cb42638b4a940f27f40c08387140e2d2e7be8b92940f0e1c4fe81ef0c3e11cc5be8ae11fd62aac239844b170e499458b81f3140e19ac5a591e704ed2d2e2398517026a48fc17291f2940f145c2638e63188e39940a983770b3a05dc13b872d01724172502cfa31fed27f61c38a0283df07bc1c38b9893f707cc8c647eda2fe0b9478141ef83de060407c87db1c22069c3ee8e910a123bfc3f6486b88ca37ba3f6c0e501f21f7c79187ed02f507be1c38a0513f604143ef8f230fce1f6c70883870a6a21ac0f7852b02ee05ec0a9911f201219fc87c89ff0c9246cc503851d1e0a0c9c34f84b5246127ee1c3927f13dd21b6065826e83df07bc37a8d0a83df3bf40f742b1a2062e4a0f7c9fd13f621b408287df1e4605ec0c087db1c22069c028881902ae05541d3810f0dea0bfc18281050fbe1f9c181821900fe1c2c38687770ea219fc3258651056207bc68282d519e527f64fd81050fb638441c389fd212a2d2a4fec105070e1bd460f8b510fba3a440c0852b0d163fe465649fb90da0e1c4fd90cd13fd27ee1c385071fe21f7c264927f13de43e47138a070f422b82436c3871dfa21b44fd81050fb61f743ef87b30fce3c8c4fe9103170623c447a91971d1927f68818b7893f727f44ff904313f53bf616182fe90db123c1c3928110da04143ef8f230fba3a443ed8e110302141c0bd81a700de3bf2940c38716f921b628389fd10da21ac22c8ff10fb61f743ef913b0f661f9c7919196a4ff062c19a8ed69bcb3794656527b96ae114c5ae4d819a523602935c38b0841372e6e581a688df11bc1c08420a4c3021409d4ed78a0e3b5a927c50720dd2d2684a8b48a32f1a0c3258651232d45268a486caa13f427c21043879d160e1a813c5b71b812ce6238861e870f0e1c51447a18696495a1c3ce8b16720e1c161832f060a142c3d0486782fe3d8a1c3c387020a1f6c70887df16720b0c74390cd10cd0e1e743838713e5401e33583890951191e331864690cf3c8c0bd81770a56219c19791b29ff31f6c3ee8eaf24d51eee1a58b24870f0e1c74587bb0a56390c505924f14391eee745861f08e2390c1f587ba870f4984745852b070e2844286865321ca401c81389511ff22822930ce8b070e14442958a1d0ca6401c715895514163fe626584731ff148e68bd80da870f145c263832f1c4e1e82027c387106645ec46a804ea14311348504b39a45e498493d8b47167243e459f4b39a45e49841a8927b24722ce45a38ff30e563d544f55261a4c249fa7c0c50d1f0149fe93d922f1d1627b293ecba50b962aca93dd22f24f63a1c74589dca4f70cbc1a58d0ca4f3118c2a5527788e6187a242c01f090949d61c48c46a4e70f8c13185fca4e30bd43c58ef50e9636c426b8ff0a4df1a1474b526d8f2a1d5a7c2c32f1f091eee2258a1314162554231807b0f7628627c2cf8509ae3c5a935c51109c60fc43584e69894639a4782526987e2068239fc73f0341425e1cb9096a4cf095c139526583023e92931c4c31e953bbe7778176a4c30ccc3438eb8a4af095c8c8450b865e1d6a249c379092510ce1ed84328927142c2494cb3903e1e7c1aa4ca5a4ae13fa645cca519160444659525f84ce47221c6c59d0719497633386610af5496e19590a786aa429c3cd52598dfa1c5a85dc4cb08ce15221c8ce2321760e4292bc69f1c060c8492ac5fb07d1494e2288de0a4a30ccc818443388a210ca927d02721c949362638e62a497132c1ce8467079d49260f98302a48f07fc1385245821a0a32921c3ad0f5542ee2ce82709ff312047fc867f072e42ea920c07b1ced48fe263917b24011b067f086c09ff319fc40b881d1be239d42498ff902f548f638a870ca4771e6c1ab47bb81d20e643dd817aa41b0ccc9064c6198c2318c2a38c5e81fb11ac07e52398dde068a91bc5930ba51de61ed887a8eb71f9c79187890d0619fc0bb817b05ea0be431b81470eb5170e3f180530b851d6e15887790fc510a63ad8429056148d633386611dc548ce1938b24a4631bd436e522f865e48b41aa46658cca183c361522d8f2e1e6c3c287e71e460bd433f82c902ed48ae126826e8d831b0435f865f1b7548a67cf8b9c89570f6c3dc84e309563a922bbc5650aee19ba859c55d2165489e6988d65058a334a912c5630aea19ba911c5c1042d47862ae91e0a44315ac2ba867b1f69487e2b1856b0ba548762db85d28adb15942b681e103be174c122521b84f2091290cc17906d1485e76486cca137013484d52158b420e32909c2e124230124104520fa1ba0cec17a520d8cfe20547e8ce111d923f42905c3c90bb548260f982f099b3336417542bf829a0afa903d08b0106092a902ce23188d480e31d866f0aba19ea900c4c71cc619d456f51ff878220cc1c843a1874231628fec1df03c609ba86dc24b21b647ca8fdc33506762dba858c67f216242528fcc1f304dd47de37391b6a3eb19a481051f38496090c2dc8dc0a2b71ba41a0915b0a9947c61b4836306821bb28f7c1f304ed406e1df901aa3db053416b82bca3d7053418f51e98b3e08228f3c26f23cb17c430a51e38b26174c8f0c5670c2946968e891a4a3bf18f4352855f2155)))) (q (q (q (ReplayFast.packedGroup 6 0x13040dc432d8fb63b2419687df06621d6a770c4571ff23b8281ac3b306f53f3e3cf8f4e9d0b0cac0c58fcf03523a1470881231dc13fe63dc8e112121302e60582fe9da71b947694d4b838a352a7aec1271eb9036624380d89fe711548d44fbd82de460a760cdb11d813e4684386e08f7f0f8c2fe443581d21efc21a4f418c663c561a590a49df31a1c78a4aad84ea47a4137496b92d601ec5564e6586ea0dc4213448d8d0e1ac2245c48d09160af25bdc63316f502de13080b6981f1cac7918e110fbe303a6f1d21516f9307e17e90d6981f3fc426b81a8971b11a47fc40f788d203da5c2c48921e52e0e90b87da97031d4c6d54b7f83ca44f25bdc10308ca11161f0844496f3184c3614b778846109424f9080969f1a2c5a6c507020a378c3584b49891a122c160452f8a5e3e42503c38b094523e604a85db043923ae3d187f490c701bc1f348098d061f262e290ca8e9b192c3f844618c660f8423084408e930d2c6d7460d88ae141429c87db1c224342303c57b1bea3d02285c509215e0ce2158c5b70ba907be728905b00450206158808108e2187c0f791270dca14846ff8ff30302142c3a68b930a1e056c3a48ba0856318341588ff30302142c946860717222e74287815b0e930cec240852b140d181e15881ef010214847f986070d323a343248c008c1b0ac47f9850b0c1a2e6488487c88c1b0ac428581ef0f8248a4303c2b110123fca158cff30a16183415887491faa43fc58a42b18c1a3fcc0f780810a42142c1588b9122ca0cd47e98b4f0c9231743038dce8563142c7f982b10c1b3fcc285860d1732442458b460d83de142c7f980810a4219a44318c5d1b9e2e647e48607864e1834303869311fe240c6df8f690c621b8a431c50b1732142c9478ff28e932e448848b12810b003c00f8166810302047f9850b010a1d244318b8b22162e0a431c50b1fe607bc040851b1bfe02143a4874d1bce2e4a3a6cb7f22162de23a4c50b170e1d2404084c71fe607bc28d8dff0e9a218c3348c471b9e167473248638a16187c2358b8f0a1607bc2638ff30a36144c1cc81810a562c5c0ac81771f1a1cac39686490f963a448ca8fbd181d1d36042850b24851d2604084c71fe602140f7851b1bfe142c5bf813d9c4e3d9a042c1ef0a3637fc0c0850b0a561a4c3728f451e76068c2a78c1f096a0c9c23586db035218843a287470e921d346f88f230f7a02145bb8b8107321f32042cb4d21422e340ad8d3e81033fcc2859291027a02040428863170a379c5c848639fe6142c07c87df1e463d5488b8b96810b3fcc948813d0102142c5bd40818302142c0f7886311f623e45c28b9d1f3e2d3c3e08b1502b205dc04b8b49064e02040428e511bb62b82431c50b22121f240f787c11013142c5d08ed516a11f2688b8b1a8f831bcc641413d9fe6060428588eb027a40d45c28b9102b60de469f88090f821f2405c8e110e12069c4318174827b142c09e8b988c57060419a8096827b142c8848b172526060407c87db1c22069c07287df1e461f747488fc9064e07bc28f86930a1619a43618c5d027a05d419c806f1df104f63348f230a3e0e9c34981531e0a12a48ea817b096a0dc483f806f11fe1b8c09e862b08e94a4e285928f9f92473619a8b5091d74a447f9850b11d62dee8e68b8516f62e44045815b16923d528e6cff3206b142c1584b4d9eaa2de2475c50b03de23ac5c28b7b011640d458a8159169940d6045841902a62d360bb8b498a260604395872d1c223a440d3819d01ca3be2475cb490a1607bc949910916ee2c447e4851f0d2619a46e788eb02a64732475cc5d11d623b41938f0523aa12d481a4b498a162d245a68b851722144c0ad9294969b03e47e487dd1d2244840ad833516992d26285928f03de2d245c28b7b162a144c20c8153252b203419a8b4e9693142c0f780f90fb638445a49293899203e43ef851f1c4d48a69148b4ea5233fcc285928d1732142429d8aaa90f70fbc43d528f82b244240bb8b85169e1cb42898e911f2d4a367f9850b251a0ac45cc528d9fe6142c0f78b9916fa2064884815308322c5a942c7ab0fbd49c678284a90992388a921cba11f3e2d42918c38b095148562298b8e9c7f167471f4ff38a16280a75cceb924620d5274cc0d520fd345e74c92371b821aea285ce8b0a15219e06a813a8a17142c9428a2b0a560ccc7f99243102a1cac26e84e1251a1a0a3e1c6590f85142e0f792850a160e9c51186e50346449c90a8a1d1a2e284a285d28f0d260cbc1829271054a219c285528f865e27d47e790930e8e38443f387db0a7a0ed4341528d82f61b2c1d690b8a133188484c528b8f2a1d82856c4a30cea3c1284cc3990a7a1f6c3dc90988f3b42b43ce52438a563fcc1998f21102a1cac0d484db0d0605ec9218746a29345241aa52899b7e1b0a943c07d1f9d4a16745928303de146c6ff8a0aa5073a2c4098a22900f054c403528184ae0a320d6c32f03593dee7bd8f04a2931e5c3ce8ec91dea4522918c7991d223efa917c669249947d61a58f3b9e8a12d479d51e78c9249328d9c153012d465e0c08159012d433e0fe826ea0bb0884560504385fe341a816c6f31a253fe61ce84469b6307940f1831a8a1736c43a3922f0a153e563348f949fa3147c8fa4eff89be36c277ec68b219d398e08287dd1d2244826f7c6f11a25) (ReplayFast.packedGroup 6 0x1a1c29488bf117a3a443d98df11efe2bcc93b80df12fe02f49298bef195a0ddc3e78adb15be05fc6b88165020d25764ed895d1492291c5258980948f291c525c6e915fd291e721810f01be291c0d18ca3017a37b45744a4789963d2457e49818aa225fa4aecadd09963d244c0895d149649dc7b08a469303060479b84cb1e92260482c92770e563d5457a4add8d8e132c7a48e43021e037c52481811f3e2b747fa8aed017a0cec19e8ca0a66f12dc8b052e783024b9c7c9533583960d4488650a383c2077c1224e3d9c7a428a999c39915dd202e0c0880aa663003c0429200a65f165c1df85d6a65b0f2423f42df8c7e0b7a75ecebd05254cae4be807b1919397e34a8e4d1cbd41a601e9068a65319640af53279aca3bcc66947cd87321f32992cfe71ddb3bb47aa5035805a40d235dc6690d753ed600b802102e63ed2991cd45045234f2989d313262e2bca990ce91220d1d2e3a59094832f0074010819717090b06334851f083212a493890c505820bba1dec07d02b60ef298fc35b04154c760728b1ca637071c524515f8392457a76ec3291db94c663248fd289bb0e6426e5317a60e276a98ac17906b6068a989ca49069e2bfa988c41320351036023840ca61f165c83f4f5b813e10b495282549c2716b42e68f5b1c2539763eb8628806f00dc72e530d80ba0232518c14714614c2e02090c48d8b38dc3f14637828e18dc16486c4a45b48b43ad47c786aa18e63e3879a8557193c1558638a613386425347a98b220df43d481d687bb01341ee5307865e459221bc39908aa10da982cfbf0d95473619791cc922f148430989169faf056c7eb5303839e0202980c1c325c12e0e5c180f8a5ff1bec38f80eca5fb14540c284e321e54b8e07f80f322f620cc09d40b39e8e0d3434f84c3016606f294bc1c306c5447628a911c9f7705647dd819b0e763a44791879902fa048c1ac4fbb8242047c1ac8fbb02f93e4640b881d103e3a4473a879f1f210ee61bb83b89f2305640cd92e302f9217e42f817c963b18cc391cb1d1f21049605e92970e46049297dc165009d4be632f86991b520c7a97bc181220d4bd601d808f25e7004c06d52f18a1e056c0ce52ef8dd6153a976c1c71e91494e28980bd24a54bae28f84fea5d30c6c190819318ed4abe0728633255d4b9e94b8736a5cb18cc36f45fd8bfa4972971c11d06b14b8607f8eeaa4773c8c91d52df8bfe17f26c2c6711b09479e2098b328563166415845a38b46479a81ac58320694b760c8869f069a0c82951c5af0bca4a8a3f7ce371c42384c2ab87eea5b706040748dcaa5b3164c30a52d7869e042c37184f909fa112426081c0a5ab1b947594e9b8a1a3a6a69fc07d1a7d4b4e70c8ef68d2f19a428f86eb1046311c35e86bf0b3a104434b861883f3092c12481f9042207ba968cf23222111f623d8f0308f94b3e0a9924ca59b02a406d52cb83ca078c19252c9870e2922963c38712c54b1632a86591505326e64d811118d94b0e70e80c6887317cc21c83e889bb44440ac872b0e5a1f2c74884dd09a2067a3e6c4811fce1d043e64f81898e389a416c653202e20b47c042c1801a0b02960c1811e413fee7fd8cd2a57f35ec1648cd2858f34c41638d649ff73fec6bd52bd8682082a95dc0231ca2471295cc58b1b5535c60e38d70a56f0cf41fe52798a3249e267cc36119f148ae0c28cad061e02e491552b582b244027a1c691066e0a9c7a18f38863b1a2c18e52b183224ac2959c6490fc14ac61a48ddaa55f118c22240b381661b8a956c15925570cc475c52a99f9e207a94dc5070f3a3d3a86fd0df0dc5416e28b88332401236622788d920b61f6a798c1bb1e6207028eac33d04c926668ea84a91e0a106c264907e92d725ac03e807913312aee2f18aba9adb0fcc1d8837a9a6f176c2ca900b05b218fc2ea85b7099219ca697c4b719ed30362cc8c0c99ef01ac10b806909890b2e19e8b2483e30b2c0f84ced878a4a6a668c269107933266768cf9043633da162c2c5199234dc1648d2e858b0b1466882c719b90b1616582c51ad94a9e1e5809489cb00b4272807ea54b03bc39087688ec31d843b592a3841e001412952a189fa07028c0c34f0c66042c8c0529f8666203294ec1c50aa14a6e2cb85d8a53311cc265854899870d0c6615013868e082a69fd0131a7d4a5e708818121a106e623581b8a52b34e466f82c51add4a4e64a83b31b1d0b7e16f8da8a5230ed44cd528f809244c2946ce3504dd052e0a581969423140c2828509142140e62848181207214e2272c4e503ad490e289851517790ce628488b9067148a68f08e5507a547a60e28dfe9d273a4c9265151869a06448318dd509864542102d1e904ea0812104c5990411485e54b85cb163d485631f82baa423144405e88b91959479e1739210a3530144013811100fd460e7cd924c994b0d340c8869f0a6232926e6c0b321bd30960c8869f1b9a3c2a60ecc1d184a0912027c4c9009d44f62fc8264a217194c90650ff8a2a3a447578ff721ae3b7a879c737104a3fdc80b90d782a6479a857c6e90345349617191be99e308a46d54cef9a4a34cc1118d20997b33c465e849119dd428e2e090c0a1431a4c28d86e50d7d42460ac880ca103141422e8538a0b7149c28290a28d77147c34986ba9a97052c0b34b05960a0bfa0dcc1011a96071427384eb0886)) (q (ReplayFast.packedGroup 6 0xd247984873a68e24749a688731252246c8e787df1e463d544474873a69a24740088021003a005c477908310e621dc8e787df0fce3dcc19650839e9a23be477886f11ee420c8e7534d86ea122462a934b924a24f47b08888a69324a44a18f61111d4cce999890ca68f4d1c29a8aeca68f0dd42448c5512321a7c5c2851f123a473c3ef8f23124a3d544444c3d857a4a5230bc3410dd20d92210cc3d0c2e10829a2c1c90aa1242e29683750912146c48549138a4e12047aa872b1d921f2c762839911ba244c28d8fe69dd707547755343857a0c7a9a0c4eb22654cfe0ad8868a67b0d2c34f853106ea122492b84fe88430dc41ba84710a321082989c0d50c262cb27d5c4b719cd318603d8c609f430a9417b4d71832235c2622c32706a9125624a8888930314247d54495892a3e8461b889b1302404c7ec8940930324747d08185127a1a2c6228981123131161b891cf188a1f724c0cfef1302147499a498181f226043ee4fa1925a222424a83050022008499e893d1af21bac989892502d225040ad8fa111360d0c19b8ce2a67b22241b89125124a2b7c623933b82a619247ef53138a3614b466393128c2f035430b49818a2a0dc41ba8e911d5e06844c086b0988b3abc7488509030a1a2c65688d90d620fec6224ce78a3e0dc40088ce6a67324a43298942a66b2494329893ca667194c489531789d21b8a456c011002e023410e88aca5ef115c42c506183e6091a24ad0611112249497b8495125a0dc456f8c4702a619247ef893c892b125400884c906e2147c673c4a30042339a97ec7991e9d4bde4818a4711113b661948ed89fbf14547fb8741105e3b7a673cce71ded12564448903092a291c4964d7986e200440108adf188e339e3348166892b487c4888889030a00440108d79124a05a4287815b25fa12547ef92f712320ec41d9885908e2339a6bcc3710022008456f8c4702ce0b946ba8d79075e35da65dc0e919754c4e3498196a5fb144c1bc8494a5ef01ec7f64a47948e03e296ac1c51671498e29a81cea45b192473b467d8d5e3abc33e510f831643426bdc453109d0b1e1638d7aa0e31a2c28a8cad1fee1ac4017809d018638945fa5061a64a222276cc18b1db118e631c8f4ea01b06047774fe78d322e1277ed0090ca63bf440b4b858a6606445c2483190621cda7dbc6b50c293e063a28e9125ed13be27a84ef09893d267d1819a9e77147c77b4cbf8a32152262fc13701bd2fce28d854895e309fc1b24ae984763492573c5e31a752b8e1708da504dd260e0898c5e92e7056465f4567868609960e1853301fe4b8463c916112e613dc0c784b7098633dc2b385bf04ca0a4a4b9c1c301fe4b8463c828d052a063c80647cd83c6078407f834305191a5e57e86970876276c0e28ed30372071445e8973098e12dc3ac87cd22c22b823e6cadb1e3e2bc457b85270f9925ce7a48ae11e8a2bfc78f8ada917b0714970443b8d2e2bf44ed8973117a10ec4bdd2ed096e3cd221dcae112e622f44bf875912f6064434c851b0a5a0d246dc81bd096e12ec2a584ff15fe10ec9998dec92f70d3479d49758dd60da245ec9730eb222f4570851b130625ec4ba498395b62b840c28f4f1e3e1e64748910715c61b9457f4973838e2b84573897313062b6c0c28f4f0f323a448838ae39e9e1e6c79187e70f323a447f3867f1eb205dc3248153249a443a4c1c1910d3225cc573851b0a5a260c78e86491fa639dc03d8ae31ba2037c5749061017a2fca4c1c69915ce071c570851b0a5a121c26389e31c4e1e6c4c18fb715fd260e0c88b85069a419436f92cb0be63da24b9cae7038e2b8428d8973130625ec4ba8ca1a2a24b724bdcf4f0f321e6c7488fe71f0225ea4b9c3311e3e32844ba897319063c7498c89a295cf071c570851b0dca2b9c4c1906d9e3e40761988d0b1f6d2b9e57f83311e3e2b6c34c819106920c8418f8263054a0bd43c587851cea20547ac8f550cfe2b9c579864921b13f9685c8f389bdb0cc47ac8d4d0e551b1e99b92ec8d2f2bf43638a491bda0d4488684c703921a5c28d8ad519c204f456d92bd15fd3f3e1a592d49bdb292457e8ae10a364c5c4ed8af317df36f42638bee9a1748b43cd46c795fa1b1c5248759010222f637581a31fd6342c0bc8a928d8f2bf43638c4915fe292457e86eb03461d6482c872b1bda22f475ccf55134522f645e87589bdb3d644a446c78eb21b1c5248aff12fe22f682c88bc8d8f2b8436386e51e76068c9894d178d26345a34bc1cb0d2e4cd2650c1591d71327e0a98176993b09341884bef9c4e1d1a57ace270fbd2bb61a6819124c63cc256ec683203a05ea525cdad148f3f3c3f249818bfe41c24aec4c70a2e04f245ec72b1eb11d6657389db1c862bac3ac8af324ee037c4bf80bd193d1d6645e8ae11c862bac2658f6115fa146c7a28dff15fe037c4bf8f1f017a2b6c98b8a4906620d2465046578cae19343ac48bd95ce276c2658f4915fa14547218aeb12ba331c57f88bd08ce06e472b861f12fe139c5798fe5017a11047bf862120d922f66638aff09963d2457e8fe90d0e14a47218aeb15de0f6c52388bd0e5a2602523ce4315d613ac0bf81911bfe2b6c06f897f017a3df45f792fd15e526065758c7901be25fc05e8fc7193a015454948bd868645347218aeb07b6331c57f84cb1e922bf47f48ad50a2a) (ReplayFast.packedGroup 6 0x310c010486f807e2ba2382c26d0e0902d605a925490b7147c86c48598a3e2dda255c5270955214e004920690a30654701446f8a3a11ba427c517247d0dfe01c837e909b3b1c84a4845a20e066c27081531d25210e01d90a8908308f4692483f8b2242dc0eb46cf808e0e5420d917d218919b62c58da68c5f147450345c78c5e358a2b8c571190234f41168d448ae315c41108223191d15c664282251aad15ae2b8856b19dd15c69918d208ad7086c10f8d568a8714cc27f84bb037502c60f1800b003a02c41eb44cd8b163b9224bcda70aa62a7a24ace5b257112267a384c31e150dae31992d683670d3c319810b0e464b5c36790de81d312fc8174075854e0cd40c5909109aa3dc2010c1b3111200847458902804306cc074888900424d2c0c0848900ea24bc79b893680eb123c1b8836b01f244243ed87dd0fbe1ecc3f38f23222e250c41f8e8d0d0620a40bb86490ca2192c2648153122a12a42e3851d00ea246a244cf4d06821a7c48e80e9111200849a58371125a03e474687df0c9220643f38f2302a620a425484b50992147437189111212426448c432583e63802010c57501d2158c010866f06e219b456f82e51e9a06cc44481810c2e24f479b8940804303a449e891d036600841928017034a007461d810d0ca612243748cbb10b112260d98021034a132c29685750ad619ec7da4021836622240748371188e0044010816909124ccc486815b092e33140e4884e89130dc46239335091110862b8856308411226192893d00220dc4623802102d2487c0ad901519ca0ecc674432586e2311c49243198cda19bc9a68ade81d33d3419292bd092a12240d9891d010203a447d886f06322132074cf4d064a4af424a81b3034a12240408017003a043448e84cd01d20d2c1978cae899b06cc4098852864b12540d98325125912562448f4d092a133428d89030dd63c6c0d18cb0899b06cc75b8940892b12248fa8f4c891322240d98e8b120606cc24490f91e9a4af44a0448989123d3434c81b3125a146c0e486bf1af2222442c8649092e2492244c6eb125a3d340d992bd064b43e44a0431981d2115c81c41b3892a239c18c81b311360c9495888ba864b06cc18c8881125e0c947b0891e864b0c640d9889b09120cfc0c883251175122649788fb1df22bb449b41b3913612240d984b70322242c266833f26960dc46239347239d1336481889b0322242c2a184cc8bb32b7c1728c468a87226c24481b3098606441a68c25037906ce2618191121606cc2a184cd0d3e418c2a08b84899b0dc449e8ef9099a4d222a1c1c70322242c1b8890510de3d8447b84cd95be46bc6234489913612241a6869f1e8e41445c285411baa128e14192dc8913226c0c8890b0a66488426584c70912128c79a8db9120a23dc48383271d35128e0e281c7109a241447b88ed211221ba244c89b0a66488426384cb0322242c24a891d091207142a285430946249c4a189131119128e44d8191121624749a48349099a128c4868f6110e113361988d9a8947115442c44899e26226a18cc89b10e6125448e84890632237422984a3108e212c63c916110d213ac25b8af51cfd128e24a88df0633122442d81c30632128c0088017011e0cfc0c8856b0ac6214442083fd06ca085c2ec884325622c9443b82d504390c6642d891d0912070c26684a3108a0c6442844cd88ae35ea18cc361002200840b4864905da14d4266833f0a6614f43ed8ec9115a1a1434f869924424ce418c81b11e5e1b22456c19106a244cc88648518946325a422c33f032215d401088510946231464b44a39252216c0e1833f0322122429a832510890b9e77b82e709450c962b8856b002e095c99e83250dda18d41fe821723690c961b880110aea008491282bd02ce0c9427484a8908b22d4423884491430b6c16e84a89087004400b808f0ad6158c2ec8207043a2284423884291471714341485b867e0dc479a84b710b624a48e79347094e3bdc7c182d706c5216e19f83a326020644244857510b61a647f3831f1d82464413d836302f20b5490f88ac90b7004400b808f0ad6158c42d836302f2085c2ec8877043a0b54592820690ef228c86688ae90b7302c469448994a6064463c8488908315d4010885a89134cfc529833f032215d401084891082216e46288518d324d0a420c9290992473a244d33f0c9224741b8848909923c0c2538ef702a614044208f270a71210622b844f10a1122648e92f714a64cfc0088021003a005c45b8877108214f43ef8f230a6a0dc41ba84890a06194c4468d5f02ee315442d849102f211ec6bf48b781f21f7c7918eb901f21f7c79187e70a123d546af868302f6228c2e2806f07ce22da99fd33f192d4d3e592925705be128a9a3c37100424d1c251934d85ca0d8a9a3cf831cc20d8a99fc4c906e246b425185011d1d473e1b880110042059c91284a68fff056c3ff4a53892a294c46fc8df267e125446f8f271b59294e1b884c910d203e452987dea107171480c4873913621cc7a6c49511cd21ce9a388731e9a241c4948905032214d41b8886f01f23b443ef83270fce3c8c79884b710513d3629a934710e606447a6888f01f21f943cf8355064e420c25b8f30a107223c07c87df1e461f9c1b888289e9b21cc4948f4d0fb6041407c888c9e9b3b247628f4d111924a628f8fe691df))) (q (q (ReplayFast.packedGroup 6 0x109c34f89dd0382141c274927f136a06ec0e1810512961f7c1ff8e27099227820ddc1c10d361a4c27e84e9068e0b440dd8649096e46b47344427802a0e2632a926e85a313f427481bb229a12dc8c941c1802a1a6c349869f02d619c415d8c0b038219540ba8d67054e27c20e0c0150d0a27943298e9682eb057432c8cd4802b1a4c00a8a28823f165c2ca8ef6802b1b4c0ba85a50d261a7c0e0801519622db200ac389002a05d42d281c90dd20564349869f0d0a0d1437082d1030205dc3958e11034e0394391811f21a201d44c942d182b21a74349869f113a227c53389651ed20614153911126521cb45418e910f02441c1688a7b0c9249d21c4c0150dd205d42d2869309d242bc2a6816b0ce2302c25a86e1064e05648b192c519a907060ba85a503621a4c34f8b5300ea29ba0bac5a5036205d4349869f16a61a6c15d8c5482eb331c34985a522122f7208fcb5f103629fa00ac6930d3e2dc434986d3036200545cd811f030a16940ac86d70da2188427c8f8b17a605d44d481770e561cb487187b91d222f2c7cb819b09a621cc05c843108de0e645d64175802a1a4c3698175002a1a4c36981850b4a3e2c5e9811f02b21b6431084fd0d0a12ac21a8bbd15120e2425b84c903822eb4072807b086e3f040be43898dae1b64310869b0d2613e427a84e90a6239a42778b4b0712109c05c917b0336059c39b81491b861ee426280e52089005636b86d10b4a1a6c34984e90a62325c26382c709de15745a585bd0cde33fc1c480148cdf0564349866f0a262692337c633176d16f62748c97098e1a4c34d82c709de2d2c2ae86d10346047c36b86210b4a06c43428531085616f473984ab002a2e2466381c90cdd005626384f909ea13a46e8842722f6059c00a8149218119be53d8435133d12ae0c2851309561cdc7cb4435830a3fe421a873709a63e5a2dec55d09ea13a48c98ef7002a05241c290c089df13a43498485239e1b5c34d866f1e1e464c2de814909dd325e34985a502d605640d88c57030a1a4c6638f8b00ea2a0a3e2d2d10e75047e2d286d302b21b440d8869309d2112c08f8c971976208c2a4816b0996315c0e487c508aa2ec262bc67118ad32ee3498bdc996301d45444c9788961b4c368869309d2153c5ee411f8da61b44349811f02eb18cc5e5411f889616940ac81b10d2613a42a788230a9205ac33884b318ae112c0c281590d2613e466381c90f8a2f3422180e5151a069c3a287471d223c8c0cd811f02e9315e58c8cdc8f8b06147c589a28e9704cc1b346d38b4a1a4c34f89bb16e1196e7f9910e8b4b1a4c5a1449f865236320d8c69f03620d4417f86d306522c2a186c1cf1a2506c61a881b105fe1b4a163c4c71cd106c6193869f0d360aec76e87c50cb61a7c34d82bb0d260d4427a84e90a6239a40d88ef706e2121417f919318ae0b1c0a485a50b823c3a0d8c4e90d261a6c3e2865b1cd206c4197869f057639cc859866f227e1654532848f064e0d4417f8c571aea34c41868015001a453410b81c50432422c1d387a8861b059c004803d0496085a0d8c7c50cb60cbc34f869b05760c9c349835109d20c340d88dc3232639a417f8d6503ba054c24f874b06da35d20d8c30d16c60c9c0d8835109fa3cc262bcd6505e6350a5b1c35120850c36197869f061a1a147cc8a628f8b1a7c34d82bb0d260d440b582ff0ce24afc6b2465b865e1a7c34d82bb061a0d4427e8c970cb60bcc6058d648cb712dc27e83270f8a06ec0e0869f06a20c341978c97096a1a14658854516c627cc32d89f096c7315c7cc8b6299631b84657c2891a911f1627e869f06a20c341978c970d0a26dc3e28a60992f12dc19384c71e62447c5314c818a2a1a142748e911d5e067c74186ae8f274a640e5430d8f261a7c349830d065e0ca4533430d861a1e4c8cb86931d962a2434f8a67030a0d4434d84e91f162a0c15fc4c71cd20afc62ac2ff18491b4e6b986d31af9310e2cf9178987707dc13782710c22036a3c9c34f0d3e1a6c15d8edd0d3e1a4c5b8474b996a359466982a902ce0094021803d194e323404d811100a24bfa186c69f0d261a6c4fb82bb06520a9c6b4830d069e270a186c6930d3e27dc15383290d0a062c186874b0f2530961538d6496ef05ac85f4af585e21ad46164ae9823a0322568c3c120812016402829c94a709e412446f78bc20fec30245598446129202bc05703b238dc37b8559153d28c611192590949286e0898d2a8ad709142b58a92940f1924178497b8aae094a4a1c77b0591250601f823b011924f63d388030ff2351c2e648eb91d61732494c07f124f1c448084925825a4772408c0411c7d087e2c2821f0b5a173201bc491102200dc22c8a1a923f27a40ad8b36923b047414e491b8ca62b42258c051022e01fa257c4af0961168e71185a31ded117e22f8ba492331f9c7f1445b964e2c7c22d898886270c541894915804e047c03f4913829a05a2488c3af107d24360c890d492174bcc8274909898634ba3a4c69f0e91241e091929091af070c46b490588ba484247dc50d1eed20fe01c883e91db069493148df8a0a43f23d4c0390f512376263905a917716246b6437f8b220dfa45bc2691c8922d60e3897a915f0d7498a42c9859228c2456c5eb1e0121de09591e68b1b090495340378b1a00da439c50924850e1e353838690e3) (ReplayFast.packedGroup 6 0x11ac8578c53098e121c296856d05ca198c335831906c6193c057861b1872185471885f1103602a40a581b7052102be2968487039249dc26390af0c3e11ac0a487652402063c62986030ada198c17283630c9e176c057856a8c9f2edc1a18069093102be0e492770eca48040c78c53215e180c0a4856d05ca0d8c18c866304e21d940e4861f08d602d48578c530a2e121c296825b06861a940574319839249dc3b286030292063c33a90af18a615b4331866b067a0c622b6c5db098e121c29690b3240633dc10e8a96831f49340c78163098e072430f846b215e145c3b292770da615742af86350aca158477b804b029221c40d184870a5a19ec67b917305220a5405a831306ba33620c7c4c70a2e1d940e492770da62d2c2b0855f1dee493402586030c3e11ac8578c53090e14b44b286a5231a2b520a4c6030a2e072485788710c3e11ac3b284c724ee121c29680550ada0524173864f1276493436981630ac2047c4cf9171048a2edc183818f18f124ee173866b23fe47ca327c1c924ee131c28b876502920b9c3018055215e187c23584870a5a2b7c623866323e60d8c3278343060d193e5db902704890b9e71182e68293072493b8765098e145c301805518a624ec5de9201215e187c23584870a5a193c1228b9b176e05240b34bb79c7a170433d4b9b898e145c5de9201090e14b42b0856f0da642ac4b2464f8392187c93b8765098e145c301805518a624ec5de920108d6121c2968e230c9e06c2301c603039242bc5db8b9b151e49945154bbd91aa41ea5dbc7650c062edc28886551f512ede7f48a1292130874484863b1c7924ee28b84c7216a047c3694939816a13fa327cc470ade18f44b245a391aa168c8df92708c07072428b927718a61d94857861f089611ac1618bad17c62ec45e08bcd127224ec2948399145205640bb872b0e123e343dc87cb103e193c7528c1b0c061a0a5d6c4c7234a2d2c3694b9b97360c1416181b90042070c5d6808502d63bcc2638517034630941ae92e2975b2e6c18282c303862eb490a924d1816341a5d6cb9b03863b6a5cdd30116e514be28c852e9723078c0f28e4e971309bc549491b8caa246a162c1e503be0b120a1c1430076050231dc63b0cf5285602985ad1429129672084a496ff08cc2dc806496f303bc390877296a715543144b39847a2ff259ac2b31c912c662bd86958a3e1a5432f86be962317947ad4169801e007c0b48b7e94ff060477692f08ef3149c3bc4a6f890e4baa057c0af09fd295608383d6941b03fc9304a018f1a27d24f7c6eb224d278601e816693bf33844e249a582b23d224cfc055049520862ae882092cb0e246a591568bab16642ea491f8c6219e478a490d82a646e245cc07b1465229618d91690641227e34c889d8a422de242fc96f08ba2aca40dc27704de0da42cd85f11f6d2036161805501291c0e34c81ee8e03355c1138d32855b28ec1568aa4800f3a34341815502f6014400387030e021d7c16487e305ed0ab693f89cb0a2a0cd440688a7114a145419a818b0d1621343258651103620543958737104a1ac484a87450e8e1e443c4831d061e0ab42f1817b0d06055c65682f9013a014c417c5ad203d206e7089092815f13dc0a580ad015e04ea397c15b0e5e3d523b2c1c916711d067918c9f23751cfe0b5891305d51b6625c8dcc8daf1bd46ea46d3988e382492646d1869a243234ec58900660dea34dc61f06c2208a337c43d08f1170e2c2822b1b4d16f638789148b4b009c2e145978a36395a2cac021224618d22a6c11715761d9414e44278a1222e40cd41bb91b632520afc3470386459a0aec66b1e09005600a815d03760afc0af42d1988e49d41c2847882bf00540ae81bb02be0b440b5891f084d13be34d869d1dc645d2213c4ef2202109a277c3450dd2331c8928ce3066a2952168c1bb02ba005434d869309d20b4459e82c702a62812168c01503760b4493f8a58884f449459a42d182be331c1a3815d002a06ec0c28515167a03e43ee87df1d223abc791819f1dbe247c324842705a213240e18b1f1eb22622255c1850a2a1cfc80b446f898e464a21bc1e103c60a3a21ac00920cd109e6408a0c8713002c82641b1a27e48120afc15d002a06ec0c2851502be056421a415f82ba00540dd818503621a6c34984e91efa2c4c213815f0d261bd20afc69302ba00540dd81b10d0a0e240af84ab099211bc0ac8b15086e2c4429287db0fbe312c269c7e71e462b72255c6850d2606c400a815d03760e240af869b09d239a40a9846f82ba005428a81bb030a3bba0afcb1902be3fbc58a415f82be3e645c84437820a2c5221ac19f0e8220bc7c343898d26057400a81bb030a06c434d84e907123df45898427898e0b1c64081530e5a05da1c4c01502ba06ec15fc1851f4906ee0d8869f03762d420e0c07b10bd06ee00a869f1a5a06ec1c48b6a83771a7c696815d002a331c9328a6482bb1a7c0ae89dd0362277c0dd89e7198e26d40c586e9002a1a4c5828335038227943298d8483831a6c34984e923660b1a0aec1bb02ba07046638a22838306ec00a869f038226fc75a89f283831a4c0e0867102ba005432a86e91b31070627486930d360b1c0a98de9002905760dd81b10d361a4c34f84e9140227bc15f816b18ae05744ff41bb802a06c434f81bb13de453c4ef41bb802a)) (q (ReplayFast.packedGroup 6 0x2ee42898351030a24844918bc518663ce4894833707b6160441a88370c963abc3e787890d620be430085ad0fd639c4618464f998e2f62066c7c9019a193c43c8f3714c127968708cac819b153c0588bb917b21ba44f289a316ca2f5c05e80cd195927962a781c91a251f260c0818514c1193e5b38f9f1505153e50e8bd101f21f7c791854f0c9e06440588bb918f2268c46f9111157e1f2459b493b9e463f1a433c0431225193e5e8864f10ce2f62436c1531031219e2a78bd115020d0407c87db0f0a40ec0728af30596095c15290c90519218e0f98c2310d9153e2a78b648b470734689454f943a2f442a785a31fb22f622d1c0f90fb638445eb901310c5153e50e8bd10b462d944338bd101622ee448289a30d16061428886a70dda153c0bc8361157e304c29d88d917522e345e24867943a2f440588bb916ca24144d18fd924fe2f6454083470d5f070c1b345a38d4e168c95a8b368a9f144407c87db0fba2bcc3c786ae816324ec05888671c86153c28c915b15023cd425b8f2d0a96268c2318bd9175214a45e28feb07323d6455f872b02f241e249dc0b10a9e24ec35386eb137b245c34b493b943a02c4433854f0a32456c48644f989f213ec8994909812a3252433c8670a9e02c437581c91346146434c86bf0c9237449208ba890cf287405881c712122a044338bd6921302c40e3854f12122a04486cbd71fea2f62484c1c9038e0d0434f86e90dba374425a8cff256e2a044d1896b25b62f12433d265166d153e5b280b10a9e219c7218ba9143a2f647cf8a811a261bac5eb8fe9166e24244d1807b18de20346834909a66e3cb2433c0b1038e219c43ccf9f1501219e2a78bd890630bb47e182748cb720c4656454f8162287466386e90a9e07246e889a30dd2331c5408ba900f6196c5eb922d2141196e4d18ba900f6499464a8b37101a35f22a7cdd10a32153c893846313462a045d4865b17890336066873681630fac0588bd08f7f0cdc67d426586860d8a12dc5ff23dd02c60588a1c81eb096c3df40cd9c22218a058c0b1019a291c5c940cd977202c40668c4904ca268c07a850901f21f743ef8f230fb61e3c5eb8af31f8e2afc0bc86ae84cb2ee405880f90fbe3c8c3ed8e11019a0d1413288628d5f3abc748868b0d5d218e84a8a8081eb26ec59b40cd81f21f7c79187e701ea2424066826513463f6457b86831f8e05ec2e28863158509960e180ff252e05e40bd826500de219a357cff70d5e24340c28879062124261a180cc91ef0d846864879849a21e247ac5210c2647da07acfd913762cea066c5091fe21f6c7088ec9212a2a1205bc0cd07ca065407a80b691e7035c8cf48f18c4246d2459c449004121e67488eaf03421ac405c91c28a870f8431990871e2906b62bd8611248d062606b90ce8177382c13840b1977202c42a180bb16ca14d40c481ad143e27fc08287db1d923b145768a20835b062429a81ad10f22bb45ec40d3819a034a43cc0f90fb63b247628b9290eb09245f48246835b062429a8b9507062bb45ed4189858622cc43a8879143e27fc4de8105065e303c3ed817702f63b5c7088029030e06240d6816100a2403a459ca8101f21f6c7088dbd172502ee05d8b649037095c8288293051a05c460c476581aa1acc2918b2c8177287405d87650f9305e40de479d8a6a1bb20dec0f90fbe1f9c0de476581f21f7c791819118f2268c7e38abe8e03104c13b40bb9502193c19e80f90fba3a4429a903b01ca2f64380817906c607345bd80212242054c05d891f17220cf462e8c1f1dc63af2380d03b01f21f7c79187e70fb61e144908923157e05dc7e38157000e268c0758b7b17891b6612b92dc8ceb070c8cc46039aa6170667c8d5c8a8702c42e089e5223e287a058cbb90162180c2a18a1c831f0cc40c7454396ca0b0c2a186750d321c040c88c090a423f9c36c8bd88e0303e43ed8e111b7a2a0233ac2c30a86148447988f7172e19d436cc6d1056a3a343248dcf123e36fa33ac8f511e203e43ef8f230fce1f6c3c28535039e29ac81d81770102055c4d180e7000d150e07c87e50f3e1f7c79187db1d921e145c9817706623b0c5c1817b05f2055417a835708531a34110842915810e0e1989148816302c45b241bd9d1a1a0c32487c8816319d434c8bb90a423f9c0588a1d17720d447468649113e4432058c33f03220c849658f35037a150c058903307b20f8450e80e501f21f7c79187e70fb61ee45e2817b0d0631fc03785c517520e0c8a94675a57a2f64327d0f91501180e50e85c181f21f7c7919111166d168e5b389f1223a2c1a0c7c18f06ae13543ce456d9e4a3f1a1a9c69f06a515ae345922a886740dc0bd4353832214cc1a690650db2375218cc159065208766da90f702ed06de2258864831f0d4c76141738866425c6f041498a364bba054c1c924ee131c28b8765029202a417385a28153072493b85170292176c30f846b215e1d9462984c7090e14b40c780a900120034419917b027608740db89090b8203fc0b940af84ee02bc13742e59a521c04647421d8a2e131c0548833039245ec93b81490bb61d94629821d036f2e245498277015f2d2c8f240a9839249dc3b29201031e05242ed90af18a6187c05481351166024c02f80611bfa18ec90191e105ca09dc2b540a9839249dc3b29201031e145c0a486030c3e) (q (ReplayFast.packedGroup 6 0x2d405b8ef9135d06c6171924c816f0d4437788230a2e131c0e28909253211ac09b80b705ce06c434b80b70a2e131c17381b114920f8457f41b18a2e131c05740b78a2e2eb405b86970a2e131c296848704ae499c46a81b1215a15bc3508964816f3e7452c83e1168902d61a880b503962e1469640b5838a33ec21081c5016e3a2c28b84c71c4e1e6c39d8355064e145434f84c7088e008405a84fb191e1924335866311222f1a05bc0b70843145c2638e270e8e36f454640b78842131c28b8e270f360d54193873b23623a2c28a8d0d0d3e247c05b85d3112e29c47f58a3b1a7a49348c18c8f0422307269ec6490cc634f267dcd450a2e33ec0c9846f0c923a2c7c6815914b535167458f9d14b12f1e48f869f1dc615ec13192df178d34f648f869f1dc615ec93985ff178d34ce33490a09a630d3c27740b58a2e121c29684ff016a0c8235dc6e5104619a435d8411188d34be34c84870a5a19a47ca840b188d2ee61988349166e2c9434282a5177134b60c88517090e06cc6524d0d8cd649d25c2c3490322145c34f8b8525960d240c88517098e121c296869f19f613fc29783e5206642740b18d0c880b13fc2028c4698ff31fc9174d218dca33a2059c191016534361598d9c99f73ccc67d4d0581fe2f6c9714cfb8d3e3d8a08fc11f0ba514be0b2862e87c3145494f90d71d75034e2388517090e0f8429780fd0326034c9358e5099f33d143728909039533d63348c47245e059428d86e50d761e4c86248d5a2f6235413947038a3e19a438181651e0933be1b98375116533a61a78eb289df13bc6d744a383aa3bac251848899cb36ec7ca4c57869a064434f92cb11de2bb47d588ef02de05c425b8aed0a3e315c8c98c770da1315e28f81910366121c3348c571949338e3c38b7099bb0ca46b94cd58a263bba667cc8117bd2b0612b8ac0998b0dcc2214cc3863645b41904bc5978a2a2a65dc9bb14b1328e62e8c9793e23c520e0cbb3017a070221bc621086d2e0e884818e812b025463748c1a20e2efa214c0bd118242020c7c0f90fbe3c8c3ed8ec90f0a0cc40c7881905f23b0c5c182f502f605542144c8f89d605fc7bd4c81967a1e1c5b54c7f82a64aaa62bcf07016e3e6a62ac487169638c2612c2211a91306e07c87df1e46291c8888b0a9813110c0104c01870a129a5f4d17f26763c0a5ecc81902b22f625edc1e103c60a325ecca47161d2f5e40c8bde97a700848b94bd189d613f46004bcb81f645cc06581fd22612f1677c8a8897733b34761492186922c940f28920976f012413b4ba9a6422eea5cdc329161d2e5613c824296cf4c1c8818a8a96cb07cc8984b3b866248ec7aa4af586622bd2067c0cf01ae40cc84e4b3783220d246ec4b2d83aa344a583cdbd14d11de63bc883495ef07840ef82429243095c0c880ff069223bc6e1828d06420a4c0b889210b7e37d257ac15b0f8d23be0c888ee8a4718442914af38cc231722fed2350bf92b0e34f834b123e1eec12b8db1056a0c840bf81a101721acc13789f103e62b0668291b4876f0e6422683b6957f118c8014a858b3a0f42541c02100452a062878f551d423f5a535c34f14c245340108a5494c30d3c1b5810b098606fa510cea70c123da250fc6e10dbe130c95049ff99ea33f41128c6c93e318cc0108ee292d70ab45634923855a28f2448c1e50f762242490c0cb0d6521ae080886a921b41c4188490988e232fa45ac3b502f521e61538cce90bb149c7ac845507321cac3dc91a70f951f261f588da8d8b0c1480e46519a160d52196c7c90c96194419686c517b23c7c5b286a7105f4ac434b46c58f92192c328832d0d4e1b145b28191069a376c34b46c58d4e0ca431c8f4f02b21e5c3cd87850fce3c8c17c82f50cfe0abe341817b055e160436247c98c963a2c54047938f2644aa196c64b0ca22f4407c87db0fbe38443c287e71e46291c6de8683222205ec5b28a810b8a2cdc196806f0d3206445ec86d1069a0a9417b8fad041a21d455f46c78c924282362c65d0d8a203a32dc4eb1e6119463258bd71d162a0449089230c9e2d9477c8bd90db22bca327c515030a1a2c7a783290c723dc43cb87990f36055c0aa82af0f0a1e3c7488eaf0fce3c8c17c830f195a405c358868302f6014c04e86510bc620ba223c34b08d618cc22384bf2149192e0588b928b5708b4341454f95ea09c205dc0bb1b9d152e0f991ef0b5609c21e9c34525c902c60588a1c824b384481e40cd80124bca058c0cd0a9e02c409283d315e6071c19f8db9098212dc8a68d71116a0644661913304ae234c274831b114a05e42a582d508f209bc138887711b648a21e9c0cd2602049606683d30a9e1bac19e885d0a3602c45dc864b13462a0455f8079024a2f1485d89088c971bac0e48f1087a7192c54080cd121a153c0588af30dd246241e982c318150f4e19e825706362e4434f86e92316468c48f864f0cb646248998b05096a12fc31682d50b2a09bc138859d259a164c01d83d28cb718cc8d1464f8dd2462c25a91a30d3e44cc31984eb08f21522325ca81019a24342a786e90a9e07247a940cd819a192c2a786eb0a36071c89580b117721b1c4d180bd19464bd463a921912d5192e0668b6510f231245ec4601807e09ba066c54f019a2f5c0588bb90c9e18044d18b65017a196a300c1b916ca043c34385290162) (ReplayFast.packedGroup 6 0xcb4195932516e50ee639f92088657066c3538351065647d441781ca8657066c353869703364ac454741c182b6143c7518f1f06622cec7aa875b0e561c246a68a81106e1e1440f8ec30d9a0be4341868f0b52088c0e0419b81660cb457a819a83830ea432b419b9d16066c0e0832b07724c945b843b9951a1b6434b432b9ec2066a0e0c19b1ec22f8a0cdc0b3065905f617f922682e73f8467240b382fa02cc63f817282fb02cc0b9922f02a60d440be819b06560ee20cdc17d02e602cc917816502a635e4699893f1786144c0cd8b731de23a443cc81c1135e071462280f2838302cc0b9922f02a605f46998bc30a26066c5b98ef10e7a1edc0c28fed00de1cec28b84c70cd23bdc1bb807b24a621745e7846721063ac20cdd22f02ca145c26386691dee121c29686991b9e06441f0417d82e602cc35d81c116e605f496a8e87151d05f605981730d7619a47818bb30a2e131c77b8377245e054c35389af00f605f439687311d221ebc21d819b0c2602e442c8abf089639f45e741c1816605cc35d81c107c50f8671790c5166e1282195c6bb19e907060c88d2e82e702cc1a8851703820cac3c986e502e6239a1a9d12f06410cae0b980b31af2232c46a84dc82e702cc1a88517038205cc3c986e507c2056423541738a2e07048f483e106560d4c956817286a70cac0ac835110ae0bfc0f2808510f2238a0b9c159178626bc5b98513030a3e5c7f687370e761cf474887b90f6e1e6403780bd0a26131c7dd901906b2171408b904702e62f3a195c517038247a405983e106a64ab40ac8bc3135e02f43e2819a838307041f09331016635e42638517163e116c52c8845168a1b943498d1713c63f3c585832b250e458c54b815315be2c146c5445b83820f8499880b31af2116c26ecd2111b9116e0e083e1117a2c7c5938629119a262422d80bd18c10d4e37283528383242c0ac83e1038211ae95683b88383070405984c70a2e1b942a4846b09ba02cc1f093311af23f3a1dcca8f1786060466a41c192160f8405984c706a218a446681cb1e8a0ee40e08eb714f23aa4538490b921606e445e84dc92170f849988857255a070242bc0b31af234820e0c159178607044d743e186a2131c05983e119f2215c473cb45108a296242bc3e1255a0d4426380b319f20f8e42b8a8e8773258c1dc89ae87c34b541f0898906a202cc1f182ff0dca35e40ac8cd7010a33a21f1c3e125aa262496a83e1255a26ba1f0c0b31af2131c28b84870a5a0d4408783e11c8637442368c8922fe3c0c1c081cb1ffa0e24042865f0d6a107c8bd83e3206615ec1cf85b7079923765a28f1f161521765d98f1f16ad0f86087835105fe0f840e5861f0c0f112c6bb43e186a20bfc0598d79098e145c1f08cff12ca21743498e4d0c92181a26ed1110e561e146db8b5d09ba2d5a303cd171b06181c90b90a319d1217646e88e712161e6c1ac8113179e21745d9496581661a9c4de490b91ce1e6c39d8355033605645cd48e7898e145c71343e191aa0f8446ecf1f255a2c2a1f0c0b30dca235446e83e1161d23761a882ff1f7635da46ac0b3256202cc353869689bb149c26e48cda0d22372314c4c70a2e45ec06d8389109d16be01d890a89e716bc314427389e609ca351c6a324e523262bf8be68b8700ac2e1469d87f61a72421c127108522ee0e489ee85bb0b748eb48998a1e3f5a44ac02d117522462c28cf08acb011c98841f995ee07e2223caf721b510e633492f883df36c40f7442185fa4672139c4e7087102de72f86bc816b16a482940b384e602cc1a880b50842020405b83e114cd10861398447016a4b1a139c0b504e6187c23580210a2e131c713879b06aa0c9c6824273912a09cc059c891084202d41a881a301661bba223c8990aca111a44cc351016a068c37780b31d161594546489798ca326c08b89828ae7145c263827704e202ac91c4565816a22442b2838707c229922b2c8951122043c139c0b50346187c28b84c706a21bbc44b8a6108f20e9c97d8a6b0aca006c0ef81e30ae6185491c82730eb1225e263852f14d60f844714895816a2d8a448c89106a202d40d186ef0166145c2638e270a2a1cec56192c891230d4405a81a30dde3514059c5170a5a121c5c280b2815b02b491c416d8fce3c8c33f90d702d9215e28b8bee90ab2c9412b82b317960a4a422c181241a0ccc32492cf012d181e7c8867e87cb06541f286068d8b044c63343b986663a2205bc0b714c902d605a83b90d8a2f8c78f8b708d8b0f8477c8b72877302d41dc844796e20f8628b84c705cd0ee605a83e10a2e131c28a83b91c4e1e6c39d882b1e9e2d6405e8844877302d41a883e1021e072c28b84c7088e343471391b10f363d3c1aa88e711c62d5c19384ef00f63d642a38e770e62460432487af16ba311c1cc84550771111e7ce8b0b1192233432743e1816a1b1405a844707c23a1c44c88950c9d1b160e28991135a215c42a864e888f2a347438b7087c33a2c53242e785ce3d3a05bd0ff25f902d61a880b7021e072c05a83e10d8a2f8a1f0c52d098e145c0c8844718aa0f8428b84c71df2389c3cd8fb115fe27ec566444786a21bbc2638dd119fe111c5e68be317620e646f6444786a21bbc2638cff1ba23be45e78bb30a4e3d641cc872b18961f2a1f0cf9d1df22d12173ce270f3502de05a80b7135a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ec0b58c0b12e510ee6718f33067e2c92214cc6f20d233021d6ccdf20d232521accb0106a30c6479c42af804a2c5c15780251fd22e7a18cce27106d0c3639d883726090abe0128b1b1f3a2e8a0cdc19b15f50aa60128ba083df064c73041dd838e344a0cdcad9030a195a0c7c20d11e106363bc8f3882df2ddc05840b3804a2c6c7ea8b9680e30cbc78b40259d1601c40cd80f90fbe3c8c3f387db0a4a02cc1a8816f039e009440c8f5502a60cb420c8a7118262b72038c19b01f21f943cf83590fbe3c8c3f387dd1d221f6c3c28ecb064e14240c7816f004a01c4059835115fa3d8452388191d1a1a0c0bd832d1486054c32485ab0d3e3d2c25a8f07191e20a4522818d06ee10a40ee419b816605bc543418f83de3b2c059835102de073c01282c30652304c0c781ef01f21f7c79187e70fb614940cd816f004a02cc5b3881915ba0cb40a9841914e907be059816f20da2a2a0cdc0b306a205bc0e78dee82df00940cd82a903de03e43ef8f230fce1f6c3dc83b90a4a05bc0598351148e20643418f5502f6054c196841908761884319927b16ae2d741d68fc515b90aa60f7816f0586291c0c78b7283df066c0b786a705860abc250419b82de066c76583270cb605bc0cd8a4707062dca0cdc19b069e0d44059845b06522daa0cdc0b3097a40745b7416f81660d44477819b02de440c1dc832d0a3e0c320b7c34903361a640c8831f056a0c849658351016623bc0b78171098612ec25b82a922a2128c0d98c97065a00843338f55150207bc35d870906ee080c652881f0d6e228c2d342a98d324b2c18280b30ca20cc449b8703065a056c5eb419b86a202cc47784c31e96066c038838315fd0776106829d05ee250c3b8419b86a202cc47784c31e960c1432880b306622f7a0c6c06f0b8a08b443a8a92804b00940c681dd033629620eecc1b01660d44251910306590636012818d1d960cc45ec418d804a0c140c6819b031e29720cdd1090049063607c87df0fce02cc1a888ef05fe440c33f832d0c920c3428f8628804b02cc31c8319004a295c584834f06a20bfc66e402582b20c641a8863901660bfc5b1819b19a607541a78ef3021e03fc0c68d65196a27840b381dd191a0094021804b00a2329c6ba809b06da03b438f82a90df50c6631c80b306322d0478f8b0886330c6405992ad16dd18e631c80b3167a02cc543815901660d440bb872d1be23ee419684a398ae128a31cc305016618e480e8b408c73056431c80b306a23f54196851f0c9e4ab4545464f91de12dc0b789b9232518e6059835105fe18a2038c071148e193c31c418d82de063479846398c7201c2327c6a700e20c64157d3251e9e0ca485387970f361e143f38f2305ea0abc17c4639863218e47a7832902a61e5c3cd90a70f0a1f9c791864905ea0be48d5868302f60a9411286850c9e07cc177464f8166229c3278ac68d0b02cc59f88c70c9d12f678f80b317c224c449a864e8773192433487ff065901c603883b90d260d4474584bd01f22064746910922061f7c0a98649065a1f9c791875b0a3e1a0c0bd83271c4e171403784b50dc61a145858f95113a266481092710606091c13e91f88d0b4ac46e78db114b2183c65144bd9d1601c41dc80b316d61a4c059825706964ac48c883211b62224c27d819b15e617f21dcc07101660d4474583b901f22064746910922061f6c3ef87e502ae0cb43c287e71e461d6c3cf868302f60c9c2e2806f097a1a1432d81cf06b216ac49181f3048e083417b82c90eee1d3c0f486f519e5196e881832d1d1a192407c87df01660d4437a86cd0dba12d4261865b1c4d1b36059835109d213f41868f308d0b02cc1a882ff038112f605983511e9612d43d08e2687733a2c05983b916d510ee1a7843b1e6212dc26193171e0910ee27584fd23a63c121dcc0b306a22bb47a581cf151212d47ce8f6114ae0cb43dd87a11a0e0b6425e430d896e21b4782419b816610ea038c07101660d440cd80f91d1a44248818b830fb61f7c324832d1c221d6c28f83271c4e1b3425b8b0717a23cc20cdc0b306a20c345b792ad0662066c584875b065a20dc76186850de63d5a186ce8b01660d449588a8b255a066c52b87c1065901c61dc80f910323a345c187db0fbe1f940aa81570f0a1f9c791879f23561a0c0bd85c500de0c345ec88e906b216ac55481f3048e083417b82c90efe1ddc0388e28861b0ee488480f90fbe1d6c1939103065a02cc1a886f124ae389c25b88ef06190ee674580b3178a0ee45b68ef916dd0ee639880b306a21bc45dc893712422cb20c1c1f3077101c607c87dd1d22142408e80710306068239ec2230e651cc60598731167e4ab45f0473181663e7477c8b408bfb247c34c82571b7617f2366cbd11bb51b1e8b9821125011aee579891f0a4236fc6e792350d4649722fec5fd1b9d1246248832c8caf2b4c7a18ad88c531bc46be44dd86ee10a207ac0f524b912860598b6a81b3037c28e80d888d7431413b445b8dea363221dc351039e2d8a1f1c16507c3147491841c18dea35f2059ce8b0165066e7aa872b15021e141b691ab038102ce0cd80b315ea0cb2195cd9f071e32aa0cdc3e106560f8c0cd86e501660cb453293191e390f8e547832b86560f86059932506590cae19581c503363b4c5b988bd06570cac059832d03361b1c7e9432b8166) (ReplayFast.packedGroup 6 0x11cc5f984e909d6145c6c889db04be04a40688cb700a2095c6a79191064644dc58889130ece365c66f870f050e00a461284b084bf364464a8009021e10e46548027075a36542d782fb04be09ba2d7c61525b22a121d6c3f914250e3e64a83ad195200241c7853f826e344a1c7c8231b220e3c6c783b114150eb63bb89da8013288c00489da86f31cec1fa8d951022363a004c00912a9093e12b80b90eb609bc0198d891b1d00266ae81bb1b22002421c830506f20f041e48d8f1b260eb4654803b01b6004c04c825d1a9e093c3b387530a7e09b469c822903ad14fe1c88270875b00246ae84390172044c65b805b04ae09bc1c8c9411af90de60048439075a32a401d80db04ba0e442d78d8f109e284c505837914390eb61d6842b1aba06ec6c88009087202e40898cb700b619bc6cb82571a9e09bc04e8abd007e1dac0488795047e37146c940099aba325400480df195204744a44009992a1ddc654800912a9119e25889b1226d00263bc83a71aba10e46268c510376045c6c88d13196e119c29f80a71666036c6c782570012010c022810d19be34e413881912562089c71786150f52166c7b7477988720c141d6842b0ef225444a782571a9e1dfc65b80a71666036c6c7804306f2213c4d1477f80a244dc04f92a48ef335743bc8439060a045c65b80a7166619bc06d8d8f1b2e011469c822703ae1d3c71082571562353a3bcc8231b220e3c0dd8d8f12a2253c1bc89a28eef32546ae8439023a009c3adc30504ae353c04e824f1c4a02fa3a1c0b91b2a09dc1fd86b68e770fe41fd8d910e630f046c7438d90460e346c8471f9b2e1c0e1418cb68223026c08880be8d9b38dc7109137049e094465b80050aae17941078caf1b2d1ade7118d8e8d4b32dc3f78d4880b316c402c820e871b0fe41fa838c8d0b2fec64a467d9f422c9232bcd2b1a91193e01d91dc887310e45118d13038e27d450183291b1a0d3c78f8a2a8c5301e445c41bb8242046c09181ba8873270421c89f50bf30cd418644798162145c21dc4c7186910e64e08a0308533a1c4fa43ad934211e46c8438d9b2a0e346c741bb996e06ec65442ff84fe363217dc7d10b3e353c61c809d1b2e02fc179ce251579067e62384110c3d066e2fc86a4824b059c6a591ea822b00ec84540b3804a2c5a03ac19b00ea02cc179818115a63cdc34b40b395f62b5c932869680eb066c0598075022a04948c3819b01660bec03a41259fea049417f819e85a71bac6be419f9f3e2c32092c18105a60eb4058816b0876143c66086eb033e07242a3898b19961cdc66d811b02490eb621482d38a5a054c0ad80b10a2e131c054924d15be0cf412b831b0c7e0b1c3758699122e0d940568055251904560cd82f300eb02cc0cd80751682045417f8b4683430cd41d641158a2a06047be80b101522634263851703022c1471387470e7640f40d081151aed079e065913080eb066c059807502b206047ce8fd5134a05dc8b18be1016202e4396851f1d221e040cf8513177e184c13b81e705a619246e791fa80eb060403a8f8b016101d6054926502b210a48b18c2100ea1bac6ae8181134a044c08e8dca80eb01d45ba4429898e145c12b833d063610a43758f328853095c3278cde8167066c0598025162e0bce0ac82f28167066c0128b9d004a2c6c03a8b5502b202cc7c691630a2e131c3248327232a2c9217dc33d04ae0c6c1528dc7031e0bea186c30d075b44b433e43599ca2008c6fa91c4861b341c6be835f1ae50bce0c082af20b21cdc7df42af86763c82056c48701590aa6012899683370abc15482f30336295c5a08ad3160a4ac45848337068635ca0cdc2af05520bcc54382af05520bcc1ac815903361a6419f8191063e0eb4186816f19be1a546d4430d867e1a640c8831f06c2302c28f830c875b334c0b58da905be053428f856f232a059c42d84b7007a45849958ae486b305641ac816b1816334a1acc3591902147c0ac8699067e064418f8429061a0d8466f84391e350d660ac835919be1a546d48d6f054e2dbc34c874286b324dc499815925622dbc0c282a706b226ac0e1932706020d7407980d114190d660bb83ad0e5a46c474888c0861b3cd466684b72016464a179c2f305ff1bac5828d7c85e71bac0b78c5302b2337c34a8da91afa0d6c180867d1afa35bc1798f8d1a921924117914485530abc0128ae105522c54527802516360c34589816b02b60bfc669430d898e009428d92b106b10aa6157802515c2009453682a925621e340128b50855f0abc186862914ae2c1432b467d91ee363232dc15b01610d4e6fa83528caf0d0c328c6ed06c9193e18d82df232918e61a192968853056419f81912396334a1d6c10f175e01ec21483ad06c232348348cd28c530abc18684a28b572a247f48a8a89473e745ee443b816205ac0ad8cde861b10ec52c843b1f3a2bf45488fd50162131c6e981591e661e1c7138a6724660c32237c16b0ce2302c0ba443b887611bc5a38b05038e0d0c2508d09066e2c32237c43b094611bc25ecf61016111be2658b4508de145c25e446f838e145c2378343229912f632487e11c4e20aa251c43b168a14542518eab0161128e1a181c70a2e131c24291cf0d0e2c1428a914d08de192485a867d242e2ef452a44a1838e0cfc1b1443b9f3a10ec57e445b867e4a5a21dc1c717c6)) (q (ReplayFast.packedGroup 6 0x32a46ca83fb075a36421fdc54d07f61de464a43fb889615340878099195236546ae86fb0d6e0e9c1fd8d8f077e364c11687678262179c65b46b7813232a46ca876b0d6d1bee65480271b2a357469c8227257204463aa8719022232dc098c1311a2515366ae8099195236542a68d9103760fe44a8454d8a9a32546ae80991952365400485350df609dc6c48d8f0fca11fa37dc54d192a02646548d95001214d44eb873b08fd153604c8ca91aba097e08e89548133026417d809900763574004853501be036c055827110be0f1c104cd910376255204ccd5d1b2a325442781ed008a353c04c82091b2608b42a6825e841336546ae8009192a213c0f68d4f008a026429f810f03b6166444a8219041235f417182d52426366435e8d6f19be051c0148857196e014455d809f0ece38843bd86fb0eda0b24445929b053d22566ca8d5d192a213c0f68d4f008a026429f854d196e215e6c880091426113c0818a188133002429a80db0132029c65b811700a22aec4a887690e4203bc215844f08f63642427cc951aba365469c802b044e13343aa87a70e22215c29f8d5d109e0e9c43cc4b104bd215e64a8d951aba34e411384cd0eaa1c443d3802b001214d406f82710156036c0238d8f112a364442b88791b2d229e1448cb690f3261c23f8cb7074e12c242bcc95044e13343a8876f0e9e38dc42b45e98b0a16b410f87f30fea38dc3a8820f0002369a2d0cabd0006369a1c6c26b1a9e1f4c6c7838d1b2e168410c8d1e8b43117c1d387d30bd2363a1c6c5a1074e17a410d838c8bd3451c41f875108ba39b22d0c03b08ee086410d809100be352223bd1470e9e38dc71092a31cce352465b82391eb9037669c8d5d007617fc05c8535089604d49968d93045221e48e480dd1a9e026423b8d97211a11fc30d85a1074e17a243cc535026a4cb46c98229089617fc05c826b1a9e11dc6cb898708fe32dc1d383c1013e17a66c791470f5220fc3a7850321d238843ee82530f6617a42004477a65a364c2c2822908ee0e9c1e08ab71b1e1fd43a8914688ef4cb46c9822908ee4c2c2158d8f1b8a49b48a345ef992a363c949802d0b0612c45078ab68883164c6c88619211a17bc220887889cb089c272805104bd228e69c8c9500a235741138d8f252613922c8cd391aba164c2b28619211a363c2f88d970b22353c5ff8d2290b31614113802b0eaa1d5c38887d909622adc65b89871b2d0f7e69c8d5d0aca363c2c8853508fe0e9c2258227005617fc05c8ee50f5220fc3a787550a0643a471b8e210e221f7425887b3196e10044c383df1b2e2af482e88591a9d0f1e10c803b189a314409a88a31b26088c6a4805f261a02441e39222914704d4996485f9b2a14d443a8d910076497c6a785e311460e9c4538d930afe21b442f82311a91229e6c8823f10bd228e29a887508be364243ac03b1b2a04d46c48d8f0b12497c6a788a3074e0f2443a8d93196e384c6a4805f0721228e09a847e912700ec09a8c2a89d30fcc41f445f89d2117422f487995d6113c57748759b2a364c2bf8045014e04ac06e82671a9e178c4368d490512365c55b85a908f61fcc2158e5c90db16b42e687d90ec1217682e928b09e5216e5508d9090b309ec6a44857a0ba352430a81170539213e6ae8d951b220c8c44a84b11b1e32dc9878d131b2604a4483475b853a1dc43b687f71c42094c2aa85570b99193601387190e221d6c05f45e7804e044491e84b087df1c4405f800500fd0c2e6a781db013a1fe4282830b196e04bc4c38d970bca16a455e87671c361fac1be864d22750c2e2c1809d0ff20fbc28280331896313c72c87170e261bf470d8e210ab20df41298abd226e352487485e71b2e1f6c14384e306163632422cd5d19523644408c3f5024200cc40880c90aaa160c3898d931c42334469d8d4e8fcb0e9c39d85890d3a0fec3d388110ff2044c4018d91013a32dc3f28d4e905f365c3818d4e9053224411487550eae1c643ec8e59156e32dc6cb812f130d2046019812107ea434c06447f980664b0c1bd47e587920a0c6c988c91b2d1f8611687f70e1e2adc03f84b11b2e1f1602987c1995e32da3dbc3a7192a04741fd8d95006636441fa80c90e2e1c4c70d8e2106f6155469d87d11a9d0fee01983fb0d3a387406447af9952357408e80331a72089c0eb84e50eaa00145f2479f8506365a3ccc12f01211e566a7809d15790e3e69c81d711220e3a3c3c77908fd030604e803302421e1c06087131b2638843bb8793957a365a3bfcca90066357400485351a721dfc3aa87191cb232dc3c38b2b1b211e1e090824f01911dfe0eb88910432086c6c98d490b263cfa3bcc1391a251dde2d9823f1d391dae6c88027023a002429a858907f60324389871b0e3a1c1c37b8d9708ea10ac21e8cb700a2026c077475b800a2452337c22d023a361c6a780270766160c55b8a150ff2352438891a90c2b09ec65b44e9a2722672060c3af018110e60648e1f17cd03061fa858301810e3e10d8d93071b13c46a443798b3a41fa191c3b50762364c9878d8e84bf32dc0948d12849f0fe41fa8d952616363a004ca230012097c4ed824f2532154423985170266364465483791425093e12f8009049e32a417dc1331a25093e12f8009021e10e4127838d1425097e6ae8009021e10e41828c95071e0e9c26592990aa2) (ReplayFast.packedGroup 6 0x363c2c4802f192a0fac1338d4f0bc6022c6c987a52069022e017800901aa357464a808b1b2e10542cc80a1017e08643ae40bf805e02644a340a18b6600bc2cc8c9503be35740048c4d18a2045c6898cb7087a02846e881cd036a06bc2f98594814300bc2d985990bae026611e8d7c8117104c6c7858907d62f9c3fe88011c6e388470d905d206a35246c9823317fa099c6a78abb16fe32da017cc951aba00241f58d390056089c017808b1952047406487190ee62472045cd5d1a72089c1f58417083636446c783b1107d00be64a8d5d1a72089c015800907d6365433687550e3200bc5748ca8805f35746ca8d39192a00ac113866d0ea21dbc42d800907d635746ca8d390b16325401582270cda1d5c3838be71b2e1d443b787550f4e1d3c38e8e211896313c22584131b1e0dec1bf83ab091e00bc0458cb7022e014455d8d4f05020a646c6832f095a03b407887bd014210c2045cd391aba32541138a93005619b43a78e2105060a246a782430bc605e41288ae10516127a017c00907d635746ca8d390b1600ac113866d0eae1c1c5f38d970ea21dbc13880d5050632dc08b825705020a6424f894c801302fc04c8d5d01ba167c01f80091b2206ec0a8802f040e022c4aa402f81ba03dc00480bf013205441d388451b1e426c2478ca91aba03046c98d91037600fc2cf82691a9e02743ad8219155a35f4161921305aa337c6b7802f028e07a4393816082a303dc65480091b2203046c980dd017e388c1278d8f075e282207bc0090182037405f809904da1c140f6808b01bd00260608d93017e037401f80990b3e00246258c4f089636246c7858301ee32a40198151074e082484682071b2e086411885a90b9a35243f987f51c6e1e8c02c837d250a43a2104c151074e02fc06e8d891b1e026407b8ca9006603046c9858306da112c6ae80090a6a09a41854151817e002429a878681ef09b409a80de818303746ae80bf0132334441e87d31a9e09b46c78ca901ee364442283a7018103de04c80dd017e20f41368ca90fa6363c01980090a6a4cb41e4810f02a103766ae80bf013234e406e8d9101ee32a401882091b1e1f4c9858d93074e22441148e0d0eaa1d5c6cb87190fb2396410f87c0841334e401881bb017e0fd4064812b8e2e1d4c1c740f79aba03746c881bb1a7202fc04c800911b600ec65b812b1b26161411481ed074e082406f80e1011603dc12f420984d6353c04f829d0ee21db43fb8e2112f617320f6cd911b2602fc04c930b1b1e0ebc505412b817e03746c88d391aba026400482fb071a037a06ecd391aba02fc04c80090a6a0374654803102560e9c1e48d930b0a20a2095c009017e026406e930b0efe363a088c42d143102fe64a8d5d022204ac65480bf1b2208246c9822d03da0e9c08e83ac8413276c64a8111025632a405f8d9103da357408e80270132167c0ef826903d21edc6a787131b1e0274710837121362af46cb85b318721a546dd41ed9c46363c1fa83b1141102fe64a8d5d025632a408e8027022207b41d380bf1b2608b43b38c951aba04440958ca9004e04740f680bf1b2608b41d38949023a009c04c80090a6a09a40f485e71a9e1c4c65b809d1c42261c3c940bf874e32a404c859f03be357400483bf0fa2363c6a7809d017e1c5c38987191c3638843b98d3b157a177c2aa8d9706fa16cc4aa888908d218d4698877d053e3b644e041ed992a35740958ca9023a009c04c81110b3e388c6c781511b264a4c2c187e10e2e07a4846866f1b2d07a613480bf013a353a0a8cca90132002429a87d108ea353c04e80bf0e26388455e8d971dce10f410c82330d4904ae0888d5d192a02640f6826d008a450c3828d4f116240fc65b812b02a236440f483d10d9e426c1cf82090bda3d5c8ed42098b3e077c58c861c83d339ac1198d971a921794216885c82a3044404c826d0a7e037a095c111013209b406f8c950a7e05446c841119aba325404c8c4d18a234e41138209021e04441d3812b1b2207a465487af0c9a363c3aa83710b3a22446d58f191b26163c16183c31b3217d494a81e50c7e35f480586730b6e126c2bd82bd242a064c71741e9992a082408883a71a7235740f48d93044e00ac19185c283d304ac6ae809903d2002212fc9c7089e27220f4c3a71a72089c0158c4d18a2110412f8d8f06e20c8c77281e90b1e0b0c6cc85f5252a079431f8d7d1a6e173c6dd91a486471d54388887884bf043c272412b874e043c6ae8d39044e00ac0958ca90f5e363c1df8d930b0a22443f087550e2e0fba095cd5d1a72089c015812b196e12c4386875104be170c6c9425f9aba34e4113856503ae363a088c209192a04446c8825f1952043c6ae8d39044e0c8c1d6c64d0ee60a72191c00908b2284a12fc1111b2232540a8c323141504461048c951aba34e40158099001214d40a88ca904be364c088889084bf002429a8099041205446548c951aba34e4113802b0b2604446d581d703d2163c6c782c31b3243147048bb5001a30f20a8c10f192a0de40958cb702a2228c6c9415180a20de46c78d5d1a72089c2c8847504d610ac0eb8d4f0e9e027c0a84209992a3574104825f195108266ae8c95013200241d683a7041234e46ae853507be364c42c85c2875b357464a8009075a36440dd8323129d0fee1df8e22875b14d423f40998132))) (q (q (ReplayFast.packedGroup 6 0x1c62f28ca91a76048404e81af0ed100e60198d91006e357400483eb1a7200e46c9822900b30444654841b1222363a01ccd39006636446ae8d97006e009c00483eb00b2352410d80711952106c01c8d8f1a9e20fc1d3847680e300c40908805019100e61358070806700dc01c859f004e00fc0048417195210446c780331aba0fac0508d970bd605446c985830256353c04e80c70ff21c5c1d386fd012235242ac8cb7025e41aa048c03f03be017c11885bf01220a1c23285948257009c01c80a11b2e05446c980370b3e00fc0048417195210446c780331aba09a41418207196e08c472c8a311a91028601b80390b3e009c01f8009082e32a42088d8f00660fac0508d4f04d2081c07bc23b1af9028604e82f3018d00e601b8009082e32a42088d8f004e357409580391b2e00dc0048417195210446c780331aba0fac72c80c7196e02740c34039806e002420b8d39195210446c78033004e35741f5838f0e9e1d5471b87191cb2031c65b8005013a353c13d8d49043620ea01bcd5d00120fac6ca80371b2615fc0b08d91007232a409081b51b2e02846a482230b5a34ac07b412d825a344a0dac57f119210e44018003035f1c64062403982c236446ca80371b2615fc6ae800907d600e40508d49044616b407880f6830f0a0c6a740a18142365202bc843196d00e66ca8d970bc2058401b8d911aba364c013803900120fac02b88c9024e1ff438387d70eea061c6a4822309e602d422a829c830f00fc11891dc82c3365401b8d930afe357401c802700120fac09a8ca9030e365c0b08d49044616b40458d4f0506286c65b41879b2a00240138039006e04d465481871aba364c1f585e10b5223243fe88030e0e38dc71087d70e321dd40d78d49044615649518627053632dc6a7833105fd06be01f800907d6017c1188147012232dc087809b0189061e0138d5d0fca1cc209acd951b260fac20981350afe35741f581611a92088c2d6808b1a9e099c6be823b1525058602f8231183104d66c78d951b2635746258c4f1b2e04d46a4822303b216a42f0836d0afe02d446483a90ffa1c1c3eb87d50eea189c346829b066242e43654135826a023601f805f0462023201bc039004e002411f803702c216cc0a88ced0845058601b8039004e08fc0048d9702c2108c1e285da82c336546ae80371952009c01c823f007e00241f583c9028e32dc04d8113018a1c6c6be870710de2f9c2c38d98828f016c3cc4037804e00e441e823f0b32365400483eb01aa099c6a785e3028e05446c88d7d10de484c2c68d991e0e337c65f8587072618146c788011c3600da0a8c3c90eed051e01c8027107a099c11f800901aa051c02b805b0721051e0138c1511250446090803118fa224207bccb70506353c045c5e322321d8201ccd951aba00e46c880091a72162c1f5808b1a92086c05f8d9701e232dc1418d4f0bc618143fe88011c421d4c5fa80030cd903c608d8c07053a38e46a340bf8436162c5f387fd100238dc3a9883b000219b2045cd951a72162c00483eb01160286144827d196e353c2f18e151575022e01c805704f609c44ed40579b2e36440048cb7088a044201ccd951aba34e400483eb007232a402b8d4900b2364c1148e170bc2178c6cb827d1a9d015e0188d5d0b1600241f5821b0cda1d3c3aa87571c421c643838ae700ad0166278802680af39645f3882e807336546ae8d390b16009c00483eb0076104c09a8d8f0072015c6c982290cda20fc3a78757074e38dc38388c90c0a365c2f18d4f050632dc2ac8d4900be023a02bcd39007236546ae85c500ae352410d866d107e1d3c71b805880e32a4c1208d7c80b3112c0378c4b189e01641dd405780be08e4449402f845e35f2013c071005e32546ae800907d6015c6c88123011632a401380c90e2e1c4c37e870f1c42028405f8d93045a0ed448a85e70f8902fe004802f00e2357464a8057011632a401383eb1b22048c06487170dfa1c4c71080a1017e353c69d855701e235240298221041d03c62d985eb0b3e077c14482331dce03766ef80c1850e165205fc071001200bc6ae8c9500ae022c654802707d6364409180c90e2e1bf43898e2101421c741348283116e32dc09f827d0d4e014404d8d490d2e08844be85e708a603ba050cca9192a35746cb905d1a921e546cb8d5d192a3644091826904f632dc09f8445085a25e2045cc9500ae3644091800907d6106c13687051b1e0ec404583d113a9022e016821904663524029807f0e161c3471b87a306f6154c107405780120fac20884171b1e32a4016811d01921c5c38987190dfa386c7108773206a364c0458d4900a6088482e8d9700ae353c69d8557041d022e2dc82331ca901c60178c951aba00241f58d95011632a4013811d01921c5c389871b0e321bf471087070ee62b9c6a78071084601340508ca9004e00241f5811d01921c6c38387130e2e1bf47108ae71a9e351c13e8d4904422a7c38140a19b2a365c5f388c90b0e364c6cc88411af901c61f580a11b2e015e38e811d004e0a0c65b8051013609f46a4822100ae0a64076818700e102865f3905d119216246a48d931b1e16e4119932e8117276c6ae8c9501163644091800901aa2552045cd95005e32546ae800907d6104c6c78589011602846c9822d252624f481a40a1967235f2045c0090826) (ReplayFast.packedGroup 6 0x1de0028c0d0075015e70c8a931b1e015c038cbfd17d6364c2ae822d0d09015e37c8ca88077001469c8d5d04e22a4c013c2270452009a017c00500ae00bc01d40579a9e00040128d95000a00ec6ae8ae104ea015c1448cb7157638843b6829b053e045c08d8c951b22054409a83c680af00ec000802515c209d40228d5d1a9e36546258c4f1b2e35f469286bd1b322e645cf85090d522cb4087829f0eda388455e80a50146138c3ed80f8804f009c6c9403b800200941388ae0806f14c40f0827d068a09ec01b809d19de1b8400a8077096a130c0ff9223002604ba01bc27d21cd00ce0388d27190e08ac6ad4005806e08640008d49004a00cc6ae8005007632a402b8d93037632dc04581af03d9015e6ca8d5d1952086402b8cb7011608f4578408b9b2a35746548001004a125469c40578002009410c8e4b0ee21d4c95c81d68077357400080251a92086402b8d93011632dc01d8121024e076201dcd931a92086469c8247024e00ec2f483a720d5022e00080250375015e6ca8d5d043206d465b81e9192a090457840059aba00040128d95006e08646a785e3000a32a47198d3a800b353c6ae8001004a35246ca8037043200146c985ad0afe02fc0dd808b192a1f2465b4005800a09c46a48d5d006600040128037043208fc11e8c9506ca02640488cb70516365a002cd5d000200946a48037043200146c980bf0376015c64a40059a9e35746a48d95006e178c000802504320a6c0da87710eda1dbc65b87530dfa38843f48843014e094c64a8005099a083c69c8d47008a0fac0704033800200946a48037043200cc6c98d5d033632a4570827704ea03dc0f6ca1b196e000401281d983b232520cdc19b0066364c6ae8001004a352401b8219037632dc0938b2c833700cc6c98d49006e086464a80bf9aba0004012819a8133357400080251b2a353c2f181ec8067000401280370432357404c8ca915c209dc11f8c95023a00cc3b88298806700040128d5d1a92365404c8ca9006e08645708277047e32540488d970b66014c11e80331c09026601b80991b2a35246ae81b5196e000401282191a722b8413881e9192a236c1f58283017e365a0f4c001004a0766048879e836b08640da81d7813234e20dac001004a162c14d87710ede1d4c37e87e91dca075c54f8c951b1e351c1f587d2835f08ec57841479c824172096c7ef1c8d0486055826722090446349878281e3287c5d040b58552255201bcd951a9235740888d93044600dc0d7803f152603c465482750242286c65b8283028e365c1d3873b016904866ae8223195236440908d2b12de04b465b40f19aba364c1118a931b2a00dc0d78ac50afe07a41338d911a9e03c42f183a710d906be6ae82230002009469c8a9304ee17a414d83a70ee23d7437e8559196d00de6ae8223000200942d68c95006e2a4c0488d97035e32a413a811d1a561c0a0d7c22315263654455857f0b5a07640228267036a353c35e8d990bc61d843a68aca806f32546ca857f1aba00040128d39035e00ac01b8d90822304446a440f1955e3d7422c80f1196d07b608b8f28822336546ae800103da2a4c6288c4d0bb60e9c0888c9524160f141e58d911b1e0fcc2748ab31a72108c82f80d5261a0ac2088c5db074e357400081ed152600941038111041302446cb42079aba365469c8271005613343a787551c6e1c4482e84b10e3d07b610d82211a7232546be859910de484c66f8d990bb60f141e58d8f094e12420f4c13510e906ee7168558836b34946be41af992a36542bf8d5d0002009469c802b0b862a4c812875704ee045c3ec8cb70b9a21dc949419b9c5a1f8a0b0cb99004a288a097d1a3025d01662ba837513e20162097d13d0dbd04ae14084ee81bb08c411780dc8233241c6874115866e0cec53241118b321d7206ecc1706c903262dd84c4818f045412540c58c7a0c540cd40a1807e300a033c2ad139d018e086806300cd027625c84f50db5018e031810c812338b482e407180e231ec1168d3480e308a41138c9280b30dcc459403984f20d9201bc123204900ce1d38e1b0e1e1a7448a8d8f077e3642018c5a9192a0fac20d8d8f2526160c4759034804f13c464a400980a2046407740019aba00cc6c880591b2600c401c8037004e00241f58001195204840388d4f013a031438c8773053a08641118d4900be3062038c59f007e09a41418207196e08c432b400187d6106c3828d8f043208c42c183af1a9216b42e687f30fea38dc3d1820f00020dea02cc031007200cc6c88037004e357441e823f04da3b9c65483a7078a20446c740319a7235740188d93045200cc6c8803700120fac02c40319a7235740048027006e00e40488d49043600cc6c883eb00e2353c0508ca90062048406487170e261d4c7108da70aaa34ea050cd5d0122352410d85b307d6106c6c7883f074e48da048c5b30b2617ac0f082391dce0a2406e4071807200cc6c88037004e357400483eb00e232a4018812101921c5c3a986fd050632dc13e8d490436125a038c1e30b66164c2f58c4d18a2103c20e876306260a0c2ca8d7d1bbe09047734039806636446ae8d97006e009c00483eb007202446c980a11a9e1794038841b0e0a363c10c8231075e160c4368d48814300e401b826913b502460198d91006e009c6ae800907d6334441e8d4f04da)) (q (ReplayFast.packedGroup 6 0x45c00080251a9e3ca414c855500ad00262d980050bd6164c6ae8c95196e045c0288219005e00dc01881e3001215ec4568e6b016e37046ef80770c6900c60518d5c805f35742d980050b26325402685d280130004012800504d609a40608299195234e42a98b810ee1000e6ae8003192a000400280091b2608b4022802f01ca0a240508d97158a1424018896f023a048c6548d910a721c1404c88770fba34e41d38d8f1be207ac7dc87a88063070c81d8a3a805f01146ae8c950012364c1168003000200940028cb7022e00bc6cb85ef12de0a843b8875300fe00e40188411027d00e60778004805f357408b8051045a000401285bf04fa0a1c6a7809f005e35740008025000a1c1401c8ca908560372022cd5d192a00246c98003011601146c8812301c50116002800301160a246cb8d5d192a00246c9822d0002038c087811d1952344c053803110ee026406d8c5f211e01141f384c902de267a071cd5d045a0004012828505420d943b8822f0ea6038a045cd5d192a00246c9822d0002009465b81170116365c2d485ef05421dc43b687f70fae03c46c883b5085a2d4c55b40f19aba045c1168001004a0a843b88753000a104403f80ef8fa2038e2e18d388117357464a8cb7022e0024045800281c3026c06ecb791c9502966ae8001004a353c04f80ef0e3a391a045cd5d1b2608b4000802501ba00be69c80e30b85002600180050b72164c72980030b72357464a8009005e3644091808b00ca0294001408b9b2e364400285930b7232dc216808b157237e42eb402f8b7200bc65b8065014b08dc1428364805f00246cb80050b2616e46ae8001004a045c045802f0bad022e11b836504f201fe6ae8001004a1ce46a74009800a022c73740039a92325400080251aba08841048d490006029464a8d5d0442014c00080250012364c2d680e11b22048c1da807e81c308840298001004a0014060810f023a06ac65440c19c82083a004cd5d0442014c0008025000a00247738d91074e048c03fc927000a245403f8ca900561c1469c40a5992a35741108001004a32dc08b80e11b26029406040e19aba325408b82210002009425240a59a3e0012026c11704420004012802f924e02aa001c003043232546a48053000200940028d5d014a364409180bf1b2e01346c98247076a00bc1518ca90b7a1dc205fc123028d013600285b30bd60a2c02683670c6a040c08581cc814b001400182191a9232540528d93048e00bc05f40c1828e365a05fcd5d1952047400080251c821f8a052cd5d000a00246cb905d1c6e1db400080251aba029410c8005017e105c5fc8ca8817f11ec08585a2814b08640878298801317ac21e85b3009a18d2001c001004a352410c8cb71aba325408b80a51b2212946c981471b2e001462181170bd601342d986350ba610ac1d382990ee21db4387871d0962000c00440ab874e0efc258802d1b1d029665b80a50b8a35246ae8c95022e0014621821900a6000401280ab0b66174c1d383bf1b1e00b449440ab996e35246ae811700a6312c62780051b2e0a4414a905d184e1d7c6548721013603bc217915c814b35246ae8c95022e08640028d93048e00bc65480a30b4a1f44208929281470004012812d1a9d02861428366813b00945054099882e11fa048c5bf03c218cc0604085826e00da03bc6330042078c0954073974e2eac5dd844d179101c61968a1c809b0d141b28633004231242c984ef1a3e0ff402a8577010a0b1201cc5eb03be167c2ca403786e60dd4604402fa28643c438240278c1e2882002c005005e09f40138005006e00bc117803900ed00de002802f04fa0014013802f012200dc6ca8d9700e20134566827904ae363419b8aa4809b00140178615005e001413c8d95000a00bc0138d5d1b2e0004012809100e2099c6548113053e1dbc3f4876d0e3a1dc43bd80991b1e38d4026809b006e36341b28d2505c20b546cc8cdf1ade161c0cc82c917ce0cdc19a83f917be03b4039853680e33574000802504f6386465b8d8f013232a409080ab17fa2fac0388d930abe17bc8ea874a8133162408986f71c720a7a048c27d0122099c6548001004a36546ae8d97155609ec65b8113053e1dbc3f48c0d1b2608b44648c9507d61cec3a140918002009457040278122009c69c8d95005e001410c8d5d0002009413c829b06ca1dc411a8753099a3252048c02f000a09f403bc001004a2b84017800500770004012827b04f2095c6c68b51239a0cdc0788a6c804f34e46ca802f000a009c549827701722b1400085091aba2a4c2c5827d1b2e17840128c4b189e0a6c71d82570ee21dbc55287530fd206143458cad095607c45f3873707da109a013cd39004e3572017c005005e00ec10c8077046208bc64a836501320a1465b4077807608640178d951a9e000401280051a72162c6ae809100ee365a045c2370115024614d87710eda1d4c71085a080ef01dc11a808b850e0d9203bc219192a026445340578ee21d4c691403b9a9e00040128d95000a00ec6ae805704ea022c1448cb7157601dc7108d930eda0a6c14f822d021e43d464a408b800a36546a7803b1aba015c13a85e303b600040128c4b1b2e01dc6c9857f0b52022c56288ab1c760a6c3b8876d0ede1fac3eb86cd0fd21a246e2818511b22f9a045cd5d045a325400282fb0141) (ReplayFast.packedGroup 6 0x2a6a098c2ef24920bb2020c04102621a4c07c87df1e461f9c3ed878504620044881832d0cd2147c44e81770d0605ec0a985c500de3f4493882ef06060a94864824682630044118802b01f21f7475785090a6a1a2c6f280b90d6217fc8f783030381028e05c88071331010600880f90fbe3c8c02082310a6a1bcc1dc86bd0c26440c1968695193e0b02020c2310022142429a8525004a1bc407c822b0fb61f743458de502de3b247578c4b065a1ac406e83f107b2028c28e80f90fba3abc2848535004a1a2c6f29101202e02e409886b1000a40b40a986490bfe07542548f050272010426484251c4611aa115c025045506ee06a81ba846300940088ae0845f3d54196422b9fb22e8a112c9191e4625dc7d684c9054a3e0c713420f9c3222820d7c17b00de1a0c2e28faf044a15c44ff83611a8104d60e1834322c204d463c41998d161b2c41a8e910f223abc0d7401183320d1c105820f0586142411780551596004411589ac845f06f41078199068e082c94b89ad0a122b2c115c8df1abe0ffc5e08457176244545e6420f83320d1c11592dd041e014c1b09150841f0664115820f0db203e43ef8f231f8e06f4549422b841e0b0c115805501f21f7c7918fc702f62a946f2811d0b8108ae0de820f01f21f7c7918fc7154a37940bd811d1aa5083e0cc834704564b7436c820f00a6454407c83610fbe06f46a987e71e463ebc4b7422b83320b0c115805501f200443ef896f0fce3c8c341817b045a1702115c199068e08ac94b8991030a1a2c07c8de522023a5c3ed80b902a62d34324878f05da17fc62d422b868e083c4bf42218cd6059417841d7995a1a2c35880b904b500461a3916118f21f340e181d7096e13ac535864900223f4c682832c841f19d42b340538912014c96e41998456088428480f903321f7c791822f25623f1c1078acd1ea22a92117c0f90fbe3c8c115819904423f1c1078a92845714d437680f90fbe3c8c29a817b00de000a110c22101f206643ed87df1d921f9c791820f04564ac40eb89911e7226ba115c56712de3d540bb8fe3065a054c20c899a84430d0c2848535036a26b44d781050fb61f743ef87851be21f9c79186ed07fa3dfc4b7832d1fc61a0c4cd84c91ea23eb47138991054a3e0a10fc3430d5d083e17e82098fbe1f9c40440dd8a2a0372103d1ff15a100de01b8fbc83e313b41394127824e193a0f6c41b06f1001e003817683d70dbc2ad41e9844a28520f0c2fd2269076e28b82c683b30b4423e41d798f2458427584b71032440c0a98f050161066632486690331041e0858021020d07460fe82f1008609ba0a1c037028603ca0ddc52304ed06d61a181c3033506be3438185063a3a04246830f054a19242ff824d106106ae3768d1283371bb41b341998ffe02c20c3c51f0992389a0bac081132d05be0ad910082a3445c536414786764b0209dc633143104d627584b71a0904c607c87dd1d222e4c0c28980825f3e9c80b412d834a4c0a095c6490ca60f8c058412382a619241f080b08243040443584c1037d046e2648c0082271474803407b820a01ec39a40f781321a5a078c34f0c66042c39140ef891e11ba076c957129a252c75a894481c7270467089f481c30d2c8d040dd8d16061427140c38d8a318a028d1f300a1030603a8a02817f00944e040b7804a284a055c33319663dca015c02b173d02961a88b5081473ce45c5408f906645fc030c08f00ba01846fe40a193da027e0b58174813714a47f24099a12a2134708865321e60cb2048cff514d9022e51689c31f3e27da03fcc6d19fa08ac675407787160f94011405782ea27aa029c28307450146623824b04860efc2dc8e0e809b453452a4039869e03fc01c8bdb01a20f5a022c16b13d205d450e403b9f0a270201cc0ff027500c60128a2a805f00945158eb7138100ae0128a28801314343298fa8800b00246ae8003192a000401280051b2608b45554005805600247378004805732540048d5d000600040128d4904422aaa004cd5d0006325400280090056043c08e812319523644689841703a2042c23d402b805e00ac6c88d93000600040128c95076a2df41e88377132e2e64004800500622e3c2278b8707020cb45708df30c262e7a018c001004a040453688ed1a2500be01782371af900be0158d91001208646ae8003192a00040128d49017e365c570818700a600040128005053203043b8876d0aa6155c3a98e211a4634ec69c826d195100ae0048003000200940988996801335740018c95000200940028cb7022e00246c9802b1b220ed45cc899716fa04fc1e8841b0d9e2e1c1ce916a805700246c98d5d192a32dc08b80510432000c0008025000a00ac6cb85ef0b522e6415084110ee21db43a98e210e3a1f5c01c8d4f0bca027c12a86271daa03b2015c02b192a32dc13e85bf000a17ac6ae811700a20864017859f014a10ac0488634805700246c98d5d192a32dc08b8219000200942528d48801332dc10c8003192a000401280050b2600246cb8031046600bc2f8802b1b2210b45c7803b088a1862015c005005e17c42c9802b082e09ac30c402b9a7200ac6ae811700a200040128ca90136392c07087710ede10ac387871501562fc406140319aba32dc6cb8c95022e00040128d491c822a9a004cc95196e08640048d49046609f4017cd391aba)))) (q (q (q (ReplayFast.packedGroup 6 0x14247f8903b00da493c3ed87df01ca054c3c280df0bb6000c0898543230a170408c8d108227176c29a847f08be34a468c40df8fce14d400881cd008208d43f680df112e1a0c1128a92808f0cf427c82570596495c16c82d705aa12a40cd8f0504de09c4023869f095e106c96640eb8a6a004400b81cd11a6010206ecdb12575005e284801700f701bc036c7351fe1005e00b8535030214247f8903b0fba0394748821f1df5000e29a86ed00050196165925705b20b5c16a804f89523c14898918d0b3a132474c4017808208d429a833d172243ac1b186ed002e013c02fc66318b9013e5c88059123e0cf4027826104c615ec33581fb04ba307a027c0590d3e2cd448f8487232221448b881f9009e0a3c12181fb13e1013e10882331f36008c178804f1b81005e29a86ed00b203ac34f812904c6005c7c1805f214a191c4f8866b00ca0bb202fc4b51ed219ac06e40598042040c02c40178a6a1bb40758129002e0ad4131891f0af619ac02f82f100cb054c731405f856a247c131857b0cd6098434f8b3505b6175403d82030226046c25984b5096e008c8b990a500da18cc09c8ba71b01005e18b826304c2247c34f8531090e142413e821700ca3c5400b805f096a3da4335807b05e2068477b8385081a04fc69481b68343142428e849d0c3639ec2d3813f0b8a06da094c5350dda1a7c59a891f090e464418d8851056a083c094828d051e03ec08189f104422a0a094c5350dda14c4035821700ca017c03482930daa27c462c866b0bb60bc40a9850b01720b945c440eb923e03ac42a8ac119de04a45b240eb8f760ad412b87a1123e18cc31689f1004206b4359866b03fe408405c8137026646340a983390b5e2e9a06ed2d305d501ee16d9308808301040088a8d186e2dc4020c04101d601ec008914f14b10106075807b008204143ee8e91195a1f7c79187e71d5e1f6c3458b4d0a6a0044284852503420fc452480dd03ae1a0c0bd8c31045a0ab20d0c01114f103ae0088a6500f749fc03d927f01f206847e483270fbe3c8c008853501d607348cc82ad1f8e2642075c7db1c2240f43ef8f230fce1e1400885090a6a23844728adb0d0605dc0bd85c502ae01bc00383e701d60ab45ae853b171a2d5a0d0c1ab034214d437690ed1f91087e1b08002812b07cc108809483573fd45b940959f360bc2020c04116e2010404a807ba23e2c2a020c07b008202546708b4280f749fc020c09500220104533911f1499010604a8231012a010411a801117d2453c03d8a50812b02545b88095186e08f204ac041021e004429a81cd012a087c07c8fc90fbe0c9c7918fc723320ab204ac1ab0a6a0044020810f039a02541a2918e812b08d40208be90a6a004408781cd0a12070407c87dd1d223abc0eb8629012907060088a48835714d40088041021e07340d5404183822dc412f8181038201040e0911d0022142429a826916ae14ec1334269a36208d2133c2ad00aa06f212fc01114ca070661b8011151a070411a83eb00222fa47f791010c92054c12f82a505da0bf42ed85dd1b260d84688425f830a03e43ee8e911d5e1f6c3c7868b121909766118f9a80830104585425b8d3244ca12ac27704ea07fc73c4253949a3d4452e425184ae330a127c535048f0cf432842418b2609c211ec011151908ee0e688d2847337c47bf42378a424a2202cc56300b100fe01f803d05e108d688180b0846300444dd8a5a843f004453241c1802232ea07ac6790cee36ec3498783113a1b5407a413183ca3f32090c0b30c7619ec32182ea816715a44108cd88023442400880b322120704008813101f21f7c79187e70fba1ecc10f81912026048429a823504621a0c7aa817b0b8a02c403791b10992423c594837724a606cc5984235838203e43ef8f230fce1f746f88011024214d47bf80b1108e1a0c0bd8b1f0b8a01bc8d884c9211e1374593421fa2120044098901302422624881821f016108c64238b20843f2d0c5858905108e2c9c8d88b1e830f12d433b8e68826303e43ef8f23222204c20b8c361049504c60b8833f032204c434c831f0022440c05880f90a3e2c143ed87850fbe0a9479187e70d06389c17b84c9041a43bc90b417181f21f7c79191110a120044090817101f21f7c7918131030e3f6410f418781f21f7c79188471eaa061c591422ba04643ba10fc8471eaa2c0c0c3c187016107060908011131105c64c28f51131904c607c87df1e4644441a180110a6a1bb45828364824709744524121a2120044059910903864b8409881c314c2048400881c302620d1c8a682b901f21f745829013165e048c5858b27030a1a2c60888d882472c142848525161a2ca40c283db1a02342460883090f9d0486008813101f21f7c79187dd1be20d1c80981c3024200845a188cb1efe3a340bb812311ad04c6098801101f21f7c791802522222c5a098c131038600441a19161096e05c4673813482e3302c1b1416f8c261af2098c79d043d010607c87dd1d2226ec3fd8b70806f04d4058401184620104958823100821b6429a8011006e07546f740378082064411880110a6614d41a488ef25c203fc12b92571b6212ec0b89281052630641098b651bee034409b8036808308c40088025008203e474687db0fbe206432487850fce3c8c0a9868302f617140378131054a0bdc7d6820d20c2) (ReplayFast.packedGroup 6 0x3a443c88ff70ad6054c0d84225802e06ac37483450316089403c818125b6372c98e8b5c844b08643748301068a21244258f6109de3fac058898f070a1762110d11313b9087e10f89c5035a251210fcf9f20ea25620c5c1ab002e087c0ee89f51452270419a818b2162025c324865302a64934058421f8356005c1ae83610dd227d451587bf066e3ce4619821b906e083e1118fca840727dc74d89f883f73e7458441ad9e7224ec41b41ab835a06ac00b8bdd134e2dac0c291251fd63f1c0588bab0e5a46c45d441d784320c020d6ca230357005c0208a29027e01044aa41a1945a1e344f5411b929a04fc4fb40fd93ee447c4ee40dda29e27a2066c9bf144a27cc75a89e6808f117450940438dd607241b34017867a011c00b86990235005e19e80471bb637ac0c98b2504ae1a640098db1002e010c18082b505aa44c4068807f051a029e0818021179501fe10a85f680d703440b38998802f068402380170a361bac0538f1a802f0cf4023807f03424af402192b1164a005c152806b046a28e49078ac880ff068403f80a785b20b2a03fc33d008e4ac40d080170342073402386990026227402180b11bb6095c5928deb15c60b54137839511a201fc7378d1f236901ae06e89ca808f011c19e8b9109f2095c18d80fd04ae0cf418d81a105aa09bc0218047172206ac138806b014e0acc06685eb035a041c085818923c218d20d6c043035a068400b80b104ae0cf418d82d504de02e40eb89cf14fe28f20ebc043035606b40d080170162095c19e831b03ae3d844e841ad867a095c18d84f91722011c0d680fd839207ec43881a105660b545e5885504de09c494080cb0bd616fc07e8634840347445b441ad867a095c18d8047008606ac0d082b305aa09bc138806b014e049c06682892281033612b8ac1236a47840c4821480d70a4c14685bf0bd601ac60c86351bf603320d5c33d04ae2e440238043198e1a7c374891f07a6418c36f80130602008433b862d13e206b40d586b283f70d04374836683f302c40b590bc83df10443804123a2ca256a067c195019d03ee2968e571271033e00c8122808f07bc0fc80fb032231e44d48043158e01e4497833f04ae0c6c59b86a123da0a940238db10602005c16a82b302f602c413780cf0e56056c06687851ffe0bdc635821b18d107e602380430602005c25e404783de03ec19f8047144a289c12b831b00860c040ebc257002e0b5405882710a1a075a0f7c0fb00220644023804318f207bc0fc89cf12ae01e40d08017200a02c20fcc33f04ae0c6c02185070602005c16a80b104e2075e2ff81d683df064463c8011145a27444ac813f8ada041207dc04704ae04fc07d833d063607bc03a801705aa02c4138826f0a1e17fc05c81d714fe2a220f7cbe1151649945a08f61002e2f5207dc9bf067a0c6c1528a2701f6289209fc13f046a005c0d0418f85ee063c364413f867a095c18d82a5008e04fc0d0801703cf433405841d78d0e194c7c490088343010c180413f945a483c4e140fb86763b3479e40dd87ee274200ec03d0249004e00e80130016006406e40478d3e2cdc02380b1068236c434f804304ae247c899831b032603ec36f906307a60d9c08d862d0cee3a7c010859523da0b540d686b3039a09c409b8133072a347c2d780731922171c6d08da3045a381a08cc0b1046a140c7bc886481f70d0412b831b0d3e44cc0c98195123e011c0588db100860d840d082b505b20b5c16a8ac113e209bc13886330ac602e41ca8d1f0a4606ac07d928117f6046403f8a3914fe272a03fccbd00fe08a41138c72823302c411a8119016232f409f822900fd06ae0668c19248906860238c0a833728644e08ee112a904fe0588fb31b5904e60588235219a28a208cd0cd139d011e34f8b37008d03ee07d9173019608048984065967a128c511404780ca0734021804706010196021830106820192021c17905fa010c2638517115e046434c813e8233010c457817905fa04e2021c04325620462021c1190086288c02189c1257a010c87c8a2a8253270409490f9223e28b2094ca271d7e289208cc04300aa288c88f8a2880870cf40218129023201540cd833f068222bc2d5419b85fa05e409c811905fa01d434f812902322cdc5434129867a04a209fc11b022504a6021811905fa04a41a080748253046417e812900e904e67998b2482531a7c9a0869f0232046c34f805505fa05e408984c724ca2f7208dc257226607bc18d4119a2120152089d1951c92464a021c1790a3e1a6417e81131b9e227402187d100ed010e34c8119024a010c89841198a3e373c4cc913082271a6432f825081bf48e4057407ba59a315203bd19103ea49c46a5907c809f095c8c8804e809301040018235002214d403d834101be0d8c0e683411b621a7c12b913300b20c6c0ca81931d3e45c4852862d01d6012403b40eb85ba18fc223407786821a7c899819304ae0c6c74f90a50c5a36c40ca805922e2464448f85310952465466184c90ac2383c7028d8b042201da06fc041002214d411d804100f6000c11a83411b621a7c12b913300b2464418d819318ee013c024c435024a01240f3404f895238d4027407b849e010200bc33d04ae0b2c92b82d905ae0b5478284a904e209bc26481ec8007142403d8535046a010400b8011039a03ac023833d2332)) (q (ReplayFast.packedGroup 6 0x13428d86eb029237fc8af844b1ef2282c03e8f5f14310136514804d015202c432991291455050e00d8037015202c400b89f50286010c19391650dd6005c1144143802e056c8158b70809b07243749072806f0134562804d0036050c0af8301038600dc496892b066e30cc79c88370f120be41a186b903fa03ca01bc04d006e2f7a0afc04d002e2daa0a1c04d006e2a1c00b812396d63e7c5ef404d809a00dc0088017024614247a88c37151d048e5b9911714c9013651189cd003600dc18080170202070c4fa8a2b066e3ce441b878905f20d0c4448885009a30cc0fe86b8820328ac01cd0f9138100de624801b002e00e401b8101036a01044b54101806e00e400d8101036a005c020811996da2f847cf8a88820300dc00b8039003606d4020808702022a2c19b821b18663ce41ae8837041e3572080d1fb0619021e5318ff516dd019e0208074806f005c01c80410036019c5518ac711520ab4892803680cf006c1808067068e070c53087cd18f2458401088d709fa130c0fe80d10dc609bc13e8cc880cf005c01c804116d617e454340398036019c0da80670036288c043888d0072140c01b40878a0e019c01cc01b03860d1c08080210f9a04d407f803911ae050c043844b023104061a381c30202057c0df84fb09823c242218f79036d019e00b80670066048c51289c3212a0cd43a38c0f0fce1e2481181ae8247288c93f89c0812f1e3444781348067005c4fa401b812e05b400b801b02f20bf402a88af098e1a6c01986eb04164bb434a82bb024606141538d69066e0cd40ac81771dde1cac39684d50a261e3c3c0831114fa0b3412686132381048e0ac8123089605dc395872d1c223f744b089b90d7a311c3098377210a297a091c99514d205dc0c0872b0e5a384474890d11f262d842318b5a806705b400d81790d3622bc17e8097002e07c40d8401b812e05b4019801b0a36083418082310246131c91792ed02a60d443158a3e824708c404b820d030a05b400d86eb006602c411e833703ba45940918fd30e5e19240b78a34847b25c47e9872f0c9205bc55a4231860205b400d86eb012e1a4c8508f570c923f4c058401b812e05b4019820d003608c405884c70a2e089c1a88ace844f089c5024231a24a3f6c567401b841a025c0b68033198e006c51e9125140a02c4113c153249a1924097401b82da083419a809722ca02c418090950e8e3c8c00d8176841b005c0198aa4812f05b41068179098e22bc02a82fd002e089c10592ed04621e3404b42318a2e131c4fc813d136d089e0b6820d02f21a6c28b84c7115e015417e80171e66473c24289f503e20a9c3c68a2d0caa455433f8d6f138a1a0440b83610a221e040268a171b66054c31741f1898e145c24291cf090e14b466386e9002a1b7436f81870712052c27f85f303e2101c7b4840903ee09da0c5d11f13ed05b6113805505fa05b41189109031508c6113816d00aa005c4fa8ce10f1a27048098a2a844f05b40198017041a0c041138ac5002208d428483ff10323fc40a987db0832384454e90951465089e4b4896d002230dc4ad420d806627320fdc6e71a25062e03a86e7263e344a0b6c033002e05b4020818b05fa2b120c5c041031601540ebc159035628145ee41ab83f62db20c5c041152a2a8c15f8ac682db00cc0b682fd139905b600b8033139a27d402a81790f1a01b40b6818b144a289c32a90c70d0200548ac88170a021e040c381531b65062e3c682a7229e28b41a386451add05b6153801706ba0d848a682b91a0501b667089c0806700cc0eb806d02da089c0d580790dd6146c00b84331f8e1cac39687851d2208a40c2833705f208340c58231038e0d0c895880d18e108c6375821914f2184c6e888f30d7a349447c418b9f261cbc0c5422983ba29920d5c03300da089c37581ab1f3e07744b141ab802e00cc0eb806d02da312437581ab03ba2582113c0170066075c03686eb1892089c5b980790a3608a40e3912b101a31d2114c07902f61cac7089095151d089e62489ae835730848b191650317054c91780b080db05b400b818b00da06b44d380111daa258a036c99116d601e4036418b806605b462489af00f22f7c036c50900d905b60198017189227d451581ad12a9025e4ef89ec8067005c04b8033135a2dc40d68be28067062c28a8097035606c4113816d030a01e47f6815302b602c426385170d361764926815d05c607bc103857300660efc8f1416d802e06ac0c5809702da07740a3416d844e005c0d5818b012e06c41ae836116e6051c0c581ab1ec202c42ec816d044a0dc441b804d086e4002112c1fd0016131c28b8224828f2dcc343814714c9089e00b81ab0316025c0d88991044e0774114835b0436061400b89671efa281484a8c210162054c3a2924d1d221e44171856a8453068c89280b0844f005c04b899106ba086c4d742258a5e037a10dc3371e7230cc10d8d58836314d403a40978356331c0d88a8d002e062c0d58cc70dd20d140d8822504320c040c2833522ca025c058801b82a6006a112c99314ce01e40c08dcb25b6039458e8b5e836306ac10c8301198e062c00b8515036229940c2822500f23fb40a9865b00371ba41a284c70a2e1a6c2ec924d02ba0dc417184ef03de006c06f4225998e258a0d8c225031606ac10c8301066a42548b287450162) (ReplayFast.packedGroup 6 0x15cc03d80ae804700dc95b81f3002e008c1f38089067a095c59289130a9d008e00b8325067a2c944338b64804301b4019852d006e005c010833d00f213e412b8b25019e15142a0854709163ccc011806303ee07d403280db04ea38c48e8916e80cb1ca420f826d213d018e063826e804714b401181f70481008e2e9856909160af40a7921c804300cc03681c7002e00dc30b852d09960cf45c88079164a033c2a3848b00c6020c01081f703ea035c032802304260e7c0a780c92369035e1b98371079900865928f33019e095c122824b04e209bc10988d10c220082031cb251e66033c12b85cf0ba2018c138826f0042080406d4021872a182c06b80210212492c032806f118a39da010c0210c6a019410891b4828304ac05040638b9e2c9424580cf04ae132c29681f5047e08cc0a08f6d236a0a341ce8062825704ac0c441418ba2173c592848b019e095c265852d03ea08fc11991b5051a018c084924b06e20192031c63500c615bc1cd412b867626d2041c08307a901960678df51ca2008c18f82b706a500fe01b81f3002e0bc4175803f209e051c489403380ca00dc00b8033028207cc0c5818d02a620b47ef80b10c9233642b08569025605940a1412b82562fa40a4418d8d1606140f982e905e20a9432490170956209405c878f193a47e20c5c033028201045b54189a06220dc3f38f230f1208aa0bcced114b90196019816d00c905be59b81cc82db010400881cd0269057e4a68f5112b100ce0198a22829b00dc0f9801705e2054c81580b102ca051a019c017006e00cc06e81048293174c2104147806e07cc00b8cd91e06050e8e8854a81fb0bc40a682ea81bb1f7c87d8208806700dc0a0821901ba21f443f89f313ce1a2c1538655218e1a0440a8817103a133c26b84d10f0a1e3c15587811d5e00cc37f40dd81ba03f20a0c0790237095c08d92dd0dd9046e00b823a819b36c40fb81f506b1026600b833f06c902363658741106d00de046803702362b3c4e780cd002e02640e38a3d06763d9c8cb87411531023606680370132071c51d8037011a046c7fa8acc823704fc04cc08d019a073401b80111589023601b89cc80f3005c87540378282023409f8079019a071c08d8017006e02645b881ad152102666be81c706be051c6b98337151d00de0c0809916e20cd401b4099838e02640a34141811a04fc03c80cd038e046c0a18c2112c504fe00b814080f30cf459282a5027e180c03c8fc70e661cac1118c2e827f023419e8017164a0a9430b80cd038e258c90789ae811b02340938343002e1942046c11b024e00445ee81270236004400b8515027e1b645b58d53030a05244d38eef00f204bc0a9808d191905264d380790e7a350a09fc127023600440324127839a033208dc0cd0292046c0e38a2b024e0a9410f82cb13e9049e90789c0823705240668017039a0d0c08d8953144e01e4093817b0e6606b4395822313e61e1433e4127990a355419b89f304ae206c49281270c01046e06681cd029228a41a1813f0d0e141c7a8810502361f6c12b87851d920c6c152818e827f256409f8a2c811b02345034149802e05045148a23027e25520a2c9c1020a1f6c708909513e9050e00b89ad028620548638989132201f44d741439c223b24861903112cd05063749188826b005c8f840d58e82452c5f040cd802e341a04bc19b1445024e1a1801706c501f628a819880db005c469405592c21e344b340438a0a44ea01bcfc71b9206a2019c2f706220b3c35685b10bc61d842c587f0803727c43714017803600dc0bc80a900aa0bf400b8043038601b4019931f221201d2036c05505fa016e02d806c808700dc02a82fd008600cc88481fb00e900ce00d803702f2015400b80332026025c4348134806700dc02a80331892019a021c017006e015400d81790152010c03e80410126033401b801b02f202a44978134819b005c01b801b02f202a402a807d00820afc5b5409382b221cc8068a8680b7010402d81aa80fb005c01b801b02f202a402a82fd00da04d44408869229e2232036c0cd00da062a021c03702f2010c47a801b012601f4054805505fa005c8848cce812700dc00d80d50c2605e428e8e65026901f601b80550066019e670878d1389010e00d803702f202a402a82fd002e010c1b0835b038601f4033812880fb03548fe851d090e14c400a86dd0dbe065c33c8677030e06ec1c4814b03ee3a52021c017003600dc17e805502f202a4021807d00820afc5ee407d808206aa02dc2bf1961010e00d8037002e03540218465238d010e010817913ea015417e8a290d0202a42838135019900de02d801b006e02a405881c9139a056c03e851b0dd6010c45d8dff22be0c9c8b28343146a28cc2ee83b7146d01f600d803700b6273405480b11ec22b2a02dc01b006e02a405881430602057c24081c900b6010c0a483270896459403e80930b960ef2049c51b039237fc021834314e101f60e4851b1bfe22ec5d2807d1176072428d8dff24fa052422586eb22be3d7c0ee8a7680b7056c0e4816d02de449402d8bc11a7e2ec202dc47101aa05040a2805b012607f40c4827b199105be0e48dff1c86139c7679125178244940c28be3179a1a440c6416d82b6072466386e9268a449c1b3832722ca449453d8d3f14e5057e0a1801b006e02a405884810392))) (q (q (ReplayFast.packedGroup 6 0xad410b86d50c6627c4034876507422e9c0ff86b30cd6028c8c64021944628a40108144804707cc04a80fd04b2218a010c015002e04143ef87e71e4604e406e867f0d0605dc3248f792362054c3d09020802b002c00b801506ca0c9c1b481c900460084019832700ea3f240bc8a5a806726d44f38c0513d9008e0058017002a0da40e48021004601d400b82470081008e005801706d207240944021802e462400ac0150dd214d4010807513d1008600a86e90a6a01d400580a90162196400b81c906c60c9c338816b0142015c818850d104d00563768015001615e402c4015802a00840118b090bf2295a011c04113d1008602d80158dda00541a0802104ae4ba2010c6ed068200540118021167a005c005803d1b623fec0fa913303261b1c72840218046002c00b91f10dda0d0400a80131b6200cc010913304ae247c27581931986044c8b88561099238142e98211019a05c2010c1e7004100ce00b800b002a0d0401e8033006d00f609280d103ea44c2019c00b068200540098db1002e3fec0fa913304ae247c27581931ca201dc254917104223c0c707824880471bb401e8b3d0016005c3768341002a00cc4f4803f009e247c21a801d0046395410b8570807f005c54c8049145d00f600580170682005401b804f024a03449474037813e02c2019c2350089008e09280d1176d006628f86c08017002c00b82d3003200cc00b8037024e008c01e803f035a2daa01fc01716d60cdc79c86910f1a20dc04687e71e461e241158a94807b00444fa83370079008e093802317be00445154037803200cc011803f002e014401b89a70022057c4a684d5066e1e34046894a806f00dc4d5405192ce258402a83370d2202344af403f8016005c16981a5024d00ce005825b00f21bac8cd4019812600fc019800b00322a1a01fc033002e002c62488d306c60d0c54789c11fb2299201ec6910f1a02344f4403792ce00444ac4033801600cc00cc6eb003100ce011801711a60d8c1938033218638443ed80f9024500ce51590f91445008e624800a8033005c1b4400d9916030c08b811d1931002e00c801700f6002c011803f0046006401b800d0065002e0118019006e00cc0f9803500a2151401f84870106002c112866b011e00f201fc0b100ba00dc01981f3002e3d547e987090c92207c17886830e4a171401f83e680a300640118037006607cc01a8065098e020c00582250cd6019c01e40238046006602e80370066006400b805106d20ff404481cd064e01045b6834701a9014600c805d023601045ee4023804600ce02e80510066006400b8099161a02b403d8a5a815b0cd48b28478813302b404c836506d20c9c0e38a6702b20872056c09906ca0c9c8cb40998a6a1ba403a405d803228a2028c051002e00cc30b81b080a3005c01984a1003227ac00b80330c2e28b44e180ef12ba02c2019c01900ba01440198089802e02640e6836880c3005c8bb405d8dda0146028801900ba01840eb8a2480c30104514405d802a05bc09a4051803227ac0b68b3e806700cc02081a113ed00ce03a8a24804327ac11a8b3e801b208c0068165002e00dc1b481c71046131c24381f30a5a002c6e88d0d03de0224623400d8a2e131c0f980171e1a2b7c0ae800d03de406c10383e68033005c019802100c200dc0f98019098e121c29682250016343401e80ad038e187c72180510842487402e904e815b00cc01080610032020c01b852d098e07cc112800b1a1a00f4243808fa36202260f980170842487418391f2810700dc112801703e6311c66c81470ad2383c21040679a1a131c24381f30a5a005c30f8e4300a21084183921c807b121c0f9801705d23c348bf814f243a108200cc037002e019c1b280610162008400c8153007a1924814403d83e61cfc0e8803d172900660f98f0d18520c9400c800d243630ea033c033002e019c03dc1c704c9019e03381530162143403d86491d4501ee019802100c2019c392849900ca151400b803703e614b4175803f19b22d241f38561243a0184010814c80cf00cc01080610a5a005c01b81f30dd2048403285451f6a0ba4178864923b203ac0378e7680cb00dc0f9801701660d8c0338725121e01948278e0523e609e40e8873e80cb005c01b836300ce390c0328da503c209e48fc406783e6153c192921a80cb00dc0f980170a9647448de8cd880c30184031c0171af9018601080330a6a00dc00b86e900f601840e3806500ea018a032c07500c9018e03389f480c3145c26384870a5a14d401b801706c6187c1a1806300c2002c0fa80830712352c06d8c5504ea09fc44b9069078203ec0628c468107002c28b84c70a5a076c9268adf23a2477c6c483fb015a020a030c61f098e121c721927901120e2421a904f0932052c0868061112e42cc2098c468113145c26381db249a2b7c5da92030822104c047808394a609d203dc535016219c468381c700f602c40fc8f2b044101ee03a814080c701d4076400b8a2e131c031800b01bd019609589ec80c3146429683a5098a480c33d8641080900860198021004700dc0f98017004601942638517044a108408f85b50b7201841214065806e07cc00b806507ce214c063904f185a47ba032c1f3064a412c07e89fd16c9008e01b81f30996008c11280631c863744781838106be4d3a031c5170a5a) (ReplayFast.packedGroup 6 0x23f428d815b00662d4400c8a6d1eaa1cac3968ea31bce1cbc76487b30c922df426f84e10d92373c31085ff00721002019c529030a1a44019872d1ea9019e006800900560304032c0311d6e00944e08f1f00ce27d201fcb37000500260068071001200c201cc44b08a2375c5c7402f801a02d401c800d00d200fc0e2802f038a146c53688fd1742280c7cf8b510d320064501802320ae05648cb8f8d00e20c9c32484c7022500fe034851b001a37fc040806b00ea29b45d08a0316fa01940dc8b8f073201b40408a6d03722e3c05c88ff0a3637fc26392d50c3e19a48bd8b870896311c01f851306ee07b41938de11b9e1ec48248b5080eb0b0c28d8dff0d4e009444188871456270450581b914320e6403a848109b61364241807125aa187c334922f0896311c3698165107243142be86250c46373c3ea89f5101e19748944075804a282c0dc8a19073222f404d89f480cb020428d8dff14da2e845be81b9171e0e64032806d80e2120445e809b16a1019647f851b1bfe4b54334922f188e1b4c0b290c50aba1584032800280d700340348081004603040128a2b138222f45004039801a01a401586ef016a00e4018c031174100e601c8551224e01ac0368f61140501b60128a131c56282a035c1a300e100e60e2806b00e200e401280908073280c01c89c080d74154501910b13810066161801880d300340b04067a562000a00ccf9f030214a419d82af20b23d9c86e916309b61a3c346881502aa1eac33f86830b0207aa005c00b00310196005825480c7002c11b4061801603d202ec00b0d75016e00585fc80b3002c69840578016215202ac00b01a5009e005802680a7002c3b2405180164272027c00b09dd013600590328093002c3a44045801648d2020c00b019500fe00580f2807b002c7b4401f84ae000a00acde31731003e007801f02ce077c0f2800d02fa0052011c023001a2c5a011c02513d1002e0118903001622fa011c02511110036005800393b6000c0118075007a000c4ed803f001a009457086e915fa4434338891b1a3900fe0118af8807b276c0128ae11892276c011800300e9008e4ed80111492276c0128ae121f2008c6248afe8047276c00180f90fbe1f9c57e90c715a9000e0118af913b600f400181c0807b009457082350a3e19a407c87df0fce1a0c71385c5099234a417e90ca80070094570800315f9008e4ed80230d2e00f411c8816807b1a5c8048022806f4604530854701e1008e011800d801a02a401b400d801a25fa01cd251241a20dc3248f23193e4932006c03700721d64006931a8073003401c8037198e131c28b8feb15261a5c4d98f9d14820bf437486070a9100e657f800d149200dc4ed84c70a2e1a5c7ce8feb15aa2a4c17e84a106a22b6a01bc03715c1007618c8ec4801b00344ed86971fea2bfa006c037001a007407b8ada803b131c28b8c3513a5003657086e90682462c8d1852d098e043c34f80d90a2e152434b86a70cee36c434f810f01c227c40ec866b25d2061c141801d001900de01289da806b0d34029402381622b8401289d88043147c332401791fe0094442401591860094430401380420a4a005c013002a00e401a8c490016048c543400b806e002a009c03d007e005428f8669113e005c810816302ca04c434c8f951906002c036835f00262c9401082b505b64a04898807f010a008a01fc03d002e05a400a800b04b601e419e8257164a495c0ca8193056a02ec35a81d10042060c03f9280807b00f401a8075002a1b9c031403d802a00e401a8a228073002c00b81c912e900d60208011007e00d401c8017008a0454284803d1fe1011600880f90fb63844547909516e5010601f800b002e18e4080403f806a005400b86930dce3d5c058820b064e36b401ec7410fbd00d601c8035007e00f4008850904a6445c5a2403f802a00fc28f8039006a404c37386930d7e192474689dd216226d201fc235007b00d44f44039802a00e411a851f0d324af40058017007a19a47ca8131113e4084307860902ca058c12d88d3067a095c27c8b250042065414682b505b60a4c10a91310c6a05cc09b8cc4807b005401c82350a3e1a64005931304b60cf412b819325d2373c035913100ee0f741024039807e00f401c403f802a4af4515403d8016005c22d4035a212002c01a80378386024a01ac039002a28ac80992bd01c5005600580170c720052019cdf11d224bc443d88988043040c5e940158066002c00a80a90162005c0e48363064e3d8400580a9016245945464015802e00843768365064e005401990eb008204640208017010e01f45ef4033806a002c00b803303920d8c1938021001602a4058804d040500d600580170066072446940338066008400a80170dda289c51283650d0e0c9c0464033804214d43768079028a022a010c033027e2a1c0198021027e17e45b540218066005409f8021150e002c1a08db100b204fc5ee8181002e002c1a08db100c21454592891f10aa0ad436a89f10eca07fc359918d01723dd417881531f460672019c015027e0084019889b002e06f4019800b008203e43ef83410d3e2cd411a84871b62018401a80370992247c5e5885525021b5467b40378fce1774341403380820d0434f8b350016005c6d88061046a00d40c0903b01ca095c592891f0f42016442a928110c6)) (q (ReplayFast.packedGroup 6 0x54c0ae803a807f016c00a403b93e2015a01cc08f03023df40154015811e00ac00980ab012200e400a803b00e100e634581810a5606942888069013641dc5a78c130fb61f742718e9124d100560158091044e023a009c009002a14640568059002600e401d801900e210ec04840398012005428c80ad00b2004c05180170dca428401c8041096a01c475387c3008a008a01dc02b0ca60064405808e803300942144013803201c401d80150012010434f801700aa014c01f81631a1a017c263852f069627c40328012807f3434004805f0dca00ac2638519002e45fc92680830c92389c33f882b102a3dac26d84d10d5617fc01f804a80b302fc049403f802e27c4004403b802a002400c807100821b940158519015a008c7ce803b011d006600c80830012005401f8b7b00a500fe2408f6b102a00fa029c053012900fe004867f20121924850802a8033120400a800908e2132c01c802b0ca619fc872881d11f601bc1bb924b079e3f4c50c83970a4e1bfa00ac015001b043c00880930136003200ac025003227d400a80692362292c50e4019804a4a0c4e0801500121b4400c80711e060b7c8bf401980d2005c0048f8f0046433402e802a802b018c004803f16f601a40048059004a27040418a19002a14f43ed8e110f720062031c03f00d2020c0048525011e03e43ed87df0f72018c31980950732233c21f4063811e01a4004805900c500fe034800900b2188401f808f00c7024c07c87db0fbe38443f3808f0302005c004909503520244193891f1e2a1a7c05486771eca018a01fc06900120164012803e815b47a401440ab9426009404b400d801a05d2018c00d006100f6006803c8153003436b402f801a00ba053c00d0259029600680b4814700348e640a1801a23fa04fc00d11f902760068900813700340e74099801a074a04bc00d170d02560068b8e81270034536404fa142019c372859b009d0236014834f038a03fc2398d6a80ff003434f834b003e0c840c9807f0dc63a7c02e86d680f300345cf4029801a01e4501800d005201e45cf808d01264494196409380b2145c263808d0a2a06140978e831ddd01e60468329010601e43cb879b0fce3c8c1a78c3f18822b7203ccf4f01190166006802900221bd403c808c80530164008805900d21494014808300e212046d687db09a61f7a014c08d00524aa4341402980b2023404180690b92123c1948029054a0bd43c58ef51cea22d429e402986521a9c014834f1ad100a601290a70f8e0d5431b879b0052446a02cd0a100ce166c3728059002f003400b402b801a00aa046c00d010a02345a84091801a2d42046c0850119023e0068a02811b00944fa40878216021a045c02500d24a6c4fa408786d606cc31980e8810702740068b7c810300340ea407d80de05ea03cc34f093d00460068010802b003400a802514162864229806880e7008c15c8edc80c3003437a40398dca242200dc693007219843338061003501ae1a7800880cf146c033405b86960022029c0251431012634f851b0dca3ba4033859b009100de1a58db1009100b696e86d103220d3434f8531090e3ccc42884ff166a17ec01680370a5e0fa2028c45d00d1004603480111405013601481e8808311c4411403f90262702018c069016a025c0128b8f1dc229b2016c04d00a100761a58db10d3e2cd448f807d003e01fc19082b509ee13ec02d807313e201ac01f8053010e0204041828d017204cc0208137042218b42d792d9003e0d2c1468633001a0c1403c84b50daa2d2c2a4801d1ac20cac6d08cb9192235441d9802d006101e648f85311e961eb42a28cf6807f1a7c01f8075801a072a039c34b0d3e00fc0068db100ae072a033c6e5236d01960f182630041012e3518020807b29b48b28070806308b4233402f80d211744cb4021807a3c5200ec07500da16bc03940199dfe10fa004c00d0012280c018801d001203040048a030062006400ec01102a100660048bed140600c400b8069005e006424384c70a2e007453680210cd23cec1bb804b03221a646e78a6f081617fc1ec8b871c4e02f428987b50805012e26385170149008628b84c7173e029428b84c71c4e20dc415903120020c9c31092b3249a311c0258163020e01e200ec069001200640178a030062060400e8f37173d00760d28517098e043c501922f0cd2054c0e58f9f16a2373c0cf8b4b170e1b4c9738597171d00260188331001200bc8a48030801300c41c1803100d2002401280211452145c263801c8043145c2638025004227d434c813d007e2702010c517098e0d42004c0250062287400480651452019c78f89f480070084001400b8016000a030c06100050226088800280b7016c001405780ae000a043c0a70005009e013800280a7014c00140858db2000a041d18d00050206898800280ff2c94001407d8f42000a020c041000501ee6ed800280f3377400140778c12000a03ac611000501b6307800280d707fc0014067804a019c0118003256202ac4e0406786620c140338d0b06ad019e01282970006273430989fa80cb3be40184019801a01c40348009006214a400c4039913a000a019c6130005006650184811eaa1cac3848a810f96207c1bb83970d0617141d48b7d099611b41e64009801a01c4034802f006200240158065170e019c50180bd0a1e) (q (ReplayFast.packedGroup 5 0xc0048007006a001401289f5000200340018007001e453403480170012022c03983290056021c00d800b008e3452007c06b000500060078005004a0002007c00f001201c4372802b000a00940048003010a3bf44fa400f802e00240018517098e0014012801905ce27d2002c0030142001404880110012023c1a7804f00f24494113864a800b00240018ca103220d3403d80790142018404780191ec201c2001c00500d2000c0078079020a1f6c7088059001242540178090801f000c0028059005600345fb8386800b0164007800d000600ac0028386801f00340078097000601e402c8009011e060405e89e501221a7c1a5801321a2069c04a80e50c663d0425f844909f6007c190401380b2023c0078f81012d003e006808f001e1d1c3f38f230059003e02c8181001243440d392af0129002e087847a800f043c0404005821e01d2001c00301420024002804f064e0052002c059000601a40478fc9000e028a001c003004a016400b800d00121b940348e85108e27d4041800f0c92001403f84610c42002a002c069000a02ac0098042801f007c004869306960c840bf9191001a005c361801d00da01dc05580210c1a04ea001c0030d7a00cc00b8005001a002405590a1004e014404c80291a35000e00486490006008c00780690a36005c0228038801f1a4c7ab80890061000e044864900b2000c007803194223a3a007c02500d2019c036925b006e27d2005c0050061000e161800f0d26147c001800b0c6200e601391b6805f14d41a58005015218843198030800f01641828025013e027407c87df1e461f9c3ed8785207614248378157001a039c003402d845e19fc86b8176802b002400a90a0803b1484019801c802700340098051016d00a631990a108f5007634986c28033131c28b80490059004e0178096801b0294002c005002602ac034850500123fc43ef8f230fce1f6c3c2800d004a00644fa810f10260ca433f868300b2160401483a720de05ec02682f8803300140348009002602ac282810f003a016401486d1074e0a947f887db0fbe1e143f38f230d0641bc33f817b00320bda00ec005014d00662c0804c801b0034002c009002e001402783270dca146c94c8083015a016485086490d26004c0558015004a01244fa8ead19c21d140118df11eae124c038401580b2023c01e91970cd2008a002c009002a016404680610012005402c802900564a7403481050fbe3c8c03e8004802b00ac00a80191f0a008a00cc015005600641c3801d00110056015808f002a49940114015807201c4009808f002a00fc05384c70a2e002402f8181015600ac28880171dde) (ReplayFast.packedGroup 0 0xd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31464 : (runProg 6 (evenMask 217) (s31464,get4 s31464 0) p31464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h56 h60 h64 h76 h78 h87 h88 h91 h94 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u12 Z1423 12) 27) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s31464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,(R Z5152 u78 78),Z928,Z928⟩,⟨Z1967,Z6184,Z1967,Z1967⟩,Z2742⟩,⟨⟨Z173,(R Z4172 u78 78),Z173,Z173⟩,⟨(R u87 Z1189 87),(R (R Z5299 u56 56) u120 120),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6796 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60)⟩,⟨⟨Z335,(R (R Z4575 u56 56) u120 120),Z335,Z335⟩,⟨(R (R (R Z1463 u76 76) u91 91) u124 124),Z5598,(R (R (R Z1463 u76 76) u91 91) u124 124),(R (R (R Z1463 u76 76) u91 91) u124 124)⟩,⟨Z2329,(R (R Z7343 u16 16) u28 28),Z2329,Z2329⟩,Z3324⟩,⟨⟨(R u45 Z622 45),(R Z4811 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1768,Z5761,Z1768,Z1768⟩,⟨(R u49 Z2524 49),(R Z7754 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R Z5182 u78 78),Z995,Z995⟩,⟨Z1991,(R (R Z6292 u16 16) u64 64),Z1991,Z1991⟩,Z2787⟩,⟨⟨(R u1 Z207 1),Z4280,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1226 u23 23) u56 56),Z5367,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2202,(R Z6924 u16 16),Z2202,Z2202⟩,(R u109 Z3150 109)⟩,⟨⟨Z369,(R (R Z4677 u56 56) u120 120),Z369,Z369⟩,⟨(R Z1516 u94 94),Z5623,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2363 109),(R Z7401 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3388⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4885 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),(R (R Z5785 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z7836 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3980 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1035,(R Z5209 u22 22),Z1035,Z1035⟩,⟨Z2043,(R (R Z6571 u30 30) u94 94),Z2043,Z2043⟩,(R u113 Z2930 113)⟩,⟨⟨Z269,Z4426,Z269,Z269⟩,⟨(R Z1306 u91 91),Z5406,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2239 107),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z403 u88 88),(R (R Z4720 u56 56) u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1602,Z5646,Z1602,Z1602⟩,⟨Z2477,(R (R Z7511 u64 64) u88 88),Z2477,Z2477⟩,Z3458⟩,⟨⟨Z776,(R (R (R Z5069 u56 56) u78 78) u120 120),Z776,Z776⟩,⟨Z1876,(R (R Z5833 u56 56) u120 120),Z1876,Z1876⟩,(R u113 Z2616 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4138 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1082 87),Z5262,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2076,Z6725,Z2076,Z2076⟩,Z2979⟩,⟨⟨(R Z298 u78 78),(R (R Z4537 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1347,(R (R (R Z5469 u22 22) u56 56) u120 120),Z1347,Z1347⟩,⟨(R u45 Z2311 45),Z7270,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3262⟩,⟨⟨Z484,Z4773,Z484,Z484⟩,⟨Z1670,Z5737,Z1670,Z1670⟩,⟨(R u113 Z2508 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1918 109),Z5868,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2682 49),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R Z5157 u78 78),Z933,Z933⟩,⟨Z1973,(R Z6240 u16 16),Z1973,Z1973⟩,Z2769⟩,⟨⟨Z183,(R (R (R Z4176 u56 56) u78 78) u120 120),Z183,Z183⟩,⟨(R u87 Z1193 87),Z5305,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6824 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u87 Z345 87),Z4592,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1479,Z5603,Z1479,Z1479⟩,⟨(R u45 Z2333 45),(R (R Z7354 u16 16) u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3339⟩,⟨⟨(R u45 Z633 45),(R (R Z4834 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1774,Z5766,Z1774,Z1774⟩,⟨(R u49 Z2528 49),(R (R Z7771 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,(R (R (R Z5188 u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨Z1995,(R Z6400 u64 64),Z1995,Z1995⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨(R u65 Z225 65),Z4296,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1257 27),Z5372,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2206,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2206,Z2206⟩,Z3163⟩,⟨⟨Z381,Z4692,Z381,Z381⟩,⟨(R u27 Z1573 27),Z5630,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7426 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3418⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4896,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1840,(R (R Z5803 u56 56) u120 120),Z1840,Z1840⟩,(R u49 Z2576 49),Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5218 u22 22) u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2048,(R (R Z6588 u30 30) u94 94),Z2048,Z2048⟩,Z2946⟩,⟨⟨(R Z273 u22 22),(R (R Z4453 u56 56) u120 120),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1317,Z5411,Z1317,Z1317⟩,⟨(R u107 Z2270 107),(R (R Z7193 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4753 u22 22) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1612 87),Z5708,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2482,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2482,Z2482⟩,Z3464⟩,⟨⟨Z823,(R Z5081 u78 78),Z823,Z823⟩,⟨Z1882,(R (R Z5843 u56 56) u120 120),Z1882,Z1882⟩,(R u60 Z2642 60),Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4148 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z5267,Z1128,Z1128⟩,⟨Z2082,Z6749,Z2082,Z2082⟩,Z2991⟩,⟨⟨Z309,Z4551,Z309,Z309⟩,⟨(R Z1354 u94 94),(R Z5482 u22 22),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2316 109),Z7285,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3300⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4788,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5742,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3524⟩,⟨⟨(R Z904 u22 22),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1939,(R Z5984 u88 88),Z1939,Z1939⟩,(R u49 Z2700 49),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z968 87),(R Z5166 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1981,(R (R Z6253 u16 16) u28 28),Z1981,Z1981⟩,Z2779⟩,⟨⟨Z190,(R Z4194 u22 22),Z190,Z190⟩,⟨(R (R u87 Z1197 87) u88 88),Z5312,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2175,(R (R Z6850 u30 30) u94 94),Z2175,Z2175⟩,(R u45 Z3121 45)⟩,⟨⟨Z354,(R (R Z4608 u56 56) u120 120),Z354,Z354⟩,⟨(R Z1491 u30 30),Z5608,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2337 45),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3357⟩,⟨⟨(R u109 Z660 109),(R (R Z4855 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,Z5774,Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z5197,Z1018,Z1018⟩,⟨Z2017,(R (R (R Z6457 u30 30) u88 88) u94 94),Z2017,Z2017⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z232 65),(R Z4318 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1279,Z5392,Z1279,Z1279⟩,⟨(R u107 Z2227 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z388,Z4705,Z388,Z388⟩,⟨(R u27 Z1579 27),Z5636,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7444 u28 28) u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3436⟩,⟨⟨Z755,(R Z5057 u78 78),Z755,Z755⟩,⟨Z1850,(R (R Z5812 u56 56) u120 120),Z1850,Z1850⟩,(R u49 Z2591 49),Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4020,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5238,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2053,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2053,Z2053⟩,(R u60 Z2957 60)⟩,⟨⟨Z285,Z4462,Z285,Z285⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5437 u22 22),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2298 45),(R (R Z7239 u30 30) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3239⟩,⟨⟨Z455,(R Z4760 u78 78),Z455,Z455⟩,⟨Z1625,(R (R Z5713 u56 56) u120 120),Z1625,Z1625⟩,⟨Z2486,(R Z7622 u64 64),Z2486,Z2486⟩,Z3489⟩,⟨⟨(R Z827 u78 78),(R Z5087 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1886,(R (R Z5853 u56 56) u120 120),Z1886,Z1886⟩,Z2670,Z3722⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4156 u78 78),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5281 u56 56) u120 120),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2090,(R Z6771 u16 16),Z2090,Z2090⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z325 u23 23),Z4565,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1359 u94 94),(R Z5493 u22 22),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2321 109),(R Z7305 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u107 Z556 107),Z4798,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5748 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z7710,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3547⟩,⟨⟨(R Z908 u22 22),(R Z5142 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1953,(R (R Z6068 u30 30) u94 94),Z1953,Z1953⟩,(R u113 Z2714 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R (R (R Z5174 u56 56) u78 78) u120 120),Z989,Z989⟩,⟨Z1986,(R Z6276 u16 16),Z1986,Z1986⟩,(R Z2783 u120 120)⟩,⟨⟨Z194,(R (R Z4239 u56 56) u120 120),Z194,Z194⟩,⟨(R (R Z1222 u22 22) u23 23),Z5350,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R Z2179 u44 44),(R Z6900 u64 64),(R Z2179 u44 44),(R Z2179 u44 44)⟩,(R u109 Z3141 109)⟩,⟨⟨Z360,(R (R Z4636 u56 56) u120 120),Z360,Z360⟩,⟨Z1510,Z5615,Z1510,Z1510⟩,⟨(R u109 Z2357 109),(R Z7383 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3378⟩,⟨⟨Z689,Z4870,Z689,Z689⟩,⟨(R u43 Z1789 43),(R (R Z5779 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,Z5203,Z1025,Z1025⟩,⟨Z2025,(R (R Z6489 u64 64) u88 88),Z2025,Z2025⟩,(R Z2916 u59 59)⟩,⟨⟨Z247,(R Z4350 u22 22),Z247,Z247⟩,⟨(R Z1301 u91 91),(R (R Z5399 u56 56) u120 120),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2233 107),(R Z7162 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3201⟩,⟨⟨Z397,(R (R Z4713 u56 56) u120 120),Z397,Z397⟩,⟨Z1588,Z5641,Z1588,Z1588⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z7460 u30 30) u64 64) u94 94),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3452⟩,⟨⟨Z772,(R Z5064 u78 78),Z772,Z772⟩,⟨(R Z1859 u44 44),(R (R Z5824 u56 56) u120 120),(R Z1859 u44 44),(R Z1859 u44 44)⟩,(R u113 Z2605 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4036 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1071 87),(R (R Z5243 u56 56) u120 120),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2060,(R Z6688 u64 64),Z2060,Z2060⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z294 u78 78),Z4467,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1337,(R Z5459 u22 22),Z1337,Z1337⟩,⟨(R u45 Z2306 45),(R (R Z7257 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3252⟩,⟨⟨(R u12 Z471 12),(R Z4767 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5728 u56 56) u120 120),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2497 49),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5096 u22 22) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1890,(R (R Z5859 u56 56) u120 120),Z1890,Z1890⟩,(R Z2678 u124 124),Z3756⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4167 u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1185 87),(R (R Z5288 u56 56) u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2098 u120 120),(R Z6781 u88 88),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨Z331,Z4570,Z331,Z331⟩,⟨(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),(R (R (R Z5499 u22 22) u56 56) u120 120),(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59)⟩,⟨(R u109 Z2325 109),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R Z4806 u22 22),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨Z1742,Z5755,Z1742,Z1742⟩,⟨(R u113 Z2520 113),(R (R (R Z7736 u28 28) u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3555⟩,⟨⟨Z923,(R Z5147 u78 78),Z923,Z923⟩,⟨Z1959,Z6144,Z1959,Z1959⟩,(R u113 Z2725 113),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z929,(R (R (R Z5153 u56 56) u78 78) u120 120),Z929,Z929⟩,⟨Z1968,Z6220,Z1968,Z1968⟩,(R (R Z2756 u22 22) u56 56)⟩,⟨⟨Z177,(R (R (R Z4173 u56 56) u78 78) u120 120),Z177,Z177⟩,⟨(R u87 Z1190 87),Z5301,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6801,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u87 Z336 87),(R (R Z4576 u56 56) u120 120),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1464 u76 76) u91 91) u124 124),Z5599,(R (R (R Z1464 u76 76) u91 91) u124 124),(R (R (R Z1464 u76 76) u91 91) u124 124)⟩,⟨(R u45 Z2330 45),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3325⟩,⟨⟨(R u45 Z627 45),(R Z4812 u22 22),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1770,Z5762,Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R (R Z7762 u28 28) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R (R (R Z5183 u56 56) u78 78) u120 120),Z996,Z996⟩,⟨Z1992,(R (R Z6316 u30 30) u94 94),Z1992,Z1992⟩,Z2801⟩,⟨⟨(R u1 Z211 1),Z4292,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1227 u22 22) u56 56),Z5368,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2203,(R (R Z6931 u16 16) u64 64),Z2203,Z2203⟩,(R u109 Z3151 109)⟩,⟨⟨Z372,(R (R Z4679 u56 56) u120 120),Z372,Z372⟩,⟨(R Z1517 u94 94),Z5624,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2382,Z7406,Z2382,Z2382⟩,Z3392⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4890 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),Z5788,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R Z7842 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3988,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1036 u88 88),(R Z5211 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2044,(R (R Z6572 u30 30) u94 94),Z2044,Z2044⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z270 u22 22),Z4430,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1307,Z5407,Z1307,Z1307⟩,⟨(R u107 Z2240 107),(R Z7180 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z404 u88 88),Z4732,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u87 Z1606 87),(R (R Z5648 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2479,(R (R (R Z7522 u28 28) u30 30) u94 94),Z2479,Z2479⟩,Z3460⟩,⟨⟨Z811,(R Z5071 u78 78),Z811,Z811⟩,⟨Z1877,(R (R Z5834 u56 56) u120 120),Z1877,Z1877⟩,(R u113 Z2617 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4139 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1083 87),Z5263,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2077,(R Z6730 u64 64),Z2077,Z2077⟩,Z2982⟩,⟨⟨(R Z299 u78 78),(R (R Z4538 u56 56) u120 120),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1348,(R Z5475 u22 22),Z1348,Z1348⟩,⟨(R u45 Z2312 45),(R Z7271 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3263⟩,⟨⟨Z495,(R (R Z4780 u56 56) u120 120),Z495,Z495⟩,⟨(R (R Z1672 u88 88) u94 94),Z5738,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2509 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5119 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1924 109),(R (R Z5871 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2688 49),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R (R Z5161 u56 56) u78 78) u120 120),Z934,Z934⟩,⟨Z1975,(R (R Z6245 u16 16) u88 88),Z1975,Z1975⟩,Z2770⟩,⟨⟨Z186,(R Z4183 u78 78),Z186,Z186⟩,⟨(R u87 Z1194 87),Z5306,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u87 Z346 87),Z4596,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1480,(R (R Z5604 u56 56) u120 120),Z1480,Z1480⟩,⟨(R u45 Z2334 45),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3351⟩,⟨⟨(R u45 Z634 45),Z4836,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,Z5767,Z1775,Z1775⟩,⟨(R u49 Z2529 49),(R (R Z7774 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1005,Z1005⟩,⟨Z1996,(R (R Z6416 u30 30) u94 94),Z1996,Z1996⟩,Z2827⟩,⟨⟨(R u65 Z226 65),(R (R Z4299 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1258 27),(R (R Z5378 u56 56) u120 120),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u43 Z2216 43),(R Z7026 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z383,(R (R Z4694 u56 56) u120 120),Z383,Z383⟩,⟨Z1575,Z5631,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7429 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3432⟩,⟨⟨(R Z748 u16 16),Z4897,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1841,(R (R Z5807 u56 56) u120 120),Z1841,Z1841⟩,(R u49 Z2578 49),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1041 u88 88),(R Z5220 u22 22),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2049,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2049,Z2049⟩,(R u60 Z2947 60)⟩,⟨⟨Z276,(R (R Z4454 u56 56) u120 120),Z276,Z276⟩,⟨Z1327,(R (R Z5413 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u107 Z2273 107),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4755 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1613 87),Z5709,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2483,(R (R Z7600 u30 30) u94 94),Z2483,Z2483⟩,Z3465⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z5083 u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1883,Z5845,Z1883,Z1883⟩,(R u60 Z2648 60),Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4149 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1131,Z5271,Z1131,Z1131⟩,⟨Z2084,(R Z6752 u88 88),Z2084,Z2084⟩,Z2992⟩,⟨⟨Z315,Z4554,Z315,Z315⟩,⟨(R Z1355 u94 94),(R (R (R Z5484 u22 22) u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2317 109),(R (R Z7295 u16 16) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3306⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4793,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1678,(R (R Z5743 u56 56) u120 120),Z1678,Z1678⟩,⟨(R u113 Z2513 113),(R (R Z7698 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3525⟩,⟨⟨(R Z905 u22 22),(R Z5125 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1943,(R (R Z5996 u30 30) u94 94),Z1943,Z1943⟩,(R u113 Z2708 113),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z969 87),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1982,(R (R (R Z6257 u16 16) u30 30) u94 94),Z1982,Z1982⟩,Z2780⟩,⟨⟨(R Z191 u76 76),Z4236,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5323 u22 22) u56 56) u120 120),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2176 u44 44),(R (R Z6851 u30 30) u94 94),(R Z2176 u44 44),(R Z2176 u44 44)⟩,(R u109 Z3134 109)⟩,⟨⟨Z356,Z4616,Z356,Z356⟩,⟨Z1506,Z5611,Z1506,Z1506⟩,⟨(R u45 Z2338 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3372⟩,⟨⟨(R u109 Z663 109),Z4857,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,(R (R Z5775 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z5199,Z1019,Z1019⟩,⟨Z2018,(R (R (R Z6460 u30 30) u88 88) u94 94),Z2018,Z2018⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z233 65),(R Z4326 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1286,(R (R Z5393 u56 56) u120 120),Z1286,Z1286⟩,⟨(R u107 Z2228 107),(R (R Z7117 u64 64) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z390,Z4706,Z390,Z390⟩,⟨Z1582,Z5637,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7448 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3437⟩,⟨⟨Z756,(R (R Z5058 u22 22) u78 78),Z756,Z756⟩,⟨Z1853,(R (R Z5813 u56 56) u120 120),Z1853,Z1853⟩,(R u113 Z2602 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5239,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2054,(R Z6628 u64 64),Z2054,Z2054⟩,(R u60 Z2958 60)⟩,⟨⟨Z286,Z4464,Z286,Z286⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5438 u22 22),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2299 45),(R (R (R Z7248 u28 28) u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3241⟩,⟨⟨Z459,(R Z4763 u78 78),Z459,Z459⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5715,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),(R (R (R (R Z7643 u28 28) u30 30) u88 88) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩,⟨⟨(R Z828 u76 76),(R (R Z5091 u22 22) u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1887,Z5855,Z1887,Z1887⟩,(R (R Z2675 u120 120) u124 124),Z3724⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4160 u78 78),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1144 u88 88),Z5283,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2093,(R Z6774 u16 16),Z2093,Z2093⟩,(R Z2996 u124 124)⟩,⟨⟨Z328,Z4566,Z328,Z328⟩,⟨(R u27 Z1371 27),(R (R (R Z5495 u22 22) u56 56) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2322 109),(R (R Z7306 u16 16) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4800 u22 22),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5749 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3550⟩,⟨⟨Z920,(R Z5143 u78 78),Z920,Z920⟩,⟨Z1955,(R Z6098 u64 64),Z1955,Z1955⟩,(R u113 Z2718 113),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,(R Z5178 u78 78),Z990,Z990⟩,⟨Z1988,(R Z6277 u16 16),Z1988,Z1988⟩,(R Z2784 u120 120)⟩,⟨⟨(R u1 Z195 1),(R (R Z4240 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),Z5363,(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2198,(R (R Z6920 u16 16) u88 88),Z2198,Z2198⟩,(R u109 Z3143 109)⟩,⟨⟨Z363,Z4648,Z363,Z363⟩,⟨(R Z1513 u94 94),Z5616,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2358 109),(R (R Z7387 u16 16) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3380⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4872 u56 56) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1807,Z5781,Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R Z7807 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,(R (R Z5204 u56 56) u120 120),Z1029,Z1029⟩,⟨Z2026,(R (R Z6492 u64 64) u88 88),Z2026,Z2026⟩,(R u113 Z2921 113)⟩,⟨⟨Z256,(R Z4352 u22 22),Z256,Z256⟩,⟨(R Z1302 u91 91),Z5401,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2234 107),(R Z7172 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3205⟩,⟨⟨(R Z400 u88 88),(R (R Z4715 u56 56) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1591 27),Z5642,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7492 u30 30) u94 94),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3454⟩,⟨⟨Z773,(R Z5065 u78 78),Z773,Z773⟩,⟨(R Z1862 u44 44),(R (R Z5828 u56 56) u120 120),(R Z1862 u44 44),(R Z1862 u44 44)⟩,(R u113 Z2612 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4128 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1072 87),Z5245,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2062,Z6696,Z2062,Z2062⟩,Z2965⟩,⟨⟨(R Z295 u78 78),Z4468,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,(R (R (R Z5460 u22 22) u56 56) u120 120),Z1341,Z1341⟩,⟨(R u45 Z2307 45),(R (R Z7259 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3258⟩,⟨⟨(R u12 Z472 12),Z4768,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1657,Z5731,Z1657,Z1657⟩,⟨(R u49 Z2505 49),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z5098 u22 22) u56 56) u78 78) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1892 45),Z5862,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2679 u120 120) u124 124),Z3758⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4168 u78 78),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1186 87),Z5290,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2099 u120 120),(R (R Z6784 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u87 Z332 87),Z4572,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u27 (R Z1386 u11 11) 27) u59 59),(R Z5502 u22 22),(R (R u27 (R Z1386 u11 11) 27) u59 59),(R (R u27 (R Z1386 u11 11) 27) u59 59)⟩,⟨(R u109 Z2326 109),(R (R Z7335 u16 16) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R Z4807 u22 22),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨Z1754,Z5756,Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (R (R Z7739 u28 28) u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3557⟩,⟨⟨Z924,(R Z5148 u78 78),Z924,Z924⟩,⟨Z1962,Z6148,Z1962,Z1962⟩,(R u113 Z2726 113),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z930,(R Z5155 u78 78),Z930,Z930⟩,⟨Z1970,Z6227,Z1970,Z1970⟩,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨Z179,(R (R (R Z4174 u56 56) u78 78) u120 120),Z179,Z179⟩,⟨(R u87 Z1191 87),Z5302,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6819 u28 28) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3105⟩,⟨⟨(R u87 Z340 87),Z4584,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1466,Z5600,Z1466,Z1466⟩,⟨(R u45 Z2331 45),(R (R Z7352 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3326⟩,⟨⟨(R u45 Z628 45),Z4827,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1771,Z5763,Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R (R Z7768 u28 28) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z999,(R Z5185 u78 78),Z999,Z999⟩,⟨Z1993,(R Z6348 u64 64),Z1993,Z1993⟩,Z2804⟩,⟨⟨(R u1 Z213 1),Z4293,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,(R (R Z5369 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2204,(R (R Z6981 u64 64) u88 88),Z2204,Z2204⟩,Z3153⟩,⟨⟨(R Z375 u16 16),(R (R Z4680 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1518,Z5626,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7424 u28 28) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3412⟩,⟨⟨Z724,Z4892,Z724,Z724⟩,⟨Z1833,(R (R Z5792 u56 56) u120 120),Z1833,Z1833⟩,(R u113 Z2558 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3992 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u88 88),(R Z5214 u22 22),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2046,(R (R Z6573 u30 30) u94 94),Z2046,Z2046⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z271 u22 22),Z4448,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1315,(R (R Z5408 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u107 Z2241 107),(R Z7186 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z405 u88 88),(R Z4751 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u87 Z1607 87),(R (R Z5649 u56 56) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2480,(R Z7526 u28 28),Z2480,Z2480⟩,Z3462⟩,⟨⟨Z812,(R Z5072 u78 78),Z812,Z812⟩,⟨Z1879,(R (R Z5839 u56 56) u120 120),Z1879,Z1879⟩,Z2628,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4140 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1093,(R (R Z5264 u56 56) u120 120),Z1093,Z1093⟩,⟨Z2079,(R Z6732 u16 16),Z2079,Z2079⟩,Z2989⟩,⟨⟨Z300,(R (R Z4539 u56 56) u120 120),Z300,Z300⟩,⟨Z1349,(R Z5476 u22 22),Z1349,Z1349⟩,⟨(R u109 Z2313 109),Z7276,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3293⟩,⟨⟨Z505,Z4782,Z505,Z505⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5739 u56 56) u120 120),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2510 113),(R (R (R Z7688 u28 28) u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3519⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5121 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1925 109),Z5882,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2694 49),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5163 u78 78),Z936,Z936⟩,⟨Z1976,(R (R Z6248 u16 16) u88 88),Z1976,Z1976⟩,Z2777⟩,⟨⟨(R Z188 u76 76),(R Z4184 u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5308 u56 56) u120 120),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6839 u28 28) u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z348,Z4600,Z348,Z348⟩,⟨(R Z1489 u30 30),Z5606,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2335 45),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3352⟩,⟨⟨(R u109 Z657 109),Z4837,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,Z5768,Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R (R (R Z7775 u30 30) u64 64) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R Z5192 u78 78),Z1008,Z1008⟩,⟨Z2006,Z6424,Z2006,Z2006⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z227 65),(R (R Z4300 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1266 27),Z5384,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R (R Z7056 u16 16) u88 88),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z384,(R (R Z4696 u56 56) u120 120),Z384,Z384⟩,⟨Z1576,Z5632,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7433 u64 64) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3433⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z4899 u56 56) u120 120),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1847,Z5809,Z1847,Z1847⟩,(R u49 Z2579 49),Z3653⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5236,Z1042,Z1042⟩,⟨Z2050,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2050,Z2050⟩,(R u60 Z2949 60)⟩,⟨⟨Z277,(R (R Z4455 u56 56) u120 120),Z277,Z277⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R Z5414 u56 56) u120 120),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7237 u64 64) u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4757 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1614,Z5711,Z1614,Z1614⟩,⟨Z2484,(R (R Z7603 u30 30) u94 94),Z2484,Z2484⟩,Z3467⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R Z5084 u56 56) u78 78) u120 120),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1884,(R (R Z5848 u56 56) u120 120),Z1884,Z1884⟩,(R Z2651 u56 56),Z3719⟩⟩,⟨⟨⟨Z139,(R Z4151 u78 78),Z139,Z139⟩,⟨Z1140,(R (R Z5273 u56 56) u120 120),Z1140,Z1140⟩,⟨Z2086,(R (R Z6767 u16 16) u88 88),Z2086,Z2086⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z321 u23 23),Z4556,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1356 u94 94),(R Z5486 u22 22),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2319 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4794,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5745,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3545⟩,⟨⟨(R Z906 u22 22),(R Z5126 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1946,Z6016,Z1946,Z1946⟩,(R u113 Z2712 113),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z981 87),(R Z5170 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1984,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1984,Z1984⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z192 u76 76),(R (R Z4237 u56 56) u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5347,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2177 u44 44),(R (R (R Z6855 u30 30) u64 64) u94 94),(R Z2177 u44 44),(R Z2177 u44 44)⟩,(R u109 Z3137 109)⟩,⟨⟨Z357,Z4620,Z357,Z357⟩,⟨Z1507,Z5612,Z1507,Z1507⟩,⟨(R u45 Z2339 45),(R Z7371 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3373⟩,⟨⟨(R u109 Z664 109),Z4858,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,Z5777,Z1782,Z1782⟩,⟨(R u113 Z2550 113),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5200,Z1023,Z1023⟩,⟨Z2020,(R Z6472 u88 88),Z2020,Z2020⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z239 65),(R Z4336 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,Z5396,Z1287,Z1287⟩,⟨(R u107 Z2229 107),(R (R (R Z7128 u28 28) u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3195⟩,⟨⟨Z392,Z4707,Z392,Z392⟩,⟨(R u27 Z1584 27),Z5638,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨Z2435,(R (R Z7456 u30 30) u94 94),Z2435,Z2435⟩,Z3439⟩,⟨⟨Z758,(R Z5060 u78 78),Z758,Z758⟩,⟨Z1856,(R (R Z5819 u56 56) u120 120),Z1856,Z1856⟩,(R u113 Z2603 113),Z3674⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4033 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1068 u23 23),Z5241,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2056,Z6640,Z2056,Z2056⟩,(R u60 Z2959 60)⟩,⟨⟨Z289,Z4465,Z289,Z289⟩,⟨Z1335,(R (R (R Z5439 u22 22) u56 56) u120 120),Z1335,Z1335⟩,⟨(R u45 Z2300 45),(R Z7255 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3242⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5716,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z7644 u28 28) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3495⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5093 u22 22) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1888,Z5856,Z1888,Z1888⟩,(R (R Z2676 u120 120) u124 124),Z3733⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4165 u78 78),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5284,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2096 u120 120),(R (R Z6778 u16 16) u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u87 Z329 87),Z4567,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),(R Z5497 u22 22),(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59)⟩,⟨(R u109 Z2323 109),(R (R Z7308 u16 16) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R Z4802 u22 22),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5752,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3551⟩,⟨⟨Z921,(R (R (R Z5144 u56 56) u78 78) u120 120),Z921,Z921⟩,⟨Z1956,(R Z6108 u16 16),Z1956,Z1956⟩,(R u113 Z2719 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R (R (R Z5179 u56 56) u78 78) u120 120),Z992,Z992⟩,⟨Z1989,(R Z6284 u16 16),Z1989,Z1989⟩,Z2785⟩,⟨⟨(R u1 Z200 1),Z4246,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z5364,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2199,(R (R Z6922 u16 16) u28 28),Z2199,Z2199⟩,(R u109 Z3145 109)⟩,⟨⟨Z365,(R (R Z4660 u56 56) u120 120),Z365,Z365⟩,⟨(R Z1514 u94 94),Z5619,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2360 109),(R (R Z7397 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3382⟩,⟨⟨(R Z693 u16 16),(R (R Z4879 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),Z5782,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z7817 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,Z5206,Z1030,Z1030⟩,⟨Z2032,(R (R (R Z6536 u28 28) u30 30) u94 94),Z2032,Z2032⟩,(R u113 Z2924 113)⟩,⟨⟨Z262,(R (R (R Z4354 u22 22) u56 56) u120 120),Z262,Z262⟩,⟨(R Z1304 u91 91),Z5402,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2237 107),(R Z7173 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3206 u94 94)⟩,⟨⟨Z401,(R (R Z4716 u56 56) u120 120),Z401,Z401⟩,⟨(R u87 Z1600 87),(R (R Z5643 u56 56) u120 120),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7502 u28 28) u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3455⟩,⟨⟨Z774,(R Z5067 u78 78),Z774,Z774⟩,⟨(R Z1863 u44 44),Z5830,(R Z1863 u44 44),(R Z1863 u44 44)⟩,(R u113 Z2613 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4130 u22 22) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,Z5246,Z1076,Z1076⟩,⟨Z2064,(R Z6708 u64 64),Z2064,Z2064⟩,Z2971⟩,⟨⟨Z296,Z4520,Z296,Z296⟩,⟨Z1342,(R Z5462 u22 22),Z1342,Z1342⟩,⟨(R u45 Z2308 45),(R (R Z7263 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3260⟩,⟨⟨(R u12 Z475 12),(R Z4769 u22 22),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1658,(R (R Z5734 u56 56) u120 120),Z1658,Z1658⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5116 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1898 45),(R (R Z5864 u56 56) u120 120),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R (R Z2680 u120 120) u124 124),Z3759⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4169 u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1187 87),Z5291,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2100 u120 120),Z6788,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩,⟨⟨Z333,(R (R Z4573 u56 56) u120 120),Z333,Z333⟩,⟨Z1450,(R (R (R Z5504 u22 22) u56 56) u120 120),Z1450,Z1450⟩,⟨(R u109 Z2327 109),(R (R Z7338 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3322⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4808 u22 22),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1755,(R (R Z5757 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2522,(R (R (R (R Z7740 u28 28) u30 30) u64 64) u94 94),Z2522,Z2522⟩,Z3559⟩,⟨⟨Z926,(R Z5149 u78 78),Z926,Z926⟩,⟨Z1964,Z6156,Z1964,Z1964⟩,Z2731,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z5156 u78 78),Z932,Z932⟩,⟨Z1972,(R Z6236 u16 16),Z1972,Z1972⟩,Z2768⟩,⟨⟨Z180,(R (R (R Z4175 u56 56) u78 78) u120 120),Z180,Z180⟩,⟨(R u87 Z1192 87),(R (R Z5303 u56 56) u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u87 Z343 87),Z4588,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1477,Z5602,Z1477,Z1477⟩,⟨(R u45 Z2332 45),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3328⟩,⟨⟨(R u45 Z631 45),Z4832,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1772,(R (R Z5764 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2527 49),(R (R Z7769 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,(R Z5186 u78 78),Z1001,Z1001⟩,⟨Z1994,(R (R Z6368 u30 30) u94 94),Z1994,Z1994⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u65 Z221 65),Z4295,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1255 27),Z5371,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2205,(R (R (R Z6992 u28 28) u30 30) u94 94),Z2205,Z2205⟩,Z3158⟩,⟨⟨Z380,Z4688,Z380,Z380⟩,⟨Z1572,(R (R Z5628 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3415⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z4894 u56 56) u120 120),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1837,(R (R Z5798 u56 56) u120 120),Z1837,Z1837⟩,Z2574,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u88 88),(R Z5216 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2047,(R (R Z6584 u30 30) u94 94),Z2047,Z2047⟩,Z2942⟩,⟨⟨(R Z272 u22 22),Z4451,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1316,Z5410,Z1316,Z1316⟩,⟨(R u107 Z2269 107),(R (R Z7187 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3211⟩,⟨⟨(R u1 Z414 1),(R Z4752 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1608,Z5652,Z1608,Z1608⟩,⟨Z2481,(R (R Z7531 u30 30) u94 94),Z2481,Z2481⟩,Z3463⟩,⟨⟨Z813,(R Z5080 u78 78),Z813,Z813⟩,⟨Z1881,Z5841,Z1881,Z1881⟩,(R u60 Z2636 60),Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4145 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,Z5266,Z1127,Z1127⟩,⟨Z2080,(R Z6747 u64 64),Z2080,Z2080⟩,Z2990⟩,⟨⟨Z302,(R (R Z4540 u56 56) u120 120),Z302,Z302⟩,⟨Z1353,(R (R (R Z5477 u22 22) u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z7278,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3294⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4783,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5741,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2511 113),(R Z7695 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3521⟩,⟨⟨Z883,(R Z5122 u78 78),Z883,Z883⟩,⟨(R u109 Z1931 109),Z5960,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2699 49),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z959 u23 23),(R Z5164 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1979,(R Z6249 u16 16),Z1979,Z1979⟩,Z2778⟩,⟨⟨(R Z189 u76 76),(R Z4188 u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5309 u56 56) u120 120),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2155,(R Z6843 u28 28),Z2155,Z2155⟩,(R u45 Z3119 45)⟩,⟨⟨Z353,Z4604,Z353,Z353⟩,⟨(R Z1490 u30 30),Z5607,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2336 45),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3353⟩,⟨⟨(R u109 Z659 109),Z4850,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,(R (R Z5770 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2531 49),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1017,Z5195,Z1017,Z1017⟩,⟨Z2015,Z6444,Z2015,Z2015⟩,Z2830⟩,⟨⟨(R u65 Z231 65),Z4308,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1267 27),(R (R Z5386 u56 56) u120 120),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u107 Z2226 107),(R Z7060 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z386,Z4704,Z386,Z386⟩,⟨(R u27 Z1578 27),(R (R Z5634 u56 56) u120 120),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7435 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3434⟩,⟨⟨Z752,(R (R Z4900 u56 56) u120 120),Z752,Z752⟩,⟨Z1849,Z5810,Z1849,Z1849⟩,(R u49 Z2588 49),Z3656⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,⟨(R (R Z1063 u22 22) u23 23),Z5237,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2051,(R (R (R Z6599 u30 30) u64 64) u94 94),Z2051,Z2051⟩,(R u60 Z2950 60)⟩,⟨⟨Z283,(R (R Z4456 u56 56) u120 120),Z283,Z283⟩,⟨(R (R Z1329 u28 28) u30 30),Z5417,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u45 Z2297 45),(R Z7238 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3238⟩,⟨⟨(R u65 Z446 65),(R Z4759 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1618 87),Z5712,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2485,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2485,Z2485⟩,Z3488⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5086 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1885,(R (R Z5849 u56 56) u120 120),Z1885,Z1885⟩,Z2664,Z3721⟩⟩,⟨⟨⟨Z141,(R Z4152 u78 78),Z141,Z141⟩,⟨(R (R Z1142 u88 88) u94 94),Z5275,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2088,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2088,Z2088⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z323 u23 23),Z4560,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1358 u94 94),(R (R (R Z5490 u22 22) u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2320 109),(R Z7300 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z4795 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5746,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3546⟩,⟨⟨Z907,(R Z5138 u78 78),Z907,Z907⟩,⟨Z1950,(R Z6037 u16 16),Z1950,Z1950⟩,(R u113 Z2713 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z986 u91 91),(R Z5171 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1985,(R Z6264 u16 16),Z1985,Z1985⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z193 u76 76),(R (R Z4238 u56 56) u120 120),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1218,(R (R Z5348 u56 56) u120 120),Z1218,Z1218⟩,⟨(R Z2178 u44 44),(R Z6885 u16 16),(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R u109 Z3139 109)⟩,⟨⟨Z359,Z4624,Z359,Z359⟩,⟨Z1509,(R (R Z5613 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u109 Z2356 109),(R (R Z7382 u16 16) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3375⟩,⟨⟨(R Z665 u78 78),(R (R Z4864 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,Z5778,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1024,Z5201,Z1024,Z1024⟩,⟨Z2021,(R Z6484 u88 88),Z2021,Z2021⟩,(R u49 Z2902 49)⟩,⟨⟨Z244,(R Z4348 u22 22),Z244,Z244⟩,⟨Z1299,Z5398,Z1299,Z1299⟩,⟨(R u107 Z2230 107),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3198⟩,⟨⟨Z394,Z4708,Z394,Z394⟩,⟨(R u27 Z1585 27),(R (R Z5639 u56 56) u120 120),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7459 u30 30) u94 94),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3451⟩,⟨⟨Z764,(R Z5062 u78 78),Z764,Z764⟩,⟨(R Z1858 u44 44),Z5821,(R Z1858 u44 44),(R Z1858 u44 44)⟩,(R u113 Z2604 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4035 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1070 87),Z5242,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2058,Z6676,Z2058,Z2058⟩,(R u60 Z2960 60)⟩,⟨⟨Z292,Z4466,Z292,Z292⟩,⟨Z1336,(R Z5442 u22 22),Z1336,Z1336⟩,⟨(R u45 Z2301 45),(R (R Z7256 u28 28) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3248⟩,⟨⟨(R u12 Z470 12),(R Z4766 u78 78),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5721 u56 56) u120 120),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z7647 u28 28) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5094 u22 22) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1889,(R (R Z5858 u56 56) u120 120),Z1889,Z1889⟩,(R Z2677 u120 120),Z3735⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4166 u78 78),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5285,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2097,Z6779,Z2097,Z2097⟩,(R u107 Z3037 107)⟩,⟨⟨Z330,Z4568,Z330,Z330⟩,⟨(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),(R Z5498 u22 22),(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59)⟩,⟨(R u109 Z2324 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R Z4804 u22 22),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨Z1731,Z5753,Z1731,Z1731⟩,⟨(R u113 Z2519 113),(R (R (R Z7735 u28 28) u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3553⟩,⟨⟨Z922,(R Z5146 u78 78),Z922,Z922⟩,⟨Z1957,(R Z6124 u88 88),Z1957,Z1957⟩,(R u113 Z2720 113),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R Z5181 u78 78),Z993,Z993⟩,⟨Z1990,(R (R Z6289 u16 16) u64 64),Z1990,Z1990⟩,(R Z2786 u120 120)⟩,⟨⟨(R u1 Z206 1),Z4248,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),Z5366,(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2201,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2201,Z2201⟩,(R u109 Z3147 109)⟩,⟨⟨Z366,Z4676,Z366,Z366⟩,⟨(R Z1515 u94 94),(R (R Z5621 u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2361 109),(R Z7399 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3385⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4881,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R (R Z5784 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z7822 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3970,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z5207,Z1031,Z1031⟩,⟨Z2038,(R (R Z6569 u30 30) u94 94),Z2038,Z2038⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4356 u22 22) u56 56) u120 120),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1305,(R (R Z5404 u56 56) u120 120),Z1305,Z1305⟩,⟨(R u107 Z2238 107),(R (R Z7178 u16 16) u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z402 u88 88),(R (R Z4718 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1601,Z5645,Z1601,Z1601⟩,⟨Z2476,(R Z7507 u88 88),Z2476,Z2476⟩,Z3456⟩,⟨⟨Z775,(R Z5068 u78 78),Z775,Z775⟩,⟨Z1875,Z5831,Z1875,Z1875⟩,(R u113 Z2614 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4137 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1077,Z5260,Z1077,Z1077⟩,⟨Z2067,(R Z6715 u16 16),Z2067,Z2067⟩,Z2978⟩,⟨⟨(R Z297 u78 78),Z4532,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1343,(R Z5463 u22 22),Z1343,Z1343⟩,⟨(R u45 Z2310 45),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3261⟩,⟨⟨Z478,Z4771,Z478,Z478⟩,⟨Z1661,Z5736,Z1661,Z1661⟩,⟨(R u113 Z2507 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1899 45),(R (R Z5865 u56 56) u120 120),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2681,Z3760⟩⟩,⟨⟨⟨Z164,(R Z4171 u78 78),Z164,Z164⟩,⟨(R u87 Z1188 87),Z5296,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2101 u120 120),(R Z6794 u88 88),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u87 Z334 87),(R (R Z4574 u56 56) u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z5505 u22 22) u56 56) u120 120),(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u109 Z2328 109),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3323⟩,⟨⟨Z618,(R (R (R Z4809 u22 22) u56 56) u120 120),Z618,Z618⟩,⟨Z1756,Z5760,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z7748 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3560⟩,⟨⟨Z927,(R Z5151 u78 78),Z927,Z927⟩,⟨Z1965,(R Z6168 u64 64),Z1965,Z1965⟩,Z2734,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31464 ok31464)
