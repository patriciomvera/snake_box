import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 134155988795496) (lf 57349)) (node (lf 12416524425) (lf 9371900836136794882072) (lf 12416524425) (lf 12416524425)) (node (lf 131405532717255) (lf 139650862661696) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 6051171644292049518604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 110512261243017) (lf 10603749406) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089971177395601554) (lf 1080969471201902620) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901717) (lf 9371864829330008408128) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 6936804512115580141582) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108257235091) (lf 138550679928899) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980091053) (lf 918834390145531934) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 9372063014101892137072) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 1071960076145508412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191075032088930599054) (lf 7379409281792660979736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 9371864816135868874792) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 14966669354) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 103365233573926) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 927828389891653660) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716465226540220488) (lf 123159127523406) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523735119) (lf 1062937482385784844) (lf 8523735119) (lf 8523735119))) (node (node (lf 1155085) (lf 864783498371137576) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 1117004865827602460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 9372081002112122585152) (lf 14564270233) (lf 14564270233)) (node (lf 16712130743) (lf 10738630676) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 927851487487967304) (lf 12282175639) (lf 12282175639)) (node (lf 17114325151) (lf 9371846796239801221150) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 950363984375562252) (lf 843811) (lf 843811)) (node (lf 14093884494345342271550) (lf 1310800) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 303139) (lf 7379472332187444281368) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 12215222316) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 1826896) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293509) (lf 1062942977796210730) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 107212584484888) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 1134999473395925020) (lf 15906218125) (lf 15906218125)) (node (lf 8117540287063797563540) (lf 139654620758136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946257) (lf 7010528436916257636364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 43432789794827) (lf 13691805772) (lf 43432789794827) (lf 43432789794827)) (node (lf 864792845495894168) (lf 1135039055815114780) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827019) (lf 8265069198701746569292) (lf 1827019) (lf 1827019)) (node (lf 13872496542763149099064) (lf 747687708834709540) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 101715631349909) (lf 1135023667417153620) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559201) (lf 9372080983420424912926) (lf 12953559201) (lf 12953559201)) (node (lf 8929278100447367282850) (lf 1098994317488193556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 8560054952304818077732) (lf 3326217) (lf 3326217))) (node (node (lf 1026915284114751620) (lf 139648178307096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772246155) (lf 7527172396562072010796) (lf 15772246155) (lf 15772246155)) (node (lf 7449976939) (lf 738678308946083848) (lf 7449976939) (lf 7449976939)) (node (lf 3342673) (lf 8560145037491505184828) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40134926082057) (lf 12215148572) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953428137) (lf 15033171996) (lf 12953428137) (lf 12953428137)) (node (lf 1777863) (lf 1135023666544738388) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 107761535320076) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155209) (lf 16912449571) (lf 1155209) (lf 1155209)) (node (lf 16845889707) (lf 7822194193255813709854) (lf 16845889707) (lf 16845889707)) (node (lf 8389369941) (lf 9372026966613175435342) (lf 8389369941) (lf 8389369941)) (node (lf 16980599019) (lf 828755800662409258) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269899) (lf 100065758904344) (lf 1269899) (lf 1269899)) (node (lf 112713432342661) (lf 1135007172930797608) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 1004406082002976804) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 1062939679261327396) (lf 3490077) (lf 3490077))) (node (node (lf 57727112241161) (lf 9298023787849274884120) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 13691699276) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 765686708812726280) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473761) (lf 12751339582) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 9371954879332323426328) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 131954818023496) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007368016167084) (lf 720657313635139596) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2885787659) (lf 100066161877022) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669491) (lf 918844280247222300) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 9150512907644345892928) (lf 6510288921) (lf 6510288921)) (node (lf 1135043461982863572) (lf 9002857862773317533710) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 116558434312338) (lf 139650191573059) (lf 116558434312338) (lf 116558434312338)) (node (lf 4362592287) (lf 1144014371514466334) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1004379691844468744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664395965) (lf 1044939577892864062) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140077751713934) (lf 8264852997332330070040) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 9298113868637915480104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 14966784056) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 101166478721066) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723149) (lf 1116979577059786780) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728707) (lf 131955623329876) (lf 1728707) (lf 1728707)) (node (lf 132507192058063) (lf 6272631652368769122316) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887797112474035109892) (lf 1144021519011135528) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524816023577) (lf 1080977167783411740) (lf 66524816023577) (lf 66524816023577)) (node (lf 761883) (lf 9298077857433082495048) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 9002839851673342902292) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 1135017070347386952) (lf 12282159239) (lf 12282159239)) (node (lf 35738356260921) (lf 8265096195010743402526) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 122604942393356) (lf 1990885) (lf 1990885)) (node (lf 1148555359906676926) (lf 15570567272) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1351843) (lf 9297933715856727310360) (lf 1351843) (lf 1351843)) (node (lf 972888033719779464) (lf 113261241024556) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136904835899561) (lf 15839518828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424585) (lf 127554758180906) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7231862348606289805445) (lf 878307490654584856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 918828887084204060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 729171) (lf 954868686333313088) (lf 729171) (lf 729171)) (node (lf 1657386792662171752) (lf 93467883945996) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892706443) (lf 14228676692) (lf 13892706443) (lf 13892706443)) (node (lf 9150449853405433495704) (lf 1144052852273938460) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 2056403) (lf 9298239989218691383372) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933496) (lf 90170691551268) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7969822190145161576596) (lf 1135030264486920288) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 581699) (lf 109962437656616) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 122606687879206) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 6936804524210208047140) (lf 3293453) (lf 3293453))) (node (node (lf 127005875298439) (lf 927841588997636120) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336231399437) (lf 7600977387255553949740) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 87970057682952) (lf 16846266603) (lf 16846266603)) (node (lf 3473749) (lf 1044938474622943292) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9740205152083657170950) (lf 109964249595932) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16174817453) (lf 17046683676) (lf 16174817453) (lf 16174817453)) (node (lf 2023635) (lf 1144052856032051324) (lf 2023635) (lf 2023635)) (node (lf 68727329415253) (lf 8781713105571002810380) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 17046683683) (lf 1204243) (lf 1204243)) (node (lf 1126004373065187482) (lf 12215107614) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8389369885) (lf 9150593983432754987092) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 1062942981286101034) (lf 2089211) (lf 2089211))) (node (node (lf 10478164980977407000588) (lf 927825091356753944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 7600923341861002149928) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1044957720103157796) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 127554355527716) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999369) (lf 8855337958876459368472) (lf 57728185999369) (lf 57728185999369)) (node (lf 990904631520952460) (lf 16107618416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091627) (lf 846751502105542664) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 129755526299716) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 9372062965723380514840) (lf 15771984011) (lf 15771984011)) (node (lf 62127843434573) (lf 113263388508236) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007367613317292) (lf 747685508469276684) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403029131) (lf 900827138461597726) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669479) (lf 1080973869248479260) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 9150539929242110165056) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 738678309751390228) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 927847087293972544) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 7822284265248361283614) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 14161084424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139548161054572732) (lf 12751994942) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12953329823) (lf 92369177608216) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874309) (lf 9298167911833444024360) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 1062965523153518652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473729) (lf 8707709972986590625834) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 100066832744476) (lf 15906218155) (lf 15906218155)) (node (lf 64327135043605) (lf 131956428636256) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 7231862344203410636812) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11610988683) (lf 1080971124496269356) (lf 11610988683) (lf 11610988683)) (node (lf 136902151184567) (lf 1117009263874179100) (lf 136902151184567) (lf 136902151184567)) (node (lf 614427) (lf 8855392028460266979400) (lf 614427) (lf 614427)) (node (lf 66528440393785) (lf 855765298430066708) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759285257) (lf 1080976073842098252) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223028284) (lf 9371900839435329765406) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 14161117196) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 15973220462) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 109961363914776) (lf 1351717) (lf 1351717)) (node (lf 1044953874296242312) (lf 136350985551916) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132506789159081) (lf 720652915320127496) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457357) (lf 134151828045866) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 1080971123154092056) (lf 4764803079) (lf 4764803079)) (node (lf 4228210703) (lf 1116987273641295900) (lf 4228210703) (lf 4228210703)) (node (lf 679959) (lf 1080976072969683020) (lf 679959) (lf 679959)) (node (lf 132507192107241) (lf 7231970430594467725324) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 927828394254614662) (lf 15033983072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819341467) (lf 7822176178857304195102) (lf 12819341467) (lf 12819341467)) (node (lf 2056347) (lf 9372081008709192351820) (lf 2056347) (lf 2056347)) (node (lf 1121530463204868280) (lf 11007164452) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269787) (lf 1144046259834699888) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 123156577386536) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 130856850292846) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 846766895268331556) (lf 3375385) (lf 3375385))) (node (node (lf 8486322021408760414342) (lf 1135007171857055768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551661581) (lf 8855392013067104190508) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 6936714436824497684488) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 8707908141265799938108) (lf 3424599) (lf 3424599)))) (node (node (node (lf 92919001325703) (lf 123158389325852) (lf 92919001325703) (lf 92919001325703)) (node (lf 1974441) (lf 136351656640540) (lf 1974441) (lf 1974441)) (node (lf 1826967) (lf 8265042170506912530496) (lf 1826967) (lf 1826967)) (node (lf 13724936103172250681444) (lf 747685508603494414) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 107215270101056) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 9298239993616737894484) (lf 14832804045) (lf 14832804045)) (node (lf 68727732084797) (lf 1044936279357980728) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10478164998020038557708) (lf 1116976278524887064) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8412634141899923931268) (lf 9298023796645367906344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 14161313828) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 134151425392676) (lf 3195173) (lf 3195173))) (node (node (lf 11342766217) (lf 9298077831044803428376) (lf 11342766217) (lf 11342766217)) (node (lf 1062970472097415308) (lf 109964048269376) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 103363220307976) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211625) (lf 1071986461069115472) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 100066161573916) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 136353133035596) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211023) (lf 855771899526365196) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 1134996726899245086) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 927853678659469340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 9371954901322555981888) (lf 15101272265) (lf 15101272265)) (node (lf 13798732086666477846630) (lf 882793497827508244) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 2080563207) (lf 1116999922857476160) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117047) (lf 9371810767442782191646) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958095008) (lf 1004396184787566604) (lf 123709958095008) (lf 123709958095008)) (node (lf 2089087) (lf 13154648132) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 9150341748868272947224) (lf 15100813465) (lf 15100813465)) (node (lf 99135754527527676485877828) (lf 9372026945722454507560) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803303) (lf 14966816828) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 882798990822244394) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 12684992677) (lf 927833887449874460) (lf 12684992677) (lf 12684992677)) (node (lf 119311307415701) (lf 136355548954736) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144046262788341966) (lf 90169349013516) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13758734477) (lf 1491011) (lf 13758734477) (lf 13758734477)) (node (lf 106115288604825) (lf 1117015860944044060) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 9372026963314640552008) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 1062930883168305172) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330573028832560988168) (lf 1008922877850550356) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575609) (lf 9150666011339979096094) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 1044957718626762766) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761))) (node (node (lf 774711505958748292) (lf 123155503644696) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15772262603) (lf 918834391085056044) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 76974940848136) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457359) (lf 107764488110136) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 92369915805724) (lf 11208417415) (lf 11208417415)) (node (lf 7449600039) (lf 13422362652) (lf 7449600039) (lf 7449600039)) (node (lf 974871) (lf 1135020368009855054) (lf 974871) (lf 974871)) (node (lf 132507124990184) (lf 103363488743436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10805698697) (lf 16643981347) (lf 10805698697) (lf 10805698697)) (node (lf 12684976283) (lf 9371702681051725103134) (lf 12684976283) (lf 12684976283)) (node (lf 6510321741) (lf 8855446074954330406990) (lf 6510321741) (lf 6510321741)) (node (lf 8523833459) (lf 1062940782262845478) (lf 8523833459) (lf 8523833459))) (node (node (lf 10671579283) (lf 1144052856904466556) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 139649252048936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1004393987374891044) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 103365099356196) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 7600923333064909127704) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 9372026947921477763116) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 6936723444023752441864) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 129754989428796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004101) (lf 139651063988252) (lf 13490004101) (lf 13490004101)) (node (lf 168232929878050) (lf 918839882200645660) (lf 168232929878050) (lf 168232929878050)) (node (lf 9076798002143725928598) (lf 7600977398250670227520) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320661) (lf 10738581518) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1220629) (lf 123158390030432) (lf 1220629) (lf 1220629)) (node (lf 68723570745373) (lf 138549069316126) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 9372081013107238862932) (lf 778319) (lf 778319)) (node (lf 14020088513050675216444) (lf 882808891795603516) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399822) (lf 6346391613663047041048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 9298059825442386935848) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 14966636582) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 7231970444888118886438) (lf 3162407) (lf 3162407))) (node (node (lf 12416524453) (lf 8265096191712208519192) (lf 12416524453) (lf 12416524453)) (node (lf 100948774286038799349235726) (lf 123158187999296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091597) (lf 127552476479496) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178861) (lf 16375513168) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 134156257230956) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 8855446045267516456984) (lf 15637881001) (lf 15637881001)) (node (lf 1071978770998051014) (lf 112163608428616) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 130307497500845) (lf 6272532573176966791180) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7379454317793297612932) (lf 13087522846) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015777091763) (lf 1116998268757737500) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385241) (lf 7822347334334842257472) (lf 5973385241) (lf 5973385241)) (node (lf 139104664461525) (lf 7231970431693979353102) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108257235077) (lf 138551552819324) (lf 117108257235077) (lf 117108257235077)) (node (lf 139101174472877) (lf 954863187164561438) (lf 139101174472877) (lf 139101174472877)) (node (lf 2089183) (lf 9372081028500401651824) (lf 2089183) (lf 2089183)) (node (lf 139105067180221) (lf 1098981673909780540) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140627843104918) (lf 7526983234382605828120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 8855364989270316662824) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 950362887816708152) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 1044926379995037734) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 954849988058529820) (lf 33538124849165) (lf 33538124849165)) (node (lf 696403) (lf 136353267253326) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 1071944681640542220) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42333143932939) (lf 1134999473395925027) (lf 42333143932939) (lf 42333143932939)) (node (lf 1515577) (lf 1135019264605519900) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 7600977402648716738632) (lf 16711884953) (lf 16711884953)) (node (lf 17114783987) (lf 90169885884436) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 954873085252239432) (lf 10671546515) (lf 10671546515)) (node (lf 140200551833759) (lf 9298077834343338311710) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 1004407179904008204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 1062977066146562152) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 7822194189957278826520) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 105564659515436) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 15571083368) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 11409162282) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074183301) (lf 10200834072) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 1144006672784883740) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 139654889193596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 765688907835981836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080497671) (lf 13826023502) (lf 2080497671) (lf 2080497671)) (node (lf 1116998273120780456) (lf 1144046255204073500) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2056415) (lf 8855365009061525962828) (lf 2056415) (lf 2056415)) (node (lf 136905775456441) (lf 765702107344224292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101715094446217) (lf 1144030866671910996) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526433) (lf 94569274638376) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 14161182740) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 8707628904894762926116) (lf 3178765) (lf 3178765))) (node (node (lf 10847144904496058220550) (lf 864791194214334488) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 7600959372857044434988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 747685508200841224) (lf 7315742795) (lf 7315742795)) (node (lf 3375445) (lf 104466221613116) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740061028098481635332) (lf 13087719452) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417385) (lf 16107044892) (lf 1417385) (lf 1417385)) (node (lf 2023641) (lf 1144030865799495764) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 1044912086343876620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319053) (lf 16912769148) (lf 1319053) (lf 1319053)) (node (lf 16845791403) (lf 8264916051025648255006) (lf 16845791403) (lf 16845791403)) (node (lf 6241820701) (lf 9372062995410194464846) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 846770199171924010) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025429) (lf 864774695634042904) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377215173) (lf 1144014372185554984) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 1004407181514620964) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 11006509092) (lf 3522845) (lf 3522845))) (node (node (lf 31338833158153) (lf 9371810764144247308312) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 13825917006) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 8560054936911655288840) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490145) (lf 129755123646526) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 10994736873683535806474) (lf 9150666008041444212760) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092016033906830) (lf 136352864600136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 7010429357724455305228) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5033271307) (lf 107214598815774) (lf 5033271307) (lf 5033271307)) (node (lf 105015777091751) (lf 927851479636181020) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 9371873836529263165504) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498644) (lf 103363622961166) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954846693886673028) (lf 139651064447102) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 1004380791356112904) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104127525053) (lf 1062953976402378814) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805829785) (lf 8855148807692109463576) (lf 10805829785) (lf 10805829785)) (node (lf 1646665) (lf 9371900844932887904296) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1004407183125233724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 7231970447087142141994) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 11611234469) (lf 1134993975837704220) (lf 11611234469) (lf 11611234469)) (node (lf 1990867) (lf 136353669906516) (lf 1990867) (lf 1990867)) (node (lf 140203907735759) (lf 6789140486433576091660) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9887797121270128132100) (lf 11544059948) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279021593) (lf 1117005965339246620) (lf 66524279021593) (lf 66524279021593)) (node (lf 1007699) (lf 9371864833728054919240) (lf 1007699) (lf 1007699)) (node (lf 16577781943) (lf 846758099175309332) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 1144024269602144328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1441187619047702584) (lf 8855392005370522796062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 1062972117002059788) (lf 1876163) (lf 1876163)) (node (lf 1148553160883421374) (lf 1071986464424575084) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1368227) (lf 9371720692151699734552) (lf 1368227) (lf 1368227)) (node (lf 1044945627757707400) (lf 116559775957036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 128108474212521) (lf 15973736558) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457353) (lf 8781713122063677227050) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 900827138058944536) (lf 1105927) (lf 1105927)) (node (lf 4228210727) (lf 954857684640038940) (lf 4228210727) (lf 4228210727)) (node (lf 729159) (lf 1008911881861857344) (lf 729159) (lf 729159)) (node (lf 1657386792662171728) (lf 6936804511016068513804) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10671480967) (lf 15033172003) (lf 10671480967) (lf 10671480967)) (node (lf 1116998273120665752) (lf 92369580261406) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1728667) (lf 9372026965513663807564) (lf 1728667) (lf 1728667)) (node (lf 1121531563521802424) (lf 1044925284241702948) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7969822186296669536392) (lf 1144037463741677664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 112161460944936) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 122607895838776) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 8707691955289546227748) (lf 3326221) (lf 3326221))) (node (node (lf 819747502366670982) (lf 954863186761908248) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928820162629) (lf 8265060173910305767468) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1044923083607834632) (lf 15906726091) (lf 15906726091)) (node (lf 3490133) (lf 1062952873400860732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205152083657170948) (lf 112163272884252) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1974445) (lf 105565330604060) (lf 1974445) (lf 1974445)) (node (lf 1728663) (lf 7527172407557188288576) (lf 1728663) (lf 1728663)) (node (lf 68727597867093) (lf 129751768203276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 17046683715) (lf 3422724115) (lf 3422724115)) (node (lf 1126004373065121946) (lf 105563719991326) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 15101305045) (lf 9298167936022699835476) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 1098971778305130538) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606868) (lf 954846689523630104) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377182341) (lf 7822284270745919422504) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 1062965521542905892) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 8781713118765142343716) (lf 3473695) (lf 3473695))) (node (node (lf 11342766245) (lf 9298059816646293913624) (lf 11342766245) (lf 11342766245)) (node (lf 1062962225558880396) (lf 16644489336) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873069) (lf 8560136001704948105224) (lf 132507057873069) (lf 132507057873069)) (node (lf 3260771) (lf 134153572876356) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 9372080980121890029592) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 116561923440716) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 765699906978791436) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 918841536971112478) (lf 11476770955) (lf 11476770955)) (node (lf 105015642841255) (lf 1117002666804314140) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 9298113881832055013440) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 765699907515662356) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080579607) (lf 954870336271843392) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 8265006123018195828766) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095064) (lf 14966390792) (lf 123709958095064) (lf 123709958095064)) (node (lf 1139548160517701820) (lf 107762877595716) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15100813471) (lf 7379454317788934766616) (lf 15100813471) (lf 15100813471)) (node (lf 44535120437257) (lf 9371954888128416448552) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 1071979319478042684) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506497) (lf 9002857878166480322602) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 864783491727163420) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 136354475212896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 738667310071709708) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13758472331) (lf 1116987276527599660) (lf 13758472331) (lf 13758472331)) (node (lf 101717107875993) (lf 1135023662652096540) (lf 101717107875993) (lf 101717107875993)) (node (lf 1007643) (lf 9298113886230101524552) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 8781505944386189901844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428896601853558792) (lf 1117004870861127756) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223028280) (lf 8855446048566051340318) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892547) (lf 14966423564) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 16375873652) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 112160387203096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 138550008840236) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 6936606350433440595976) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490125) (lf 103366038880306) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 1135014318682636312) (lf 9597689991) (lf 9597689991)) (node (lf 7449600043) (lf 1144008871808172060) (lf 7449600043) (lf 7449600043)) (node (lf 778263) (lf 1135019268498227276) (lf 778263) (lf 778263)) (node (lf 16175194349) (lf 846753701128798220) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722761) (lf 16107044899) (lf 9597722761) (lf 9597722761)) (node (lf 12685041835) (lf 8264898036627138740254) (lf 12685041835) (lf 12685041835)) (node (lf 9224371956932425629850) (lf 8855392031758801862734) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 765703206855852070) (lf 2056315) (lf 2056315))) (node (node (lf 2080612379) (lf 1135043458626453624) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 131952670539816) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1310803) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 8560136017098110894116) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981061849222) (lf 1144014371111813144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 9371900847131911159852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 7231862342004387381256) (lf 16040943787) (lf 16040943787)) (node (lf 3359067) (lf 8781695117560772362300) (lf 3359067) (lf 3359067)))) (node (node (node (lf 110511187370119) (lf 131954482479132) (lf 110511187370119) (lf 110511187370119)) (node (lf 1974465) (lf 138550679928860) (lf 1974465) (lf 1974465)) (node (lf 2023623) (lf 8855337980866691924032) (lf 2023623) (lf 2023623)) (node (lf 13724918087124272316500) (lf 846764700405825550) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 109964250497096) (lf 12013707411) (lf 12013707411)) (node (lf 35738221912093) (lf 123155906297886) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353237) (lf 9372026969911710318676) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366077) (lf 1062950677867495480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1302559) (lf 1134990677302804504) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 9371810772940340330536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 14966620196) (lf 7986864231) (lf 7986864231)) (node (lf 3227941) (lf 6936741474914936373286) (lf 3227941) (lf 3227941))) (node (node (lf 15637749927) (lf 9371864807339775852568) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 112163071557696) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 882780299124572168) (lf 139104396091621) (lf 139104396091621)) (node (lf 3228009) (lf 1099008059235991632) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 864777994168942620) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418185) (lf 138552156323916) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735147) (lf 882793497290637324) (lf 8523735147) (lf 8523735147))) (node (node (lf 11476885643) (lf 1135014319085289502) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 954875276826345500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 9298239982621621616704) (lf 16711950553) (lf 16711950553)) (node (lf 16712130803) (lf 1044923084413141012) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893331) (lf 1135014321366990912) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117023) (lf 8265042151815214858270) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709958062240) (lf 950360685840629772) (lf 123709958062240) (lf 123709958062240)) (node (lf 14093884496544902529118) (lf 127554087092304) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123708011454617) (lf 9371702677753190219800) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527523827993837576) (lf 9298275998224501112872) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404873) (lf 1062972120357503038) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195205) (lf 8560172049193664806954) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 11611185293) (lf 1008898681950502940) (lf 11611185293) (lf 11611185293)) (node (lf 134704738771093) (lf 138554572243056) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144045712696983758) (lf 6936723446222775697420) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 918828891447050372) (lf 1597622) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136902151184553) (lf 1135030259721961500) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810635) (lf 9298276015816687157320) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 9932767252) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10330573028832560971784) (lf 1080980466318344227) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575585) (lf 9298239963929923944478) (lf 12953575585) (lf 12953575585)) (node (lf 1925283) (lf 14966439950) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 6936741473815424745508) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284316102818) (lf 131951596797976) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13758980235) (lf 1008906383632629804) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 720654014831771656) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539279) (lf 127555697705016) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 107213926793244) (lf 13356032135) (lf 13356032135)) (node (lf 7449403407) (lf 13690830876) (lf 7449403407) (lf 7449403407)) (node (lf 103367511432038938879508502) (lf 1144027567264612430) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852679219) (lf 8707718963693170966540) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171593) (lf 16644333688) (lf 1171593) (lf 1171593)) (node (lf 16845873323) (lf 94568603549726) (lf 16845873323) (lf 16845873323)) (node (lf 8389402717) (lf 9371954909019137376334) (lf 8389402717) (lf 8389402717)) (node (lf 8523833451) (lf 1098969579281874982) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579275) (lf 711652306021744664) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 864791195288076328) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1004396186398179364) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 8707718976887310499876) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241189) (lf 7822284261949826400280) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 9298276000423524368428) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 91268592222216) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 130854501072956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342651529) (lf 878296495940796446) (lf 11342651529) (lf 11342651529)) (node (lf 1378164161560985618) (lf 927847081589604380) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777753) (lf 8265060184905422045248) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 6936714440123032567822) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190542357) (lf 131953610481776) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656265465900) (lf 139648580960286) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1040479) (lf 9298240000213807661152) (lf 1040479) (lf 1040479)) (node (lf 14020088513050138345532) (lf 103364831084604) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777367054) (lf 86871619387416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 98531217785703672605851654) (lf 8855355982071061905448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1004406082405629994) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 8560136018197622521894) (lf 3211559) (lf 3211559))) (node (node (lf 11342749833) (lf 8855392002071987912728) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929465358) (lf 131954281152576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091565) (lf 129751499767816) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244397) (lf 8781713156148537688168) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 1106053) (lf 3408241) (lf 134156391448686) (lf 1106053)) (node (lf 15637749897) (lf 9150593950447406153752) (lf 15637749897) (lf 15637749897)) (node (lf 999912930287337614) (lf 116561655005256) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104127393965) (lf 6936615359831718608908) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1138699) (lf 100066161614878) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 1135012667535654940) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 8265069192104676802624) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513108) (lf 8560136005003482988558) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 83572884127876) (lf 139650191573027) (lf 83572884127876) (lf 83572884127876)) (node (lf 138551351550124) (lf 1008906382693105694) (lf 138551351550124) (lf 138551351550124)) (node (lf 1826975) (lf 9372081032898448162936) (lf 1826975) (lf 1826975)) (node (lf 139104664527069) (lf 12617777212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140627843104910) (lf 7600770210677578252312) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 9371873823335123632168) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1044957721445335096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227955) (lf 11140726822) (lf 3227955) (lf 3227955)))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 59927477723173) (lf 1008893184392282140) (lf 59927477723173) (lf 59927477723173)) (node (lf 679955) (lf 138552290541646) (lf 679955) (lf 679955)) (node (lf 132507192090831) (lf 1098966279404814348) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 42334217805837) (lf 1134999473396146216) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953443865) (lf 1144026463994478620) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 8265060189303468556360) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 6936741465019331723284) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1080973874818842696) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 9371864810638310735902) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892581) (lf 950367282910494732) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678942) (lf 1071984265401319528) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 352291) (lf 8264916047727113371672) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 109962706092076) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1099008065611399276) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342663) (lf 8707908131370195288106) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 10201096216) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 11543085084) (lf 130304812884133) (lf 130304812884133)) (node (lf 9002984002601856041108) (lf 900825490804768832) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695761) (lf 8707628891700623392780) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301854223) (lf 14227767331) (lf 5301854223) (lf 5301854223)) (node (lf 1116998273120780440) (lf 1135043453861691420) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826971) (lf 9298086866831360507980) (lf 1826971) (lf 1826971)) (node (lf 136905641238745) (lf 828752502127525924) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6789122479188201341064) (lf 1080987068958376032) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 869299194305118368) (lf 12215189544) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 14966489108) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 8781415881189735350308) (lf 3195149) (lf 3195149))) (node (node (lf 100616656707719) (lf 900819991233363992) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 7822320301741961707564) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 765699906710355976) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 8707746011679214305340) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205152082650513412) (lf 105564055535644) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174653609) (lf 16643981340) (lf 16174653609) (lf 16174653609)) (node (lf 1777815) (lf 1135030263614505056) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 9395896332) (lf 2007157) (lf 2007157))) (node (node (lf 1319049) (lf 16912449603) (lf 1319049) (lf 1319049)) (node (lf 855787295240175770) (lf 9150359766565317345310) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389369933) (lf 9372081009808703979598) (lf 8389369933) (lf 8389369933)) (node (lf 17114816755) (lf 882798996190953514) (lf 17114816755) (lf 17114816755))) (node (node (lf 33537050976269) (lf 900803493189877784) (lf 33537050976269) (lf 33537050976269)) (node (lf 117111478853765) (lf 7379562412976084877352) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 116009483239460) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 8707908128071660404772) (lf 3359007) (lf 3359007))) (node (node (lf 57728185999397) (lf 7822320290746845429784) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629901) (lf 14228570196) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016382146554406048989228) (lf 93467615510536) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3514795) (lf 1062957271447371844) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 9298239960631389061144) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 138551887888456) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368015970476) (lf 81373255860236) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2885804043) (lf 864780749256523806) (lf 2885804043) (lf 2885804043)) (node (lf 135802505339063) (lf 954873077803057180) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973286937) (lf 8265096213702441074752) (lf 5973286937) (lf 5973286937)) (node (lf 1135041812513980628) (lf 9530114062) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558232961156) (lf 900827140743299136) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 7527136360068471586846) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 1004393985495842824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703836) (lf 1071961175657136190) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 106113677910169) (lf 9297870665461944008728) (lf 106113677910169) (lf 106113677910169)) (node (lf 40136939708425) (lf 8855446054063609479208) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 950367286131720252) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 846770193803214890) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 12684992683) (lf 1144001175226662940) (lf 12684992683) (lf 12684992683)) (node (lf 1728659) (lf 138552693194836) (lf 1728659) (lf 1728659)) (node (lf 140203773485263) (lf 6936714439023520940044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000834017453136196747268) (lf 13087637548) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106115288719529) (lf 1135020364117164060) (lf 106115288719529) (lf 106115288719529)) (node (lf 679963) (lf 8265069196502723313736) (lf 679963) (lf 679963)) (node (lf 9372063017957968363702) (lf 8707709960891962720276) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1253401) (lf 927853686511222860) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702584) (lf 9150539910550412492830) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1071979316256817164) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 1099008062188847212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 12215058456) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 123156845821996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 16376291444) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375437) (lf 129753781469226) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 918841536568459288) (lf 1006706695) (lf 1006706695)) (node (lf 2886000655) (lf 1008900880973791260) (lf 2886000655) (lf 2886000655)) (node (lf 974937) (lf 1135012671428460608) (lf 974937) (lf 974937)) (node (lf 1657386792662138960) (lf 8707691942095406694412) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 13892706439) (lf 15033720928) (lf 13892706439) (lf 13892706439)) (node (lf 12819341491) (lf 819747501761691678) (lf 12819341491) (lf 12819341491)) (node (lf 2056395) (lf 9298276018015710412876) (lf 2056395) (lf 2056395)) (node (lf 9187586568371679461560) (lf 1062939682751217700) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7969822190145161576584) (lf 1117024662070427760) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630403) (lf 113260972589096) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 14161281104) (lf 7852630117) (lf 7852630117)) (node (lf 3391763) (lf 101166076067876) (lf 3391763) (lf 3391763))) (node (node (lf 1035927981128999074) (lf 1008906382290452504) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388872717) (lf 8265069181109560524844) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1062937482117349384) (lf 15906726059) (lf 15906726059)) (node (lf 3539285) (lf 1071960072789819452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10268778631) (lf 116559171977244) (lf 10268778631) (lf 10268778631)) (node (lf 1581225) (lf 109963377180700) (lf 1581225) (lf 1581225)) (node (lf 1827015) (lf 7600959383852160712768) (lf 1827015) (lf 1827015)) (node (lf 66528306045013) (lf 130851279847436) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 82814444134824463330082835) (lf 17047249022) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126003272882405530) (lf 109961766567966) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101305037) (lf 9371954912317672259668) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 11409817642) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606860) (lf 1008889885857382424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412670172896167502018) (lf 8265006128515753967656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041038983332) (lf 1062972118612672548) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490079) (lf 129753378816036) (lf 3490079) (lf 3490079))) (node (node (lf 101716168335525) (lf 9371846792941266337816) (lf 101716168335525) (lf 101716168335525)) (node (lf 1062970472097464460) (lf 16912924796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 8707709954294892953608) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309923) (lf 1062977062656868432) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3277175) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 756691601501437980) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 123158993305676) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 828750301762093068) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624254603) (lf 954870333990141982) (lf 13624254603) (lf 13624254603)) (node (lf 135802505322663) (lf 1135017065582231580) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 9371900858127027437632) (lf 16711885013) (lf 16711885013)) (node (lf 8523800691) (lf 828750302298963988) (lf 8523800691) (lf 8523800691))) (node (node (lf 1677910023) (lf 1008913531800387648) (lf 1677910023) (lf 1677910023)) (node (lf 17114341567) (lf 9150449838557864919070) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764448) (lf 950340894631034892) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9335178535360133824700) (lf 1044942876427747396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123708011454623) (lf 7600815246673852039192) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259970569) (lf 9150666016837537234984) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 1098994320172548156) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522881) (lf 103365502009386) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 900812289282998300) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762089264516544363790356) (lf 138553498501216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796814) (lf 8707601870102859120652) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11610988677) (lf 1490979) (lf 11610988677) (lf 11610988677)) (node (lf 136901614297257) (lf 1144030862041055260) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608356753915930) (lf 8855446071655795523656) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528305946681) (lf 104463537258516) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10330573011789929414664) (lf 1135019269370642508) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223011896) (lf 9298167906335885885470) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892515) (lf 1004392886386851854) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 6936723459416915230756) (lf 3350935) (lf 3350935))) (node (node (lf 10773348921001831055364) (lf 113259898847256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 139649520484396) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 7231754255613330292744) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359055) (lf 8707709980683172020280) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 1144021517937393688) (lf 11208302727) (lf 11208302727)) (node (lf 7449436175) (lf 1490972) (lf 7449436175) (lf 7449436175)) (node (lf 974919) (lf 1144026467752984652) (lf 974919) (lf 974919)) (node (lf 16175194345) (lf 8707709956493916209164) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805698701) (lf 16107044931) (lf 10805698701) (lf 10805698701)) (node (lf 12685041819) (lf 8855193846986918133790) (lf 12685041819) (lf 12685041819)) (node (lf 1810525) (lf 9150539936938691559502) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 828753601639153702) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595987) (lf 1144050655733727352) (lf 2080595987) (lf 2080595987)) (node (lf 55531042086981) (lf 136350717116456) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 1728672) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 8707709969688055742500) (lf 3424537) (lf 3424537))) (node (node (lf 1384489) (lf 7379562404179991855128) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 9371954890327439704108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 8560027915313891016712) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 127555966140476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268778629) (lf 136352529055772) (lf 10268778629) (lf 10268778629)) (node (lf 131954281644200) (lf 139650191573020) (lf 131954281644200) (lf 131954281644200)) (node (lf 1630359) (lf 9298059838636526469184) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798484) (lf 1062937482520002574) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 112163273752652) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311917) (lf 131951999451166) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353229) (lf 9298276022413756923988) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1098979474886524984) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960965571011592206) (lf 1143997876691763224) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 7527172394363048755240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1004403883113906214) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 93469628776486) (lf 3309861) (lf 3309861))) (node (node (lf 128105521160359) (lf 8855364980474223640600) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806735) (lf 113262583201856) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 1044909887320621064) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309929) (lf 15838576720) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 33538124898317) (lf 900806791724777500) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192781) (lf 139651667968076) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 87970326118412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624500363) (lf 1144021518340046878) (lf 13624500363) (lf 13624500363)) (node (lf 9076626847213796245654) (lf 1008918473160097820) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272217) (lf 9298276011418640646208) (lf 15101272217) (lf 15101272217)) (node (lf 17114800375) (lf 1062937482922655764) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671562903) (lf 1144021520621748288) (lf 10671562903) (lf 10671562903)) (node (lf 12819292319) (lf 8855337962174994251806) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 950362884863918092) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 129753110380624) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15101075617) (lf 94568200896536) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877768) (lf 9372062974519473537064) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 1062965523690389572) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 107763548586026) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 15906218149) (lf 1080956277062172700) (lf 15906218149) (lf 15906218149)) (node (lf 134704470204565) (lf 139654083887216) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 91268860657676) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 136902151184537) (lf 1144037459110920220) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056413) (lf 9372062992111659581512) (lf 2056413) (lf 2056413)) (node (lf 113643491687329514818043960) (lf 127553281785876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715094462613) (lf 1080980466318344259) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559225) (lf 9372026940224896368670) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 950362885400789012) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 136349643374616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772278987) (lf 1080963977670688812) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 6936615357632695353352) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211601) (lf 129754720993336) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7305658333200028598407) (lf 1335324) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449600015) (lf 13825064988) (lf 7449600015) (lf 7449600015)) (node (lf 1777875) (lf 1008922876978135124) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 8781505939988143390732) (lf 16846332147) (lf 16846332147))) (node (node (lf 1319055) (lf 16643981379) (lf 1319055) (lf 1319055)) (node (lf 12819259563) (lf 819749700784979998) (lf 12819259563) (lf 12819259563)) (node (lf 6510321693) (lf 9150666037728258162766) (lf 6510321693) (lf 6510321693)) (node (lf 17114833147) (lf 11141382182) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302683) (lf 756688302966538264) (lf 1302683) (lf 1302683)) (node (lf 117111747322053) (lf 900819992307105832) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1004403882979688484) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 8560172045895129923620) (lf 3440925) (lf 3440925))) (node (node (lf 31338833174537) (lf 8855301930079440338968) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871693) (lf 12886392896) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 6936741458422261956616) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408225) (lf 134153036005436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490135177) (lf 10603487262) (lf 13490135177) (lf 13490135177)) (node (lf 12282388627) (lf 954868679756480540) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 8855355995265201438784) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028069) (lf 8707601871202370748430) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190509573) (lf 131954483052656) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953559213) (lf 864791194616987678) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 9372081019704308629600) (lf 778271) (lf 778271)) (node (lf 14020088509751603462204) (lf 1044938478381236284) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 86441664369572064459407374) (lf 819742003800817688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 9150503887250951602216) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 1062972119015325738) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 8707709970787567370278) (lf 3326247) (lf 3326247))) (node (node (lf 15637749925) (lf 9150539907251877609496) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929432590) (lf 136352327729216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057627309) (lf 134149546344456) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309933) (lf 129757942218856) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 8560118005452542083208) (lf 9298167903037351002136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1071978770998050958) (lf 123158724870216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298240007368016167116) (lf 8707502790911056789516) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739467) (lf 100066498166814) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957911) (lf 1144019866924613660) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 8855365002464456196160) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863588) (lf 8707709957593427836942) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954846693886673028) (lf 139650191876222) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 1135007172259708958) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 950336496316022792) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 104464342712382) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627843072142) (lf 7822131139562495524888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503777927) (lf 8855392010868080934952) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 14161477688) (lf 1908841) (lf 1908841)) (node (lf 3195197) (lf 129753513033766) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1080950779503951900) (lf 59926403915789) (lf 59926403915789)) (node (lf 1745107) (lf 123159530176596) (lf 1745107) (lf 1745107)) (node (lf 140203907735783) (lf 10738565132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887652997285959254020) (lf 1135014319756378152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524816023593) (lf 1008919572671741980) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 8855355999663247949896) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 93468420816916) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 1117002671837872200) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 9298086841542593069086) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 116007872626700) (lf 1925349) (lf 1925349)) (node (lf 1148555360443547838) (lf 1099005863165591656) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 417827) (lf 9150359763266782461976) (lf 417827) (lf 417827)) (node (lf 1044953874296258756) (lf 112161729380396) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835899593) (lf 15839420524) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408201) (lf 8781695107665167712298) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221798021) (lf 107214598766616) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 900814488306286620) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 918839889314283584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488510992464) (lf 8781415867995595816972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671480971) (lf 14228414548) (lf 10671480971) (lf 10671480971)) (node (lf 1116994424628641944) (lf 1144050653250650140) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1728715) (lf 8855446073854818779212) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933528) (lf 846766900637040676) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 7969714099905612644488) (lf 1117015865977405536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 565315) (lf 105564391079976) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 122606553661476) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 93469494558756) (lf 3244301) (lf 3244301))) (node (node (lf 127005875314855) (lf 918834389742878744) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162635) (lf 8265042159511796252716) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 828750301493657608) (lf 16040960235) (lf 16040960235)) (node (lf 3424597) (lf 107764756545596) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760605869319544422404) (lf 107215269134364) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1581229) (lf 16912449564) (lf 1581229) (lf 1581229)) (node (lf 1728711) (lf 1144037462869262432) (lf 1728711) (lf 1728711)) (node (lf 66528306159701) (lf 127552744914956) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 87970460827784) (lf 16913031292) (lf 87970460827784) (lf 87970460827784)) (node (lf 1126004373065187498) (lf 9371720695450234617886) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241755165) (lf 8855446078252865290324) (lf 6241755165) (lf 6241755165)) (node (lf 17114816747) (lf 1044928582776586282) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478020865789331144716) (lf 918817891967795224) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125908377247941) (lf 7527136365566029725736) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 122606553006116) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 8781695104366632828964) (lf 3408159) (lf 3408159))) (node (node (lf 57727112224777) (lf 8265042148516679974936) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464516) (lf 15033876576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 110016824868412175078228012) (lf 101164197019656) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3539297) (lf 13153992772) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 9372026936926361485336) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 139651399532616) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 738678309214519308) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 878307491057238046) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 1008916274136809500) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 8855392024062220468288) (lf 8120901657) (lf 8120901657)) (node (lf 1135043461982748884) (lf 130851414065166) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558434312324) (lf 918841539252813888) (lf 116558434312324) (lf 116558434312324)) (node (lf 8523341855) (lf 7600923336363444011038) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 950362884595482632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548161054703804) (lf 1098982773421408318) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 123705863954585) (lf 9371657641756916432920) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259986953) (lf 9150593959243499175976) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 122608163618876) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 8560136020396645777450) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 11611234445) (lf 11274616860) (lf 11611234445) (lf 11611234445)) (node (lf 1744981) (lf 139652204838996) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 7010501415318493364236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9887797121271134789636) (lf 918841537910636588) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 106115288719513) (lf 1144027563506122780) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007691) (lf 8855365006862502707272) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 103364025614356) (lf 2039929) (lf 2039929))) (node (node (lf 31337759301641) (lf 954875284275494988) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047702584) (lf 9298113863140357341214) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1098994316951322636) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 15839002732) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 105563317338136) (lf 1466531) (lf 1466531)) (node (lf 1044953874296258696) (lf 131952938975276) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803241) (lf 16376389748) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391821) (lf 130853293113386) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 954870333587488792) (lf 2617319431) (lf 2617319431)) (node (lf 7449436199) (lf 1080958476085461020) (lf 7449436199) (lf 7449436199)) (node (lf 729111) (lf 1144024268729729096) (lf 729111) (lf 729111)) (node (lf 1657386792527921232) (lf 101164465455116) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13892837519) (lf 15033172035) (lf 13892837519) (lf 13892837519)) (node (lf 12819341483) (lf 7084306415907579953182) (lf 12819341483) (lf 12819341483)) (node (lf 1663131) (lf 9372062994310682837068) (lf 1663131) (lf 1663131)) (node (lf 1121531562716496056) (lf 1098968479770247204) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7969822190145161560200) (lf 1135039060579942512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663171) (lf 116559507521576) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 127558315409512) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 7231970443788607258660) (lf 3178773) (lf 3178773))) (node (node (lf 1035920284480454790) (lf 1116992773347541016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162573) (lf 8265096202707324796972) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 10738532360) (lf 16846282987) (lf 16846282987)) (node (lf 3359063) (lf 12617121852) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11342520455) (lf 116561319460892) (lf 11342520455) (lf 11342520455)) (node (lf 16174817449) (lf 113261912113180) (lf 16174817449) (lf 16174817449)) (node (lf 2023647) (lf 7822320312737077985344) (lf 2023647) (lf 2023647)) (node (lf 68727329300565) (lf 134149814779916) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10134659219) (lf 105565331415104) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372394033306) (lf 112160789856286) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16980386013) (lf 9150666041026793046100) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1044932980823097394) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 1080947480969052184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7822338331541218279556) (lf 8855301938875533361192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 1071979317867429924) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 130852890460196) (lf 3522847) (lf 3522847))) (node (node (lf 12416524455) (lf 8855355973274968883224) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 17047142526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 8781496930589865377800) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178857) (lf 15570108496) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 10603446300) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192783) (lf 131955086458956) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 846764700271607820) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403045515) (lf 1080971123556745246) (lf 10403045515) (lf 10403045515)) (node (lf 7010591510958326464662) (lf 1144024264971190300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 8855446067257749012544) (lf 14564368537) (lf 14564368537)) (node (lf 8523800679) (lf 846764700808478740) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080563219) (lf 1080971125838446656) (lf 2080563219) (lf 2080563219)) (node (lf 106115691372703) (lf 9298023791147809767454) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764448) (lf 1004392886252634124) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139544861982818492) (lf 1062957274937262148) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12953329817) (lf 8855193843688383250456) (lf 12953329817) (lf 12953329817)) (node (lf 57729796874249) (lf 9298239969427482083368) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205353373736) (lf 14161510460) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3547567) (lf 8707718980185845383210) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 918826688060915740) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 139653010145376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374734) (lf 8781388846397831544844) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13758472325) (lf 1491107) (lf 13758472325) (lf 13758472325)) (node (lf 136901614297241) (lf 1080987063388209180) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827037) (lf 9298239987019668127816) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 1044916484390387732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573028832560988180) (lf 1144026468625399884) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575613) (lf 9371954882630858309662) (lf 12953575613) (lf 12953575613)) (node (lf 1990891) (lf 1004403881503293454) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 747687703466000420) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 116558433779736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893214411) (lf 900819992575541292) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 630578719991365640) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408207) (lf 103366441533496) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208351879) (lf 107212987154460) (lf 11208351879) (lf 11208351879)) (node (lf 4228177935) (lf 12885426204) (lf 4228177935) (lf 4228177935)) (node (lf 581655) (lf 954876382914707534) (lf 581655) (lf 581655)) (node (lf 16175177961) (lf 8781496932788888633356) (lf 16175177961) (lf 16175177961))) (node (node (lf 1171597) (lf 16107724912) (lf 1171597) (lf 1171597)) (node (lf 16845873331) (lf 9297915704756752678942) (lf 16845873331) (lf 16845873331)) (node (lf 6510321749) (lf 9371900865823608832078) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 1044926383753330726) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080595979) (lf 1144050657881211000) (lf 2080595979) (lf 2080595979)) (node (lf 97926681079912863791333380) (lf 138549740404776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1826976) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 8781496945983028166692) (lf 3522841) (lf 3522841))) (node (node (lf 31338833174565) (lf 7527136356769936703512) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947084) (lf 9150666019036560490540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 90169080578056) (lf 15772246187) (lf 15772246187)) (node (lf 3440987) (lf 8781713131959281877052) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11342520453) (lf 138551552344092) (lf 11342520453) (lf 11342520453)) (node (lf 168228701880338) (lf 900825483422728220) (lf 168228701880338) (lf 168228701880338)) (node (lf 2023575) (lf 9371846814931498893376) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 1071944681774759950) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 116561320263764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 136350046027806) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 9372062998708729348180) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 12349341752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777399830) (lf 6198817661073102192664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 9150485872852442087464) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1044957720237375526) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 101166210285606) (lf 3326245) (lf 3326245))) (node (node (lf 128104447402121) (lf 9298086838244058185752) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465414) (lf 116561118134336) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823917) (lf 9127460872) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342697) (lf 15972810832) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 59927477723179) (lf 918821190502694940) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192777) (lf 116562057658446) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735143) (lf 1044923083876270092) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 13087604776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 1080976068271767580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 9372062987713613070400) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 1098966279941685268) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 918844288233209928) (lf 10268893319) (lf 10268893319)) (node (lf 17114325175) (lf 9298059819944828796958) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 1004406080392364044) (lf 942183) (lf 942183)) (node (lf 14093884496544365527102) (lf 130852622024784) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1008911880453079192) (lf 819749700382326808) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485861384) (lf 9372080988917983051816) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915945) (lf 14161576004) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260741) (lf 1044928579018293290) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 15906349229) (lf 1116985074618007580) (lf 15906349229) (lf 15906349229)) (node (lf 9003002018649834406084) (lf 138555109113976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 6936741460621285212172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080497675) (lf 13087801408) (lf 2080497675) (lf 2080497675)) (node (lf 136901614182553) (lf 1117024657037197340) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810587) (lf 9372081006510169096264) (lf 1810587) (lf 1810587)) (node (lf 13872496543862660726840) (lf 129752305074196) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88520954912905) (lf 1117009268907638868) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557171361) (lf 9372062969021915398174) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990819) (lf 1062965520469164052) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 765702101975515172) (lf 3293449) (lf 3293449))) (node (node (lf 1026913085091496068) (lf 138548666662936) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 1144014372453990444) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 7010429355525432049672) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244369) (lf 134152767569976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 1597468) (lf 1122313) (lf 1122313)) (node (lf 1360147564766511142) (lf 14227767324) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 1827033) (lf 1117009268035223636) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 882782498147827724) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805682313) (lf 16644595832) (lf 10805682313) (lf 10805682313)) (node (lf 12819194011) (lf 7379472335485979164702) (lf 12819194011) (lf 12819194011)) (node (lf 6241820749) (lf 9298239990318203011150) (lf 6241820749) (lf 6241820749)) (node (lf 16980599027) (lf 801734202898137130) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269907) (lf 10200776728) (lf 1269907) (lf 1269907)) (node (lf 125907840344261) (lf 1008906383364194344) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 950362886474530852) (lf 15638241445) (lf 15638241445)) (node (lf 3473693) (lf 1044925280483409956) (lf 3473693) (lf 3473693))) (node (node (lf 57728185999399) (lf 9150449835259330035736) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629957) (lf 13423263816) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 7231889363602151653384) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440993) (lf 8707746012778725933118) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490266249) (lf 10940039198) (lf 13490266249) (lf 13490266249)) (node (lf 16308953267) (lf 1008911876090232860) (lf 16308953267) (lf 16308953267)) (node (lf 5973385289) (lf 9298077853035035983936) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028053) (lf 6936741461720796839950) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981046450943836164) (lf 138550679928867) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980123837) (lf 900819991636017182) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 9298276037806919712880) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 1062952876890751036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 105014166282391) (lf 7084261376612771282968) (lf 105014166282391) (lf 105014166282391)) (node (lf 15503794375) (lf 9298077839840896450600) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 14161362986) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 8781496947082539794470) (lf 3162411) (lf 3162411))) (node (node (lf 128104447385737) (lf 9298113859841822457880) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644899552838074382) (lf 138551351017536) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590605) (lf 720654015100207116) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342701) (lf 130857453863016) (lf 3342701) (lf 3342701)))))))
set_option maxRecDepth 524288 in
private def p32762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ac201514da29a1d928b8c6e70dca15028a2c03d020a005c05d506b884e41aa3b6c76d228a0cc2396c5030dd20c84396516f819e10128b6c42709e2110a8b5c427088545a61ae843ea2cf0edc1f451658ab218228b1c3b307dd4586213843ea2bf1f943f1515d8b8e1944861515b89124524286515982d61d4e3ad8752a2af054c08990dd02ed406e80d8136a2ab13bc38850f98b4643e284cc5750ab242628a9c44f0a19453e34e85030cee19f436e914ea2a303ec87fc42321fd453e39286278c46189c2a0510989f644228a6c8350fb5442628687db106a1d944199108a1ef128c87b512789f6449a885c4e9221544be27f912e82b7056c0638180a21f120c211910ea297402c8a4c32f228f1f8c8a2c7e50f25450e24f85ad0d9d444688887c4a2831f6c89fc835106544f6371913b89ea17e4389513985ee437a89bc7db201544d618e81272025442e186910aa26712a437c513189121432897c49509d6145a896c71d225720cc41a878b065d44a630b871ea24f136c86f9115104e113441487dd0a19440627f9100a24b0df41d75123a0661be2890c829104d447e3ee900aa23b0e7c3d3c7c510521e9a88dd03320151f1e40e87c6a233138c88bc42308fa10dc2cb900aa22b13ec36a90df0e3a444e4139111905220da887c437026e44363e288290ea5442e27d86d521be209c4148767106e44260bb84590e39441e374869d220b140c18a8726a2071f144148766a203126c87650ff886e43f63e3881d0eba05aa87dc5750e4940ce8198826a1f31a7428185990a821b9c3118724a1ef04840a450f58cca1be2879c6770cfa1502878c7e50ed943be35086ca8eb720a43ad50ed89de145a875c4770d95207e3f187e5103d43a619790e78eca439641a878aa1c70484354829aa1c3140c34e8726a1bf1b5437c50dd82d6436e3b288350eb1436608e90128c2313fc30850d7892a1b2a0d9c03503654356278835d0881434e154848f02711de6032877910421ce2868c5830b0211e2867c5d30c65433637490b18d521c9a84bc1ab0b06425a820c1ab20820a4423c8583216141060d581cd05861a7c82050cb8a7614bc02a81cea09b06b416c904d0425432601e80baa18f159c21e868ea18b15642db50c38ab2182a860c49f08f141962bf85d320ca074a85fc6570ab215ec0f985b6a17b159c34350bb8b8e092285cc57b03e61ffa823c46108c6411a85bc5750c6542d62758442a1671a8424f85b30d9942c602d81cea15f026410950ad89a602441ed80baa15706bc32f82808f431f643d043e587ba0f9426950a982820b2a853c03d020942961c08020a147022405650a1868e10c41ac509f810e029a84ec49308f1426e2ad85b8a13319442dc509780b60742820c58308f11b4602290408d931b2423186d08fe7204c3f950958b8e1822849c16102be00823a2c8230e89424627a8710a11f0c64319508d8a6e18ca397c72f0005422e0af82e8a113204c3fd480f901e208c3f8437586960f8c1ba5087868e154c218835aa01306a4804478387be0f64269475790421e0a39bc1390e6e1d5a38bc4cd07d91c3e38784bd0e2d42161a58374a107016c23c50818aea16e283fc5750b6d19d61a3835b0cea1e7c408c8011021090e0d4803f048606e23bfc77f10421e623ffc057039d1cd639a87fea0fb20843bc47f981120f443fc820aa0f706a4023856b037d41e62e485cb09a541de2a080210392150401086ab20eb04a414f506783d606a483a81bd0a4a149c8335075800a001c0e7852f042541ce2e6821284ef03ac13b5071a0d21d0a837c34b008e15ac1b8506d8696011c2b58372a0d71254222506990421dfa833c1cf20cb003c10943f188ca0a7a1f5c3f109760faa831c3bb07d94186056905f8ffa1d263ec8748a0bb1d1c82dc8130f3941660d480470ad606f23b9c8130ee5415e2e982128ff317943bf88210ff1184627584910a29183630685270c214156381823f0c11414e41a8764a0a3158c386504f899e0fa25cac65f0d152e1e5cb8b950cd62e1a826c09d09a5412e34986bf20930ccc40d881d0f1d411e27f8725099a100a3d5c80b0f5516fe27f84990a2916f62df85250b79411627f849b0a2d40b627f902ca0531404814504387460e8423c4d238ba618d2690cd211a4611e22eac5d504250ec637686eb0a810eae1d88461075541061a5843d0ace0dd22e7c5d10b9e134a81fc4a1029540f6250814c8b2f1f742cac8290f8914762cb851d0b2940ee2718435207305a481bc7c7103a1d7281ac75b206720a43ee43d5876a0f52818c49909fe409c25d8512a05712641be902720560ebc1de85750b6218ca229c45908a61c72817c50106fa40b61db8404a05713fc814c37d0811409e1be84ff080940963748728a04713fc2768512a0431b8c38a4639876e0f9a31bc6390a5e18da80fc4fd091e044c154817b203b04e480dc765106a1d4280cc2b70946053280bc71d0f7b1db43f2883c829f175c2694145829e11940a242e78f36208c3de42e585ce134417245ff8ab616d22f6c5ed0bfe150280ac5ef0c021502809c15d030540461a3841f083a0d5a807c8df11b61502806c6430c823f42805c4f708fa135c286409583060564082409181220254269500980860702803c0f3050138c60d081b29b6b38c401780291b6938c671880251ba5) (ReplayFast.packedGroup 6 0x4996008810aa4c70edc1f647378e6e1f9a930c49f0b5a1b1a92fd1b90d7543ee35390fa8c4f1a0c33d862686471b7419145e98bd246da8c1c149029a04048e0415b8a0a056a844c31d024e0a6a3e2c4ff23051e76844879c8f531f143d447b3905e1f943d9525d8f9620ba92dc7a7073144c627b91308d7b470c35e51d9891e13a48ec51e5891e0aac030858f23c949661d583a90ab615e42db5257823a467a286c4f70a19495623a83ae85330a6437c5253861e405a928c18f2269493e27f818f21b1493640c86b6a49713f40898176a493107c326518f8352463a80ec48d00c24072923c0f9029149163c583308dc31b8436f8540a4871a4c35f516f903a1ea23cbc5f322dd1d8e3cb8762a4830bc4388520789de48fa8f2d239027145be2f48540a2c713bc8d84bcb881a2f2a419c83509f620cc38e512989fe43b2884c2a7065d1e164098784a1ff207c35f50b189f644a280fd109089e113480b49a78d420adc367451989fe064c28c49a18c8e0fdc2ed91628a2714141be916e8647141419190b0888702dc0104435884610d221fc44309fe13bc4d0849b0a250d8e21f916906c6182a4d0c27516862e8c87f9207088613bc27f91b1247e118c4d083090dc62ec44ce8bb5174a1c94030862b203e03145d449a18886481c27790ff247e11ec8d88b431746269c5d8830d209647942c789a0a47f13fc28949a7854e0a944d3523d89c603ec887523ba3d62ed28e9c4fd23a51d9627e83330f161e3c41a881d0eca206c0bb923988b21afa901c75b0f19469e3099028a1ff110c28bc49d09de13fc0cc851697ab171c8db480786f20e723e2c81d100d110e90381530dc62d0c9018ba30f8a43fc4d282a502262f543b288350ea21d648d3847b091a120c5e38bcf084e19fc27991691796139c2214bd582a613f40bb8bbb061a47ac5ea51a7a34e04dc5e7923781f2462624a9188a1ff481c5d187c5174247ac5da830d246626723e2c7c5175922b627190fe8f8b480c25187c508fa22ac5d086a1056e1b2a455c67f17551f1690184a3240e2e8435082b70d960adc09086a109ba128c27e86650cfe19dc33e88ab115a2eac88c84230a1a03e43ee90f7029620a406f807d00ea1f145d2837308660d4c5d384f507d60fa42f684c7098248d6367857908f148be34e86caa3af140c8eb8bbaa40748bc5d651e5861a1a4c15384fd0226480c8f2473380061f64399522fa45e2ec2919c4dd02a6461627e9184a0af06b482b5231822604da8dac42709e646d2915d05907551f8e3f187e50f2648aa917d20717462d0c153922d8612451a915c2a72415110e279871108860bc4914c0f902d5489e0f48dd6a44b05140a38121058545ce1be9172a44711d40a3522182ca387a3e5c7e50f95487e2de8f288f6b20d43da521d8326486e27791c6a0e713ec349921a827706b483941338276113c09951cf89de13fc0c791cea437185c3268721227e200a90cc4b3094e05aa8c4c427231145a62139168a1ab109c86a50cd8a0a0c7486652178fc61f943c983349013202c40450eb88ca43aa90ac4f50bf21c32909c4d30e1a46442fc83c2a4231a7c2cc86c6a41f13d4386514789ee451a903d20715b548363f187e50f26482e1858332a31319fc8c45207a40e2e848f880dd2269482624191a6a40f0c745d05205854e0cca901c8350f160cca900c505031643628a3d147234947fe07d816aa3fb044c184917b89fa45ea413c6bb05330a6441351fba2421e3280bc4fb202d47e624784e9084603ec335843723ef470c35d512d89f644b28fac6650e2147ce18c85032199476621180fb23b147c6282812702ba06228f7c47508e60a6a8f6c3b709a547ae28191d6a3d3040401051e78cf615028d0c4f709b61b548d051e58eca20cc0bb84b30e39471627091c4853320a440c4297852e11dc14c51e38ec21f9441751c58daa1a4c21184810cd647128f0c4e301f6044c8875017a02e05da8efc6a9235147760908497029146a628191a8a3b7108c8ecc66b086d475e18f90cca3ab13a4247866b22a1474e0bb90e70665474627f91cf893a145a8e6d0e5066144d62829134a3970c2419751c980fa40f28e3c4ff0a31471621b87c50f9620a43f28819106e20bc35b871b0c7e1bd28e1c5951031470603a806d004146fe3499114a37b108c1a98432a377206435d51b9a27e205a3e7c8350f9e116a8dbc6a30d4e15028a3d147066546d624b8442a367199435d51b189fe126428947958f2e1e528d7c83b0f73202c3dc51ad8bf20fb28d5c0fb0cd6443a8d4c6dd0e4d469e07d8136a34b121c26e850ca34717742c48ffca3431c748a0850ca33f14141909012a33b122c8cdc5890d7d466627d830f22511426242841f0a11465e21584d2a32b15ec2dc517785fe45da8c9c465231546462f486e10e19463e2af81baa31714148c5518d88de11dc8c5c313202546262798442a263137489851538f161e4c41a87e50eca1f8c8a98176a30f0c3427d861706621e2c41a8765106605dc22c8720a16b109c85a5185a262044c3f381770edf1e5c3b7518389da14528c0c3051e0945fe26e8489226204dc3ef8755903a1d528bec69f0d3615028bdd0e902ed45e641488270df545de3718710a2b70c2c8ad51758f161e4c41a87e50eca1f8c0bb84a90a1943968728832a2b713ec26e915aa2e7)) (q (ReplayFast.packedGroup 6 0x470c35b53518f5e45bc22d86bf073a04449a0c2a326811eee3dd876f02f14d3e22d88388bff156c2ff934d8a621a1a9a5c56706d94d261dd83eea68f40d42865345a2be143232ec65d0d0d4d0e2fc85f306e14d0602f814ca67f04840a6533d86fa100a946c75b22424a3299dc4af07ad4ce60a9816a8bd317cc2f4533780820dba99ac47702914cce1bc9156a663128c2d782bf0d9d4cbe26b847d08320d4c94a532d819a008294bd297086d4cae1b9856307d94ca63598ef28b87170c3a653278d3a1b3a992d14d050d4c8e03d8144a6431b7498fc69d0e494c7613f8662a637118423a814aa633128c15f814aa62f15ac84253158da6134a989c47702994c463dc87e0a61f04740a6530d881e455a985c3d10c9d4c262e3860aa60f126428d530586a219948b053038eb605a2822c4ed20894c062d786c8a5ff17e41f384cd0e2944761a984df223a10d28fbd1f7086d4bf63328436a5f701041b852f98cc2401a93ed27d086d4bde3d8875ea5eb16cc2d48370a5e71b8c38652df8d264b7a978c32125d94bbe0088104a5db1ba439352eb8e4e1c94183861302f60fec974c7b90ed54b9e37084d2a5cb1b8c26952e38daa1c6a970c4590d754b7e30a871aa5bb13341f692db87ce01041b952d9a21a04ca96bc3b90a814b4e3da913f25a54b562f683b907cd4b4e1fb92d1895e1c6a967c4b30e394b361b283a8a5971b54964c6930e354b1e00b8104a0cb0d9483247a78f4e10ca962c09920ad4b0e349871ca5831a4c95fc6210e414af61be8404a57748443708710a5730eec1f452b78d26468295ac37907f14ace01d836ea563158430452af8772134a047c08f017520860948820a55b20f4955d0f102f54aa624d923ea07313a407d903923b14a9e1879232a54b044c0a98174a54705740c452a18daa1bd294fc4d70cd6402c2cbc59708651c0e38184d2a53b1374286815325371f6c8298174a53301fc24f85b322494a5e2ca87dd0a194a5621a85950fba0a1a92dc4df06a6496c21a52938d264a4636a871ca51f05740c0528da4321be240dc6191035454e24f85b322a60eb2945c82b0df14a262b38370a50f470c219468f876e100a344c68f0a521a228ddc4830cd6138421b910f0b2a11648dd50a98936146a3d2c4e701f648241a990a88e671ccc3d25285a4964a0e878883d2503185c39052398eaa1ebc2479239241149fe24780fb23b249f68868134a0eb071483a517fa2fe1ada93dc4eb092248fa93cc6930daa494a3a7c72f0e9d4696023856b0381460e40f8510a2ff11541cc51758dba1c92313c6270e49455e1da83f6a2a711cc3665151895e1bea89cc04506e1445e30b871aa2170edc20250a9a21a10d2832c5b30755415636a91988d3315741b645238d32148a81dc7750e9202ba4d0c37d074d20d601b803b088120a61b39160904703e42224821824a008240ec3c10a811eb61e983f70f6a1eb240dc4f91341205624b918286c7109c1b147f98a9e1fe2409c4f722fd202e27b9174900313f48ab47f789c645423f6c4f722a519d62a986748fd7108c81d40958a0a02523f4c4d7222d1f9617b910a8367155c0d947d989d244e23ebc4f723490cfe19f90a88fab06b483242778b9241520d3c1a704ed05e627e81788a2313dc2884279834e09e213dc1a704f5082e0d2820a86af0d1c1ab4359868e0d621adc34706b506de0d081b687f313e41fc4437884610da219c4230865143e27b850e8e3b13ec38e417d89fa05f20bac4fd02e905ee27e817a8e3f13ec38f471b89f61c6a391c4fb0e450ffe27c83fe87fb13e41fe43f789f20fda1fdc4f907f506d60d081b48ec31f943b040039026000a39ec8130e791e6e411879a8f0f208c3c3477190461dc23d8c80b0f61116e40e845a8f5f207440d473190521cc2076c82901d91e2641487ae8e9b20d43a64781906a1e021bdc78906f51f4e3c487f68f831e243e047a38f121e8a39fc7d90e7d1a6640086988fa320843e8472f90421cba34cc8150d31148e3f585228fa31fa429147a58fda148a25ac7d709691d363e984b48e631f5425a445b8fa2116a1bdc7a506f503b63a680ec80071cc4001450b8ae2070e0d181c28a1313dc284417789fa05da143c4f70a1503d632f80f5050e0a028b4c49309e245a2390c4fb0e4143ee28190fa934f128c4d35277833a471a87bc2b721ed436628290d8a1db140c87650878066421a857c1ad215d42ce15a90b28fff06ac3ff4b958ad22e522eac1ad0ba940962819024838306a40e041bf835206fa1b6c34b06d90dce1a583728cc710ac33140f7885a03da0ddc1a9037506f60d481bc837306a40dc41d1835607420e9c1ab03a5145627f8514839f06ac0e741cd835607320e5c1ab0395111e21384468883109c2204445884e11121e1c34f07850dbe1a5836e86e30d2c1b844058a02101228dc4ff0a350e261a68388842706b410944078a02101a201c5010805102628084088817140420547258a061c92394c5030e510a060d78280a00f06bc8035019824240620c3c505030d06062828180a027141480941838a0a060a0c2c50503091c9e28187268e57140c395527589321f128f8c31d23e149ce36e90e0a4e30c648ef50b9835642e2833c22b20cd49be24c9022a4db046c0a3526b893e16b436641898a0a0622934c37f08f1499e20e85dd1fe9) (q (ReplayFast.packedGroup 6 0x46a417f85271c7d395672a8f471c92088c7ca4e559c8a087410b8e389c8b504c7ac4e339c663d4410c8e529c67087410b8e329c873e3472182231e7d38fe351927127a24fe2716c2ff23521b743949423236d2f567228bd51c7e086c7164bd584422f52722ce551eaa08647c84e359c6a08741118f429c6b391410b8e34a84b0c9c133819700a1508e2e385d327d21c4aa10c0d70809507e0038017020d50767d482171ed1506e00d800d017550662b281bca82f2fac5a2858b17d1505617f82e4a827396410c8f94a823066c894540f8ad206eaa06ce13042e383a5eac2271e750b1e01f81b885770aec16349a985fe46a423186dd0e5249cc4d4871317aa4146279868320a245829c3d3870d7d43fe243858b21fe1432a05c1fb0371502600b810ca80f15940dd5405807a04320b8c4e7014a05ba0b3c167095205c2a01c4870a19500627985f30d061c32252c3fb094a0a1a9ffc0f921a94ff626c8286a7f7136420e8286a753010c223519b8086011c220474f8a6614e431a41578a4e18d20aac35d275103fe013924b02f612b40a9815702aa013422d80ff06921d3a2f4c7130bd21c428c1c487083e460c8cd4ba7a7f6177c2ee8ba6a7f7306c2f08bb2a7f30b94174816104254fde0d781ad05c94c0e9818766a7eb123c09b53f3895e0fda9f8c5610d0d4fae8b093eb22d54fbe80a8712a7db45ac8b080f327d7011408253e9897a12fc17551b98daa1aec8dc871aa7cf0efc01050d5892643529f2c493075d4f8e29785b4a7c300f402084409fff16247ff45e98dba17a431352f985d64be4172407780ee01bc0105393807e4e4a9efc4890a1944163749104a7631f4c3bb42bb85720ab44d682ad05764ec45f353dd82ba06129edc46508ea0eb29d8c2ad17ca4ec415682a314aa03ec9ec8ae903223a829ecc11317b54f5e1c280cd08094ea603f93a8a7ab05640918182a52f135c94b535da6ba0d5a9e9c12323154f46140801704254f3e2c893cd80ca4f2e39f87f4a793103c9e3c3b507f54f1614082e8a6d317ec3894a718c2a1c824e7c11315d10aee0ce82ba935346a436e86a30e224da438946618cc20a0215dc2ad057626a453882bb135230ac15682b905764ec44d4938b139d4f0e0898a18a783186466b53bd89da471a4d4d3bd27620aec15c89a90d124f049c593bf137d4f0653393bf8cd63cca4d4c2ad14aa13bc9de82bb05720ab415189a88d7b120435e8436a71703ec75049a989c6120417f86e322ee1c4c33285610d1614fc29e89a9135a2fbc07d938aa77b0ab45f253bb82a6492a9dcc7af0d7d4ede2fd870ea76b0d4c78c53b38a6e182a9d8c2b902114ebe3448f32a75b1dcc3a353ab8bc61bea9d4c5b107554e9e3358c26a4cb001493253a580864e8e2b481c0a7431624839539b890e4e6a80dc1132036492a9cfc4a70a194e768a08286a737120424789f8a73315e42bb8478a72f106c88e49e788fa120c23f89e6a72b27f42448ce8a727159412381c0a723033c0c052fd8d264bf29c7c35308694e3692e90de9fbf178c1a98fdea4bf1b5492f871ca7171a4c8fb53898d764e1e40f8286a707197c803536b85d21754172535f800e084a11bc23702754bf6240866b09c247da96ecbeb0cd62fb281ac4dd0fae40d499c528581020acc090903ca2774df41d3511fa2c613bc2fc92dd227543be3ad911e821f13d42fc83e68213043c004810897b703ec4094bcfa6220ff2028c051179e2e8a5e9c66b0d752f3e1398bae95bf127c2d683a695bb044c0a9927893570c3c94249a98dba0bfc18a936b22ed268e13f868c80a32e8c0ce80508f0f126c17dc2b121dd01465d5899d1746064452289a313524d7c5d680fb09c6108c80587db0fba1f7c3ad85950eaa10dc21a8bb113561ac4155805102262b6a028c4f70dde04d43e7802b071a0144032873b0f0e0bec99c8ada93570d4480587df0eaa03ec40981332472044c02f85870b120eac56f49a9934629149af8ba313522eb4271900b0fba16544d586a117460ac431e86650d921b2c232849f05fe0c44387829f0ab209b48ca49a9832226a24d5c43701f626724d4cbbb15ba402c3ee859509c6267c07d92fd02a6402c3f088090fba1d6c3ed905309c603ec089923310264ce40ba82a305e21b2438785870bb6097432449a393462e8c0c88ada93474d7c52289a3175626745d6811301f6138c211815309fa44c440987db0fba1f7c829875b0b2a1d540ba816b086e10d409a802b009a26a45ed82ab0d621f3c1c680650e761e1c17d49a9a3b22ec24d1ca45174626a44d18bcf2466441c1878bd2935329140a984e3270626944d4899f23d626ac36a9385861e407a9c1d383175a47ac919830f17694e0e5d19107177e4a9c5dd5381897648fa9bfc09304254df601d9084a6f70d3c2695379818a05d29bbc4d7050d4dd631584028dcf15d48b846e58e4e1cac91786cf0dce1b942ba855b0a814dce2eb809d04254dc601f81c0a6df1a4c35d536d8b4216ac2a0536b8e2615848d48bd50e514da62b0868aa6cf44fc82a53658b661b3a88bc6d5222d4d8e2ee8a48a6c306f400281cea6bf4d7c4d18489179d4d7e241847d13494d763d18776a6b718bc3168540a6b345ac8b0870d02064d5e2b18370a3eb0bc48fa47bb8e4a1c9c30983070f760ff29aac15302ed4d4e1c48478a387) (ReplayFast.packedGroup 6 0x4b0c259924aa9cb414c89f817909664b0aa71cbff0cd62fda7c8c34d085211e27a1cf910b1e3d0a058c0b1016a0082936c497020249b2943c481250d538686285591a95537e08d80f6a66b118c99a54dd835e06ac14e54bd824252f40a6522388c2488aa6dc3af075221b62ae908490c3108c26f87308f4f21b4437802080d7218c430802080d31e9c1cc400180d2000403546b98d72113436054d98836162488e5287a50e1b02a6bc12100f60acc0a6488b910e222c01054d59132226c01051158d260c3488a549388c21452a34c51508c2119420284cf0301518e26f938ea72f06aca3151b98d2646e29cac47f272d4bfe27a92fea23b11fc88e525b88fe496a99cc5cd29252e165c29468994f328c6534ca5882e329294fd39b2729109623e929e86f7137499c40ed884a03b21a4c34906f51f960a987e4a97f140ca5f47f78ace1fdaa11c0932845502e01c940aa2e7126c91741b38a0645ca0d0c1a10365471627d91c4a52b11f426b9294831b04740c654878922521aa08c49d2821534e27792a8a35713a48d54cc3855e048466154d18c2a4fcc38f54cf8daa0c3480f54cd8eda05e29f3c409080e0e149f354cb8a12107c3f088090c9d53260cd8610831b06348c5509d884e4272a63c41306f20fda3d6c3b50f5953160ae85050dc613d426954c3831604740a6815b238153061da943ca97f10a41a684a30d3a11e2a59c34b069a14cc2958493296552f6231829ca977232433588e6916301ec2dc48af915e17742f188b0915f24c42ef88ae8deb20dc89086f4a97312442759160a95f0d3c29c834d0a6652baa5bc34b069e13b41f354b586960d34299852b093252ce1d383a900fe16daa58c34b0a7a14ac24b868722c152be319840288e311c40a654ad83f606f2268c4d10e254f6e30c862112a10eb625083ac9c874f6c81e4e339c66390aa55c71d295311640bb54a7801a006c08780baa94b06c45ea82251c690b7e16f84d2a9471b8c38954978a0610a41a686a9292d24b656f810f124324b42078419124124b64968413123d043e1a5834f021d1ec63d887e0a9430d2c1a6949f80fa12841d4549d869e0d349ba4adf86960d3456f4d5b83fa356aa4dc495088152662518429069a1a84a4bc12108f152560528166a92708c43055491838209840df548f921e0d4c489548d926e24ac1a98942a7eb0aa49fa47a98f52193aa45c0c9077e1012a44d43b0c0e1724392548789d611023fbc43d06e51bf624187f68dcb126c34e86e48def1bdc25386fca90b127487654838a0213fc2828ae3018a2f32a0cc153203d4d860a99460a29b143c8a68178a57f1dbc41f92bea30b129c25991849b0b1dbc41f871e9af30dcc1f343758082158c1ba4d6f8af607ac2af93609a5b34b41118d6e9aef06bc0d682ec846f024c11b4d758cc615026b4cd791ae607646894d5d866643943904d599aba35646b481d71aed35660ef81e51ab135766ba8d8503b635726bec03f283135b629381bc9ab7157c6a4c03f037934360f181d71a1934ae6958d6280ab01540734d2b88da11bc238845f1a92348268ccd5b1a32086c6954d5b8432089c6be4d179a2e356c1108d6ca903360410c8d32a8ff15ec0e6547d801e084aa3dc57b051607326d4c2271b5151de2af9476a8f31d14055547783fe00e40de54758eea1cfc0314d9b8e7e1dd26a5c52f0c1535261138d9a9a8f351c6a481d71a9550b61da86d5285934e6a3281b681d7196c075827a9a6f340c3108cde9a6b15fc0e64d0b83aa34dc69a81e503c634e4a378d0a80af015c0e554738b821792a38c055039d51be02a946d8af6073aa35c4c3096e4da25c2c5010a062e12a34c5010a062e643108b82970b18645c25467a8561c7a5c2c617170951969d680a6a8c7073c00a8540a8c31b5480f545f83920a72a2ec1f100aa516e2bf81cea8b3013c0e152d38d264b4aa2bc5010a0618daa2ac56f0b2134ee6c082551a7517c62f88540a8a7054c26e8168a6ef11f49bb545187962dd2a27c57f0ffd026628085050132015c068544d89461b3a82ec03106ae4174054544b805238c2a24c05b00ae1012a23c5cd046242baa22c02f1c61510e3d18740a88312740cc87c4a87f188438f543d86f2104c1fc4cc3893a066c0a44ca7a87a329c2098cc2994710746514ca5882210546524ca3882e107c651543d881e1064657543b8b8e181aa1cc49509e619fc8b0543786a6106c7f246298c520e0c20145f589e20edc2fa836707cd4b9e27a92e6a86b15642b086c6a86712142098286812f03c404b8020a863121428852d3890a0de420986210a224b4c3ed542f8896115c143914d02ed50b620b861528561c6c2268455050e4c441fb542b907620f43dc915f07ee112c1435429892e01d408181468b5316a436654278b9a159411a860aa84708cc01f80baa82b21cc2c48868a7f3037c1f453d1846a501a4d4d1a90d4649cc17f93f90e1e4f444d4852b0dba1c4c279868aa7f34fe49e889a923521b7429c801f0a560bfc351872924e20a04329860b04620b929fcd3d1135214e400d860504264fe2a09c8090fc14fe69e889a92352007c3519271050250529e8c1ad05fe06bc17251b78ac6159c3874f919522162c51a4f43947a162451a4e3f96a616245a449a984ce26a2716c037010526a671682ff27d226a2716ce2d0dba)))) (q (q (ReplayFast.packedGroup 6 0x1e54ace832ea22b568488a82a3054e0aa45f28b4517ce26b424084e120161f742ca843701f24c8aad0d11505460aa45f389ad090e567e26d9593092e1f6c3ee90530eb629540a982f702ee05ac0889246a22b2f9c24391152b3b0bdc52a54f5969253d424b94d6aa1347acace86112a1156763578611275d566e17b8a5aab2f424c2695115865e1e3c88a880a8cbb12a428643678d12133425e865d06ce565aaccc4cd097a45a41ae865d2b2f15841f3559589d205aaac9c4db0a194e262439388ab230c248e9558189da4742970c44f25c12ee62ef8bb8a40b48148bd557f855248c29dcc459277142f622090bd22d53c560a98be7299e2fba051d5810146184478a84e52afe2984243850d0fb644fcaad8a68aaff560419380a30c223c5417b8f05060a09ac17b8f0502a61394ac794cf2afe30f2ac7cc37230e30c2ac0d5812b1b47ac52a558b86120cc2ac0cf1509ca028c0a982f70c2255f4243850d0fba1d6c0b680a52b0247ac1358ba0a9830314a605589861205e2ac0d1eb1e0a2fa45d0957f8bba08fc797557da3d62f9aaacc4e50df612bc1e954d9a3c605b29c7c80910594d469a885892a42535c4d85351981226ec2c794d716a548163c79115889e556278acf15090e136428687db0fce44fc3ca8bed23d6310c349830d08a31c8430b845118753c560518611186919b618483328147028c78a866d2afa2f9278ac6af0d124efc33648e582a60c240bb466d81461364243850d0fce1e543ed913f0d5e1a245f691eb18863ccc349830d0e42185ca7e8451a40a09c45ab43c7a416310a051c0a32afe19b452f815305ee309c6028be52b0e122c46284e509fa1a4c07f830d0daa556c88a9585136e405c41b88390d661274228845722421cc49a883c70df519b661680a3aafe1abc34480a3277e12045338c0d137e0aa408987a481471abc34493bf0145099620d87aa814755fc3578a67186a303424e80a31876106c3d592dd0b12106c1a98481078a1abc09094d9271e03e40a38149056616f49598f1481471abcac092dd093a048405182a3054e053403d8b568147054cac0958918860c34349866d0cce238447284df09020994982912d065e045c08c86db0f161e343c7913f0eb61ebc390816b02da1afc2b780fd01461cca132d5812b120bcc5d9958b04ca2d5aac5cc43181a163ca7455898d5e47ac96e5587a3d630baac2c693061a1b5489655838bba2adaac0c6af275d55fe35786891e664c1c9d3557d89b2121c28687db227e556c35786891e6647aca9f557b855226b2abcc69321fd55de16191c8aaeb0a9c5ab55738c5655aaab8c3532add412618690488f57137c1a985890f5555be24084df0865412634994ed089e41229d3d3a7186949a63559268aadb20d40a5556b8d520c7c39555698ac60db23d5c48b0f55559e09082b3029555960908be687370e6c02f8144aac70df4a6d556185664c8aaafc4e505ea4eaa8bfc48b09be0d4c21986b307311f263de92c28f5710cc3e485950f5620648bf5049a0921aea2ebc5d7078555761d884d2aab70c3494955598f5e4b8285ac491216953f6a7e8c3a893312641be83a8a14b0d348525557a2421bda22dc38f08b54e3e26f8589271e496c2ca845510324672a77c30f20e54c163498fe4a2770df424c913b29dd1d163a2873a8d831ebc8b786c1260a0e62a96c2a9091e1a4c186952ca08f18ac823923eaaab1aa439255538cca52e2aa8c5590b6901be0378274aa9f0c34633554d8cd61be28bcc78d096645e2037c06f0041552e1879292826f1a0c8b540ff8552044c24784fd0d260c3436a871d29ce20e441e88170ea243c435d90d3026e19ac07f54e7a0a644fca7355498d0617cc38a55478b12106c32640cd88220314a79406f9042071403780cd070a01720bec411018a05f497494f2aa8b01fc1d746878a7e1a1a9a6c5252699550e295853d0d0d546e292951a8d5b14cc29e86ad1f21550629585330b6954fe3358c2ea3ef12048fb553d82420a7aa9dd3a71e6554e62c58f28a62f011c98b5537a36e0db2a9ac5270a5e16daa99c043037d54c62b09338aa5f1784327552d8d76205c829913f259e492aa95c043265954a6296853b0c15549e0e581cd00b24342a92c1cf00b20a6aa91c38121394ece29493b2aa4318f42c58e3ea3b712048ed551f8ac6172c303551d8ab216d4a8dc52f0c0d54662f18bd8aa2f118c232829aaa27149c29b86869de7544c9f846f58daa1bd274ecef31d3a04c46e646f58dea4a4a22fc45f09a554562b08563088d544e29485370c0d50ae1da840f0c4250ac39053fd881e4ff2996c56503810326064932ca9f71a4c18794faaa2315a40df550f8dba1c4aa86c50106fa4272a85c315204954263358be48bd717ac2a043f188c60fc2a83cfcf1f46087c7fa55058cd6178c9505503881e321a47dc8fb11fa0082a80c37d291553fe1a98fe68b2f10641a98597050d53f63358c2886c7124c1b154fba30a1c72a7cc5db0cca1c52a6cc2a3029a0524616805f01f25362a7bc835028d53d615489b09abb1a4c30b830b1ab953ce30c93c6a9e347ec19854ef89324492a74c30d29da113c82543f9a5d20fe27f9d053227e53a27f2c30d22f612cc8964eb99fe63ae42188fe4a677129c99d54ed8d260c3419991d30f1612cc41954eb8bba1bdaa74c30d29cf) (ReplayFast.packedGroup 6 0x494e9eb9092a3ab125c278842721aa0d7403e959902020ea423690a501220eecad34dcf86f20e641a8881a93870c3c0bc41398272373a38dc13900e21c6c4e1931513ad46ae0388bf693871c6c98a871b235604e403889db00e204e44e1866b00e204e48ea956f06a64c1c4ea51d58f8644fc8f5954b13c546ae308871b8e3601c4357868929c63cca8c1d1eb14d540e6adf8bf0900f158c2b091608e3732640388bf90e360a8c09c8071090e564c3ef916f1b9e125c09094d7239205345f8805f17e622fc45e8b47083220542c78807073a2fd41bb948a9b9f01c44d7471b8e3632660388bdc8e3701c45fc8071090e564c3ef87af0e36125ca6b91eb1932161c5a3858f17e201f46e783ab03ce41ec7684c99ab861afa38dc71b1ded04e609c8c8180e22ffa09cc13902a6044c640903924fe4764050805f0f86414cadc8174990301c46408bf696b71ed406647ab8ac6182209cc139277a01c453c8071190229f4335813916b62a0498387ab083629da640c61102711eae3d58a769773177c77f413982722ee40388add190232626a9c11324f13206038813923d6312a5adcd5302a6320408980712306184462491d523560be41558ba304c62d6a8c1cc81027201c46255181988e35b497b933a988f13a462345b188e6118c2d895449aa732040388a6a9903571c0a9811300e2320430891eb1aa60aac93c827116e5354e0a98113235649e464a4c8180e204e4ae38153022647ac93c8c9898ef1a4c9294c4785f2178c6b691e30df52ee60388a7e827301c409c8c77189a44c43ed913f00e2354a09cc07118ee04e41558b4704c62e8c17c9180827301c463b815309ba44c43ee875b1772311c08987db20a605d405e87df0eaa123c09c805f01cd311e05080b92b912ee609680711772311c0968bb918ee44c43ed913f00e247aca7d8c8098ef01c463b8a849aa747aca7d8ca098ef01c4535848f2b261f6c89f8d529773460c38d807118ee56ec77b82ab16b6098c5dc55bb890e564c3ed90530fbe1d543ee875b09b601c4add82ab04e22d6aadbc2f92b6531de8c184872b261f743ad871b00e231dcadb8ef70556571403f8dcf02620dec17c95c0ab8b57345b755b782a6121cac987db20a6044c0ba80bd0fba1d6c3ef875509b601c4add95cb055601fc5a34c77a30648cc03891eb18ee10647904c77861e31daa8ecf2f2a3a3ca28c1c07109b6258c9ef87db227e29ac6a9c07129f657124eed1eb13851c6eae3918300e2573c4eb871b2b9a277238dc15300e213f438d89c3090e564c3ed913f0f6a56dcae8471b890e564c3ed913f09b6278c6a98f210d261b5438d840f0e9a184c4ec83b326795746354872b0c2618ac4ec93c7881e03149e355cfab8e01c4ae78bf2ab97572c07355cf890e0a8cac987df0eaa1f6c82987dd0eb6136c03895bb17f6573620e8f20ab77054cadd95cb814209acae4c16d05f22e8aae3c07114ad57168f58a86a3070a8c03886af058a0b2c5f8827117f647ac8c195c38d263002ae0c263174556fe35785bd1e5256f62c4858f16dd56ee0a98113027205d402f95b9817a039aadbc307063e48cc94989e2ab6b14bc3045417a82e1ae2ad9c26b174556c6949911123952ef62ef8bbd0a1156be29d8608ab570da41f455a786ba0fa2acdc82f22be14225e9c48117a509963358264ab2b0cc4901d20302d9561608989d0ab032acc54a83531545555e9cf92c2a6574cac1f4480daad23cba3e8c7d1101935b627380a502d908ce01f8093046635b41095205a40a0cbaa9dd05f0bc95466184923298a3152c0db4bbdaaae1f725dcc60d1e5e2ef45dc8c50a6671774a8c5315893a146a5dec5e30bba2ef28fec0bd02f1411e2ab81b691cf177c37b48e386ca20d49f0919b009123168f589c68edb1db40bb46b5a08e18ac25d84bd080611cc392445185ee054c8fe43c7881a4cca07fc309018a5332051c78d066101c635a80ff18861a4c18688c5186a01c4616900b0fb61f9c89f879508a101c607f86b51886231461a8bed1e2a26fc0908d571aaa0c340518c1b11ce238c2788497078e0a8c15391dd029a2d5c5338103020201c40a984dd0042407c0b083bb26290f1e07f86b5118a299c61a8c43061a054c26e87ed078d3c56243830d0d26044c7f991850cbb1f6c32e9016918b028c07f8c1b09da23148e889be918b03fc35a8611185a310c15481131fe61d449048a6681ff1abc78a955b107a457c46291db01fe1a24a9d40ffaab620f48af91db119603fc4dc88370eb656041518be723ba298407c9594ab03556c41e915f23b6561417b8a60a3b7121cac948c59e2a028c4629581093a556c41b875b23b60a8c5f08121029203e452d959582a60bdcaca51dbab3656128e5c4e123b5231630888c50cd61f94a96895e918b231407f89b69e2b1ad4ad38c37090e136cac987e70f2a56ac4e095af14d2472c78a82f7206a0a8c07c91dcab5f1abc34495adaa7e3cca8e5c6b52b4e30dc24395930fce1e5453482f7239556ae1548a692b530bdc19a55a78d6a028c60e94410c22270461782a9022646ac53455a586ba01f41d555a3a2d20d7403e92588d6b1ad4ad0d1eb17d9567e154901aab3b03e481a55098fda0cc288ac4ed29261a3a35ac3092a1247ac88a866b2b3a0a8c15486b517ca2f9cacf89acab3b2f9c24395930fce)) (q (ReplayFast.packedGroup 6 0x16242c788a116de189c9ac46c1a2de125c360934107394b0e0318bf92586563cabc959d80c62f72abcc06317e654e409091c905464a1403184d92af21364a9c807d094204840a380f9090e018cace8a56aaf330045fd9579168d567628687dd0eb6514c05295b2a8571364a15558f80c62fc2a81c41d2a052d6e5ad87daa627118c989468780be11543438144aacb03ec21b555781f20deaaaac00b003a0412a9cd539243604e2a9cd53900c626baa9cd0352586018c5fc8063246652161878c00a773024405d52d5883e0e7a961c063245b47ac5ee51d3871656fa839c3c910c140d60318a569e2b13d403f916906ba19ec1d585a125aa4db264cc3b727ad31ae20f841d18d51f8e2098c86895726bc1558b46871f086c77140638956326481a82f300c6098c5d040638fc612ac64c838f20e640d41798589025a535c24e8f150652098c0318baca06b0e3c64c84ab027248b48e9922d20e618f4255838f1932054ca6b9561093a03e481a958ea0e73264255907305e609c41318baea0e70e3c64c84ab027248b483991d3a4364b0c8e9830d17dd41ce91684ab071e3264a6b9561093a125c07c9035186e0c3483953afa25a5644197534f80860432916d1eb095632641c78139290a4b0c184922ca5870a8c991959d17cd48b664c91d3865e1e4c8af87d717cd41ce0a983310f1a1d6c0b584e304e2339a1c7c1392436326425587e3071e162478a82a9061226e4031c5891e52054c0ea848b09ba1f5c20f87db0fbe50bc82987af22de05dc1cc839d08b2046401586b700c6154c39d8771036a07f47684f159e52080c77b438f89560e3c154827113750e3e78a8c990fc648b44dc838f186d3c568f5957b0d5e46aa64cc1391e2a326453087e323a6162409c92c3083e0c248398a68a587122c94487e11012107c2c486dd0c9a184caaa8a54a3a7474c5314ff3808a1fda256c1c500b90e3e089848b09fa1a4c1868ff308b6205c3a884ad09660e3c35f521f883e487a944c41f0a21474e13884aa9e2b3c54869c2a912bd3c5678a84ab14aa0acc77b438fa1a64b0c1c7934e9e2b474c09c921b14c229a478a895ea43f1f6ca1851d38d5e474a255d28909561f8c90f858916a5487e3f1838b0d5e4a2490f52498b124922944c4ab251204e490d8b50a51304e425593af0fae4a243f3879516b20c349dc5289a3d62d128b5c441251245aa9dcc33105e656e29d7c4ab145d1d961bc94310fb61ed498644ab8eca054c15387e30b1e122c2554a6da7720cba3b2c13914da1f8c90d82a70b1e1d94a748abc8ecb0c24153858f09161d949d78332a9eb4d143c953b9a2f64ee43c7535189ea02e43029262a367010c0dc4a6d854e1abc53644ab86121d9222dc2a90226122c27e86931fe60c3480b88170ea2492c25586bf21a6116c3b44969854e0aa44c847e38fc604e44b48c9989de47423f1c9690fc632648d984a100fa54e461b830d241653a43c5858729ca44940628c20a36732644b487e323664a145f351b3993225a43f186af2a7229b68f58a6c99331f8c4b491b31932295409091c9054629a4186920b241b121c9a851b392d21f8cac68c99a45a1f5c3ed905302a601f415191c9028a044407c956491c7128408188e294db0b0c77b47e3980e25a48d9807b19321f8c5368c4f16ba0c3415391468fc732644b491b300f653d43f1920d24591f8e5468a97146a1f8c80554f594b248b415394f4a6a31e2c3c9913f22be555a906c2a7169146ce5ef8c9912d204848d98a590fae1f6c89f8c0f0d260c34390920d054605140a680f908c256dc30b8c08a41b2964607830d228d46ce4b48121193204b409c86af09e6125ca6b8147029a03e415191b30b7a4d4479451b3890e1b8c90687d7206a0bcc3ef82f1174a303c3d785fb0d2646ca906c4870dc62a5c349830d241a143425384d9225a4b0c54482f1107217e43d791b3a3661c52adbc1392b6e40d417982712b7309ac21f55b7951a2a5c80586930fb644fca728721017a0314309840915155696153866cab3306bc0d582a0ab231e343ad9218aacb40d41948176aa730a8cab291c8a9f7162ca7453af8f2612a49a252f786123c424b4c139243625a28e9d1eb23570b1477b50eda1da118c8d450398cca42d24b4c969137225a415483090226474c0a98a60932b19ec98e4969a07246ac4cd830912d20ccc153895f13821f5c34987db227e265497b49698f161e4c9d792f722be02f406287d7205e25a24cac721132a185c4dd53af890e1e2c3c9913f22be143425384d9258627ca4cdd1eb1359265605e82711336265434991a70e414bde82994e502f2054c4ba4995818a26528d5c2a9022646ac9ef84a92b2147560899590a3570aa43f387950cd940e660389b11e2a303c64cd1eb17bd32061798d6c91cb044c472413999021abc09c866b085e4eba38dc1651c4d1a1e15186be827304e48d58c990d5e1c6c34391d5092e01c4a6b9038a4ff1abc2de8c732a722d928ead1d519310e6e8b787af09161ae435b82a308aa0e6a343d0d502061a1a8eac71b288201c45fc80710e36510424b94d72b8e1abc09094290d0e49fc24591d52b261f7c3d791eb25ee4cee2c78b46a5ef570c35b51d58cca45b45fc80f92b261f743ad95b706f51a1e8b495a523aa156c343527f80e22fc293cc501076e17d431483b109a6) (q (ReplayFast.packedGroup 6 0x4a02372c31f0dc951a61938062a5a30ff41fd845525a146be0679469032612ec25f840508ea0602391c2af239105ee0bd817908ae116425884b307fe46bc3914187823a063c0c355cf8dd21c92ae6c0250a8a0f44ae5c39506ad08d611a932cab9313cc33f9176ab8f1a7499855c58b9a42baae1c0fb203556fe0cb94d6ab7b13742865525852e14c43529524ab7703ec400444b861a112a477c8ef08a704843508452ab7316b44d34453856e5372225d13f20a6114a1ccc76b07321ee422583fcab6f136c28748298d02125441442bb85760b12a79c41129e551a60c99468ab670bfc89e522582be48928e1c47d23854c76352931caa3f0f64a8f546388fe518a9acc4f326b1533e26d94ce8f4b120c3d2527d890649f23fcc1a50ff11eae3d583e8ab4719fc8b4559d892a567232fc65f0d19567633f82faaac30c3c30b9560ab1f0c3430a939eaaf30bac14f857f219d114e0bc817b0966114aabbc59d06fe0e9a360c0c50d8116c624f85ad0d8e1b242d882c0aadf16bc367483390661e2aab0c7db273f414c89f871f0e4212cca54480b861a1e2c3c9880b227e457c9cf84529b271f6c2874d2d9a5a364aaaec5610d19554613e829aaa731b5437d4c73861e31caa97c2f5066153e63e88670a5ff1a7491786c70b5e0b02955c0c525fd31ce36a943f0fc620f4227915f2b251f8ea1f883d018a4aaa343c6870fc631ca343c41f0d0d537e1878617230a1c7c41e94c7a2be43c49ef84a92495529e2ef86faa2db12548b654978ace0f9aa1ec30f17dd50a6187943ea6f7168c3645347822605ea9a0c4892b2519768c28113090e1a4ca73865ca6770c3c4f15295aade53e41e945a58b4a4a5297fc30902f54b0e151829aa52b166c2a05285983e105c614527f88524dea936cf471eda088471c524389b6437a912c27d29bd484e3028714a3db044c9fa51d3a0661bea8e1c4d7086546b62ef8fd8a32f0edc20344a5884e14041db8629094940d628091ec9f070da42204f5f861e4a026fac3dd0805373e81785b498db1e6c3f848a1855643fa40dc66b0d6d1fde1db933c8d831c943938613060e0e640bc84a909620a1c98883fa894b17d4aae439b8a820ec48cb43998ed6414c3dc87db09490b0e1db9374828f12bca6341398b1654ba031c0632a720e64a208bf92b3a0e6ca9c82c300f601d40a3838b02720e6427a80630d5e1fdc360881b01f217e434783eb076e0d445fb8bf508264a52360c7f7073654e4161807b00ea051c1c58139073213d403186af0d82206e2de95bd11411b0609080750bf21a3c08783eb099e0eec1b9852d0d8247023fbc1470916028440d90350fee03e435f481b858654e403d81470716018c35785bd2b7a2fec20f8f1a8fef018c1cc80b9016654e409082c300da01d409c94a7117a470484986c184fa03da1cdc06317ba54e4161807b028e122c09c839900c604841cd80f902861b048e9868f021e0eec45e88148d83028405986bf10ce219440a439b827254e41cc849709ea45b4220866506a20e6a347c4f523590e6ea9c82c300f6051c2458063206a137428687df26760e6a161c0632a720e64a208bf92b3a1fdc161814709160e2c09c839909ea54e403186af29ae5584230849701f2295c35f80a117f6162420f86c1076e1a3c78d83ed0aea5542360cbfb083e162426e848b0a1a1f8440487df22de1f6c3da86bf014213d4360929517ea0d441bc881a8fc7107c3f147f780c6051c8e982c384e204e41cc810f0bf2051c1c584f52a72018c3578c6d0586051407c8dcf07d60fb402287f7098e130426684cf076e0eec9094dcf8916028435f8a6a98db04e41cc85f9028e122c27a8063206a137428687db0f6a31b407383ed017a0ecc1db943d17e931b681a84dd028e122c28687df0f5e54e403180a10d7e47ac07c8145168e3004151858f248531166fa8f5f03b23e0a450c38b1e364cac20f8413076e321a360c48b09ea323c64185891b9d1afe26e934728a505568e18436828f5674a9c83992882018c5fc95392b1e01f42508121028e03e48e482a3250a0554031848714ae054c26e850d0fb61f74829875b28a6028407380bd02ea11645fd90ff168d1a1e20b8c6c82ab05541cc95390d5e1a1c35f8271094201f41619225239211d408d83a906c2043235fc6bf0d0f0554ac795390942048403e814701f20e64a20806302722fe45fb848709ae295c0a9900b0fba1d6c2ca816b086e10d4178866506a24bfa0aad5390732018c09c86af092e055434386c100fa52848b4835d24b223bc78a46c18d0e1afe0318c448d0f0554a9c849707321abca6b95a302aa54e424b94d700c649fa0aad539092e0e6435786870d7e01f41ae83a908ea0554abb46bf80c63114343c0632a720e6409c84f50bf20484a14849717e222f403e835d24da0ea41f383bb21490e661cc80630272486c5fc4627870611e21ccd59d0c4e141c961953900c6121c5f98bf7083213649978353050e03e43ef95610f5e45bc5a3858f07321a1c1cf462780c62f740318bf300c654e428392c30272048424b94d70c4e121c26c8419050e1f7c3d7813909e654e40318c01117a22fc5a386930b1e1afc36082a306ee0de440a948b17e9189e27984970242109c28186a9292e11e41bb862717e61b06243841909b20a1c36087de8c4f1b7424b84f30716) (ReplayFast.packedGroup 6 0x3c5c7918e9d1db215c402780670e72516683e9458ab9b08847498ee51dce3b8476983952b9a04c402796918f461d04033568f83aa08547048e211c3636c4b1581eb03f2153c70f8e111c2a0e542b8804f02625a36033873b0e821e6c3e983570bc21642b42d6851c2e384c10f8e20ad173b0c766821f1d8d5a262188f18871f5a24112838ead133ba410b8efea187195c86156878402050c1654dcd9b9a08846e254ad807252b201dc03b26ad588e77682191da13cb67968ec304463b8a796c21d04323b1a2a1c215274a40242a185651e594f360fc94069e5b0854b15802500863cb40dc81d503d64ca41108f231e2e3b642b8804f279a164a994cee91dce3b9476995cd072a15c4b114f179e460e5478b4f2d842a4ca402190090abe15940dc81f91e594ca6021821504423bac804855f03723b9c0fc86b31dc13cb679693291e455a16b428ee9043a3bfab42c22904423b8ab41cf331e521acc77b567380f659cab40c19900c5567e184959ea37703ec8dd567f82a60bdc26e9508acfb4164222567b832644d2b00d601029559e6186939ea6cb127c35082b526c95996b329462a753011c9d4567786064da2b3ac6a10946269c84d86caace7128cb395615895e5852b39c2bf029959c6240925f8cd61a4c92f566f82a61db419884590f161e3489f875b24321c729d5c4e905f24eaa196c2f3065959b607d8434acd713cc21391890cfe50e438680450f064d5a876c32121d959a61869232822b013408a8134accf19ac94b56658f861ed41e35663860e598634e92ecacbf067430847b38f661bea9fac4e32ac94b8615492e127e94a2e3e384b32515597627180fb02d1596e2d98296acb3126c0ca851aacaf13cc26954cf82a6533ab2ac44d0a19594e3108f30aca30664880564f823a062c947564d89ea1814b01564b83324c52a6cd4d921bd592617282eb02be42aab23c30b285553b608982a929d917462e883c2ab97157436352b789b2103c95b50d5ab96435495c95d4ab97133c25f8361016e0fa214bc49f075d014e08e8052835f06bc0d58296a70f1524ae54f37840616e2622d3871e6e078462253878362079c6224f998d261c826f0cf99072a37827c2c2a70b1e1a4c9c34e8d9f0a096c7464db5805636d2b08c6172c2219b2b22cfdb1f2a590e1278f80ac83138433591beac7f1a8415b84a3134e1b2c2ad865eac7b0c3c8cc87bd26a94b6615280fb00c24b628a4d149226158ee0d781ad05dd58e6576835315e158dea7e8af8ac6b52ec46f5633a91e2432b18c39520b934e611385511a7156d629295b4a9c7538c5fe54fd8cd62bc2906d4fd187145ee18681530daa0bdc896845922f5430624e819929ad403690683308b6f16e42db86a121813f5e7eb900d1f9218fc7e54fd79f9a3f4c3228fd68aef12542798576ac5f3edc7ac81d71f0158b67ee86b31fa958ae0fe918eac530c448035627a88e1c3a4d4c31513515896312933ca4af062c92b4027804e151c1ca843106b2588e6368592ac4308e4a055041a082549ab0fc551044e511204bc693012d587615886a105352f462f185dd17a1586e090829aa94f13a417c94a68cbb0c3c32e5619883a143a01bd0f7203200dc08654f586220d12a33c2f91ad94d16086814aa1631b5485852b78c420ed4a3351a1890e4ada3e8d4f5066119ce22693448a9b0c2c36a84db0912581c28691a10fb61f7434b8695227e448438f86fb0df2186c2a687d10ce5585e1849612ac2b11541ff561382a60bdc3b65611a73e1e2aa7dc2a729f54abe0c79256830f4abc2a04053831e12740298186ac1f0aa46ae560d80b6073ab05c69d25e14b3e34e95ce80a7014c0c1480b8f16202c3f6913f089a4b3ab04c617273d15de38886c90d9615dc37056078d260aa489654979fb23d6410d8f94a23f17e427787130e1e447c2669496ac0b13bc2fd96038dc60c043895245861a4e7c9225601906a45aaaffc5590d9157f634e872aabf715741b955f987960e4c1ab55f7842a182a714c64107ea1082147c465051e38a2820c28f2081425e29785b8841717141054e358bfa0faa714d09703a2016423c4bd597aa38d4114821f1c5157d63209472836b152c0da55f383ae06d2af8cf05066e3c42af7c30d100157b60c99306a3a306648e84073894242940108073075157ae18d89a8a85f05640c052d9a5b2518a1fcc0c5061205e4a1783f8aa43047c0c580cb03014ae603e84a109e20d7486a88e30752040485280b3257119d632b85bc8cb7196c33a54f79be20e547e34a9b89ae136426e8a9aa537054c94d850ea70f121c9c3514d82a6453287ad0f5216909ee83e875728b2147c13d40018a920e540009443a8860d5a40fc481090e309a35bc69317dd025e24385890a12207c35b4053829a05240298037012d1c2e01c855f037d1c0e38587029c7f548471f858f1811500624b810329ed479e279940123ce1c32af4c04d091b0094032439d8a8a15c41cb86450b2104be2468457025e0e72af3c19b00a120ce36a830d02a60bdc3b6833108b220ca968c7b5227e4b42af2c30d0daa1c7c3de924aabc7138417b95baa07303e481c537b8d3e1a6c2a090f326f5578682b800f039d577e25186caabbb021c05555dba1a24d4a8aac6dd22a95766abd8beaabaf13cc36e870cabab03c408255d3884e10ac34655d18616))))) (q (q (q (ReplayFast.packedGroup 6 0x204a32fc5690cbd447611594aca1b7010c0de481b88fe162440d50ada2be56da3f7c7ef069650e2853d593089a4a423f7c4950fdd42869b582130a6e0a02848c11d2ce5420e27a903481eb0574371918b06260bfc0c2834505d203d4175507d8a12291a1e3c7b9078d40e6371966a80a301445d04bc5a27e574215dc2bb2bb23bda028c0512475205e1548e148ea3054c8ea46bb86f2105430a93f3259101465d9805109de47444ce4051976659ec02886bb09de46c493d8a4505521a4c185875115c203ec27186e3275e47d48fb47518552054c70a845b17891aee5d994d3176117a69fa966d06b7154ca7c405197662e8c096835b00a217a4ace830f17621a4ca7388170ea21aec1558b43148a054c4d5826f175d1aee247923120721aea1adc611025a0d6c748506b8b9e18ea78dc49b1e2f1a842d782b50d9d3bbe18593a09dd703e48f64ee7832a1842772c03704fa5872770c2af267d3b7eb3c91369db7126cab74ed7a39a1c7a769c2a923753b0e18687f09d834c1c5d24e9b81f64712749c0fb1d2304247504e71a32644a2721c19321510d6e1ad8a449bff126c8d885ad228613ac36484731bfd388e18495e29c2b0c243f84bc7978e4acc0a24e13a3364e8a708c2a90fe137fe1d382970ace4df26e6d0832bb501a623f8353081a0de40344dcb82a61bf26e4c15306f6436c0bb4dc5816e57ea0a7c14f05dd07de0fb946e9b8718841ff4dc19dae079476045998d3e16643674dbb8dbe42449d947bb85fe53d23a9c753241105f60be841108ae1eea6d8c02b270d04ae00a801f02563e42373c69d2bfa1b9c3934bcb851634d25e3c04506dd20460cc90a8901f41e41b147f182a6120cae144a589e212923f7d4390cfe13cc8db92ba81eb03d4b134581839a34d42c0872a8f3f018407d911c8ce3501ca07870e8bd3065456d4543832a44d228fd40f275206e228ec4e32b750d6e07d8baa86b313cc36e85e8850b0a142098bca850b2f1c2078bc084f741e438642438ab2194430441c38b8e194c95840eb8b8e194c30540e9808242b2033c55d25f500ce32286b3072e07a428e40239e2e3b4401195cd1e31009e2b8804f073a1fbc83e81c28047008c1108f17042a00cc01380671da207e4b1582431c3d019e78b8ed101d600ac02f80270066153c0118221042a074470f803f00ce4024294824303aa07ac76b82851dde0d640849145020a10bc1e280e906b609ec3cc435980be0d4472194bd17be0e4c78d428581e6401c08282cd262654f2033c215007e4e8c7938ef100be0d4474d8145026210c4b41806683a30854b1540eb804e00cc0118221042a19c4b108db11ab6372a02ac49722c1009e78b8ed1004e0e441ca803300460884b1080551b61019e4de906b136d01560708dc8804f009c01980230ce20d442ed805504860faa02ac221048601547088571049a37fc06d8db100560784075405583a238640338dff04aa388c2bf8055039d019e2c3835100ae036c1458db1075638740338e1483a3092c12982511c22388ca278dfe80cf07a4a2840278046088478b80270056019c70780e11b81019e1ac822103f609340e84027850a15c428f802304423c5c10a835900ce07e40f58ed51c2200fc9d180271db5019e78b802304420a142a1857106b2013404681d50a9e06947078ec103de373403395f91d91019e1a387990f461cbc3a080e900ce04b409890a71d21150e76885710f3d0a162a1828500460884338879f83d6384406b8e708ce33c5c768454383aa008c1108f17049a150c3fa873f06b20134032454383aa153c10a85931da207e40f58ed51c221acc01f93a31db50d661ac8dc303d637021acc1f103f63b02142c1d50046088478b824d01d607440fd8ed083a336c406b8dba81d703aca2c87ee81d7153c2c885e1270e51643cc40338046087c78240278d66153c01581e9004e0d5c2f185e10ce2203c28e40278f3e1e8440887f50ce2177c28e40239e2e176c10a8ec3004e3b840119685007e07e40dc4023804e3b84b498ee50a863c5c76185db042a008c0fc8eeb0a9e0e2c0dc82430376001402180391c2614942af8e931b8a0f44773843100661e643ab8eeb06b2078476981d1050a03ac76f4359969645a45a74027ad26150c78b8ec3042a0a8c01381b90376010c01c855f1d2637147218ee703d204c44c840279e2e3b0c2ed80231e2e3b0c0138ee303fa3b9cb4981fb0a860a8c2ed8eeb22a61bcc359870f187d009e0ea96931dca153c2a1838b1e2e3b0c2ed8215004658acb1081eb1dd63b9c6e28ed30d6615c49948593004e384c3f88e93007e0d62019c03321415a4e78b8ec32b9b08548d245439e2e3b0c10a8543234a3b922a1c5db1e2e3b0cae6969503aa07e40fe8ee70a8a07ac76985711b8a0e541a88ee1042a008c77596930d66010c2a185931c261fc41acc79b06b15a5678b8ec3042a5a54b158ee6ad2b3c5c7618215236657346e28f171d86085482c8ee5072a3a4c1638e1307a206e4a078eeb08625a52b4bc04f0ae207840e15695980a300c27893a8ad273a4c6e28ee1028a04c44d8435980560e541ac9387085e0f14086801721915a3e01c81b8ab9b3c5c7619195842a502a791c1f323293c5e10d8eec9b9b3b1410d8ee080470854a0793a50ad24e8c9b881d50046011c01c968f1b9a58ac0f581f92b9a) (ReplayFast.packedGroup 6 0x1d3e46f92a90d8104ae24184e30ece1da42ca87552aca514490440838e9e237c360812b1186020c31e888b11d9020e27f94990696003400a91eb10aa2544a738adf1e3624dc49588a901061034030927b291a37ca3a7c8df0d8204ac42d87e311ae13fca4c8adf1e361d3ca69927b10ee214c49488a725b225023f1c6c111be04ac46186d5061a4b2408887e290b7230c18686c111be04ac964811110b64aaa448c4ff069e10a427792e490b7185424d834b069e0d343b5876f0f7220fc538871f08aa1b54a688411082a534c49a89290f8a13b49fc83a88257237c360849b028e230c0068539003e006c299801510b623ec445890b0c620c3427f8891108e04ac089869114e220f4878935510c5224630a81991e61222e46f85390a661a7431a95ce90b7539c47a8adf11e6103456f88f329ce23d4408834b275253fc47b476582a605e23a7d4e70936481c49a414791be390c3a78147037d1d3e0c986c1828e23420dfd13511f1051e46f86c1028e582c476414791be06fc36081471186103c26c86210e9e591ca1583070eca02f49688d928ecb47c49ee819111e11d3e20784d9089a1154143931122ad051e0a388c3082e248456f8930828f051cb058936828f230c3b2893115be247c0a3874f121d051ea1887db0f6a44fc310830b028e50fa3b2c8c30e9e243c30a871906161d9428788f50fb647c405e92d08ecb141c26a84a709b64ecc4a4474f832244d447a46c1837e237c360876510b6230c498841712721d3c49b956b11e9216e46f81bf0d82216c445874f2ad62fa2445c8c3081e1d9442d893912a121ee03e903e90b7230c20784d90eca2d6c2874765803e003400a801b111614e429988971186224c3b2888f0c6a103cab5889d10f6185444a93770fb61ed442d47658a7214cc44b88c3081e441c3188eab11391b060df88df11862b7c490889f0d821d94967862111391d9646188df037e2b7c490889f259e2b7c6a384850eca4ff43ed87b529811d9649c89368d8322446b484850eca24e43604d6995be4b3c6a3c9391255224656f8890913f2b7c49088c30c26227c448c8930eca224244fcadf113e247c2428921118614e429986c10e3218ea360c9370d3a1ba43604bdba86259e43ed489f95be248446185390a66227c883863a913f184c3b284d9076a2b7c5ed889f12192f6e3b2886892730314310830f073205ea44fc15307f121ee26c942c90b74c3422a9646837f06fc46f44b78de248620dfc8bb10b6128ca4c82b7096e0d2c1a781bf29ae038c1f441bf801a14cc2958015039e06fc44f84b706960d3c6a393f91ad1216e461850710f624e442d8e7528661f6c8298bdb129d39e606289c29ceb21ec283885b1272230ca5288790a1e1f6c5edc621061e4e7a4a7d37910a9216e42d888286531f743ad8bdb065247fa496c4f1293521ee374885b11860d2c29c801b0a6600548f5931f03a618d40688e350ca60fac071887b018a39e243dc01b0a72084c43d80231ce9216e46185390a66216cb05863b226a594c485485b8a7214cc42d892d0d3a18d4396492d90b6064446185390a6618c4496891d1dd2245a496c34f08525314476892d129e3ba620b8eaa925b23b449694a510e63aae30a8ff6925b23b436a818b0a0e24e4a1982f70fba448437d85db1dd20d2c1f5485bac160d2c71a81910316141c49c834f08525314461885b123a219c424891b17461b54a1982f90fba1d6c89086fb0bb60fac1f380a109e2059c07d891290b7582c1a58e350322062c2838939069e10a4a6288c31dd20facaed85db10b650cc3ee9121125a59ac476492d801a007c0838853125a2ecc4a082f301f60c14755566b85ee54e2a19d1312865216e283893910ee529442d88792b6e1b5417a91d29dd303548f888ba9db30d2c1a784ed07d139d67748ed9049a035c73a56678a7214f4299852b201d4de6089815326f1589e0ce93bca3ff13748ff50ff855643faafec66b03363cca747c0c51d1d57ee05c8608abb70d2c1a795d989e20fa2ae1c84f0cd6214aaddc9430cd6256295bc66b125125264a48935256e2562acec66b0df155be0c5811d23913af607d8ebca9f33db473582191f5921be1a5927b1fce0d4c43754d583264ef271ac0b91c6952c627894b0a49b064c30846f98df24484926459788fa165aa52c413082e21a456f887297ab52945ea5325a64a4d5244ac34b001a007c00d8015112a50e4a6a4939a9f221c427484e3127153e626d94f8aa7b0674487509183164242a19d4330a1e212c20b8adf10a153e626e84d7297924b64618413125a2b7c49454f5801a007c00d801500d5539e24d902292730d2c4a49439127152f61a5800d003e006c00a87a7287221daa28c665054645ca8acd15924614fce27793b2a5931a8496453b38dc64daa9d4c34b001a007c08294869f2312543508f90a70f067c0385385a3d64bc4095537d831644d29b5c50502ba49fa9b0c4872ccd4cfe006801f021a330a994c4eb29614b2627f849b1f211c2e15887ba83ff07fc385438f871e5a2a07ac19101e94aee0a99384a5670c3c9b05255a942248291dc4c9098611e2268c4bf09a147d630c8c8aa3db08e4a0751d589e646448b0834b0a81471627991608bef0bfc17e860c8bd717dc2f5422d845a09d28c9d03d0942495289bc49b0d8d43fe26e90ff08b2)) (q (ReplayFast.packedGroup 6 0x1f5c3ed905323d61f8c639891c8fc7054c3d2c0c52b111d3e041817f01a2217c08381530e9e1e943f1891b10a60aa44238e151281211e429848f0696521c07c959e8fc7041c3a787e3109223c4461808302fe217c08393790ede20fcaa591eb12391f8e041817f01a2217c083874f10961f8c8f5885b22f61f9415495c28fc71f8c42391bb11ed212e041817f10be0bdc27480d1020e1d3c3d281530696521ca5c80f90cca05ac3f2875d0f5e1d54970884723d621523d2c173270e24523a7c8d1010605fcb40810781061d3c083885f02fe230c468889f11d91d3e8f588ba820f034404186af0a7a14ac083965f0d09135636a81132c79041e25a834b2972217c06880831186041c99f88f7069652e442f88c301060344083933f1206020c068885f118657f4083c34b2972003400f81070e9e212c26a892301f6067474f474f869652e43a794bb0f49115629c852b08a91e9619387a52c4e00341a594b9003e041c42680fb2a7a3a7a3d2c34b2972589c497474f881a0674790445ba3d6218a068c45b01a209cc45f445b9186020c0bf80d10e9e21bc277889102a2458c08791d124f6220c3d2830d08b6212c154889688b7116c427884c912f248c3f8884a909f0d2c206845b1fce0d4c42747a5983a24ac42a894302260aa43d248838e9e0344903846309de043c37188910a5645d48d482d126d203ac389486fa2c6043c4358869081a21ba3a7c17f0106230c3a7888287f30ed420783f8910723b4349885f02a6214673c87bd0e411d3e0bf817301a247ac193808300c6043c0cf88f902fe230c006801f0036005492a847b00d5034606889a910a2220c0bf40d190a214e4299863102fe05cc461801b002a03449ed874e9107018c041485182fe020c44b888310a247ac47c886311fa1abc006801f296a5a04aa088f32752211c08385891d7a23da428c8c11106251444881511152020c4a884ef02fe235c492845b23a2214246bc94501061abca5a48c19186020c0bf8897110622a429c85330c62230430a894b10f21abc006801f296a550449584150b125a049d48855020e250c07d8eb6918323044a586af296a1abcaa08fff12552306349830d14e220f487880c502f522a644188970106230c29c8533122e245444e891d0c62185448b86af296a2434aa08ffe913b47ac4784883910622744a888a7a3d62fa244ec883112e05fc4618417113a47ac478847b10c52276461841702fe247423d88789107225c0bf80831186220c38c891710e61f5c3ed93db2cf1225e0bf80831186225c44e889f110621ca44fc48702a656f43ed90531cf12276041817f112e121c4d488c310f256f43ed9053032e253a44bc5390a6626a4318889d112e06744a5489d833a251244bc8c30c2a05fc06e8e8e9107105c49c447b89ba0314184914c83130bcca4a417f82fe0624468417f910659ec0bf41bf8cd646e20bfc083110606fc23d817f0f6f119428d46ad88ee4bc20bfc47702ba22440bf86ad25da211c481890b0552123c1a5800d003e006c00a806b1da61edcaa988f688f7220c23d8193233d1f8e154884688f7220c23d86ad231623c2356c19511e111ee441819301061abc44185050d5a124423d815d112206fc8098307120623dc423890b0552497a0dfc8830a0a020c357811d0fc606fc24e92510d5906fe4418189037e062c44147e3a4ae220a0c4c883031206343f1488b8546491a3f1c1910fc5209eaa18105088d1f8e8c680830d5e1f8c41380f52976230c29c853325e209cc31d93db2009209e29e852b01ea1a123f1d18b08ca224c394c34b001a007c0829543088910a607d92968313220c04185050d5e230c0c484290e5224743f188491126219c89887db227e188441347298312020c21488930e52256443c87d70fce1e544458855112b0aa4ad4488b8106141435787e3823a125c3f147298852224c04188c31116124c39447e3a6fa1ab2394c7290fb6476c3eb88768e530d2c1a6913f0fc644d439491f08fc71f8c481488b8852224c041888b10c224a2449c4f32765222e46192d30105218618591a08853062404186af1186003429c853d003e006c299852b002a10a434288611126225443b888b0f4d225634987d70fb644fc390c62106161c82449c8c30106062421488610a7a1abc29586850a7214cc489891b111719ac31d8621200910a645f834f085253140c488ed1182020c34996471185218629e86af0a561a14add885b03163cca42dc91d1286256443c8ed310a9209e34992cb0e420c2c48d44d5a56e248a0c4d1eb10c647ac41386e926d6135404184870a1a062447882a912061f9c3ca95a8904f495c423472981b20ea20c4c6e926d61354190815d0106121c46192f10e5211dc3098189017a14343ed87b527920d3c21494c523d623d23f1c62125951ede34988270fb11b061859640828f50449d44083828e020c4414455a96e57ec76c408391be1b0424d84ff010611543db891d0d3a20449c247b791be441c22a88ec8e9f031473b44558d82237c22a84f9833a42a225ac19d260d1156360874f09da020c46f88c3121e1154208840d122e2b7c486445581061b043a784eb1226108c26a886702a6230c27c84ef12361b54276890f076a12d43e38861106e1edc46f8455122e2b7c4868811291e11fcb36884888ab18548ab845525c5) (q (ReplayFast.packedGroup 6 0x56f4227844d25064d52221c0b30885523e9538b02a91b26a45005487861e5822356c6ad233d51ee2ef8f2ea8eb19942c3892ea8e7185c92246d780fa1b5aa28d551006d50ce185871ea58f4b1c5cd5431813a0b7a94dc1031f2d17fe27584910bfe453494d542d8c2e1864672542b813a134a779c4911de6201c94d540989da40d2a02c01d0016050408253fd933a17ec4df4fe788323f9a9fcc9bf05ee257a9facdf11eb2079c7ea53e59cb23f641108f94a7b7033cb274a9b953614329e7d3d7076e4ea2423c191108d36d625589bd1b6a2ff293fc0830a0249fa98ed31d28094c8e24b842727c24ee25a5cb51169210645a542b9832e0ae499153b38be617e4a1c917d008a49849ab53a3a65a4e8c38753a9800a003c05d53a1809e15c49e7539da1260bb29cdc6e305d94d761a7935ca70f12fc176537b869a0d3c2018082a6d7100c9b4d2c526e610125e6d35f03792f2636f85409787307c2078c128dbf13cc36f867b0e210a161428bcd179210645e1535d869a1014041535985fe528a32ecaf1185619744db475382a6044c3a95349861e33b23a9c7532cb9440e494910327754cfe20c88f2a64b117c8b0531d802e002405d52ef821255549775319884e595a977c6e123cd4b96251859921e64decaef4e13892e384a8e2c0cf080d384e27991a51c264712971c4f3088d4b8635090eb053d42de2e38651216d4b6e350829e8b774e642dd503d8ad24dc2778d0eb2c393b561a08f2e9d8b15eca38903c9b833b146e08ed49d8b3b1477881d71d953b160ed81df1d894b4e15587f0a41f1994907503d8242406481e85bca59f057417552c99b2641fc31b8d9322754b1e5cb858916f13a367468ff6a11b14c4846466185ca198417552138dc613d49094b9f95ae0c3c5cf52b795a60c3c5c9520385fa0d127cbc19700ea05127adc4f126911b5e25091248b871b5c2e186fa97a70a944bd429989c21b5415486930cd60a645e94f3d86621e2c3c9913f22be429a3cecdcd0539179e2a792950f3a179a72dd20306553906109937302c2134a441c227110538be72d8e411e7a08847174e41844e086c7204e5b9cb63d6c10c8f96a53f10fc522413789e604da946c4e925194a6ea5c9139216940de81b9462a52f18fca3952958a9e00c41ab528986160c24590525f8a96079c71852558e7a12324b6c96d083a25ba923c04f03b201926a5c5251a9547fe8ff84789ad735fc6988221043235aa8ffc0dd1aa9198e33b8662a3cb3c8478c83cd1c4d474e27a83ec9aeb06b416e8d74a37b157c0fe85b8a01313d41f44855893e0ea23d9c8551c3909162b2824520110f5e25884b30f660f5a502d29f273611f42418a04a373001497751a9838e0a7a877d0ef23fd463600392c6a31712548a686810d8d455e1258edc93430d744d0514d8aba156c8b051378fb656f2391c19702421c8a87ad4f10df542ee12d8f80a1631a7424d91730ab61b3a0c1c11d031e060a83bc6cf289a126c0cf4f7f849a09547bf47ab8f561832834c3b725b6498a81fcdcd053d4016a5492908ce70cbc89686730f253696a9d80ae9b3b12e426487129a7f34fc6d284311b3907b60f68bca9fff04c46884fb9a0d2082a7c1c427085a4d3a78ec28305d53c4e2a581db0ae21642774ca6301f630a275ecbb10cd62eaa75bc6531d57171c31a4e9f8d662d52714c7071c513a3e263842709724cac1b74d0f9a7a04c4687445f88ba117a73bc1d9005204c4a3a95f285cf0d5c17384208f7f0f2c3df4e7588364e82738cd7d24ba1f62714c5612ba536d61528b549b27149429386329afb11fc8de4d799af239847f383cf1fd135e66bc8ff5079a39aa6bcc3cb07a239923fccf891f723ef43fc8e4e9ad31ebc3aa91e49ab730b45788a5f106630ba6a3c633219e42ea69cc00728110b86350869d06490b7e17082de8f7f24e41c9905b0f7e38a2639c391113d2d6e28884db23a529c61869610932b0db49a595ca92d3136c243939d259525668a092ca92a319acab8480b861a202a147c477051d253e0178d38800300ac000494b89ba4a6a44fc035113d10a623e8428929313a4b35406989be01a24a2c4832cd924e62a795f8926b13642cb47f984421fe2498c1951ce124be34e91368487171c121492b80be36d2494c48327e91bae1de962483eb07d4a3d46a58dd61a92038c6ef00e12496a5780828baf08ec6ad4247848e35f204ec09d0bad20a627888289247527404147ff8ffe14bc857492189be4a5248fc1af20ed0556240815492171394a824903892e4d623fcc5c50ff123f624292888d4b1a944ca44ab92d212aa47dc4f12b4d23e6279954891ef1a7c2bd944c91e7137499248d781f243d2461c9c101f629a2460c6eb263922a6a07967c913f155c9ae81a0912f3ff47b681e71bf52246020837507c64f949ab488391064eb4b0f4883805e0f3c055486f89e23e0a42dcde703b23d3242acf1d07a23c4a429c5512895213e7328ff5044e3d8a426cf311e421904797484b8c2213b493a8d788e5b467c23b872c908f0c4c06793dc8fc70c24581474f861642c20bfc2f30661041e03d931881a30434010811f1029020e461808302fe034442f8153020e1d3c3eb87db20a61f8c3d2891a8fc7020c42f88c302fe041c3a787d70fb6414c0a987e30f4a23c23f1c8c3010605fc42f81070e9e) (ReplayFast.packedGroup 6 0x128418f956b056601ec871827f26b616ac89242bb985226dc6158805057622543a88323127a583c631493d832643b2191c3232c1e30ba3a8c80505521d4440291eb2c1e0aa464a493ba0a6239244ac9b7100a56b444a8c5f19d244c43ed90531276239459647518ea22c0a44acc272b5a22545f2893ba3e202f4067893b0c2655ac4a1493ba2621f6c3da93c9183d225609c819f0272018c578480582722fda15dc89518be0aec44a89ca857722545f4889518c2201444a893b055224f44fd8193057527ee631917b160524f615495a90f16414c3da88e51606064c8d7919f06424f7462b8465017a1f14a798c129277225440282f70552317490b9130900b225409c8c4887f7192c40188050f6a44848a883fa912b04e45d58c8d112a27fc6788cf523d6583c67c48959756141c5028139062e0f146468a9b0fba448444a8cef0bba25248f58cf6912b2eac09c8c8d05ee22544fd893b127a47ac2a68cf2912b0c5c2838a05078a2a6c3ee87e70f2a44842ee894923d622545004c8d89ba55925d5c139175632346488cf519de33a4647967b1659324609c8bab191a32444ff960f19e1324609c8bab191a0bdc36a8c9113f60c2cb034c91ac1e27e4647967b130d323e17b9472991b276c6488c8f191a1a4cae1967b16212eae5d591eb140233b467b82a92cf632563a88b3097a3044cb0b4bab827247ac64a40cd819a4ba49bc45d9877a176209cc13914bd19760cd8344827309cc32e818d15e23f8cae5865d17a226a417f8c1302722eac1338edc9757139c5f4841d0a1e1f6c89f8c6318be1a4c7af41398cba065c7f195cb1826139c18887231dca32c413682670a1e1f844048bab18522d3c09c8c2aa3cb01f4ab14cb1883a10646584bd197ca19740cb83111dca2f4432e8fe3032e0c44772871929a13f8e32e8c271ceb066c98a4bd18cba0c44157818d2b96304c1a282fd0bee47943918bd119e22cbc67a8cb3061e39d25e8c68917a23f8c801830f29fa2bda8f2c68919f233dca9f93332005404e9b3882499a7414c9a4465d84e61972406d053061e4eea3dbc19506261edc809465d8cba2034277927692874794310861719a52036406865d2b96250a78fc4111e3d250e0ce93071966099c4a1480d8cba572c1c5819d1826203471393371e3242a47908391079654728f2d3c119e520361c5819d1826028479091e5079e2032673c69d286a52224a1cc130c1a2f44797465d94be09cc32e89fb1286335c4e549438cba27e44a194952919197632e8cd717c919761398c27128626a4a478c272b96304c4a189a919ce107417f83110cba0ac4aed87bb014a52760718e648cbb19746174ce7a95e33ca4a1cbe519ae250c4e58943293a339aa47d48f18c533ae26684cf05d1250e675894319cd576ea128344a8cf44843ad946709664eaa675cce723d644c43ed905318c233aca85862b26932c0c9bc8c5699d7572c67391eb182644c43f0880909122c0c5f492330226576c94e4ce798ba27e4594811319d64d24674910719da1b54139963d19cd4d26089815319d647ac9a455db883a1774aed55df8976133438855db84ba192a34dc6c90d361a32ae5d5b3277a0674ad955c382a626aaaddd13f2a9556de2ba86cea69333b434986d52692405aad9c3c52b5b0c5c61355a7a3d63172acfc29d03ee269aac4c33b1f853bbe20f8eeeab0f128c15b86cd029607dc14f5571856e1a84aef5283853a4a0c00881ceaaa714ec01048b180fa22c2450c69311410c5e18b8a5e9dcb0484772536fa28256da6add36f065e1994178902086330c64b304317862e356caa95565a3d6323c6488c93192a121c30b89590a19554eaa48be4aaa30c2c198878b0f2644fc8af9655250155269be8af0a507128c2cc93312505550e1809212aa830c2c79e54ff85ee3cf26add4ff1ab6304aa9dc55f0ad21b329a2c7d70fb6414c0a987a5183d4a1617b8c609b8b461c67c4d5b9ab60bc40a984dd2a122fda1dcc2b70d42114c0879143134e4b941dc85f909ea1a3c6e283e69ab72f948f58d5aa507073ca3880052689356e5f2953b02e64a0c6ad953b2506054c26e8c29061230bc30b87ed02fe4e7c5d587db0a1e4d44942528382a6323c64a830f0c2e4e7c3ed95bd089e11349418176aa7747ac89e95052a7554f617b8c2caa130c24a84553b992a4acc6495505a94a30b2a7fc31729fe063457854ff97ca53fcac354d184e61c8c0cb82af06221374a6882fd2a0a47ac34495ad19ed541667c8cf5196633c45d990e30b120b4c01194caa9ff0c4418781971e2153461578311032e0d12856d0ad105d3b7625182bd032e35546ab8ef704da19c4a938ed11dba075c5a74317862e297aa5ccc2f258344c43ed913f061630ac9608c1e862f0c5c4db8be52972530689a94bb81ba47c2a5cd1eb185e2fdcb348af0a5a3188420b92d0a11b1f74ade431797ca0c5c66bc19122690c5e5f2831719ae1974ac34cd7a20e250e6178c2d25662bc218bc9b717ca304c4a183170dc60bfc0ae91f105d613d4a239358928744c43ed905306220bfc9fb95b30dc649c427a94b91662250c9529379017a335c1db8405232e4f5c2338383211a40d42f69093016e0fb2a5cd2a715e152be9538b2aa9530c3c40054a5861259faa4ec9ff130e4acc8f58a00a567137495954958c2e261c187939f0fb6)))) (q (q (ReplayFast.packedGroup 6 0xbdc6748c3520161f9c3ca82f317665304647830b0666098c6774c8f9dbe0ca46474cef931a0a9456b4ce998ba335617b8c4298cb04ac62e82f718d2319423e900b0fb61f7489f859519aa33a45838edf19db185c5f44ce9ac9e062c06786371e6250b461d4cd589c62fa447f890113a20c2c30b92810e3e334e34b869519631b6c2f44c8f8c2e283262ec4e318ba323c658830d0a3a280c23e87d09407054c8c38cfb140623243f24cb198ba310ca528c36992b52945094c918d42048415b963f0535323e5f78be7299e2fb262ecc5d09c62bec5798c4988fa3122646c42f1d2625ea62ed4c118b9317e2178109137230dc07d830b1d6931765f48bed17de315e30b830b0daa3b5a624c30b0fa1300e30b830b1dad2eee18093b6825704ac8f58bea8e4f16349ca417d8e4e0c1c0be4bab8b1a0e7a2f8c6030be12d7e17982f700a12c061bc840d24b52bfe2ca946290ff13b49314709a21a2512356c4e302d6188e07d89bc89a31ab4196c0dd06410cae74b8ef908623c0a190d2f1064211dc951412b8256592c196812b160210bc29f852d15fe1ba498f86230c56598418395c709461a7428192f116be1994346865309a20b44384830105460c9c271843f05e60cac0508e5b02a621fa195c2f3035a06a400c82a306561e342ca8bab06a20fac1e18d6b09a52eae8e188cc89a313446bb4b5f8dd24c7c34e86550d8d2c06095832d15fe0adc15186e9263e18ac0419661060e128c34e8b010d8e453c5948b5b85e60bdc1358bb29653452c5f34b018dd2195498f4aff8dd24c7c34e8655289904ae1968b290256266a4e7c271058104ae09582a3064e126c34e92f123d64bfc33289cf247904aeb3083070256539c34e8dff1db61a7497891eb159b2b3457f92d9160104ae089812b27752ca659491eb085e04241938173165b067c9c589ac965310bc084869d064e4bc40cf8ea1164f03ec4bd4ae1a246564a33ec2b708a65264372432d865a592c33e48998a62226254dd171263d19f633e88a691931994ab8467d865a19f4abe40ab88fa138c28687e110121f742ca875b0fd210d4a2986650aa600c4366872f0b0e1d0c3cc80ab20224c2a33ec47d09c614343f088090fce1e543ee859509461a7492b86e923d64bb4ae783070c262a6c199833105460bc436586cf0cca19f42c390fb0fd2470c45888c90c92193407c83510bb6107c98d8713075213d46014a9b95d227eea528bec928747ac582493b86121472462d5e318c9226629b8634865b582c1964751819e442a228c39727410cb6196875124e60c1c44c849b204647ac5808451138d22668f588c5113225f2462d1eb24e60c1c22889ac8ea30cb449d87510936408c4624751865a24ec4bd89b908fa56f43ed87e720a61e543a8493b9276250c24d902323d62c024a1c327033e24ec07d842f02122bcc89887e70f2a24f474b8305066a0a941318aca927b0bdc57c493b82260ca449d812b11c924ee0a980fb09c6226c0b5893b0eb1226e17b8c348653044c0a99233065244c20bec0c502f90cb644d832c91931074326489b9336534c44cc0fb064e2256217819f1d211f8e20e864a88a3054c28e924b0fe2044c91982f302560a945dd826316bd0cb6228832d0fc647ac58347e38d3a0bdc3f1898b13125984ae783070c260cc43c8c5dd0f1a1e44890880929d651d432447e385ee138c07d966123d60c1c051921917d212de2ee90f4865b114425b832d23d62742196c15309c60bdc4dc91eb0fc605ac5f482f70612054c07f94cd0662272405e878d20620cb420d89c48fc70c24051c75b014512de184845111ca385408984b70a3a0a9409582f31722098c5d944b7acc6578a228c3c509c610bc23e8a9b0fb61f743ef87e720a61ed43ad85950eaa1e543a884511252251407d84b70cca0d4c20787e316762c7c583861921664c3456b8457054a4822228c98b083a114225bc42f078a11f454d87dd224216543ad84e31252251407d866506a20d4c44a82f7096e1f8c1e586fa912b2c9c58f8b071132226c24f837d074e55ac46085a726b51f8e17b84b702ce0f445ad475191ca0c249fc833088a310bc1e2847d15361f74890875b131a262c17b85dd29d61144196d1210f12177419694ea88a312dc5ad432d8862556215dcc2b136e0aec44a8139065a067c03191eb16050aee402889502720cb40cf82bb00c62cc41858b2905524524179826b15c10cb640288950576114435a82a923d61f8c3a888c9065a23ce377960500a123261548751250a0cba3a8ccd30f15114615484510dde581402882f3066a1e2c82988e515e1114615487511662114467c47518ea230b244ac8f3112a27f44648ce922621f6c3da8c5f19d20c5c8f8956b017a033c30993c919a923ce44a880513fa23246748cf718be47c406792c0919359ec62f4895936e232444a83170fae1f6c3da8be523e255ac05e86132792033c60f48959192201444a95a69193201444a88c919da318c8f880cf29712326154830b228e309a44ac895118f064c3564895a43a59ec6318c610ea30c2c36a82f72c0d0c8e2fc920e857730a461582bb2c962f94191954905750c8e40282bb184e0c5c3eb87e70f2a0c8cad28b4e86471f5c3f088090fb644fc243841d1192231c184934511e61164ae88c2f2ad60c8c3099547180916ae18696088647) (ReplayFast.packedGroup 6 0x186c151826b087e0bcc594461f844e385a30dc18b0946036c98745b19c8616c20b1d00b0fb644fc27184b302c61c7c38e861b0c3e1a541ad45b1815616c4217831d19211a5e8e687208b6302ac0959201060e2fbc5f694ff17cd02ae72180aa82cf40dc0b34297981e4b645ac413381f6539c24d84e31bfe16b415186c708e60a5c1d3805f06a21c240994553854a482a21bc2b5260102ae05582e7a98226b20c4c1890dc6138c89e921505e219940b6843301420d441f541898dde4ff42fc8c81136502ae05180ab0dc610bc07d810904be44647508665242a2eeca5d900b0fba1d6c19380fb223219942d88be1265e06245db40bf81f63aba055c12b015602fc61a900b03471f6c3da913f17da47c405e80cf02b33094061c30b0c42210c39040bf81561b5405f89b908fa564c4d687db23e244fc18580cf287e26d205fc0ab05ee138c07d8483017e564c3ed87dd227e1d6c2ca912102ce25144a480a106a20f442ed86d507d62f848f880cf061650fc60840bf97ce0c7462f40ab98860bdc4e088c309c6120c61b8bef2b2647c489a87dd0eb6165489080d52432059c4a286fb06a2176c1e883eb1839028e05194d3018602ac2718159017e04ac0518c3d17d20adc09084a30dde2bd446988d525763b7c36d86d90c3e0d6c0bcc0f90ae643da0b4c4e31891056606180ab085e14145f4845329320562061c0bf025602ac5f48c5d187a402c3ee859508fa0c2c271842f021231943f484350aa644d418e91f101aa03640678e0b1b7e3ac431b8031079a0e4c759862105cd02fe61880ab81461bbc09584e30346128c3c080ab0616185c05f900b1dbe1f6c3f3888110fa44fc3ca95d10e3e0ccc34b869515d21b6c1518121108a0d6a05fc6170616128c5798153114a5844a39967905460bc417987590f86200c5d68be70d42048442284e3086e05a421a86650d9a484c2c38c15079a1932055cc3720161f6c8298bef056e048435087e70f2a128c47488eb15f6054c184817926aa05fc05f80c3022e02ac422c0f9029215ce072814a82b30adc08e85050946062ca61857302b24e423c0c1a30946028c37787810616185c422900b0fb61f9c89f87952ba21c7c19986970d2a1b6c151937d023a138c45a88b906b603e40c58148908b4df45f34843ac2a1c7a3c0c1a326fa228a2e1c6a12c350ca635081212b0d068e09581a3065226e44e086171dbe25ea194c1a301461bbc09584e301f61e042e1900b06521f6c3ee913f0b2a25141a3830b0c2e574438f86970d2a1b6c43e835a8b8704ac3c0848309c6185c46788cb15e6044cae196790b851e0661b832915f517a6464829c8347057405186e30dde04ac27181a5034626e423e900b0fb61f9c89f87950616185cae8833302fe1f4438f86910d2e1a54151899d05e21b6c4228843135a0d6c18e81272af20594175822f1cb9068e09581a501461bbc271848304be402c3ed87dd0f0244fc2ca8945068e0c2c30b95d103461c7a12fd4c117cd0696a608bee83471a5c34a86db0bd2068c0d2825e98cb03ec4dd4c5d937630c41948af498b70bcc5d74c5385e62eb2484c90913a5306e08f806d02992d5e27a9166934758e4577490998ce0ca458445f1861a59ba1afc5f107d60fb41af92d6920b13b483448c988f24344b0648a382562fba37ec4e30dfa4a2c494435ba0161f742ca847d0fd20d6c21a479d942633f41948b408e4f10bc08488c31d4115ce08e84a30d420adc87b80372ade10b4079879c8ab7232489343258d96426c36740a38ab6126c19280a30ae6048415b9441033243040a690f7239203e461d805f16ae30343938c1a8ae7028c2ad812b188615cc4828b5f04c6228c9fc48a5861a113c22681770f7a5742451c30d02a6138c07d84830226406c9dd82a50ece2e5c45188a50b2a26ac669963c920b0c340a9851d230e2832480c51d137d15ce095855b064a59ec0518c43131a2cec07d893d0a470c2c60195910661028e2ad83252cf6126c09584e3085e0bdc2918121056e51040cc90c1029a43dc8e4805f01f223fc18380a30ae62bd40a9816b0eb2414c89f900481470bdc27180a3167a332c65c8153106343f4a3140a385ee138c4188153014605aa47fc2b702421a84a284831964a2b643938b208a470c942ad85230ae620ccb3d8af48cdf4e3421b4523864a04ac2ad85230256388c4e04523acf62bea27ec5591e450c9627e812b0ab60c9c6348523288206645f48c530616185c3378325160e3c34a398d9305e22d7ca1d91c71e0e3c2c9f483cf045e3862337d44118a62fa40cc91af0c6e3c7c62c45238256156c27e8c690936138c5f488ff12022744241830b0c2e148c58381532b0a26ac9cf85c3ac7a1a5c34a87c31961148e5f491af032618dc62c87c51e3e314a27ec55b09fa0bdc29145738daa0bdc60145238daa300c5f444fd82560c9c2918173064a13f40cc92f689fb04ac5f484fd13a5148e24d8b09235e064c31b87c517d2316c62a86191e3d13f60a984fd05ee04ac271842301f6120c6e5811302d61994334866f121224143ac875d0ebe1d8c3aa87c7101220c49188135128a170c15182a500be0d445b19153189e0e341c983950f9e19342b985228ab704ac2178c5d05ee31943508c35191e128c4d381212ae20adc2ad866513461fa414e80f911ee22c40a54c8f98ba)) (q (ReplayFast.packedGroup 6 0x2f406781590d42125421391310fba448492186650712232414f82a322b50e263508495084e0ad4859903e81b32fb445c88b50a99032e0ae812d006e04cc1ea8495084e141406582f105e6226c46688d1175a1b8c279867f231250e490984d30e2a4fac8c680450c0217bc077935722fa54341e140cb82ba04b41ea850517ce0c740658495084e1b8c279867f09a64fb467582ef029e0c0482640cba3e244d406c80cb018e033c21b8389186910de3508127063a56642828f91092a109c15182a521120a7c5a8827d1b9a419401043898daa47c4067830b065e1e2c89f943f18410d8e24a84270d4211e415a9365246a0e220b1c67f02c645a41b143d5ab66309c5f2831d23e2033c1858bc31fc10d8e8c49439008a13cc2138363003a0f54aaa4363a31219fc27984270a0a057437181630e221c34180907927660d8a1eac11d0316056c282815d0dc64f6ca9084d32aa60f0a1add3110a1d0b1602383aa82f3107428787dd0eb61e248908178852f09347ca41a5849a3e020bcd4eb0cca177437d955924320d4441141698bba1f8a0b1c50502ba40e2099d60b0349037e83c86088183138c41840ab88ca060201bc1330182066424e912901be02ac01b8833187d02ae01b80ab15ed04ce06f80c1006e0c9c0b18b5f137a04cc57b8ec304c636d20b1c0370c46037c27181632bde26f20b1c037018204cc01b8af6826759ec5f5412baa6e0d4c7e340fd832659ec1628e94818300dc06080fd01be04ac1798bb115ee3b7c30b826b187104ae060816901bd03f605580c1006e04ac07e900b0fba16543ad8c4111ba0bdc46c830b02c630fc1798bb105e2138c2178109137a03ec21489452cba2fac332831d242630641e68eb081fb03f4055d37d015503f606080df20161f743ad87db227e0c2c01b8beb0d5a47c4259943f019e308a06fc03702563102060c037186502ae01b8bea8147083c106854100421aaca2f40698cca24d201bc1331022037c05180ab026603f4186817900d2402c3ed905326aa044406084a3085e1a8415b95712662199414b911904fa03e42b980368183037c186900b0fb6414c9aa81170232112c05e84e302a6407c36c86db1dbe184c05186ef117222d41ad82f105e644f45d08be1177603043328be3126a40a45ef435b88fa138c3e8406982f203f418684e3085e23344688be70d420adc4d3957125ca450c2c38665180e0ee460a8d7d00d21f0c61090530c4a0ef4469876482f303f41aa94cf061a2fb415b900b0fb6414c9aa8111094655c4332817922310d564198c3481fb10bc57486a1056e03f48a1957107724d2c57989a315de3f9c5764297856e128c2cc81210d424a0a07ecaf905ee550457940c1a0161f743c484e3081e1874060835b01fa0594399835507a9037e09980ab014604ac2d882972ca2037a191c2cf05a60a6a06fc29709c62fbc35095712286199457d8153186e11f406f82f1227a303c2cb8c1c81bf55c4332812108a6128c45688ed01f24b9487b9225029601b406c80df00ea470484982110782027a14bc5b1094610bc5f786a102420a5c27f8f1b134e55c4b1f85a3053a574c464429798862bec17b8c3708fa564c3f383090f2a0cc20c4c07b2acd04ce0c482a3014602ac09584e30266534c14b832312f60c344dc880b06650c8e07d80ab02660c9ca698894852f270437182a315f647845f786650d420ad493082968267062415180ab025604cc4e0897b22f626fa099c189054602ac09583231d86062405180ab086e186c15a893d15f2539c37e8aef1596199496c813315d9186e0558ae8886f062415180ab127a456c57943238546385457d4189814602ac09584e3085e0c9c30d832329a6067c08486950d42450c4f3871d061a4e2c0c48665086e2eec21f82f30fa226e20c4c15313ce26e44d8900b126a1f744d9875b0b2a062238ec32729a6067c34a86a1228610bc08486e30e3a199490a86c90b460db44bd842f01f6268c74c471d92f603ec3f48af28d2b10bc084832716590c8e371869517de1a848a1871d13820a5e5ac8297054a307419191e08e3b2fbc35091430d2a10bc193898f15b2228c07d82a529ce04240cf8e948d2b0c9c2d78bef0d4241dc393461b814602ac095871d0c361a543c094cf2cd20c3442247818f02263417b95408f030c9c283819f0f020a94565478181f610bc0848e948d2b04ac05180ab0e3a186c34a86a10f02126ca738dff0d9619943ce830d0fca440c4df48d3817a101a3cec4e30f3a26344c18e7113011e7649487c710561f6458f8ad725b22c8a3c0c6a10f020c343ce88c59066281a3ced5e30fe20a945c84781864e067c2178b3513122b4c17b80fb0dfa0a9474a866524ca49ac58d8e2d00c2371a34ac12b014602ac38e861b0d2a539c6ff8781061a1e7441989d08f3b578c3f882a516c11e06566897c8c37186c3c08afb294a1e7230dc61b0d42126ca738dff18861b2c17b86651146372c4e048a3931e2b6459292d916411e062718b93166e33f450482a502a60bdc07d848322b1186e3c08b090c36539c6ff89d316c6315496c8c4e908b4fe44804843a99e59a44e847818a0e242238ec27101451c2605280fb02cd1a5634a8b05118a273234ac30d1609186eaa78b3719fa578c50445b1856e2fba055c0a3015616c4848937d2c9e480418391cf064e) (q (ReplayFast.packedGroup 6 0x36493d80d929a603ba07fc15324961dac60283c7183d03be01b80cb01b203bc07f813d04be33c40a984ff29320adc22986e519f254f48c3425f806e036407780cb027a03fc18484e905ee054c198878d03321d6c91490f681ff04f45958b2f05ee03fc27f867c827b54f409e815323d60c2412f8dc519e1097e41996130226280209ecb2b165e0bdc8f580ff98ae2cc2077c0d9019600dc0778b0301fe31844198c6281ff4a14b31869d0dd21c943098c6117d20cc43c89441182503be01b80ef18c22f444e540ef819600dc58140d98196036409e825f092a13cc33f918928724644908834b008a03fc350957101de49849a192ee81ff462407c867f09e62f9c1aa80ff07a6241c15f43d382a61374186901f06c61b4c9204355910e0afea1c867f06960ad624a921109e646448c493b30dc6479a12fc0d9027a00dc0658be504be55c435082b722862bc40a98c27062e301424295bd0fba1d6c640826b1155097e5788c2717ca47ac12f413d81b2032c01b813d056a47ac1aa82bf07a611148f5918901f230f418683d518b60d8a222c1530cfe125435082b70d9a114c26e9189287201141a584f3064e1a941ea8445061a202c0bf843f25ea167c2f6902105e25422222c4dd231203e45da82f306f61d6c3ee850f11fa107460795a318390f4e57a82bf231247ac07c8afb07aa2b6c1798522857f0f4c350918901f219fc279849527da5554a1c834b008a463441084452baa13748f589c1061a202c0bf82bf13391116089923310260c1c96143d395ea47ac8c49439008a575433f84f3092a4fb407c8afb0a460bc41799021273608c456d4355856a0f4c57991eb231203e41aa83d5892a13cc33f86a1056e1b348a6845328720d2c8c486a50602550c81091390b3a40521e9d18928720114aea867f09e612549f68af323d60f4c33f84f3057d0f4e8c480f906ab30dc5d682f30be10afe180902104624e6a15acc29184e2bc48f5831709ba107428787db0b5630ba12fcc2f2cd226da0bcc30b066104f606580d9006e2f945f38ae902a61374a1c83510cfe13cc09e830d1016407c2578be902fe1b8c5d0954306022f8438a841d0bb6143c3d883d2827b2fbc07fd4390696462433f84f3092a109c281869d24e64c8436e95d7245e462c36387110b8e43ec16686630a82555415f813d2086426206cc0cb056a03fc06c817906aa2d6c26e880b061a0cc20bcc17904be0e2626e8cd506b7054ca84425f82f230da077c4950d02168c36340d9806e032c15a80ff01de0364579825f127a0c2c2ad8af884bf05e457d40ef81962ba206cc17901b209c4077825f299e59a44df425f81de54644e040ef986e2314077917b186903660bc893d01b22bcc57d825f131a33bc8ad425f89ba1b5412f897717a60d6a12fd15b17a62b2a0acc40d256903660bc825f01b219945798afb15f224f40ac425f84be2f9c4218bee84bf2c1449e8b09160e25f444488850a9905e68f58ae916b62f9c26e81532cc20c1c49184950fda0cbc1519327245e19e445b90f881ff0ad406583d501fe05e412f89fb088a30ecab886810cca269c15b8121092a0bdc2cb88b10612052c07c8388888b054ca528c430c2e2294b3c913684bf032c15a83d501fe47ac4fd8179927a10dc57495710cca05e459e8159167505e649e8ae90b2e0adc22981210d421254222832504be21ec0bc80f90ae5165e4d382b702421a8424a842711ee4e6414f829d059a3662222d5710cca01ecab3936501f211142b9c5231681111694687dd106e23f43a78b2084bf4ae4577417989ba05e2083c10310dd03fe06583d52afa111444d812d17ce03fc5018cfc81ff55f41ea80cb088a2f9cab88665056e0484350889b056a1f940a98495084e0c2407f8cdb06621404a86878d246a097c0838324888b226c5998b3518ae2cda1eac0cb006e0f542b984dd0b2e054c2cc84452cd2310a2ccd4cf2a3232522cbcaf9127a165c4c58c57131d165e49e888110fa153457d457395e615cc5e88c348ae7226c4e68a0314110f5606583d5086e054c26e9519088b4fe4a844437a3d62ba21eacc35128647ac5e889cc86c70dec6e4875b06c50e266e4825f06c7113c846435b861619ca15ac03701960d6c15a410781f2041a1add50515e10ad601b8c2684bf0bdc94641a38cca1b1a0c3c427105213c41d8818682c7103c1ad93c8826740d437683b122fa189a093c3650889032e7218133006e0f54065812682b30c2c893412782b2049c17b816326fa2fb20b1d3f9024f097c26e8127023a062c9be93db21b2056c041830702c60cbc339878b0f261b5489f915f18b21434226872082c70a8c45b8814824f097c26e8495084e14140b181a30d42049c18e91f108f2232405e80cf06ee0a7c151830b065e19cc3c584af0daa1ed46e189f683470c2c79e89d082c7125428281630d42049c18e91f1056a41d4067836282c70c2c4e886d5224e300c3328be90b5e19cc15186cd08e61a440b191412521058e2868485138a01fcb2d40ef854a2d4206cc6a1056a435a065c12d006e04cc1ea8495084e14140ae80cb01b20bc40b186e3112613cc33f9189287235dc9f593ed0e2a011407782e92736201c3c1907926ae50c48be950c82c70bdc0d1913081b30f5406c81599126058a06cd1310fb644fc3da83d50a0a0364093831d23e2) (ReplayFast.packedGroup 6 0x113c08b81192cf253943ad8a6d0ade05b42a3802d010e233c46587328ce720cc07e8c348cc70a9c5a8464d81fa17c4579462380fa0eba2f8c1670be2188c9be83d50fb644fc01b86930e424f6c5f146238c46059a313c0830c4b033c9ae4623a6fa0b9a30ec0d71d1518068f582e68be3059c9be816724ae2fba2ecc03709ba121c3e8432d865a0b9a2a6c0070c490cb68f580fd186d0b9e07e8be682cf03f401b8327065a0b9c0cf816728d226244bc83d50fce1e540bfc30b02fd129636a94a6886f0c2c34b432d806e059c3498437065a0f545e287da886f03f41938437033e00dc031897a886f059c196843723e2033c1ea87db227e00dc3498721136910de19683d50fce1e543ef87af0fb644fc01b848702ce0c2c8d0830b1f32184c34989bb2af626fc2fd87211ab626d425d91c482cf059c07e832702e6067c0318036865b03f44dc416782ce47ac4e04167806e032c4be8167065a274a0b3c3272af646aa07ec03701960c9c93d81672d020aec40b8167006e03f4252843702a617645af854c8bb353ec3498719064e5a044c895d10c2e214441d89b510124d444d995470bb226c22a6c43702ce51cc25244ab938a0d4c4e344378c022d7c07e86ef00a249ec0658037064e059cb4082bb086e0c342f88153137612ac2a689b289571b8c19392150cca481413884aa8c0349ec0658037064e059c07e9681057610dc18685f12c0a26ea21bc43716be1804252c037064e059cb4084a48c0349ec0658037064e059cb40893b057512964cd89c0886f03f4b02927b019600dc19381672d020aec21b8817141d10de07e9605114d059e07e84ef23a210dc3008167006e583c4bd4167ac96059c30080fd22c62bb20b3c1670c022bd20b3d27b01960aec30080fd0dde58140288b5f094a18740528b2702cd18763008aee894b03f4371927b01960aec300921512f61994252461b8b1e412a2f7c4150b1217ba300d21d01f9030607d80c0886f03f490e843701fa487457d44a589c6187401b42f781f626b207ec4a501fa20cc01b83272d020c3493d80cb057617c44df4183890219ac33740fd81fa060c17b925115f10bde0c18bec81fb060c07e967b15f103f60c189d1160e49ec06582bb006e0aa407d927b01960c9c08480fc82f357448728178830712943008199093a0bdc01b927b0a2a12fc30d90c10c46060c1839641252620fc3ca910921822d3a311c2f7006e1b04568830b054e44ac949461b8d822f92300c2f7006e49ec06586c1057517c67088036894b00dc25286010c35129630d84a50be2188c8f58037102e284a311c153094a17c4184958502ee1da43aa89d1006e120407d957e8c37129430d91eb2cf62d0230dc4a518d2231c58344a5894a189c25285f10c46186c313c0370c030c9cb4044a58c0217c48f584a50c4e4abc5744627918e25f2300cbef0c02494457d46018be259ec300462587764caa30ec0fb05521872311d1eb094a26b230ed10f08b247da30dc4a5138118064c784a5168117c693d80cb2c960aea07fc0ff0ed517be30a864d10061ed489f86ba8bb301fc4e0830d2ba2214441e89b521e247f481545b1ac6e2bda2d7d37b27cd16ae05990628b47151494b459f80561efa2cec087110516668d988a8851f11ac147439d83c20e722cbd147006d15de014925e8ae70f4494a455ba9ce37fa291c23d2799129676980368923138c4a24445805624e21fcc13914f9041e24b810687ab1f5c01b40cb8d5e032a1e9c67f0aed0f1e2819384873736ec387435580be311215ac58b258d05660b083bb073503fe3dc815881df04049124037806e032c07f82bb2c9603ba12fc4eb084e0edca0493d702be110cad59092841f124481140ffa4f603be1fc82b509ba032c1e980ff01de04841aa8497084e097c2ad8153094a0f1cab9847b07aa0c2c405901f0da6111427986a50a460bc417988f911b6237c8078bb10f2e083a252c55b07f20ad426e80cb06aa097c2b9830b1016165c08783c7094a4d440bf88b28b2f0ad41e9855b07f211142b9c0ef06aa097c065857323d6043c4aa84a519c5083e312820f0bb111ee28086ab0c4d0fe615a855b02a6137406580ff06aa11ec1fc8c188ae703bc06591eb294a341223dc0cb11b611ec95c84131815156e06583d315ed153627380a52b29129627985f926a2498c25280b7279e424a291c49706c60cbc07c82a308a721ecb00444581962bdca678c3e878f032c6114159876a05621aac0cb006e30aa12fc25f078e0f4c15a83d5088a0bcc065835515ee2ec4b26861702a63064b3c88a50fb64fea222c4dd2aa10f560658c4087a703bc9be80fe878f47ac077435581960bdc61f40ff81fe032c15a89bd2a32032c57b42b5819630ca12fc0cb187103fea6080ef81962faa06cc67f0569032e01b80cb01b203bc40894e7093649eca6980ff078e1a8478b825f1bfe1b2c33283d3061a0d521e9c987165e2b443ec82a523f6482a12fc25f15e10f1e93d8be481ff126ca69927b078e54f407f8f1707a628045c5830911ca0a9487443d3a3d603fe93d8c63078e0c9c24d923f097a49eca738c130d6a598c98f861301fe273c6ff40ff81fe272a1e3d27b15e10d563f289ff171232cc08993bb054a407212fc2a322f630b20e2c129038a0a720a7c3b1029e15020c3cc5715f504f6849818681df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c3918c071866122c17e8693055e30d436a84e915e6054c0cb8b510b1e1be49d391dd023e03e40b88c148c37030c5f34303ad1e06e4021814484230a7c47b967482e305c48f193aa823f0c4415781af0242065c10a849701de52c408f881509e23b840b083bb032e09cc06d809f060608443d54601ab123c12179c0c305e50d6e1db9253206904ae18792bf1cf1030e17e80fd06b6030c277941105fe589cb2f89b3027246c409589b08187030c73a81530ce626fc36a94e7188e26ca061c601282225ec17f80c28c0339d4b2f86012cb225ea300c6010c3604e498389bf137a26cc4d8890b24ba254230dd3bd0c0306544bd435b8c020d6a2f8c60b0b964cf21adc35b10220cb228ec51d0bbe178463f451d9936178c63e435b81fa0d6c19643d397e60d4c5f8435b86b6147410a8037060a538c34483d31e05147630883d3831e10da17ec2fd186d0e2641483d2823f02cc40a811b023e110a17ec3891cea27020cdd3a51eb103f607e819b05fa2ed45d685f10a3a2ec22f8cba1006e2e8c3c386651b96597c09c451d82a62eb46a9805085fb17c407e819b0c360bf433b8c33061e4eec28e876f027220fcae48c3520aa09a4618467781fa066c2f8861b05fa1a4c33b8c350dc6054c18789ab0a3a30c409c84f32ced19de07e819b15ba186a331c66505ce2034412465da1ba4a9230dc5f1033630dc17ed65f05fa151a092d3ed27d60494b0e45f181fa066c01b838917f200dc93d8bf708ff0c3c28e419b83362eb423f80fd03362f9c1888681186d11fe0cd82f286070fb407383bb2381066e07e819b0dde014423f85f1060650441888fc3061e27022f8d411135911fe377805109de13fc01b811708fe126c350832d024223bc15b9571293219dc18096031b2e48d480a447f8be20cb20cdc0fd0c02198c33e849d033611fc897865d0c362e8223fc19b299204e4271861b17663b0475e847f0cde03e46618ba08cfb180433e965f0272126c4d6819d0f8a4c1c35089b3136226549da468185fa0c3c7e1467d8c0219ce4df89bd2cbe04e4335830f02cd198e07e86011382186c5da465d857a193609086a11dc258fcacf461b83360bf47824601806e26bc40885f1806e0f56b408bfc85370b4416a829a81fb03f41ea86010be21bbc02883032cbe151e09685468c0300dc5fc8aeb006e59ec5ee44598c2e188464343d581fa0f5422c85f195e6335c5f345d981f203ec8b681388b2f3edc268c3431e09116609684d108b20674b2f8c8d0271151e09c8109017d11660968195225e1162268c4d115ee2be457d84e92cbe04e407d818289a306540968ee708b33a4c09c43d587aa0bcc01b8e4315d50f5607e8037086e0f545fc4437806e2baa1eac037025a493415d94e30dfa2ffa1c4c03718010d6e01b91cf15d50cb601b89ae81fb00dc07e8ba3065a26940c68ae2865b03f401b8ba3065a063456d432d806e2e8c4bc8543133d0b9e27490de81fb03f417389b905e6063457942f3806e2fe2173c03705ce49445758311055e0bf432e42e7806e26bc2a1897a81fb0b9c07e89cd031a2c12173c0fd006e312a0bfcb41167a2c941328b2082cf13a48df40fd81fa045e01b8bdc81fb0bf4061897d03363c12061c1951e0900de0618037064e03f408b812d02e6067c03140cb8d5646a2061c2e7018647ac19640c385ce0f543f387950196030c57d817f15b5030e1ea87db227e1ed4065832d23e202f406780c305e6059a061cbb501862ea2196c0cb02ce0bcc5d042e78c0203f457982e7065a03f401b91f1019e30dc6108693086d0cb606580fd18a505de410950c819703f408b812d064e05dc0cf80370552032c77b8263059505e6184830b15f505dea608177022e0b9c1ea87db20a623942688ae882ef00dc08b82a917de35741358be882cf0f5408b87e70f2a00dc1548334823341c410541178232059c1ad82b3024205dc18f86a9053e55ac309832d02f2054c08b83d50fc220243f387950fb6414c01b826303e60e24179958a87132ebc3d2924917521b5c5d2417786b60cb40bc8153022e0f543ed9053061205dc22c83d50fb644fc01b84dd090e098c3e882f3176a4a045d7435b865a05e40a98119022e0f543f088090fce1e543ed913f20a600dc0b3838906b6140c18f956b0d5219b4193806301ba184c09082a3054e0a7c5a9857f24921e940e78b49169a00142509523205e47921c4c6932b4a57445a9432d822e04640bc832d23d609c41ea87e70f2a00dc1ad83d50fce1e54193817f04d64a7a1add5a516b10cb60bc8119022e0cb48f5815307aa1f6c89f9053061205dc22c838910664a0461d432d84e204648f5811702f200dc184832d106655d42cb432d99aa17620c4c497031105e608c91eb0be2045c1ea87db227e00dc57d869302f2574457a41798be22bec2f8811707aa1f9c3ca817f04d62b6a08cc11905e62e8413181788233045c26e835b023105e608b83d50fce1e5401b81192b4a2d1208cc5f115d1045e07e832d022e046407e80370d2609c40bc8c3082330bcc1318bac822f19341968167006e03f433181170ce60bc419382f3087e2d4408c84f3103e0c340a9869329d2214430d858718421b5c603411996a253ec61885fb0dc6198c38a86652091045e1868153006e1a4c07e912d065e3f949d79205094e1b6c36c878b0f1a) (ReplayFast.packedGroup 6 0x8640758f951fb61734a23933921863a2c31e8fd527ea152c2b795e927961642053ce5907ca3d6401280a70e8e1dcc39e85771faa1b0c74590b9248e3e02361c65726723e547ac8e592bd209540ea81d903c63f6c7c08fb720fe15d407581ab17961b9c6a3402d8112171475785e5005a418233bcfcf1eb2089c2a88df1004a365c6cc83cf0cee02bc7ed87470ee638c40ea93f503b2122c2ae865520fe15d47c0828f0d86410a3b1c565047a52b23aec23d06a258ac1d547278e3a3a2a390c3cd20b915ce7ac8df100620f442b98227113e1e8c9fa81d90e963e0484f90b91d151b5e1c883568ce70e443394677815e417cafa4673879a198e2a4905c8be315141e896308b830f3c2e0826b04e22f045ba822704423d647ca90671f020784b158fd48b830f3c31e8025072e0e4c7ea8fc70caa41bc7ed8f590b82089c2a88da487cb022404387211f2908462b192fa816b0e5c1c98fd500ce3f1a01dc03b016a0384108827114760f9432b86d687cb02d4108826b149a00ec7e78a9d1fb2178c1e58abb1f8e1b8c3898041236e13cc842421180763f3c07080d7016a2a746cb8d99156e106c2088a8f154e4af425d84cd099e0ef41088241218603a41d54211816a3f6438983e4807700ec105c0e51e0900ee72c80b5153a3f3c1e783cd1fb23f1c01d826b04e2195c51d905927e900ee05a8a9d1cb23f3c1e78fd9079a3f1c2b1803b156e1044553820b01d617c2105cdf11b2e36641338263047a28ec7ac93f503b2078c1d18f8120823eda01dce59016a2a741058fcf079e0f347ec803b1f8d082e72c820b1be202d45478a9d1f9e0f3c1cb8fd90cae3f52105c0b5151e2a7455b841b1f9d02d6108930701c6084498380e51cb2084498395ed016a3f3c93d827101ba3a2c818820b079e0f347ec8fc70ca6195c98b8fdb27ea0fd451c4211842237c407280db01c2146c8e38e8b1cb2118423284bb0e4e1014947820a842302d4138875d042239622a3c3f5155102d605a80e501b6038430893070a3642a47e791c71cb2119433184ef251e287c550854728d219ca05ac0b52bda46c498384ef01ba038c7e786771d1640c472c820b079e3f64118951b1f2a3adc291c2551fb5082e54c80c5143d02d605a86770dde13bc371871100a24744389856126723e541058f59043239641b7c0e3238d082e6a58df10a4641bc9d291bd1f6e3abc7ea813129ee259205acdf1042a1d8c72c80e301ae02d411782410c223f3c745836f1f2a3f647e3808d088a1dfc105476384c637c43aed64b0e4e2a244b38061146d06d63b881b48e9f1dcc62847339be23d649fa81d90ab23c8c7c041b78f421dd40db4727a4f6198c7e74725849a3a2a12cc2591f85198e1e783cd0cc51c86a238e8a8e3b0374782470f9f021bee12d8fda8df353dc7ea46ed89de543a357c6170d5d1b966528cad083633020f7c1d5040608040fc81ef1faa37c47ac8f810a96512c9d88f128dbb185c30c8cda8db309547ca46d7848e4fd2369ca1f143a0d4c51146cb944e28a42c48a1c8d8f037474546bb84aa3a2a357cac30c322aba356caa506a62a5a34bc2191cb11a56a2e8f808d0301f480c467d950619ac1fc46778c1a14dc7ec467394f22a1454083f914ee17741a986639fb255a47e3465b89ca54e230fcb0d0bba2c5a30dc1f31f01151e0ce8f048a6f14dc5278a9f0bc62b0229bc53700a2178455145378bbe4d8a245cfb71eb258bc0f1945d1be10f9655d958315390bf617e8e0882ff05fc59f42fd9c3610c4712419b8a5214dc304416f8d261b54ace40fd89c6472c3e687c70ec620ac0b784b32a9903ce27494d8818700dc07e8215018604b408f80bf0dde36646cb82fd021246348dc9555085e13cc93d8bf911a2066c8a2803d078a110c9d195d501e63d647d9935907c60f947e386ff006a196c7ee42fd817e047c0618eaf01f60bf493d8c371d5e03ec17e927b006e2fe41398c31231230cc3498f050322570c57942fd806e151c5fb421181c63c120cdc2151cb2084410a8fd90e1e089c0cd4211aa563d6410c821085f7008c77f42f3861e2c3216bceff0c3e3b1a169ce4b1e92089c7da40bf823e030c07e80bf0a8e597c61a8c37042a09cc61886170bbe3f6c7ec8d93212902fe08f80c3025a00dc5fc927b021202fc5fb421182763e520c1c3eb07d2133c06f411f818604b401b811f05fe2fe4277811724f604245fb848309c603ecb3d8aeb2362054c0898bf102d61d743aa87c7026a12441c98eba823f030c09680fd042a0c1410881390212120c27180fb1a8635141798c37186a060c3378c330cca0bec18882b10d424b8436490eb1de235bc14d82d705a63a8c75382190436383475f8657023d0bee07e821101862f9c179c215060a04e407d812d02120674750421181fa085418280c305fa0bcc61b8c3509162bcc10884950cc60bea108cc350daa2bcc0a981130421122e10a8cd706090bf607e8be705e70854b2f8304842331dc6194171900e037a08fc3e50c19030e17980c31372065c17e818d15e6047c30d8311055e04843918c0704da09cc1878b51186216347e085bd1d8a4b6a08fc0c305e626e40cb861b06220abc0908723023e09cc35096730421047e17980c313720bfc30d8c3509d20bf4619811f2b7e0ae424b80f9030604e208fc0c305e626e40c680fd05fe)) (q (ReplayFast.packedGroup 6 0x7de1e28227005e40ecb0f41f1806a09020f7c0af02b33e5438e8724815f174c35d406780ae15d432a803b1b2e36640f98d35039e016c02c85b70a4e18d41db944880af3f6c03380571f02096c74594472c89015e0578fd500ce015c3b1823d00760f140f5824720b239647e394f707ca198a057c67700af019c7ed803b1eb2015c0ac8fd5015e3e040f88e8b288e3e5410c8e5907c607bc7e78fc70f42190c1c887f51e2507c6057870e83df152c1e283e31f9e3f1c01a86d6815f3f6c7ac8057015e3e5410c81a79cb2050e12a861c815f05647ea8f59015e019c7ed803b078a365c6cc94471d1608dc09d93731cb2003c042809b005e06ac0f894710b06102c7e786430ce60fd40548fc70e8e1d2c3c18a390f0a1f0417181e508423ecc7db81a70716050c75741ab9faa00ec1e28df127ea0a3c1cb8fce82b33d64057806700760564b22803b00ce3d6405781591f023f6ca23856e82b3156432b8fdb21723c8c74587f701061b6485f857b03e606ac2ac86570b9a45949cb947f21e6230202bcf5900ce00ec1e281591faa152c0fb8f9500ae3e040ed81ef1cb21b9c9d6944483df0f141f185731f9d015e03382591be23f6c05781f1168607947db82551d16094c0f7805684b300ec1e285770eea1d243d086e71b6209620fbcf5902b202bc0fb806684b33f1c1f18e5883ef3d647ea803b078a08dc09d8e59010a00bc056874f0e8d05660ac8f952c8a15447ed415980ce3f6ca238e8b02b207dc85d42418ee6411a0acc03b00ce3d6405786570b9a459427a94471d1606b42ac8fdb1b3237c412081d90e663e043fb857b0106056409d42419686096c30d40af80ce3f6c01d83c5042a09041188e591f2a1b9c3a3877304aa591474590b91faa15dc06d8df080cf3f6c7ec80af042a019c12c8f950436502c7ac4259842a0964a5690670a4e3e04857856e84b33f647ac822701c23962033c0af042a3f6c7ec803b078a0a2c12c8f950442396401f85d71faa151416f80670a8f07540dc42dfa0b207acb2142599be23f6401d83c520ce3e042a38fd50a8a18fc0f08067073a396416f937304b10b7e01281e109e241b41c593a084b3419c7c08d971b320b7c12c45478076175c0fe905907d50a2e0578fdb1fb23d641138e5905163e041cec0d70add0a2e7ec80af1eb2089c6f88fdb00760a2c7ea863f0e423a2c7e791970cb2151a033cdf100ce3f1a145c0af042a3f6410d8f95044e39649b98fdb0076365c6cc90b91d163f3c2cf8fc707c20b7c2e040af9fb63f6401d83c505163f542d187fb20b61b0c1ce8df1015e59140fd911d045615a42b58fdd1f8e421c8d98eae815f419c0578f94873b1b0c7ed803b078a168c3fe87490ff6416c3f98db11f8e1c9c7c0839d1f9d1c9e01d83c503d6419c82c8f9504763964044802501591b0e7ed803b078a168c3fe87491eb21b0c7ca82551d161b9c390c0d71cb11b9e01790a28d8700ec1e285a30ff61dcc7ac85771be21b0c7c081db2c3e096c2b38e588d873d642bb8df103e2432c35d8e59005e314235dc22f26fd0a2e14586779fb619dc0fe822b231d0a2e7ed8fd9051637c40fb8f8101b615ba145cf591fb60a2c72c86c30d763e02361c25b0e4d1aee7ac90b91d16021c4a7428b9fb60a2c33bcf952c8a154685c86ba8517154401d83c505163e040ec944b0eee1cd4afa8fce851708bc85c81f31d162d0ca3f81e31f6e0a2c2e0c25d1f8515ce6398fc68adf096c745456781a63a2a0a1c1431c590a3e01280872bd21d1405440b5a05e18d2033d4f71b6231b4033403b841600ea057c255014f036c745403b815e37c401d8565047a03ac7ed80a71cb23f3c9bd85730eba3f1c98b9059092607f40f583af1f020dfc12785670b9a3e52053c565047a03aca1182471f2a035c0f58f7f1d1500ee0578f591f9e00ec72c83e5051e3f5405a838b014e3f1c2ab8720851f37c47e7803b1cb202bc1f28f59072e19cc2e08fc70ac615ba05ac6570ab23c8c99c8f811f2a093c7ed915d04c6426201dc0af0482035c74580b500760eac0208563017603ac049828e80773a2c7e780af0076195c8ae8fdb20520fd454c841d155102d60578fcf1be200ec05a8a89083a2a4432b827127ea28d20dac1b50e75170601494650aed15ce8378fc7079a0e4c54445678aca06a45e4860e815f082c05743a3a0f63f1a057cfd9074639647e783cf1be215cc2b380af1faa0eac3228a9f04e209ac82c40af9be215cc2b3838b1f9e0e8c72c8fd9004a0f3c0fe85c11f8e416410a822b015e3e543a180891f7117062a78721010e1c9a2b9cfd9074639647e783cf00761704544841f153d159e1d18e591fb20e2c33b85731f8d0e8e7ec80d701c23f3c7458df10746508c11d85d71f2a3f541cb824d1f0207ac82c8fc707560f2c54443a39be23d64019821504363e54049905701763f6c020859f1f8d0a46a0993fa851f1b647ed41ef85163f0a0dbc6451f9d019e31f945480673d646f88d971b3206dc7e38041006607549fa81d903c6019c1d183a11f023edca6d857b051e42741489526806737c401488530eea1ddc39f87d30d8614942ae85671faa3f741cb8645073a00cc0328f811f6e012c0f781ce8d8737c497d838b00ca013430e41b79eb215446f88029036e1112053ce591be2158c1a5838b014e15be7ac8df1042a) (q (ReplayFast.packedGroup 6 0x185c7ea8b7323d651fa02dc02d006e2dbc32c8fdb005a00dc85c946d1d16016c7e7840907ea2da202cc0251eb2050c7db8fdb00b2082c9fa4059a17207d42e08e8a806700cc02c863d1fb236646cb802503d60a3c0db4033814e09b401941a7805a00dcae040a79f2a3f647ac821b0066029c0e641a19eb2068401240339f2a3f647ac821b00b200b401b8025174609240d38fdb28ba02e40198fce814f3e5401282531fb6513c24580a71d15094e7ca8fd900b200940d3c63f0aa23f5202cc1a704da01620d3c25300b200940d3857f039e001413381b8834f009402c825304e6069c0e684d104ce0962147c55f04d30564a3f42599f6e35bc7ea81e91be252b40f785692c5a2f5a0d3cfdb1fb23e5411081a684a73e547ac80591fb2086c01281a1039b099c5a141a18b2e050e0f181e502850166012805903d601647ec8f95005a00dc7ac821b2b81050e7ea946f1be101660a18f95004a094c2bf945d289e073c0e68e8b00b601640d08fb7014f2f2c05341a19be200b401b8d991b2e09a45b781a104b109a66f8802d006e19547ea8fcf03d20e5c5b2826b2455094e1298f9484b307a47ea42539fb63c1412a86c682873f647ca80251eb2086c0a1857f04a647ac0e64143805a00dc7ca8fd91eb2086c5d181430491094e01680371b32365c2bf945d039a094c9fa86551b260562129cba304d62dba0a1c1431fb5046608c950a82b315eca36805b02b109462bf8119219d092e2bf95e083ef1494293947d039d06862af85b681130854109402784961802012c02704da0092013cfd9005a00dc01281a11cb2009c0fd8088804f3e040fb8fd51fb200946f881d5004e3f3a044c0891eb107de01680371fb200940fe8f590342076672c8089844e5702017c485267d00960d0802d1fb23e0472c81d903ee00bc7ac802504ce2d0c82c8671014a02242ef83eb16fd022672c802d04ce2d0c05283eb16f500967ec802f1eb200b401b8b6f16da094c10a822b1f2a02241268e8b01b637c47e7802504a20f3ca3c873a84a72e8c33885df16e100be0168037044e00bcb0f8b430eea099c39f8b6f16da09446f880db1d1616747e74251809e019420f8fce836f06dc7ea4241809e12320fbc1d9005a00dc0d08e591fb207dc7ac826b04e62e8c82c80a507d62d9a0fbc02d006e089c5a18269168d07667c081f703b207847ac8fd50abe3c1406e8e8b04b63f6c145829683ef082c6f841efa95a51dc2b486c881534dcc31b90cf258a02a20f6c1bb0372149c9af41db897a1c5a0e9cb6f006e28f20d0c1a1015e3e041ce8fda83570ce415893c48343035c0fb8f8082b301642db4119a3d634d205ac0af2a1502b66878d82815315f4202408586760e3a02bc0571fa1012e0258fca80cf3a1c70282271cf5015e7a9821b1f1d012e7c6821b1ea100ee8f587d4806b36546c684311a7900b602b802d006a1d8c11e85651be258ac7ea803b03aa07840de8f81000a516a01dc057005a00d411e962b1faa1d8c6f8803b078a019c72c83e5004a012c7c0804f1f9e0e5c054874500c9019e3b18df1078a0f8c2eb82471f8e3f540f58db11f021e642b89458806b015c016803b078a3d6403381d5015a37c4a2e8f8103b63f5484c838b074a3f3c7e38085006a155c1ab8f950f461d2c0708e5904321b9a056cf590b8e194c02f81d927ea1ccc7c08575217202d2033cf59005a015c01d83c500ce37c47e780851f2a07bc72c802f04321b9c3a387731c6206842a58fc71faa08141d29098810b00b402b803b1b2e366411882370276023472c808509ea0f7c1218fc70ce63f52046c5c70ca608c472086e30dd2364c304406780be019c7c08159005a015c01d8d971b3206b41189447046e04ec9b98e8b1cb2006c04d81ab0ab215d4973824280cf015c01685c70ca600ec2bf8eb70c660edca2491eb03a500b602b803b078a3f640338fd50a8a02b472c8119011a07540f68df11f9e0fac322856b20b24474a998215005a3e520fbc2971d1507b604681d50232015c0338fd503c207a47c08fb7289e419c0f68e8b03e33e54053c2511f85023608c803b00ae3f640338fd5015a02346f8945d1f020fac2b5911d014d023601d80571fb2019c7ea80ad1cb21514012808d1f023f3c3228450811b00ec02b8fd900ce3f540568e59023207aca2790671d163e5404685f1074504660338fd500ae3d6408c93f503b61a5208cc03b00ae3f640338fd5015a07dc72c40ad815a3d6401f823b0a8e02bc7ca81191be207bea2e8f81049a159a08cc0ad1eb208ec1e281190097017c2bf81eb039e41640258fc729ee36c401587a30e820192056c0af1f2a171410d80ad1be2517408cc1ef1f0102b62a283c50aee1ddc39a81b70bc9019e7ec8057007619542ba80671f0207bc72c8241015a46f4147805703aa157c1458f950442022401d83c5004a046412c40ad8482019c7c08f5903b237c405680a79f2a093405340ad80ce3e041208f5903b237c401d805703de39640178fd9044e07542ba8655078a348c06d8e8b205e021c2dc80ad0aba1d1c0f88fc6848300ec02b80671f0207bc72c85750caa3f641208f590abe07f48de828b1f2a094c147cdf1074a0faa129c03b078a013c01282530e8e0962145c22b0ba62f3212cc089044202b2129c38b24a9090601d805700ce3e040f78e591fb2) (ReplayFast.packedGroup 6 0x447a108c3e3042118fe08f915482672d0c1378ba2814706b405141058a0204ca068c0d10209174e2e98d748c6b13ac77943d789520f5a2f3cec528fd058e26c816287a30f442f3438d809e39da097d1310fbe1d548b787af0fba16543ed848909ee107c2c4919d025e0e3230ec2f91e09186e88984a48c0311f4244896a86d70dac97145b9861a16e21c6c42301f612443e7838d026917c61db926327ae110a2dbc30d0b6d1796438803712291766516803716310f861f080e88b8b39241138f468b832c4c01b8a248b730cc42dbc78b1016414c89f84a9094e52aa2d1d5610fad1676ab0900a8b2f19942ec4577a26240cc252455192da259a2a5c5df096e1bdc88d83168a8f046c9cc452389b62b8226fc427092a232225bc5df014a10748c044338bbe1922093c493024d0fee20b83fa830f008c797411f823e0e740c3417d82a605f21cec19d0a8e146a08fc11f073910865d38fbc873b56340c341f5879e29aa0e6c35309be07d2060c1530181061e0e684f9030d0c260a9865c84a34d2c34c86c8830f148c0e694d314d2295cb2582f104a210841ce8433030e25bca39895a830f123416f8309030d10ce13583048843390c0e642539b3e369c1e88d30848700dc07d89ae839b148c0e68a6483eb0de43d641cd839a0bfc0e6965f03ea073412882f114d212d42198a6683eb1edc0e6c2f10486073427791d114d2295c349854b142e3f94089895e839b0bc412184b724f6073421081f4839b073403183a2839b06640e68252896f154425b424384a20bc4b3d8a752bda064c308921d14ce141c1e7867d048510ce19383f90cd6120412c90df104a20bc89f87cb0866552c36941f592c62a1c0fa83f88aa35a042a844b7896e2a122b9cea12d123cca121c0c314f22a141fc84df271a090a2b7c03714c9152e01b90d2865b47ac57e425189da47441284299a3d60f3a128c251277a0674196895f04a3408c24d93bd0326067493d82f104a20a642b9854b006e138c07d8b1510022fac18391df061e327a2a5d0230936299214cd3bd033a0a6408fc1170a0e0bc48f5811e85334ef40c9819d14ae563450b94ed14d10946811849b277a064c0ce927b05e209442b98a65006e538c6e58b1484a34ef40ce90230936118c22e819324f613b41788251039a47ac37492ed060e0b4481a856f053107360e682998576297a0e6c1cd14d20a6452b42518a965684128457385762ac22b7c1cd14d64f0c154832f0f16414c53792ab143115ae56280371939159e64d80371581154658b80371455152e15d8ab284a309440fa8ca08a8f118c88245238a0e139617880c284b3138412c418386e6060a25bc25112e512ce01b8a5e891b00dc533448b962200dc511447f961600dc50e4029861e287a012c0250051116629393e288a311648fa4171884e05c2210d681143505dea808176881710447f843f5a69a18d21f2c66d21ce4aaa1d2c5df2a5e0e943b643cf806e29521d2c4a922f10c2608984e5061212dc259876c874700dc50b439d806e296a1abc2db28550c862ee865a85c718844fa42df806e298a14bc8d702d507d614b86d504ae07d407d88252b76286a14bca8508fe2c5a147c12b13b10986a78955e84b313946094257890219ac270866e84a700dc4af4251855200dc5648a2b02264c12121ca7912a229da117c2bb07f107d6270954c839b19ac37e41b5958e188455541a7961e188458c41a5952601844b8408d806e2a5c5498a950d822a32016c48102dd0096012821b043239a2014cfab1c8e089c7a240259ed6088471b40018e3a000401382751be23f3c0148fd5072e3a2c0268001004a085411e8f5927ea15dc6cd822e805300040138275004a15647458d991b2e08c47ca82690349000638e80011f0207cc7ea81eb1eb237c40148e8b009a07547e78397036a0192000ce8b03aa069c7ea86fb1d16009c6f8802d006e36646cb8025049a3e5411880af011a2e8c0548e5901ce0294190819f025a00047e3856307be4ce20d3ce8b0df63a2c1018d991b2e00942e38575049a3e54118808d0486082c85b81a70c69009e13980271b32365c012826d03e23e540e690b903ea3d649fa80d704ce396410c8b42839b00946cb8d99004e09b40f881cd1f2907c62e6823103ee4ce430484f5014d0736745852304da009c01285c704a207340f8424b8226122494e40279f0200941259447004e3e52125c0251d16093412b8f952b1208dc073422f804a12340328e590052091c7ac420b8ab203ac2ba8dcf1d6d07d60f581d9847a501a0e6c57f211e34d20dbce7f043239ea0a1c1431b65069e25d8705080a118491741a1994e32d4663840d19b1056665186e48287377410c8dd08247048ca1740a78b9a029a08cc0371909029e3718e4080b311ac0a5403b8ac257fa019cf2d1c2d0096012803320ce3d64019802500b2029c2bf811904c209bc01d90ce82333f6401980a7015e396411381a6814f09b401281f31faa3f64019802d006e09c40ec8fdb0c7e00b401b822f26e6035c7458fcf080e0fd46434059804a00cc02c824b04d6094202cc02500663d647ec8fdb00b204640d080a71faa18fc1398b990c422e0c0a18e59044e07320a1c22f0ffe4dcc20340a7804a00cc6cc8d9728fe09cc0ac826703ed016e1138e5880b33f6c012802d006e3f6402c805b0c7e)))) (q (q (ReplayFast.packedGroup 6 0x29a452285df25410ad606382b48cfb2bfc3b34679a9be257a018c0b909e200c233bc4f100a912462ca875b2cba41cc248467382a64c0c9dd4551883616343cf454b92b625d44b785510a9519a6515866912e519be63492a7160d19b6a43921e8cd32b24a6f8ac08ccf1374a0c46638daa33b438f43838b7e12ec1c146618d3e56da324d27b0c91193653480c7186d173e37093ee8b63125c83d919b2a2201522b9c58d1975152e36a936f2331078e7bb8ddb03c63ce2294c3cb0de9148653380031869127e34d86ce891336b46cf84311a851206a1e8ae885730ae430b8af483af075c6eb443582de257a214d1db0fb644fc965861714c5108e7b48fbb03c637e21e8c4e506890f2608f834482df0aac53241558d26138c240866b02de48840aa42599486290451b8a3d04b219ac2ee86f487074b2499e435f8b7a04d47944349821215ca1a3c405080e0e0c867432b96a226445178acb254e2d620dfc481037d0c865a282af13210bf65338a652ce229a217bc52905010ae64ac87d6856b310c57c92a7137d09e65c78003147d06469f6908b27d5058e09a8fee829309fca9241359c7e2d5461c858d181504be3508162824b0be447341178912044c39b93de822b0f9c11b83e881db065c8ee40d18cc60c82045c75b2aae43da043c495024900c61ae9169093e19e41af400384e6021c09c842920161f6c00189a901d9000e04381170272022c068800301f20ae408b8689032e021c09c842920161f7c8b787af0fb644fc08a812f062a00c415192dd282d00c607c8197028a01f49018030825f4efc62141158e321a4c5f6943d2521034608b808717d5000e0438117027210a480587dd0b2a11f426e800313520bdc21a834717d61adc5f488b5025e26b2045d2dd0fd1021e04582ff13520c4408b81390852402c3ee875b0fb611f4043819704ce1c8c157826d060616f406886bf06f6045461e8c391c7e0c3c78441158b7a0ad471f8ecb0446521c5da40d186220abc0cb826d0e46048409c80f9028a3e5c0a4933501c2545c14f827f28e214941b9868b0656059417e4087811626a408b8139085203440c89233010e0c3c61e4087885204e480587df0eaa11f408981350fb6414c952811527b213743ee8595086a0d1c3f4875b06f61afc4d486ef0fc2202489f842309ee0f2413c82ab0d621acc04395e90f9e148447487410692105c1e843c9885204e480589a90fb60ad6a438c408323402c4d487db1382521c4dd40d19352402c2d887da8117045c09c900b0fbe45bc00182670e460abc0188003055e065c18881390852402c3ee875b01a20dea018c1970d1211f407c82b9028a0c0c02f808b241a10c40188c3f181a0ad496a408b8b7a3bd47678f271c7e07945aa403188fa4834218866b18162d5420f8baa8007045c09c842920161f7c3aa87dd0b2a1f6c829847d09ba064435f87e9086a48341a38003187e26fc47085ce800713742ca847d086a00c41a3875b06f6054c21184f70cd619a437882f911b226f43988113254a0f2404581152bba000c3a34191822e04e421480fb18ca26f44df866b0a96099c4ce4117822e441c09c842920161f6c076c0ed17dd045e88381390852402c3ed847d0a0e0c44158811705fe0d140cb80e504ce09b4a128109004e19c40c885b18b62230a0c8c1910d7d045e88381390852402c3ee875b022e19344618c4306f60be41338bb48c9b402c3ed92b3290e30ea2d8d48718c910a613986610852065c15787bb08521c8c133864d018e16c406384dd15ea2be456d8aed05f22ef2214c64d085226a406384dd15f62bdc57a897b114209b456544298272031c2d8842912f5193613986610c9a0bfc09c80c70a0e0ac43dd826704da509407180e5032e19c4000810912f603ec0c88e0c8cc3031c574464da20e19340638afa8c9b04e40638af908fa137428687dd2242031c57a84a504ce2b6a2a5c15305f2152a323c42d06b503b6a438be880071e1407680028b9f09e4043412f825e021e80587df0eaa1f742ca875b0fb6414c0a9847d01f610a408992a52cba124487f808684f31624214812f0d6248e2043c667026a045404382792bd10f4630a92df0c8e1b6c11483d084f300c439c87570e5e03b613c80ec83171c8c5904117857a128c0cb864c818f031c0c591350736045a26fc41d082e244495c8c7889a30cf426840d185e20d12008c005002203421fdc71b1d410fd66dc8e4f03d2399a1cdc18d018d0c6e23186a3217906461118ea2830b0a04855839a82c7137c14f40c7818e00dc0c28bdc81eb17745ff40c7830a031c18d966104e603d40c893d52bd614140ae872d233e211c9ee861308ca11ac05e83fb07ea2f840b18be287f704e496e842887eb13c42e783f527d5061686680c7818e530408b40c784e6031a07accd71359031e07a80c7022d03d6063803717f600dc8f880cf0c6e11447fb841717e9031e07a819109ba0574189826719ae211c9e98185017a031c33082f107f602f489887db17d22fbc9688be287f727444cf8be913a627242ef861707f5198685086608cc71074856465d9cce393c3598e6e895b58b47db44518c7a1142206c03714c1073620681cc834355ec5ee415982b20682094c1290959188e25086228cb739d4b40449f893e55da1b5c68306d5122e09c848a8b870adc2e14649823e) (ReplayFast.packedGroup 6 0x1be68c8d1680530ad48f582e701de1a9437184f302420bc4037812924fe58ec06c81af0296384c24b84f3084e414438681b500524dcc03984d2805300dc71780292512106442741b589e649fc24b88e3036a11b4852837f103a4c620dac07d0cca00dc31183a90b0e169436886eb10f60a8c19a878f0f5e1ae45638a29036a49120d7c7070f2e240c2cd837f0c45052e09382e70dc604a427991eb1c26109c0d7937309a61404695814b1b4106be717948515d504a609382d50b860b6426784c5056a0b9c8f58e13092e109c09082f102520a8c1598141208246d4150870708e638bc06e8405109e052c01b83350f26457c01484d9081e14342438aaa805300a460e414b8296103c1798c1c8297322c1878b0e8253125c09386e320a20b6415a82e700de47ac3528e1302420a6c0d786ab23aa1c1c71780e5029610f46bc817917e501be09391eb01de249413d806f02c20b5407280dd04ea0624159810323de06bc094802084f7384c090846f04f646d40a0832306af52046b9427b8e0e01ce6b98da91a6501be09386e32c76141c8f5892501de1a94709849702424c64037827b0e0e09d442781890566032c0ac8103087a0cac1e0807284f71b8c24b84f3084e04848da8055020609ec195852524d20dc213dc4f3084e09ea195c6a50dc641442a0406f89e6109c1de847b077e1504341914d100e15b409b804500dd0b9e09382e6856b049c15a82e797460ae601b8a44856b1b8c709849709e6109c8288d571da2389c07682190e0e3bb448180eb05b2511c8148356856319fcab842ad892e4c6469082231ac5076e0ed8e01045239f20edc2250446381a0c8c191044a088c71041919c1e08a4766412f9dda061c10e82170be6389c6a48ed0824f47cc1368127062203cc17f8267281e501c81081ed27d1049e1398267024e0abc1588191025e2d0a0c8c127055e03cc66b834304e619e417f82670006109c2798ed11aae3c149ac8217014e3bb2097c2e709ba2912093c0f304e6335c188812f0f76065c0728925024e1b8c17f82670a0e13cc9ac871103220496092832a832315849fb849324b20d941ae94e126720ebc1758381212504962de8124824f000c09c84d7024d052609a8d4e825f03cc1398cd72b921c2c00181970cf103ce0798cd7025e09cc15a8668825f09b40798273055e099c0cb83030e46335c188812f0b7a3bdc7888f291da207945cf412f855e065c090831111fe355c09740d1892e0342079ccd723e609cc0794097ab6a156445840878e46065c157808702721bbc001831111fe1a2408b8273032e136c133826d0606025a08bc66b14c903ce04381390006402c3ed8a63142e521c53440bb884e13c405b9596810f09cc8f980bb0736021c283864d0852299205dc08701e602ec08b82ad23e6136c093ca2f12be298c53288a114d1045e13680bb01e6021c09384930b7a136c517895f02de3eec7a186cb034a045a093c311035e02ec07980870dde099c093814923e61bbc1338507145e152c0b7842114c5052627882670dde021c0798311035e049c05d8a2f029242f415c80e30682076c0c890c707d50ae621a8ef6817709b404380bb23e60ae2093c60d09e2049a05dc0bb05f2141c072834100010ca62de813516963fba093c729033656d49f8880727da4fac2a083b102be173417740bb85f2134418881af01e6021c13380bb09260d7a05dc5990dde0d7c05d916906ce0ca205dc60d030e03b404986bb228a02eca8981268653355c21384f121aa05c42699373030d0c66278880680673cb4a0680328573099c2248ae505722b9a173cbb1133a2ebc4508bb483173da47ea82231ccd025e2de80971ee23efc0f29000824b04d42114097947a290c51f8097146903ce24b95bf010e065c391835e81db3b4479782271c4d021e1398cd70632099c34a80ed010e112407983190d2a021c0768576810f03b418c869515ea099c56d8319092a136c2ef80870cca0494417882d22be20248988509131e260430b864b086605a420b8587130626844c240ed86321a54133818b07ae03b49598bd881db0c4417c80ed0cca0ca407c837b0eb61f7495982e681db0be415892b305ce1f74076928c87af0f5c1338449a5662ed21ebc1530622125435082b105f20f5c09286650d9a0ca42c380f906c60dec3ac875f0eb6414c40487dd2b7a113c0ba825d08650f5e17c82b1105e1d841bd80ed81f203b20c5c3190d2a2bd424a826715b60c6435082b109b6177c1eb86650d9a161ca65818b094a185c34d43d789b60494412882f227e457c284818b222e1134ac942e7ab7a12143918cb881a3040cab640878bbe0be41888319010e13c40688b25096e029420e83d681a30be4252882f22be44c4068898281e7054c18c84db05f203cc89887dd187a1d6c890946702d60b9c2cb8c1681e70be40a983110632136c27b8a0f0daa311c4f784f1010e199417380f30a4620940508449090a1d3434f89e88aef0be40a984b70bbe0c4418c84db0aee13c404386650dee20bc8af8761226214240b593ff136115de60e857713651a7e1d988fa8d2b285c53184db04ce1a7c3328a6920261a5234fc6790d3e125435082b10d9a161c53490550c2e20ec40484328d3f136c1338a5320aa20f48af872320f919e650b867914c51a6e9c784328cf319e4534469594c6)) (q (ReplayFast.packedGroup 6 0xae4b2f8ba28147556ca9688390cca1d5477590b4813f04e45d1803714950276a4b809d1eda087c7a3409d842e08947d640999d023a143598e8880e701cc040841102322a9a040cc7b006e2a72039c41709be107402ac037153100a645e803710b90096090849709e6109c01292690986131402a8029056601cc18080810462580a040c2eb05064e6a039c37f0a6a14cc298852f00e500a602a802506fe14d429985310a5e00a47098073038e02042d0820680e709d42d28622805300140128427092e048493480ef00e613141bf86ab0a6614c429284f3060200a4149946b28ae36242c285a128ae36ac2d88d7300fa34345c2407386fe1aac090829f0af6188a02ac427092e04840129269098a130c28184ff0a0a0dfc355852f0a4a001413382af2922049c18882ff01960bac14f86bb013215fc02a8d2d00e64adc12e8d0a80e7131426184c1055a362a014c30101464e6a012c6ab0242125c213802504c60acc0e380cb00f6535c709829d01ba081c16e93990aea34ec6d540258242125c213847b0d5614c427985b1005200941339271031a0abca088197024e09cc77091dd01b60384039829d2c520a7a039c63721a201546968b850dba342c66c80c5166501565a194831a15009601484f32946009402a860504e9015601282b109e647442de8497084e048423d815902c5009627991d1056200a42d885350a660d64135809d0bf201cc0128d991ae6088c10b8d33046e3602012c029013a13cc002934300aa1bfc299853506b20ac413591d10bf201cc32b85b1084e029c991802501ca39140978072813b13cca51402985fe0ac427981210a6a14cc24b8427000a00a433a93990af215ec2de84c101de027c2d5868f0042470406b805c80530ac427981210d56001424b8427005215fc2be8479028202748da8707029d05060908497013f45ac04ec15d029500a601480ef013d00a601491b50e0e001424b84f322d614d42998387013a02ce05983bb23a500a60a086ab22ea0ac408f84f30b62048429a8533084e0014080809f08da0e1c2c1802102965a1c0c487010e0e10f40488f5b060200a4039889700de08842e24189820204843558525000a125c2798055031244e204fc1410d5613cc2d881210a6a14cc0028497084e48ec23c85850392008404f80550e1a08fc9a18274813f13142608707034e038406d8659045a027a0d3cd731b46079c68941418d560484002849709e6109c0a087010e0e069c8b581af08f236ac32c8b84835f0ac4090800509e611b42c1802902960cfc18081871685069e0908427092e1aac29a853302821c1c0a78479070e001432c81d3109a038c8e983bb0139053e2608d5701c6474a0a0c2b109e604843558525000a125c8da8055020244e40c48d570282053a0c4c5350a6613cc2138479070e00841dd92f321261c0a0aec33f1aad053e6c48daf1d3e368a0a5c6ab026f0a7c166829c813b03bc0104029892e109c090847b013a1aac29a853324d211e4269916b070e026c8f440058242001427980d102060acc09b91892802238c083819904d60ca2002c427092e048427980d12336040c1b582af056600a4820918911c616ec41a8005027f0d546fb4005892e0484005800d020e13cc081836b236a19ec00281372802238c0cc826b09e6109c0ac847b0b9d04de279812128020664279812101a20acc15781032312238c08391eb026e01ce5d1843f168629345248a5114a601cc523413782064624279812101a20abc8f5836b11c6109c24b82b3005216ec8cd93e1106a041c012c025025328bc5308a6914b6295c5328a5900e7136420c8f84804b00dc5a38bf3014a01ba002c02909e6048406881030016009418e815d0009009608191b509e6048406882af060247ac24b811f0cca0a8c8c493e1020e00942728a2514fe2ae48248abc80df36e471c81e71ccd00a608191b50cca13cc09080d105660abc1519189092e466c9f088e3020e00a4383830100e601ba014c103236a19948c484f3092e466c9f088e3020e00a46cc8d731a66088c03740298a0213fc09485fb005104a626180d989e61c4a037c5010a0613fc21f8285149229445298a4d09b21a4c9c4402982b23682002c4f311c6041c0038005092e11041a581370d4a1b8c0908427263200a42a0814f077a0a249a940298a5e11ec1e14025856a47ac17386a50dc6384c279812100520c1c16682cf05a249fc09480d902960094237806f0e0e06bc8da940529b900960a591eb059a1b8c27982d10252125c2138121263200941598141051a46d4220813708f21c1c09f92692a1a0e848358658827f0dc42dd80070cb210042e84025892e13cc090845305a21b8c98c814b059a125c2138121004a09c42f44025824e0bc48f583070dc613cc168927f01f206d409f812101a2052c16780ef1c2611cc355829501ba01740c48021077e0f0431d8025034e0d8c52b41b5911a0d8c43241898e0e195c31189028297049c16686e309e60b4493f812901de384c24b8427024209ec98c905101ca09d40c482b30206052c23986ab052a081c2da83a90da2203c386414b884e0714a6e829d004243441e0832a8253125c21381210d4219fca1c9189056e1b34022829d25ea09ec46440d985e200dc198879322be036426c850d090e2b1c2db8a2881b300dc60e900d1541) (q (ReplayFast.packedGroup 6 0x34e01b852b01aa007c29c860710e621dc43585dd01a5035600a802f2965034e035802f0a6614ac2da94151ff9007e00a820f002a13c41a5834f07d2007c00685e500d600bc00a94b10312123c0418539069a14ac6fa935d0c2602f406988772b261f6c89f92cb10f20b0cafd40d3806e031c125888e803f00542788083069618e2006c267002a00bc1a5800d003e034ca0d94b109e2209a069c01506960d3caec8267001a14e4295860f0382099c0ae808f84ce01441a080ec80d700bcb33401b828e005600a808f006e14f4017852b01aa1a1429981af10ea006c2da94152001006e00a802f296a043a00ac08f006e043c035886b01a6020c087937b0c2601ac35a8111011e00dc017800d003e006c00a887510d221ac43c81690f4d0446088808f81aa046448d826700a2043c08f800d0a7214ac93b819d26ba4dec276808f258a183cb424119821e046408f802f2c9606bc117866b1232099c028819d0c3901ae76c806b27790466087811903664dec0da8653296d06d6087811f0a7a00bc29580d50d0a14e400d890f04ce0144109860f1fba3ec410f9002836706cc08c853d005e14ac06a86850a72243c30381b48367043c06a845482330f1408c810f005e0714a5a81b2838b14ac06a85390c0e14f40178685036b099c4579002836700bc48c8913121a099448b4169a59644444a8411981a60f1429e802f0a560354342834b0a723fac7fc83cb2006183c133963281a7020c087937b26ba0f141a5852b093244ec06986511af1043e06a802f01060d3c0878119038e05a448d89191226243c3358935121a07240d981b482d300dc06a887702d2074c0e38119038a121c04195930fb623d489f82072ae624da0e2c1c526f5081e1859292838b05a4041862b01aa00bc30981d3006e04640e2853d0a561a141a581af10f23fac4b4830b0a5105a608c81d3090e00dc0e3937b0c2604444358873052205a2088c0370221074e0e38119005e035429c852b12a624cc0e9860724ce25320e9c119005e24fc23e81c7126603544a98083069e564c3ed913f03a64cf449396351269074e01780830c2618ac4ab86d52865071e08781c7010607241a682c30232043c06a81b5006e21dc43088788393043c45f85390a6600dc9bd845b0c65071e0178875006e24620e2c0d509ae136c4a041af81aa00bc006801f0036005443b88750cd61e9a08cc5e5021f043c438810f035d044606a8876821f000c46840d5805e035408780370222251c00189188223043c01b80d5022204640e285e5111e24743eb81530fb6414c4e180bd26b9071608c82731249043e06a81110232003400f801b002a21e43d3885710e2043c0d7c12710c5043e43381af1dbd035608c892509de044408c802f021e458c903849d01aa0c9c01b818910f221d4a76885682230714133801b0a720bfc3718110838b07149f985e4838b031c42f411990be26a401b889c8223084c18992ce81ab4d7405e92770312219c4878913121a223c95280fb0cf901ae06a935c805f01ac01785390a664dec883863280d700bc035811129a61152088c08300d64dec01785390a664d7431980bd069a1d442f28119122e219c44781c5297e5284088890d083e252a08cc5e5005e4d741a6834b006e21cc06e80db1e42215420f886880d70d2c03594390232179401781c7122e243c4338913083a031c9bb888f0fb6414c0e4948712390726063888f010614049398307277623c4a4c8848838f0d3c1a6808328421bbc017834b006e21cc43594bd083a4ddc3f08809038e1a748ba86130c96176c6bc41c7805e24920dac91d10ce246c06392b3111d01ae041850100d614ac01785390c0e04642f2808306960d3c1a681b526ba02f406781c5006e21cc4359421083a1eca0e2c5e5111e21241258866836b04640418625033d0466017849b124a1a74b2583c6805f248c9bd935d0c4e184c05e802f1022539c27c94d324f606d401b884110ae21e443b830d0daa04620dac90f1092247444788671236244c27d8153254a1b540b1c4910ecd00be3138163036a07140e38273122a223c433830f02264acc01741c782c6248c139891c838b058c0e28273109107160b180830a02526413988f0805f246c017810f121d06d60b18adf04e624320b1c1b5006e020c2808163108106d619381c50bca00dc31381b510ad071601b892310f106d618694c7230a20f438f81af8c264dea0c4c849006e21020a7c14f10bd05ee00180c282c75264a7a415d8a72006c109813280d75264006801f00360054035414f806e22fa035c8f1006e01aa099c24917aa014204fc30d0daa027a08ccd85268d027e30a83790e3e579441d84b10f720fda028c14f175a291401b8ba32cbe291401b8051023242a2028ca45006e2e8c0a7813300a22ecc0ae8bad17622ed404f842f0d122e841888bad013e00dc21781190cd60c3c787415d80a2291401b8ba302ba597c01b8bb302321a2475e8f3282bb053c8eb4051829e1bbc0288bac8267053c5228037174604cc5d6854315b504ce01b8ba3175a2ec456d818d0265053e52280371746049c5d04133806e2e8c4cf81330d221a4c8828bbe8267014404f91d90b2a206401b842f02323b048fc881b055604cc5f4414b82260f920a0c2a514e104be26c94028233579c5d140cba8521ef40bd409f813e) (ReplayFast.packedGroup 6 0x3e00d800f04e60094b25800080db099ca20965f26390096037806d0036003c0cb8267004a128439183ab23260ebc19c846708da488c1c0800d0082006484992f9012617541f090c8804b01b40128273026901be03680250036003c139819704ce014403781d504ce41648d99223075a04d2037c1d5034e01bc088805b0446375c6b88f4703c207c479c406d801e09cc0ea826700a258aca9a806d00b6004c8b2406d84e60754a9a82672c56003c02881570d760272012c1d504ce0144012806d058e3da2036c1b1044a507411b8ffc804b075413380511cce08a41118ffd280e3da200dc00f04e60754133805101c201f400d82bd2d1e05842de818a80370384007819704ce014400d940b021d006e13981d500fa02542de819704ce1d8c00d95b528e2370200dc00d029e025c3b1827303aa01f404a85bd032e003c1a2807500da038413384f520124cac74786df003217b401281cb1ab2029c00d414f8ec6065c00780e104ce01449b98032812f099c13980130c190256b2580db00fa0384007827304ce01440f7814f0076025430580eb2672172c20381591c6502560068273001e01f403a814f0076128c0708267012a025c45884f50a6a0e24995854d098e13042a391c0812b09cc007807d029e128c0cb80e103aa099c36486cf266a3fcc0b4943909e2413c04a41698d92269c25186cf266a4e0c2378469007601d403e81690976133c9b9939b030505a6364807d09461b3c99a8ff30076402424f414f84ce07bc070805b00a1003e0cb8273067a099c0ea8303001e023e0ea814f0bce108c04781e503ce379a047d2271e99003e19e8273011e0bfc007408f81c2099c0cb833d03aa0c0c047413583aa04d20b0c1d500fa04d20aec1d51e862afc2c68a9282af4314a7085bd06fe0f8ca4f414984ce014417c817a827b04cc1358212822f08941148e2a81e72c3401b8a1e810b099c042805081231a1c6388c85082a325a01ed59b094900468ab8f10801f099c0cd800f2aba0d04799800f04ce0cdc08f8011007a00ec0a48a6101e6295201ec011023e04e408b85208023047c1788003017e4e9cb308c32801f099c0cd810309e200440079515007a18248d285cd0682099c00e8050801f00341228011020613c41a0826700a2006404885630872011430485cd06ae05c4078800f02c20082048c26d0022040c27883370682099cada819b0032003c04881cf07d2130426684cf02e20bbc1f89006824b399c7b482191f51025621395b5033615849f8843b02ae037a048c5cd05b20b6c9b992b12649004606b8010807b13c449693f1088d004608183e307ba13c413395b50022171c0e1916108c2118c20291050c6100469c9810307c613c419b834104ce066c08f801127e245848b484470cee118c232803d012a1cac13680e10249004608183e309e2109c1a082672b6a066c01d949b04ee355c006803d09e2006409e80910021055e2378324829f078c42d81dd03ad051e1838267028e01420a4c00d2b6a182429d85c71535006e19b826700360142088c111042e1a5a088cf59043a38e202dc05b1eb238e41148f6c80b7044402d8fd8822308940884147abe2046676882171dd904461118e6a821f064416b4103802a17dc13382ff174e3b5206cc1271359034e0f98268805335946b384d2803b3bb476882191c4d0066014800b801a14ec00e80d3067a002c00c852d0a7e0cdc48f88b681a74fdc18888b6802b034c06c8af5002a30c40ca86111262005461880d915ea065413380511876040c4dd80151862047c53181091dd20be474b410381b22bd45318037031a2fea06cc0d314c6054c06c89bb14c6099c02880151862597c0ce84b518523ba49de8c090906305c1a980a50fd5036600a8e75186103562928156802b0b7c00a8bfa81a70b7c5fd408380c62ff2009c6e3010600bc09382ff00264fa4b2491768027099c02882ff005e049c041826d032e0ce4181801301aa22dc06940d581c200ca069c00d0dc6049c17f814514aa000c36f8103200e4e72009c01300da003c0a24083805e09cc0cb826d010601f40368075001a099c371812726e606b48498a550006572498c85bd0291020e371802f024e09cc17f81970106295406c80028107099c9b9813b002e026c3718083028a34e424b84712631020e371826706720614174402f8a2e020c01780d30e162f9a069c51700d5020e0cb806a805f145c0178c3104e601ae2068bf8805f145c2068bf9005e301c3918be6805f003404184f50a2e0e2c466802f14c2030c371806b18420edc9eb80d3088602dc32340d396ae034c02283fa80d7105403540d3801a1b8c27a835b1d1e2d5a017c517005e2982041c517182a298420d8517006e2fe44d4806b806e2fe46198589186e0634a778af2805f00dc4d48bf8803f007c2468bfe803f2fb40938e751869003e006800f0021006e19d8032802b049c5f4400d829e003409388ba801b00340a7801b11a1003600680d3006e21da006c0d3006e007c9ae80bd26f6184c1a68083069e4dd4313800d00d60054017887910ae4b2c186883d21e246849a385e526520622069c01f26ba02f49bd8613069a020c1a793750c4e0034035891b123a223c965830f107a43c43b28866803f007c006806b005e14e4299852b0c0e03542da80d3121a246c48791a3122d))))) (q (q (q (ReplayFast.packedGroup 6 0x7c610a93a283df08549d441e7842a4da20f2c21526d5078e10a8d4a83bb085481e41d7842a39020e9d35100a1073610a9164839708543d540c3818601420e4c2152365071e10a95c4838b38d402841c3842a430a0e0c215261103ae10a80ea81d3085407441bd842a503a0ddc21526e106e610a9372836b085499641b3842a54aa0d8c2152a51027604e8050835f08546b741a7842a415a0cbc2152749065610a9058832308542ea418d847a01420c5c2150381062611c8050830b0c040284183847601420bfc22b00a105ee10a81ba82ef08540de4171842a06e20b4c21504e90586135805082bb17f40284157842a18320aac60300a1053e10a8608829b0854182414984c601420a2c20d00a104d6b26805082370bd413040b98172014205dcdf11bca08746dc401f84ce0bfc338400f803e003a006c00d017500c60068030821f00342f8410d801a05da083c00d06b50416006825e81fb003408240df801a110a06cc00d25c9032600685d2818700342f54077801a01da060c00d019102c60068f14813b00340584097801a424a04ac00d26d9023e00686e0810f00348794085801a0ec2010c00d0041003e009826700a202140078a60810b004c61a401f803e01f6063806d824e295200fc00b003e0362029c00d09e2109c93c403da9f249b410d85c4803f007c093803d0902468201ec1270cde29ca00fc01f002633f40938c68803f004c1338051003e2af417c80be803f049c5f74013acbe0674005813904e601b4009801f007a014c07d808500fa338427c8cdd04ae486c66f407d833a42a403e4085807a007c009806d04e60674133805105f202148808d36810b099c028806d05f2597c09c800b04e6004c00f803d00a603ec25a84e304da01f46578ce119be33745c1858f09de0aac34991770cca1af203ec06d2cbe04e400582730026007c01e805301f612d4136862119722e64680858f2c4e2c04665405385c6283a01ec01f096a09cc009863700da597c09c819d0016099c028803d05f201f4136827304ce014417c819d243616f45cb80531e4901f68809045196e283466f8cc901f6599201ec273002618dc08f819d1e01007e0ce921b04e60674133801f277a1832016cde90c8637aa00fc4b504e6004c31b806d04da047c133805109f216f400f84ed1fae0be4a16803d1ff6089410f802c807b00f4963402d9ece3e9c82c93730229007e27c806d096a09cc0098637033a047c1338051005a50b400f8f2b0bc2333465485ef198900b617c8bb8803f3394668942d0bc2102a009c27304da597c0ce90a9002649d41c14013833a486c85491af00da09cc136965f0272002c13380510b7a021c306801f02fe004c5078d031972332c17c80c0802700b40098589011e01f45c0401393da32ac65f80fb014a004a03ec58b09c6023c4f98cd101f60184089866b24f900b65ce8a11199e154465e401f84ce09cc0ce921b2cbe021c30690a904da16f48d7806d0272002c0288085005a007c03e80531976023c666407d84ce0144005965f027209b4036819d2152486c1398087235e183408f807d0109007e5cd82f9003d00b604a802d16f23a6c4c9402d8b12023c0168b7e812b1a4c2c5802d012a023c4f895c31645025604a89ea805b138c01640958d260aac8fc95c3163d02162de8095012e021458e89e9061e4b4a042c0850b1e028405281551991025e2718cff14162ce417c80fb295102565c38997172e2b5417c8dca810b138c2c78085141a00b617c802c810b03ec15592fd0109023e20d85e11fd901b6139826d033a099c25a806d2c4e42a490d85bd02ba14dc3068ffc810f44546c99095120901b60ce93bd010e09b41398a3d0c2e12d451a965f027206741338051146e17840e68a39235e42a490d8a15061e01b2043c4b52cbe04e40058975090609cc561826d1486099c0288a9700c21634b138aa50d5a106c2f087a9073d02163a98b3a80a700f467f858f196d00f62c58572803f26645bb870916f9004e17c80fc801f0be4061400b84da04b400783210026003c04a80532cbe002c04b8a408017065c047809507a2003c139809500a6597c005929b032e125c60d8085003e021c01e401f84ce040c306801e807b09cc007800b04ce014495c8b6316ba2fa4274803c80a7023c04a819700a60f24001800f02922e42029c095001e290402980979476021c5184053801a02540078a431482216409c808f04e6065c1338051096a51040298a350c1a2f1c51b8a15061e3f7a047d64b06220c1c04a8273001e099c0288a31012e023c0018b8d1722186c3314097801a099c0cb800f04e6109c24b8c1b00164a6c84980970c1a0c64278809d170a037a04bd29b0016065c24b8c1b012d027600684f1020e065c24b8c1b04e6099c849809702e2515c6a84097866e007a04ac273220e065c882847723920d7a047ca4300062e4a042cb91024e2d8203ec2f9235901d62ee943680db096451f401f801a09b40cb8267060601d40708145003e125c0808ee10042424c049808525f1007e0cb80e1028a01b407c826d001e04e4086811b029a128c13c801f26c22d4203ac19704ce01441368303021d006e29695ae801f099c00d800f057a065c251814503aa4c4c03a8273011d01d6a9d90da80df1174235814c804b00947b282171f490096112821f1e81) (ReplayFast.packedGroup 6 0x297a006c019007a402c52f800d0fde296c0978a64829b04f401b8a17061a006401e844b0fb6402c0a68a5f14ce1fbc53294030952129c3e489c2829b564c853844f255901f601b813d142e01f453085b70aa609c4517413d806e530452a4087a64248bc330862d010d048e03e8a6082371364b0c407782b6048c03b40ff83be142a07cc33d0355030e329820a813b0bd41d2408d8d5e005203ec08d00fa534c246407d8daa592c0468e430e3205e401b812d00fa05344b3407d811a1b5424d8e43247e12ec03e93d70c5203e438c817924f600dc096863d023e006452d8a5502363c5c9f4811d145e09fc141827d054a030c2ad8251013a1fe203ec7191c8605e4a69964b025a04f403e80ff0daa00dc0658a99029b046c0b040cb818a188406540ff806e0c9c5518973155a05cc06280fe80fb04f438c8e4302f2126ca698037023e16b42ad82a302c2299c19386d505ea3f0c19782e1034601f209ece430745023638c8037025a047c0a6927b02ba0e8c28c8193097e146c23295ed02b6060409e81672b02036c046816f85ea0582046c08d1f9e0e4c6f8413daad24c5c99b836d0a4e04f20b3c1931e31057601b921d142d05362b794ed006e0404a3440ff81fe4d1a08ec4bd270d034624e818f023a493c18380d0825b0574096827102990576b13815d006e51044af415d89da14640ae816f29ce1924a20897f13c627844ef86d512c6054c27482f9030a4a4c0b388370cd61d6c8908297045d0616a20897f02de4cea0aed44129aa05740b784ed29ce25fc4f189df01721a4c4b1926302a60a3a0b9ca95006e31d2010c05d004105be276927702de460c0b9927b29ce408c24e816f045e13b40b0851924ee19240c291eb1899061617c89dd0cd6372c1964173a4f6539c811849d02de08bc27681610a3249dc35a86490ad62a0c64489df162a13a417c80fb018a0c220b7c271204612749de84ed236200dc19394e70c92047c0b7856b147e06940b082f501ca37c20b7d27b09da46c401b864902e625cc4b5895d12ca19ac27082a70b1e4a1c1a8816f038905ce0b082a902df00dc19394e70c92047c8f582c902e629ca0a6d4e70c92047c0b0814d12be299c517816f2c4e0b2c52b817385ea3eda0a6d62729ce192493d8689021200dc15d94e3029905b61c883971bbe085c6e9416b9be237f43798dfa829b0b2c6da8ea90486295a0a2c0fb0ce503e60b080f90372079423080dd0a3503e607c803714ce46bc07c81610372101c813840508c211cc0a286b502f2184c36a82f51dad051635a8179006e0c9c08f85d915922a5c17a8145158e539c93d8aa5132a2ad42f186ad0ca63f120a2c037064e1ad4198878f2d0225d46b482711485028e154803714ce0bf405184b2820306644af40f9a40e03e423081e711e50346b38888b2b6101ae23a931b01a201aa07cc409080e11849c040bf9a0e3424269405988ba0162048cefb1c3a088c764408b828a0082008c0111dd9020e31e841d082e01540414085812200dc0424083aa06105c63c407d8f161e34829913f224244cc802406b8202008201ec11f007a01ac08f803d05fe0bc453080bf023e55f401ec07d02e600f4039d22d180100f604182f10462031c116815309ba05cc03e807317fa00f45ff91db0fba1d6c0b680a1029a022c9598c008117476c3ed87b5090e2f74ab595730c262fd49e380c517e64a740e2845706a20ff41ff842508260ecc5fb88fb17e100f6045818502e601f40398bfd0462031c116815309ba0bc43eb87dd0eb605b46b680a117e617e41f595cd0d1e17e40dc803c811705cc03e8bdd02e601f404191eb1801020e03e81730462031c116807317fa168c00a407382e601f40418c010462031c11680190116005403982bf047901ce03e808b002a05cc0418c010462031c116823d02e601f408f8231018e01cc0cf8bdd00d32fdcadc83b92ae22fc40348bf2811705cc03e8083180208c4063822d011616745fb408b82e601f40418c010462031c116815309ba0bc4045946106c648dc5ff408b82e601f40418c010462031c187822c80e701cc041c07d02e648b2039c231018e08b40a984dd00fa05cc00c811f05e208fc041808b057e4624a1c801501f201140b5875b0fba2f7489888fd0a1e1a844d78bf12b46043403940838462031c116807d02e6020a045c17300fa2fdc11880c7045a054c03e817305e2402c8778bdd0fba022c4d7423f82e601f46008231018e08b411ed2b317fd08c6118807d847a0c54883807d045a049c10d82ff05e229545f68beb0006476c3ee875b28ce0dec5f080f909e20c6c976423d80fa08b409382ff14aa2fb45f784dd02a61b54a1e901e847757341f7423194ae05ce11d8173046108ee116803705e20a642dc8a688473402c52f4231845a031c52a94c1045b08b41d18aea845b047c579812715d108ae2a2857103c21642110c037018e2fe2018c4db0a124d044b29593280654bc300803112e102160428aa7082a2a3a042c41f082e2a2a029c64f28261442006c4f10bea0edc9eb86290a020214029800d2b55075e23581d6842b085484a401b842a006a028c2150a3d00c601880508437099c0284213842a56d2105c215041502a610a80a883db08540f641f7842a07da053c215014d066e10a819a841b0854163413b842a04ea103c2152771)) (q (ReplayFast.packedGroup 6 0x1660c6811708d2117407a4053822e1d8c02c85db006a109c091906d140a350c6888d9f025227f44fc89e5002a16241c98052806b00d405280bf1c5201a2094cfff1b0d01a6213812320da122201acd5501c602940c68069017e02940c68565022e109c091906d085611a422e8d7f006a1a2c07ac1d10d9d00d601a821d1a4a04dc68a40bf814a06cc0c640a5884e10b49a7803d0256109c091906d014a060c05f81bb006a149c10f86bb1afd02960958427024641b401e84b901ea132405287130cbd03d625c84c707de132438a812904360014006801501ea2fca09bc4311a5d04ae0528117084e048c836842b085a11a42358f831a7e197c1408d9d026e07ac8f640bf83ba060a052cda7099613240529067015b00f417640a5884e10b49a78139099613240529621025615a488e82ec814b131c25c8427024641b409c83ef09961324052817f03120bb2052c117007a0164234846b053a132c26484c7097204f405280ad0452345409880be814b109c091906d12c2271c25580a51a4904f668d82291b0504e60d484cb099200fc09c803d05da419c04980d7004104e68ca8182822f045c0fc820d0305045e01e81f903b2109c2168117269e04e208bc4c9097215a408b4139898e12e4213812320da07e40ec83ef09961324215842d025604a4140817f1e3904ae25c84cb084e048c83684c9098e0fbc094812a8247048c83d846708ba07f40fd83ae825f119c22e9544825b00dc551412b82fe0bb2094c4c909721c54094812b006a34fc09682291a5d04ae2138c1315660fe42f182f51b2104a626484b90e2a109c094812d027204ac609412d806a34fc1148d1508623492095c427006e029464982f91a3904a66a08d2f02ca3652091c46708ba0ea4233845d03fe0e9a08bc7132ba504466bf821d1a6103c609c89db006e25aa008c00d135d002e005834101e2004410d827304da055c00f8e5481e3002c0ce80f0820734c405341019ae235cc26940f18b9a002c008821b020615942ac85610ac6044408080f105fe26a41398343288e039402b84ad0cba0d1c1d5822302b23d8a088c5cd0206002c1a1803a8207086c13995f6820303c413989a900160bfc2b185610ab2159410d8057288e09b407281f707560d1c8bb815909e604fc13c40f1843609cc0ab400b8436002c00281568017086c07885cd000a57dc2b08563020213cc09c800b06910406078800504361734afb856122ed03c6002821b0206055c0088e5504da007a008d393046e00f407180f104e6086c0f181ef06720d0c1368237039e004207ecdd5042e378a078c147068903be1ca8db100565a4206cc42d01e21e0a011c0231d3903460dc80690475032e7658e1f04463bf2010c46b08ce10b4010404b8096032c10f82251e7d032e7d082171ec102c60db80b0813b027416940b982223e22058ce031c02085c702405782ae172caef85612bed00960128056814701840b5409f89de117c903409d822e39341118f4a80fb087c7354073801a295a033c1db00cd01c601e82e4801305c40bd800905ed01ae01e805a80d304ec0038234806300f4018402f82323c12002c00d04e601cc139800d000a2fe40178bff00d22bac92691af1c8659ec5fb8bf517fa188406881a1037d01a60068273005e2ffc36a800517f204b45f984fb14ae0c3c0a9806b135e044c034901717ee1a4c27592a917f901ae139800d10220f52034c15302c64eea017c00d04e6295c0028bf9025a2fcc27388f3243a00bc0528aeb24f626bc187814517ed0016006827314ae00f400c80c715d64a9c959830f02a626bc5ff806917ee1fbc5fe86930fae04ac5ee87db17ea03bc002939f0182184c2d74069801a09cc52b80c715d60c3c33384af25662ffc37192a7135e054c01e842f20162f743ed87dd00d2414c9cf87890b2a2ff43b28e790c2602f45fa9029232e2fc41e9840717e6106425d892080633c1479782251da1003601b958d006e04f450b8a69001a0054035803114b2107c30b8bda806301ac01b807d0fb608e401b800d002a01ac09e807d0fb6046c52d8071142e29a42db830d0032568c95c803114cd01f609e800d002a00dc5348a170896563cb3c80bd234e2972038c13d00d6003400a8037142e29a4186801914ca121c8d094fb14ce28bc0388a590c2e521c76f87db14be4fec0588a5a80e300dc534806b001a00547778a6480d700dc09e8a1714d20c34530806b14ce01f453280710146040203ec03714aa01f4534806b14ce1b54530813d142e0c3404e809f0196297204fc00d002a00dc534813d142e4a640a08a2e813b257c080868080fb00dc006801514d2185c01b8a5914d201ac53386d514c2003400a813d142e0c3438f883b101202744af944100fa296a04ec03714d201ac53386d5027a285c186871f107a43c441d880914c2003400a8019022657949a3809d02a202f403e8a5b0172036452e8415013d0366276849b205a21fc23a846702aa03f203ec5dd0836192a035c03714c2003400a8a69005e257ca69960f14c9003601b8a69024600dc534813d142e0034533816f0b71003601b8a69027a285c0a680c514ba02f42db83270a0e01f44af830d003200343ed87dd0fbe59e42ca916f0c260ccc8cb90290812101c1518a5b14b20ddc1c284bb077e0ef406c841914ca04a48bf807b00d6) (q (ReplayFast.packedGroup 6 0x1aa007c21b037209cc0cd800f0b9a08dc09d801f00de005c04d80f8805f086c066802e801f003c0098c33024e2faa01dc4f5004f009c02d81668057149c84b40278066029c02d8164803f00ec0a7400980d6086a001c21b232a009c001801f0056086c0048127022100ae10d9195004e57341378043011606cc029401f8436465401381d12b9a007a001c0030436465401381d12b9a00ac024821b00a207b408e402b843606cc01540438436465401381d12b9a0122001c21b232a009c0e895cd0006007e00f81db008601260fc81eb04de075410d808b0412087402980bb027a04e471e8e4f1c1a002c027813101dd000e10d9195004e0444001806c8057086c8ca802703a25734038810900a6419c024826f005501c610d833903f207b4038403d807a02c205cc03d0171032e01e80ca812300f40484067807a019a0a1c03d0285009601e8024809700f40254057807a015a08ec03d0239076e01e81f083b300f437c40bb807a02ea016c03d0059026601e8098839f00f417d41c9807a3f5a0e2c03d27ed06fe01e9506837b00f471941b7807a4fa20d5c03d1c75069601e8f34834700f46b041a1807a347a0cfc03d1a39067601e8f7a833300f43884197807a39420c9c03d1d05064601e8f8a831f00f47bc418d807a1c4a0c4c03d1f99061e01e8dee830b00f47e94183807a395a0c0c03d1fb505fe01e8f0082fb00f46af417b807a3d5a0bcc03d1e7505ce01e8f4e826700f40994171807a3a920b7c03d1af505ae01e8d8e82cf00f46cc4165807a365a0b1c03d05d5058601e8fc882bb00f4729415b807a385a0aac03d1bb1054601e8e7a829b00f4702414b807a3b8a0a3c03d1ee5051601e8f92828300f46de413f807a39ca09ac03d1f9d046601e8e8a822330d417c8a60821700f47824109807a04449f241039f460874732402f807a00ba00ec19f003903fe01e8efa806700f409a84f500660dbc72a4033826a00f40028e550066038c08c4001807a0002019c03d00660002066c0e3007a3952019c0e101ca00ca03ec22100e501be01e8e55097a17340e5405b807a395409d809b037213d43718101044634cc08140498116086c024906700f9012600f821b005607241a183fb009228f4a3d8a40809301241148e671b72078471e40499bf63ff40f08f868057086c037802b07ea08a40858dfa8057086c02d802b045206f4024408b843607540fe81eb03f2022c037805b005608a46fd8fe91ffa03347c3402b9cc239ac7338db91c7a153c1ca802b009e15c4b46405b843604241148e611cce36e471e804f00b603fa084cdfb009204c40cb8ebe8117086c0058565078a022c08480f0811700f405d8f9d1eea04e40458db0827b398410e8f9c82733ea410e8e66804f00f40134137807a37c2095c03d1f0104a61c983cd288657a2091c0371511047e01e8f631f9e085c7d14117807a0e3a088c05300fb3eb41148e4880a7087403e40499bf63fa47fe8e6b1f0e0124029410b83d23ff2077c3c501dd042627a80d080b301640c640f78ac203c2009c39d002503d600b81b90322057c26940f18b9a053a06ad31724ea41b2029c54900a503360158395009e1de4b4b40c98c6e3fda05fc0e3030d02962e0841d01e5028e0028014813b00f47ec4053872a15c4029859281171e642b881e128b100e601c82c480eb3d8c1118e6480df3ef41148e4e80d3088c69840619ede3ebc10c8e6c80b71df43e9877b0f360e546d885e10455014e1ca87f50e7e0902024d0030d663ff201fc11f0dd900d624d9023000a00d4a698ce6806b047c3768035000a126c93d90a9247e037425d84bd263e012495e803e8093126c91f84bd21c24c7c854819d2c9649ec8118019000a1a744ca806100a601240fc831f0581014e93d849b247e12f498f862f00a5012608f90a901c604cc24d923f097e12ec06e80e5033a592c93d8d2327ae101408484750092016c0b482c10506042407b808a80b7016c0a440618d3a49ec24d9023132a48fc25e931f2152038c072819d2c96001408f90b10d9e19848408f23237a052409991eb034e0274a0f81f5079e2ffc17c851d1efa3ab46f68f551f8a155c1c64053806a001401fc89901aa1a3201ac49b0a364aa425e931f22e6438419c8307125e43ec27584bb023e126c002863f2046339c10182a30d3a03940cc80dd01c6064c01a85a701924af409993172a6600fc029801500c2275c4bf817d13b101860308c130fe203ca030c06109162c3c30f84111d7101863f880cd1905014e50d8a791502258c53d8113076a031420892ea807f00fc01b8d79143e052c54c403f806e018201ac699006a00dc029803f00c335e44b34053806e35e4544403f806e00fc5208aa32b02159c030841b1be500fe01b816b00c235e451b4035806a29dc5428963014628ca01ac015006a03c44eb89e100ea275201ac03516d631bc0518c92806b1fc4079847f0aa22b3a011c06901c201a40718069007e045c213842d00de042c052811700de01a40c18053006a109c1388233004603c2052c06900a6109c091906d098e119c25c845d07ce1454a1081591a9901a6091842720da014c01a84c709720fbc6098123084e41b41294053831a00f40298d9700d209c49e8811080d3014c138824680a7014c25c845d247d01660fe816880a7063402c81b300a5) (ReplayFast.packedGroup 6 0x10c044841701dd003627f8501001900fe0d481ad006500360068097082e01ca01ec6ff00c5004e01591b1000a005401580830026037495e805700a5004e002803d004e005404192bd099e1334263837d0a0201fc94c80e7001203a400980ab075100f600280150106033c013801325320022015c4bb09ea13bc0158005002a020c00792bd0a260df406e80db0026009cb2d8008805b0014075801501064cf4007c031001e106c040402b80a2028427a802b026a01d4081856520ce511c0758e8c80570144050884f232a014400082291fe9009672f8db71cc60eac049401f805e00dc03c401b8fb6521c0514013802a010c05240079a4e088c0144001800e006c00085d7010d000600d8001015e00fc32a801301c6073a009c55900990006003808700360004016801e8003006c07180d7000207cc07680130036038c000823703e6035c00380250056064c12d818e8057027407180d701fe167c09f4025804a006a009c01b00260096071817e8027006c06b80e301210006009800080370094027802b02a2006c0bc803d049a069201ec025000e00ac02280870ab205f40d1804101a5006e02285cd004a00ac0be81a3000e0104043801b039900ae0038087005601140dc85cd0082001c0e69009038500ae020802b009604dc0278025007a086400381910aae24ac09481bc809f0114a23804b004a0374b11404b8096053406e815a809b07040198214809704dc0038197008a0104043815d072600c42ac80bd033e068401380d30b6606ac061825b030501160208137000e0094495809d008a021c427844507261e8c3a0804b009e019c026802b00c9013e85c80270356075402780648097027422287a30e820e4c113804b00ce42e401381a503aa0902025c54f005604a2022c197044e05ca020c02500d600b60038040804b001c012802d0083195c043403f800e021a016c007010e0164012402b83aa009a012c007010e0424012855f03fa0a2c095818104b6038408c4025800e06bc043401b8216029a003c005000e005400d804101c6000430880d5004a157443683db1095009604e81c9015e012c32280248037001c0358007013a00542ef85e1003602fc000926f041e41b200dd5cd000e006c01f80008037001c09980150152027442786410306089c0bd4007ab9a158c002802b2bee006c047800701160054016804506ca4624018845900121624092402d800a00ac00d810b01e64d5a015c01b011e001c2b18369031600ca00dc08f000e0014045856302ae084ca8f801b042a053c1ae83690b9200c40308ff3005a00ac04c91bd022206f406c80b924f6002a05cc0c1080d026601680b903d607e4000809903120e5c0c24099802a184406e91970132002401a808d811a00dc06640998b12043404c4061800e00140ab83690ac60854047808b00c200b60a1818702ee07f4016801480c3001c002815706ba00c41b483df0ac6547c109808f011603c48de806081e3062c05c402b8062065401580b9837a0e5c092408f800e158c002933906ba0f64078810b288e109c05384ff0a06029c1a3800b02d5001e002808b0ac6023c836837306da001c02283df07b204ec030c031037a00cc0a183970426072c10a81251e6e116403084fd0172045c08e8147043206aa08ec24f02e20e342aa81450d8a408c000411782f2093c0d24111834205bc10c81a2811f001404783df01e5043612d819c812b119c2158095075d023e002808e81170f8c108808b011e195c448408f82ae042c079408b86ea109c10883e30082158c236837f000a055c0d8810b011e081a041c083010210440458037154d02fe09680be821713bc00040f3a3620002076c155030e096c0a040e181ba042a065c04301e5024609f82550295021e1d581d90061004e85493070b79000e00a803101c2036c072814904020814065800301da02442c481b90016002420283470d3a1184043801281ab184406a4093872a00c2044c093006e288200ec967006e0222001c003003901f6001807c814b000c052405980060162008c00300210406001832c81f3000c6da40f7800610da079c00301e503be00185c08107000c041408180060202066c00308a102fe001851c8177000ca7140b5800631e2058c00317e5025e0018bf48127000c587408b80063212044c00313ad021600189e280f3000c5ff407380062fe2038c00317b901be00189ae80db000c57540698006300200bc5cd0112071c00380170b5d018e03583df0f060404034816480a712ec266818c8013000c004805280bb054c26e839902ea113c22b8bcf050d016e1be805b0d52043202dc49300f24b32029c00317f90146a4e8f2080931b8c0c640438006018a018c00d00062fc2017c00300e5009e0018168803f038c018401381ee16a4078400f800631ac20e841f0245002e00180850029002601b80728007004c00480030012086c00580930112149c0dd400b843602fc9c980098026086c136827300120c5437489a925da40948f58581038a118c23b84730d4e002c05a80e101ae058c02e84cf02be025ca1080df00823aac1d481590095002e139821b001604cc0b181b70b8e133c0e5400b84e6086c0d3948b1a45002610d800f0012002c01984f5046e009a004c273002a086c00480e3022e02bc426400f843600bc007803101c6)))) (q (q (ReplayFast.packedGroup 4 0xe015801300060344a13400380561b8c00980030002002c09d809b0dc606e40158029000e088c69480a6800706e409d809b08be1734a238027035a03940fd807f00f61454001850503ae01da006c001001a009410e8de0801b0584731821d1f3d002e0058013000a008ca9881b103c6003401880150836105400780210c7e433c00b4023805a004c0058005001a00c401580150046106c20a800f0ab2158c01094d3006646bc00480e5019500ce000803300760e4c7ae82171f3500ee07e8000806705b4000402d8026002c006803100561594011c0052bee172c0758015005a106c20a8021080e100c06e94928043015405a400b8016004e015804880171b8c006802b0026132c26284cf00164ef493d80e3265640240238020801700fc002800d0056008c05b81070015008e80495cd0075004e019803f002614048418c99076e10b401180df007a4022009c005001a00cc00594d3013e49ec1dd801303722e54056403380560662010c0a70065004e09d8032801b004c0068033000a009c03f81fd2b9a0eaa006c013000a0054013807f001a00fc01581b9022a0d84020845d08d611a4233812f012a47fc0f985cd01660082020c013005606e408a8361000a0054013807f001a00fc07a80a7021e02cc1f694c5214a038cb2d85bf0012) (ReplayFast.packedGroup 3 0x16c31a85ff001e468c01840278022007c0048037100a46ec0a480f8804b007c01b806909aa0042011c0f7002f01f48d7800d806e025c003c00500460054003800d018e005a011c007000a005420b861907e60322003c007006e01ca00bc0370201001e00b8013000a0fcc00a80070c6e10447fb4021806e01a200bc00f000a004c00a83f3006e033431b926f1fee10540184013a3d6002a007c0370161000617c8000801b105c30c80c500b9002e01b8070800f023400a4003800a001c001800b037d001e00381b503a200e400395cd0ec607449c980030016003401840078006002c08f4003800600ac37182370319)) (q (ReplayFast.packedGroup 2 0x1a2001c013001a00dc04292b3003e000c05194870fb6046c0e9801c8003002c8f5803700d2008c0008005002a00dca6980090d26196cae1806e8003001c01b80972c96008c0058005002a009401a8037003e003c05d84e90022044c40280fb24fa017c0008026801f007c0028015006a00243748019020a) (q (ReplayFast.packedGroup 1 0xc004801b0fad000e003800b0006048400686a1000a0054336948700621f6ca86900b02360c5a003c0130041000e000803700e6004c01b8003254e) (ReplayFast.packedGroup 0 0xbc01b801700da000401b8073000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32762 : (runProg 6 (evenMask 217) (s32762,get4 s32762 0) p32762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h64 h72 h78 h87 h88 h90 h93 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R (R Z7848 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u88 Z1032 88),Z5046,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2034,(R (R Z5616 u26 26) u90 90),Z2034,Z2034⟩,⟨Z2778,Z6886,Z2778,Z2778⟩⟩,⟨⟨Z187,(R (R Z4203 u26 26) u90 90),Z187,Z187⟩,⟨(R Z1304 u90 90),(R Z5153 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2245 43),Z5767,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2986,Z7128,Z2986,Z2986⟩⟩,⟨⟨Z489,(R Z4507 u27 27),Z489,Z489⟩,⟨(R u93 Z1554 93),(R Z5250 u27 27),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5870,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3191,(R Z7367 u16 16),Z3191,Z3191⟩⟩,⟨⟨Z772,Z4928,Z772,Z772⟩,⟨(R u107 Z1819 107),Z5396,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3536,(R (R Z7538 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R Z5066 u78 78),Z1105,Z1105⟩,⟨(R Z2072 u8 8),(R (R Z5633 u26 26) u90 90),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u23 Z2807 23),(R Z6928 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z247,Z4274,Z247,Z247⟩,⟨Z1412,(R Z5169 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2277 107),Z5788,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3035 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4596,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1614 93),Z5284,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2498 49),Z6070,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3236 u64 64),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4957,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R (R (R Z5431 u26 26) u27 27) u90 90),Z1866,Z1866⟩,⟨Z2664,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2664,Z2664⟩,⟨Z3639,(R Z7619 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4052 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1137 88),(R Z5086 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2203,(R (R Z5651 u26 26) u90 90),Z2203,Z2203⟩,⟨Z2843,Z6963,Z2843,Z2843⟩⟩,⟨⟨Z315,(R (R Z4440 u26 26) u90 90),Z315,Z315⟩,⟨(R Z1460 u90 90),(R Z5188 u78 78),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2319 109),Z5818,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3078 u64 64),(R Z7293 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z603,Z4688,Z603,Z603⟩,⟨(R u88 Z1665 88),Z5312,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2521 113),Z6226,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,Z7418,Z3359,Z3359⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4990 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1936 109),Z5473,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2682 49),(R Z6764 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3696,Z7771,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4142 u27 27) u78 78),Z161,Z161⟩,⟨(R u88 Z1238 88),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u107 Z2228 107),(R Z5696 u27 27),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4461 u26 26) u90 90),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1507 93),Z5216,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2335 45),Z5849,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3139 109),(R Z7322 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4909 u27 27) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1770,(R Z5361 u27 27),Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z6316,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,(R Z7475 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z999,Z5019,Z999,Z999⟩,⟨Z1987,(R (R (R Z5590 u26 26) u27 27) u90 90),Z1987,Z1987⟩,⟨Z2750,(R Z6812 u104 104),Z2750,Z2750⟩,⟨Z3761,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1042,Z5050,Z1042,Z1042⟩,⟨(R Z2047 u104 104),(R (R Z5621 u26 26) u90 90),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2782,(R Z6901 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z200 1),(R Z4207 u27 27),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1390,(R Z5157 u78 78),Z1390,Z1390⟩,⟨(R u43 Z2249 43),Z5771,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2995 u90 90),Z7143,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4511 u27 27),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u23 Z1580 23),(R Z5257 u27 27),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2456 u64 64),Z5956,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3203,(R Z7372 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z776,Z4932,Z776,Z776⟩,⟨Z1833,Z5406,Z1833,Z1833⟩,⟨Z2645,(R (R Z6568 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3613,(R (R Z7596 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1115,(R Z5070 u78 78),Z1115,Z1115⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5639 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2819,Z6933,Z2819,Z2819⟩⟩,⟨⟨(R Z269 u8 8),Z4312,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1432,(R Z5174 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2301 45),Z5794,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),Z7255,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4616,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1626,Z5298,Z1626,Z1626⟩,⟨(R u113 Z2508 113),(R Z6080 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3261 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4964,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1885 u104 104),(R (R Z5436 u26 26) u90 90),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2669,(R (R Z6700 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3654,(R (R Z7626 u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,⟨Z1146,(R Z5094 u78 78),Z1146,Z1146⟩,⟨(R u43 Z2210 43),(R Z5666 u27 27),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6970 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4448 u26 26) u90 90),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1464,(R Z5192 u78 78),Z1464,Z1464⟩,⟨(R u109 Z2323 109),Z5833,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3100 u128 128),(R (R Z7301 u16 16) u104 104),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z614,Z4704,Z614,Z614⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5343 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6240 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,Z7444,Z3378,Z3378⟩⟩,⟨⟨Z982,(R Z4995 u27 27),Z982,Z982⟩,⟨Z1950,Z5481,Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R (R Z6773 u16 16) u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3712,(R Z7782 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4156 u78 78),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1242 88),(R (R (R Z5126 u26 26) u78 78) u90 90),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u107 Z2233 107),(R Z5707 u27 27),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2952,Z7031,Z2952,Z2952⟩⟩,⟨⟨Z406,(R (R Z4465 u26 26) u90 90),Z406,Z406⟩,⟨(R u93 Z1515 93),(R (R (R Z5235 u26 26) u27 27) u90 90),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2339 45),Z5854,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7328 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4914 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1775,Z5375,Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z6332,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,(R (R Z7482 u64 64) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z1009,Z5025,Z1009,Z1009⟩,⟨(R Z1991 u104 104),(R (R (R Z5594 u26 26) u27 27) u90 90),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2762,(R Z6850 u104 104),Z2762,Z2762⟩,⟨Z3765,(R (R Z7829 u64 64) u128 128),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1088 93),Z5055,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2052,(R (R Z5625 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2786,(R Z6918 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z225 65),Z4220,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1395,(R Z5161 u78 78),Z1395,Z1395⟩,⟨(R u107 Z2269 107),Z5776,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,(R Z7173 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z512,Z4562,Z512,Z512⟩,⟨(R u93 Z1599 93),Z5271,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6026 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u72 Z811 72),(R (R Z4939 u26 26) u90 90),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1849,Z5410,Z1849,Z1849⟩,⟨Z2651,Z6586,Z2651,Z2651⟩,⟨Z3617,Z7601,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),(R (R Z5076 u27 27) u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2175,(R (R Z5643 u26 26) u90 90),Z2175,Z2175⟩,⟨Z2834,Z6939,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z276 72),Z4356,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1446,(R Z5180 u78 78),Z1446,Z1446⟩,⟨(R u45 Z2310 45),Z5803,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3056,(R Z7266 u104 104),Z3056,Z3056⟩⟩,⟨⟨Z579,Z4636,Z579,Z579⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5302,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z883,(R (R Z4982 u26 26) u90 90),Z883,Z883⟩,⟨(R Z1889 u104 104),(R (R Z5440 u26 26) u90 90),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2673,(R Z6715 u16 16),Z2673,Z2673⟩,⟨Z3675,(R (R Z7632 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1162 23),(R Z5099 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u43 Z2218 43),(R Z5683 u27 27),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2867,Z7002,Z2867,Z2867⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4452 u26 26) u90 90),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1495 93),Z5202,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2327 109),Z5837,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3104 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨Z1731,(R (R Z5347 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z6284 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3432,(R Z7455 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z986,(R Z5000 u27 27),Z986,Z986⟩,⟨Z1962,Z5495,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6784,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3719,Z7787,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z175,(R Z4172 u78 78),Z175,Z175⟩,⟨(R u88 (R u72 Z1246 72) 88),(R (R Z5135 u27 27) u78 78),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u107 Z2237 107),Z5756,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2968 u26 26),(R Z7054 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4476 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,(R (R Z5241 u26 26) u90 90),Z1519,Z1519⟩,⟨(R u109 Z2360 109),Z5858,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3165,(R Z7357 u16 16),Z3165,Z3165⟩⟩,⟨⟨(R Z697 u16 16),(R Z4918 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1780,Z5380,Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,(R (R Z7488 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1021 88),Z5034,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1995 u104 104),(R (R Z5608 u26 26) u90 90),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2770,(R (R Z6855 u64 64) u128 128),Z2770,Z2770⟩,⟨Z3794,(R Z7837 u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R (R Z5061 u27 27) u78 78),Z1101,Z1101⟩,⟨Z2060,(R (R Z5629 u26 26) u90 90),Z2060,Z2060⟩,⟨(R u23 Z2797 23),(R Z6924 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z232 65),Z4246,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1408,(R Z5165 u78 78),Z1408,Z1408⟩,⟨(R u107 Z2273 107),Z5782,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3021 u27 27),(R Z7181 u16 16),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨(R u43 Z530 43),Z4580,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1605,Z5276,Z1605,Z1605⟩,⟨(R (R Z2485 u104 104) u128 128),Z6052,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3211,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u72 Z821 72),Z4949,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1858,Z5414,Z1858,Z1858⟩,⟨Z2659,(R (R Z6600 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3632,(R Z7612 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1132 88),(R Z5081 u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2196,(R (R Z5647 u26 26) u90 90),Z2196,Z2196⟩,⟨(R Z2838 u87 87),(R (R Z6945 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z4423 u26 26) u27 27) u90 90),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1456,(R Z5184 u78 78),Z1456,Z1456⟩,⟨(R u109 Z2314 109),Z5813,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),(R Z7279 u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4676,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u88 Z1656 88),Z5307,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2516 113),Z6152,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3351,(R (R Z7410 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4986 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1924 109),(R Z5446 u27 27),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,(R (R Z6730 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3684,(R (R Z7753 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4126 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1166 23),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2224 43),(R Z5691 u27 27),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7008 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z4457 u26 26) u90 90),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u93 Z1500 93),Z5207,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2331 45),Z5843,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3117 45),(R Z7316 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4732,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,(R (R Z5351 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6296,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3451,(R (R Z7460 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z992,Z5014,Z992,Z992⟩,⟨Z1975,Z5505,Z1975,Z1975⟩,⟨Z2731,Z6797,Z2731,Z2731⟩,⟨Z3756,(R (R Z7793 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4188 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5149 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2241 107),Z5761,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2975,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z459,(R Z4496 u27 27),Z459,Z459⟩,⟨Z1539,(R (R Z5245 u26 26) u90 90),Z1539,Z1539⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5862,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3181 u64 64),(R Z7363 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4922,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),Z5388,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,Z7532,Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1026 88),Z5042,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2018,(R (R Z5612 u26 26) u90 90),Z2018,Z2018⟩,⟨Z2774,(R (R Z6877 u64 64) u128 128),Z2774,Z2774⟩,⟨Z3810,(R (R (R Z7842 u64 64) u104 104) u128 128),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R (R Z7851 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u88 Z1033 88),Z5047,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z2043 u104 104),(R (R Z5617 u26 26) u90 90),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2779,Z6888,Z2779,Z2779⟩⟩,⟨⟨Z191,(R (R Z4204 u26 26) u90 90),Z191,Z191⟩,⟨Z1387,(R Z5154 u78 78),Z1387,Z1387⟩,⟨(R u43 Z2246 43),Z5768,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2989,Z7138,Z2989,Z2989⟩⟩,⟨⟨Z500,(R Z4508 u27 27),Z500,Z500⟩,⟨Z1560,(R Z5252 u27 27),Z1560,Z1560⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5871,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3193,(R Z7368 u16 16),Z3193,Z3193⟩⟩,⟨⟨Z773,Z4929,Z773,Z773⟩,⟨(R u107 Z1827 107),Z5399,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z6534,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3553,(R Z7552 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z1112,(R Z5067 u78 78),Z1112,Z1112⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5635 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,(R Z6929 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z256,Z4305,Z256,Z256⟩,⟨Z1413,(R Z5170 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2278 107),Z5789,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3037 107),(R (R Z7201 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4600,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1617,Z5290,Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z6072,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,(R Z7388 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4960,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,(R (R Z5433 u26 26) u90 90),Z1877,Z1877⟩,⟨Z2665,(R (R Z6688 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3641,(R (R (R Z7622 u64 64) u104 104) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4069 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,(R Z5087 u78 78),Z1138,Z1138⟩,⟨Z2204,(R (R Z5652 u26 26) u90 90),Z2204,Z2204⟩,⟨Z2846,(R Z6965 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4444 u26 26) u90 90),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1461 u90 90),(R Z5189 u78 78),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 Z2320 109),Z5819,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3087,(R Z7294 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨(R u88 Z1668 88),(R (R Z5314 u26 26) u90 90),(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨Z2522,(R (R Z6230 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3372,Z7419,Z3372,Z3372⟩⟩,⟨⟨(R Z960 u27 27),(R Z4992 u27 27),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1939,Z5474,Z1939,Z1939⟩,⟨(R u49 Z2687 49),(R Z6765 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3707,(R (R Z7775 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4144 u27 27) u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R (R Z5123 u26 26) u78 78) u90 90),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u107 Z2229 107),(R Z5697 u27 27),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,(R Z7022 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),(R (R Z4462 u26 26) u90 90),(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u93 Z1510 93),Z5217,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2336 45),Z5851,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7323 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z677,(R Z4911 u78 78),Z677,Z677⟩,⟨Z1771,(R Z5362 u27 27),Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z6320,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3458,(R (R (R Z7478 u64 64) u104 104) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z1003,Z5020,Z1003,Z1003⟩,⟨Z1988,(R (R (R Z5591 u26 26) u27 27) u90 90),Z1988,Z1988⟩,⟨Z2754,Z6813,Z2754,Z2754⟩,⟨Z3762,(R (R Z7814 u64 64) u128 128),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1067 u29 29),Z5051,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2048,(R (R Z5622 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2783,Z6909,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z201 1),(R Z4208 u27 27),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1391,(R Z5158 u78 78),Z1391,Z1391⟩,⟨(R u43 Z2250 43),Z5773,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2996 u90 90),(R (R Z7144 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4512 u27 27),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u23 Z1581 23),Z5268,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R Z2457 u16 16),Z5960,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3204,(R Z7373 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u72 Z808 72),Z4933,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1837,Z5407,Z1837,Z1837⟩,⟨Z2646,Z6572,Z2646,Z2646⟩,⟨Z3614,Z7598,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1122 88),(R Z5071 u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5640 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2821,Z6936,Z2821,Z2821⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4318 u26 26) u90 90),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1433,(R Z5175 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2307 45),Z5795,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3045 107),(R Z7259 u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z559,Z4620,Z559,Z559⟩,⟨(R (R Z1646 u16 16) u24 24),Z5299,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2509 113),Z6088,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3262 u128 128),(R Z7392 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4965,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1886 u104 104),(R (R Z5437 u26 26) u90 90),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2670,(R (R Z6708 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3656,Z7627,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,⟨(R u23 Z1159 23),(R Z5096 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2212 43),(R Z5667 u27 27),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6992,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4449 u26 26) u90 90),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1465 u90 90),(R (R Z5195 u26 26) u90 90),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u109 Z2324 109),Z5834,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3101 u128 128),(R Z7302 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z615,Z4708,Z615,Z615⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5344 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6256 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,Z7449,Z3380,Z3380⟩⟩,⟨⟨(R Z983 u87 87),(R Z4996 u27 27),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1955,Z5483,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z6774 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3713,(R Z7783 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4160 u78 78),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5128 u27 27) u78 78),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u107 Z2234 107),Z5753,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2958,(R (R Z7033 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4467 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1516 93),(R (R Z5237 u26 26) u90 90),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2356 109),Z5855,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7330 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4915 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1777,Z5376,Z1777,Z1777⟩,⟨(R u113 Z2558 113),Z6334,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,Z7483,Z3464,Z3464⟩⟩,⟨⟨(R u88 Z1016 88),Z5027,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1992 u104 104),(R (R (R Z5595 u26 26) u27 27) u90 90),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2764,Z6851,Z2764,Z2764⟩,⟨Z3771,(R (R Z7832 u64 64) u128 128),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1091 u87 87),Z5056,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2054,(R (R Z5626 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2787,(R Z6919 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),Z4224,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1397,(R Z5162 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2270 107),Z5777,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),(R Z7175 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4568,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1601 93),Z5272,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6028 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R Z3208 u128 128),(R (R Z7377 u16 16) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u72 Z812 72),Z4943,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1850,Z5411,Z1850,Z1850⟩,⟨Z2652,Z6592,Z2652,Z2652⟩,⟨Z3618,Z7603,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,(R Z5078 u78 78),Z1127,Z1127⟩,⟨Z2176,(R (R Z5644 u26 26) u90 90),Z2176,Z2176⟩,⟨(R Z2835 u87 87),(R Z6940 u104 104),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u72 Z277 72),Z4358,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1447,(R Z5181 u78 78),Z1447,Z1447⟩,⟨(R u45 Z2311 45),Z5805,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,Z7269,Z3067,Z3067⟩⟩,⟨⟨(R Z586 u16 16),Z4640,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5303,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z906,(R (R Z4983 u26 26) u90 90),Z906,Z906⟩,⟨Z1890,(R (R Z5441 u26 26) u90 90),Z1890,Z1890⟩,⟨Z2674,Z6722,Z2674,Z2674⟩,⟨Z3677,(R (R Z7704 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1163 23),(R Z5101 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2221 43),(R Z5685 u27 27),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u88 Z2870 88),(R Z7003 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4453 u26 26) u90 90),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1497 93),Z5203,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z5839,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,(R Z7307 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z622 45),Z4724,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,(R (R Z5348 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3433,Z7456,Z3433,Z3433⟩⟩,⟨⟨(R Z988 u87 87),(R Z5001 u27 27),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1964,Z5498,Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z6786,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3733,Z7788,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z176,(R Z4176 u78 78),Z176,Z176⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z5136 u27 27) u78 78),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u107 Z2238 107),Z5757,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2970 u26 26),(R Z7059 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4480 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1533,(R (R Z5242 u26 26) u90 90),Z1533,Z1533⟩,⟨(R u109 Z2361 109),Z5859,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3176,(R Z7358 u16 16),Z3176,Z3176⟩⟩,⟨⟨Z724,(R Z4919 u78 78),Z724,Z724⟩,⟨Z1781,Z5381,Z1781,Z1781⟩,⟨(R u49 Z2586 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3491,Z7492,Z3491,Z3491⟩⟩,⟨⟨(R u88 Z1022 88),Z5035,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1996,(R (R Z5609 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2771,(R Z6863 u104 104),Z2771,Z2771⟩,⟨Z3795,(R Z7838 u104 104),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R Z5063 u78 78),Z1102,Z1102⟩,⟨Z2061,(R (R Z5630 u26 26) u90 90),Z2061,Z2061⟩,⟨(R u23 Z2802 23),(R Z6925 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z237 65),Z4248,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1409,(R Z5166 u78 78),Z1409,Z1409⟩,⟨(R u107 Z2274 107),Z5784,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3028 107),(R Z7183 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4584,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1608,Z5280,Z1608,Z1608⟩,⟨(R (R Z2486 u104 104) u128 128),Z6062,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨(R Z3232 u64 64),(R (R Z7383 u16 16) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z822,Z4951,Z822,Z822⟩,⟨Z1861,Z5415,Z1861,Z1861⟩,⟨Z2660,Z6616,Z2660,Z2660⟩,⟨Z3633,Z7613,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1133 88),(R Z5083 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2197,(R (R Z5648 u26 26) u90 90),Z2197,Z2197⟩,⟨(R Z2839 u87 87),Z6950,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4424 u26 26) u27 27) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1457,(R Z5185 u78 78),Z1457,Z1457⟩,⟨(R u109 Z2315 109),Z5814,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z7282 u64 64) u104 104) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4677,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u88 Z1659 88),Z5308,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2517 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3352,Z7414,Z3352,Z3352⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4987 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1925 109),(R Z5449 u27 27),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,(R Z6732 u16 16),Z2678,Z2678⟩,⟨Z3688,(R (R Z7762 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4132 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1167 23),(R (R (R Z5119 u26 26) u78 78) u90 90),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2225 43),(R Z5692 u27 27),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u49 Z2902 49),Z7012,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4458 u26 26) u90 90),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1501 93),(R (R Z5209 u26 26) u90 90),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2332 45),Z5846,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3119 45),(R Z7318 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4904 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,(R Z5353 u27 27),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6300,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3452,Z7464,Z3452,Z3452⟩⟩,⟨⟨Z993,Z5015,Z993,Z993⟩,⟨Z1976,Z5506,Z1976,Z1976⟩,⟨Z2734,(R (R Z6805 u64 64) u128 128),Z2734,Z2734⟩,⟨Z3758,(R (R Z7795 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4196,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5150 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2242,Z5763,Z2242,Z2242⟩,⟨Z2978,Z7073,Z2978,Z2978⟩⟩,⟨⟨Z472,(R Z4498 u27 27),Z472,Z472⟩,⟨(R (R Z1541 u26 26) u29 29),(R (R Z5246 u26 26) u90 90),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5864,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3182 u64 64),(R (R Z7364 u16 16) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4924 u26 26) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1807,Z5393,Z1807,Z1807⟩,⟨(R u113 Z2605 113),Z6416,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,Z7534,Z3500,Z3500⟩⟩,⟨⟨(R u88 Z1027 88),Z5043,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2020,(R (R Z5613 u26 26) u90 90),Z2020,Z2020⟩,⟨Z2775,(R (R Z6880 u64 64) u128 128),Z2775,Z2775⟩,⟨Z3813,Z7843,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R (R Z7852 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u88 Z1034 88),Z5048,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z2044 u104 104),(R (R Z5619 u26 26) u90 90),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2780,Z6892,Z2780,Z2780⟩⟩,⟨⟨Z194,(R Z4205 u27 27),Z194,Z194⟩,⟨Z1388,(R Z5155 u78 78),Z1388,Z1388⟩,⟨(R u43 Z2247 43),Z5769,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2993,Z7140,Z2993,Z2993⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4509 u27 27),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5253 u27 27),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5872,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3201,(R (R (R Z7369 u16 16) u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z774,Z4930,Z774,Z774⟩,⟨(R u107 Z1828 107),Z5402,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z6552,Z2626,Z2626⟩,⟨Z3557,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,(R Z5068 u78 78),Z1113,Z1113⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5636 u26 26) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2816,(R Z6930 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z267,Z4307,Z267,Z267⟩,⟨Z1430,(R Z5171 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2299 45),Z5791,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),Z7218,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4608,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1623 u87 87),Z5291,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2506 113),Z6074,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u128 128),(R Z7389 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4961,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,(R (R Z5434 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2666,Z6694,Z2666,Z2666⟩,⟨Z3651,Z7623,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4071 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,(R (R (R Z5089 u26 26) u78 78) u90 90),Z1139,Z1139⟩,⟨Z2205,(R Z5663 u27 27),Z2205,Z2205⟩,⟨Z2852,Z6967,Z2852,Z2852⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4445 u26 26) u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1462 u90 90),(R Z5190 u78 78),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u109 Z2321 109),Z5821,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3092,(R Z7297 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z612,Z4696,Z612,Z612⟩,⟨(R Z1674 u128 128),(R (R (R Z5340 u26 26) u27 27) u90 90),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2523 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3373,Z7420,Z3373,Z3373⟩⟩,⟨⟨Z970,(R Z4993 u27 27),Z970,Z970⟩,⟨Z1943,Z5475,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z6766 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,Z7778,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4150 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1240 88),(R (R (R Z5124 u26 26) u78 78) u90 90),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u107 Z2230 107),(R Z5700 u27 27),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z4463 u26 26) u90 90),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u93 Z1513 93),Z5219,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2337 45),Z5852,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3143 109),(R Z7325 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z688,(R Z4912 u78 78),Z688,Z688⟩,⟨Z1772,Z5373,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z6326 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z7479,Z3460,Z3460⟩⟩,⟨⟨Z1004,Z5023,Z1004,Z1004⟩,⟨Z1989,(R (R (R Z5592 u26 26) u27 27) u90 90),Z1989,Z1989⟩,⟨Z2757,(R (R Z6817 u64 64) u128 128),Z2757,Z2757⟩,⟨Z3763,(R Z7819 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z5052,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2050,(R (R Z5623 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2784,(R (R Z6916 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z206 1),Z4214,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1393,(R Z5159 u78 78),Z1393,Z1393⟩,⟨(R u43 Z2251 43),Z5774,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2997 u90 90),(R (R (R Z7162 u64 64) u104 104) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4556,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1582,Z5269,Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),Z5976,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3205 u128 128),(R Z7374 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z809,Z4935,Z809,Z809⟩,⟨Z1841,Z5408,Z1841,Z1841⟩,⟨Z2647,Z6574,Z2647,Z2647⟩,⟨Z3615,(R Z7599 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1123 88),(R Z5072 u78 78),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5641 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2827,Z6937,Z2827,Z2827⟩⟩,⟨⟨Z272,(R (R Z4320 u26 26) u90 90),Z272,Z272⟩,⟨Z1444,(R Z5176 u78 78),Z1444,Z1444⟩,⟨(R u45 Z2308 45),Z5797,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3047,Z7261,Z3047,Z3047⟩⟩,⟨⟨Z565,Z4624,Z565,Z565⟩,⟨(R (R Z1647 u24 24) u64 64),Z5300,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z6092,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,(R Z7393 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4979 u26 26) u27 27) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,(R (R Z5438 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2671,(R (R Z6710 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3671,(R (R Z7629 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1160 23),(R Z5097 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2213 43),(R Z5670 u27 27),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6997,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z4450 u26 26) u90 90),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u93 Z1493 93),(R Z5196 u27 27),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z5835,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3102,(R Z7303 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z616,Z4712,Z616,Z616⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5345 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6270 u16 16) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3403,(R (R Z7452 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨(R Z984 u87 87),(R Z4997 u27 27),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1956,Z5489,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6775 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3715,(R Z7784 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4166 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z5129 u27 27) u78 78),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u107 Z2235 107),Z5754,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2960,(R (R Z7035 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z429,(R (R Z4468 u26 26) u90 90),Z429,Z429⟩,⟨(R u93 Z1517 93),(R (R Z5238 u26 26) u90 90),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2357 109),Z5856,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4916 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1778,Z5377,Z1778,Z1778⟩,⟨Z2574,Z6336,Z2574,Z2574⟩,⟨Z3465,(R (R Z7485 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z1017,Z5028,Z1017,Z1017⟩,⟨(R Z1993 u104 104),(R (R (R Z5596 u26 26) u27 27) u90 90),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2768,Z6852,Z2768,Z2768⟩,⟨Z3773,(R Z7833 u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3855,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R Z5057 u78 78),Z1095,Z1095⟩,⟨Z2055,(R (R Z5627 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2795,(R Z6922 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z227 65),Z4232,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,(R Z5163 u78 78),Z1404,Z1404⟩,⟨(R u107 Z2271 107),Z5778,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3011 43),(R Z7178 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z521 43),Z4572,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1602 93),Z5274,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2483 u104 104),Z6034,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3209,(R Z7378 u16 16),Z3209,Z3209⟩⟩,⟨⟨Z813,Z4945,Z813,Z813⟩,⟨Z1853,Z5412,Z1853,Z1853⟩,⟨Z2653,Z6594,Z2653,Z2653⟩,⟨Z3619,(R (R Z7604 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R Z5079 u78 78),Z1128,Z1128⟩,⟨Z2177,(R (R Z5645 u26 26) u90 90),Z2177,Z2177⟩,⟨(R Z2836 u87 87),Z6942,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4421 u26 26) u27 27) u90 90),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1448,(R Z5182 u78 78),Z1448,Z1448⟩,⟨(R u45 Z2312 45),Z5807,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3068,(R (R Z7271 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨(R Z587 u16 16),Z4644,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5305,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6112,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,Z7402,Z3328,Z3328⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4984 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u45 Z1892 45),(R (R Z5442 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,Z6724,Z2675,Z2675⟩,⟨Z3680,Z7737,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1164 23),(R (R (R (R Z5115 u26 26) u27 27) u78 78) u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2222 43),(R Z5686 u27 27),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u88 Z2873 88),Z7005,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z4455 u26 26) u90 90),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u93 Z1498 93),Z5204,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z5840,Z2329,Z2329⟩,⟨(R u45 Z3108 45),(R Z7310 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z631 45),Z4726,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1748,(R (R Z5349 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u49 Z2531 49),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3434,Z7457,Z3434,Z3434⟩⟩,⟨⟨Z989,Z5012,Z989,Z989⟩,⟨Z1965,Z5502,Z1965,Z1965⟩,⟨(R u113 Z2725 113),Z6788,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3735,(R (R Z7790 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4180 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R Z5137 u27 27) u78 78),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u107 Z2239 107),Z5759,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2971 u26 26),(R Z7064 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4484 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1534,(R (R Z5243 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u109 Z2363 109),Z5860,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),(R Z7360 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4920 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,Z5382,Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z6364,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,(R (R Z7500 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1024,Z5038,Z1024,Z1024⟩,⟨Z2006,(R (R Z5610 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2772,(R Z6869 u104 104),Z2772,Z2772⟩,⟨Z3799,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5064 u78 78),Z1103,Z1103⟩,⟨Z2063,(R (R Z5631 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2804,(R (R Z6926 u16 16) u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z239 65),Z4252,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1410,(R Z5167 u78 78),Z1410,Z1410⟩,⟨(R u107 Z2275 107),Z5786,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3031 107),(R Z7184 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4588,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1610 93),Z5281,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2490 49),Z6066,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),(R (R Z7384 u16 16) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z4953 u26 26) u90 90),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1862,Z5416,Z1862,Z1862⟩,⟨Z2662,Z6638,Z2662,Z2662⟩,⟨Z3635,(R (R Z7617 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1134 88),(R Z5084 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2201,(R (R Z5649 u26 26) u90 90),Z2201,Z2201⟩,⟨Z2840,(R (R Z6958 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z300,(R (R Z4430 u26 26) u90 90),Z300,Z300⟩,⟨Z1458,(R Z5186 u78 78),Z1458,Z1458⟩,⟨(R u109 Z2316 109),Z5815,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3076,(R (R Z7286 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z594,Z4679,Z594,Z594⟩,⟨(R u88 Z1662 88),Z5309,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2518 113),Z6198,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3353,Z7415,Z3353,Z3353⟩⟩,⟨⟨Z932,(R (R Z4988 u26 26) u90 90),Z932,Z932⟩,⟨(R u109 Z1930 109),(R Z5450 u27 27),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,Z6739,Z2679,Z2679⟩,⟨Z3690,(R (R Z7765 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4138 u26 26) u78 78) u90 90),Z139,Z139⟩,⟨(R u23 Z1168 23),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u107 Z2226 107),(R Z5693 u27 27),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),Z7013,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),(R (R Z4459 u26 26) u90 90),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u93 Z1503 93),(R Z5210 u27 27),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2333 45),Z5847,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3134 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4905 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1768,(R Z5354 u27 27),Z1768,Z1768⟩,⟨(R u113 Z2551 113),Z6312,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3454,Z7469,Z3454,Z3454⟩⟩,⟨⟨Z997,Z5017,Z997,Z997⟩,⟨Z1979,(R (R (R Z5588 u26 26) u27 27) u90 90),Z1979,Z1979⟩,⟨Z2748,Z6809,Z2748,Z2748⟩,⟨Z3759,(R (R Z7796 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4201 u26 26) u90 90),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1292 93),(R Z5151 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2243 43),Z5764,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2983,Z7078,Z2983,Z2983⟩⟩,⟨⟨Z477,(R Z4500 u27 27),Z477,Z477⟩,⟨(R u93 Z1547 93),(R Z5248 u27 27),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5868,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3184 u64 64),(R Z7365 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z750,(R Z4925 u27 27),Z750,Z750⟩,⟨(R u107 Z1815 107),Z5394,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z6436,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3506,Z7535,Z3506,Z3506⟩⟩,⟨⟨(R u88 Z1028 88),Z5044,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2021,(R (R Z5614 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2776,(R (R Z6883 u64 64) u128 128),Z2776,Z2776⟩,⟨Z3816,(R (R Z7845 u64 64) u128 128),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1039,Z5049,Z1039,Z1039⟩,⟨(R Z2046 u104 104),(R (R Z5620 u26 26) u90 90),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2781,Z6897,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),(R Z4206 u27 27),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1389,(R Z5156 u78 78),Z1389,Z1389⟩,⟨(R u43 Z2248 43),Z5770,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2994 u90 90),Z7141,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4510 u27 27),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1572,(R Z5256 u27 27),Z1572,Z1572⟩,⟨Z2435,Z5954,Z2435,Z2435⟩,⟨Z3202,(R (R Z7371 u16 16) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z775,Z4931,Z775,Z775⟩,⟨(R u107 Z1830 107),Z5404,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R (R Z6566 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3599,(R (R Z7563 u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z5069 u78 78),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5638 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2818,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z268 u8 8),Z4308,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1431,(R Z5173 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z5792,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R (R Z7226 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4612,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1625,Z5296,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R Z6078 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3260 u128 128),(R Z7390 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4963,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1884 u104 104),(R (R Z5435 u26 26) u90 90),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2668,(R (R Z6698 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3653,Z7624,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4076 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,(R Z5093 u78 78),Z1140,Z1140⟩,⟨Z2206,(R Z5664 u27 27),Z2206,Z2206⟩,⟨(R Z2861 u64 64),Z6968,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4446 u26 26) u90 90),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1463 u90 90),(R Z5191 u78 78),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u109 Z2322 109),Z5828,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3099 u128 128),(R Z7298 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z613,Z4700,Z613,Z613⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5342 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6236 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R (R Z7422 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z971,(R Z4994 u27 27),Z971,Z971⟩,⟨Z1946,Z5476,Z1946,Z1946⟩,⟨(R u113 Z2708 113),(R Z6769 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3710,(R (R Z7781 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z165,(R Z4152 u78 78),Z165,Z165⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R (R Z5125 u26 26) u78 78) u90 90),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u107 Z2232 107),(R Z5701 u27 27),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2949,(R (R Z7030 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R (R Z4464 u26 26) u90 90),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u93 Z1514 93),Z5221,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2338 45),Z5853,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3145 109),(R Z7327 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4913 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1774,Z5374,Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R Z6328 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z7480,Z3462,Z3462⟩⟩,⟨⟨Z1005,Z5024,Z1005,Z1005⟩,⟨(R Z1990 u104 104),(R (R (R Z5593 u26 26) u27 27) u90 90),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2759,(R (R Z6847 u64 64) u128 128),Z2759,Z2759⟩,⟨Z3764,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5053,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2051,(R (R Z5624 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2785,(R Z6917 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),Z4216,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1394,(R Z5160 u78 78),Z1394,Z1394⟩,⟨(R u43 Z2252 43),Z5775,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2998 u90 90),(R (R Z7171 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4560,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u23 Z1592 23),Z5270,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5994,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3206 u128 128),(R Z7375 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z810,Z4936,Z810,Z810⟩,⟨Z1847,Z5409,Z1847,Z1847⟩,⟨Z2648,(R Z6580 u104 104),Z2648,Z2648⟩,⟨Z3616,Z7600,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1124 88),(R (R (R Z5075 u26 26) u78 78) u90 90),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2155,(R (R Z5642 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2830,Z6938,Z2830,Z2830⟩⟩,⟨⟨(R Z273 u8 8),Z4340,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1445,(R Z5177 u78 78),Z1445,Z1445⟩,⟨(R u45 Z2309 45),Z5798,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,(R (R Z7264 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z573,Z4628,Z573,Z573⟩,⟨(R (R Z1648 u16 16) u64 64),Z5301,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6094,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4981 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1888 u104 104),(R (R Z5439 u26 26) u90 90),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2672,(R (R Z6712 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3672,(R (R Z7631 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1161 23),(R Z5098 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2214 43),(R Z5679 u27 27),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7000 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4451 u26 26) u90 90),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u93 Z1494 93),Z5198,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z5836,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3103 u128 128),(R Z7305 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z617,Z4716,Z617,Z617⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5346 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6276 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3412,Z7454,Z3412,Z3412⟩⟩,⟨⟨(R Z985 u87 87),(R Z4999 u27 27),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1959,Z5494,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3716,(R (R (R Z7786 u64 64) u104 104) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4168 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u88 Z1245 88),(R (R Z5131 u27 27) u78 78),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u107 Z2236 107),Z5755,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2963,(R (R Z7036 u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z434 65),(R Z4474 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1518 93),(R (R Z5239 u26 26) u90 90),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2358 109),Z5857,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R Z7348 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z696,(R Z4917 u78 78),Z696,Z696⟩,⟨Z1779,Z5378,Z1779,Z1779⟩,⟨(R u49 Z2576 49),Z6340,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R (R Z7487 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u88 Z1020 88),Z5032,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1994,(R (R (R Z5597 u26 26) u27 27) u90 90),Z1994,Z1994⟩,⟨Z2769,Z6853,Z2769,Z2769⟩,⟨Z3793,(R (R (R Z7836 u64 64) u104 104) u128 128),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1100,Z1100⟩,⟨Z2057,(R (R Z5628 u26 26) u90 90),Z2057,Z2057⟩,⟨(R u23 Z2796 23),(R Z6923 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z231 65),Z4240,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1407,(R Z5164 u78 78),Z1407,Z1407⟩,⟨(R u107 Z2272 107),Z5779,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3016 43),(R Z7179 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z525 43),Z4576,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1604,Z5275,Z1604,Z1604⟩,⟨(R Z2484 u128 128),Z6044,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3210 u128 128),(R Z7379 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u72 Z820 72),Z4948,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1856,Z5413,Z1856,Z1856⟩,⟨Z2654,(R (R Z6598 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3620,Z7608,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,(R Z5080 u78 78),Z1131,Z1131⟩,⟨Z2178,(R (R Z5646 u26 26) u90 90),Z2178,Z2178⟩,⟨(R Z2837 u87 87),Z6943,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z286 72),(R (R (R Z4422 u26 26) u27 27) u90 90),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1449,(R Z5183 u78 78),Z1449,Z1449⟩,⟨(R u109 Z2313 109),Z5812,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3073 u64 64),(R Z7278 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4648,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u88 Z1653 88),Z5306,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2515 113),Z6132,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R Z7405 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4985 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u109 Z1918 109),(R Z5445 u27 27),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2676,(R Z6725 u104 104),Z2676,Z2676⟩,⟨Z3682,(R (R Z7740 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4124 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1165 23),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2223 43),(R Z5687 u27 27),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u88 Z2879 88),Z7006,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4456 u26 26) u90 90),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1499 93),Z5206,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z5842,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3113 45),(R Z7315 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z633 45),Z4728,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1754,(R (R Z5350 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3439,Z7458,Z3439,Z3439⟩⟩,⟨⟨Z991,Z5013,Z991,Z991⟩,⟨Z1967,Z5503,Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3737,Z7791,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4184 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5148 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2240 107),Z5760,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,(R Z7065 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z455,(R Z4492 u27 27),Z455,Z455⟩,⟨Z1535,(R (R Z5244 u26 26) u90 90),Z1535,Z1535⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5861,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3180 u64 64),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4921,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z5387,Z1784,Z1784⟩,⟨(R u113 Z2603 113),Z6384,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,(R (R Z7530 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨Z1025,Z5040,Z1025,Z1025⟩,⟨Z2017,(R (R Z5611 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2773,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2773,Z2773⟩,⟨Z3800,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,(R Z5065 u78 78),Z1104,Z1104⟩,⟨Z2066,(R (R Z5632 u26 26) u90 90),Z2066,Z2066⟩,⟨(R u23 Z2805 23),(R Z6927 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z244,(R (R Z4264 u26 26) u90 90),Z244,Z244⟩,⟨Z1411,(R Z5168 u78 78),Z1411,Z1411⟩,⟨(R u107 Z2276 107),Z5787,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3033 107),(R Z7186 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4592,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1611 93),Z5283,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u49 Z2496 49),Z6068,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3235 u64 64),(R (R Z7385 u16 16) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4954 u27 27),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1863,Z5417,Z1863,Z1863⟩,⟨Z2663,(R (R Z6650 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3637,(R Z7618 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1136 88),(R Z5085 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2202,(R (R Z5650 u26 26) u90 90),Z2202,Z2202⟩,⟨Z2841,Z6962,Z2841,Z2841⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4432 u26 26) u90 90),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1459,(R Z5187 u78 78),Z1459,Z1459⟩,⟨(R u109 Z2317 109),Z5816,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3077 u64 64),(R (R Z7289 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z602,Z4684,Z602,Z602⟩,⟨Z1663,Z5311,Z1663,Z1663⟩,⟨(R u113 Z2519 113),Z6218,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3357,(R Z7417 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4989 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1931 109),(R Z5453 u27 27),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,Z6756,Z2680,Z2680⟩,⟨Z3691,(R (R Z7768 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4140 u26 26) u78 78) u90 90),Z141,Z141⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R (R Z5121 u26 26) u78 78) u90 90),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u107 Z2227 107),(R Z5695 u27 27),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R Z7016 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4460 u26 26) u90 90),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u93 Z1506 93),Z5213,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2334 45),Z5848,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3137 109),(R Z7321 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4908 u26 26) u78 78) u90 90),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1769,(R Z5358 u27 27),Z1769,Z1769⟩,⟨(R u113 Z2552 113),Z6314,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3455,(R Z7474 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z998,Z5018,Z998,Z998⟩,⟨Z1986,(R (R (R Z5589 u26 26) u27 27) u90 90),Z1986,Z1986⟩,⟨Z2749,Z6811,Z2749,Z2749⟩,⟨Z3760,Z7799,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4202 u26 26) u90 90),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1293 93),(R Z5152 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2244 43),Z5766,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2984,Z7098,Z2984,Z2984⟩⟩,⟨⟨(R Z484 u26 26),(R Z4505 u27 27),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 Z1549 93),(R Z5249 u27 27),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5869,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3189,(R Z7366 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z756,Z4927,Z756,Z756⟩,⟨(R u107 Z1818 107),Z5395,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3517,Z7536,Z3517,Z3517⟩⟩,⟨⟨Z1031,Z5045,Z1031,Z1031⟩,⟨Z2022,(R (R Z5615 u26 26) u90 90),Z2022,Z2022⟩,⟨Z2777,(R Z6885 u16 16),Z2777,Z2777⟩,⟨Z3817,(R (R Z7847 u64 64) u128 128),Z3817,Z3817⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32762 ok32762)
