import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s17811 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150422815860589019164) (lf 90117) (lf 90117)) (node (lf 11879702697) (lf 2048238) (lf 11879702697) (lf 11879702697)) (lf 65426780905495) (lf 3211529)) (node (node (lf 87420906365067) (lf 9298140900131284402234) (lf 87420906365067) (lf 87420906365067)) (lf 138001394393243) (lf 6376087639) (lf 3342663)) (node (node (lf 50029725442059) (lf 945863684692525124) (lf 50029725442059) (lf 50029725442059)) (lf 1450145) (lf 16913400012) (lf 3506559)) (node (node (lf 98967590600869) (lf 15973072910) (lf 98967590600869) (lf 98967590600869)) (lf 14832738445) (lf 2039929) (lf 7895981161854204739600))) (node (node (node (lf 9740205143287027277828) (lf 7379454321087469649950) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1482805) (lf 8120901719) (lf 3408153)) (node (node (lf 82209907429036952849055752) (lf 725157614727577612) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685107381) (lf 14966972575) (lf 3424597)) (node (node (lf 981886983818403978) (lf 1949857) (lf 981886983818403978) (lf 981886983818403978)) (lf 116561924366530) (lf 16175194345) (lf 878288799225069596)) (node (node (lf 89464347826477860678582280) (lf 107762474844186) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1071978770998018190) (lf 139105067032763) (lf 8043483061248158040088))) (node (node (node (lf 1812062219) (lf 8043600158137004769310) (lf 1812062219) (lf 1812062219)) (lf 12685058213) (lf 51133398278171) (lf 3326245)) (node (node (lf 14228553884) (lf 1044913185855119374) (lf 14228553884) (lf 14228553884)) (lf 8523341855) (lf 1827025) (lf 3408241)) (node (node (lf 34636696870935) (lf 9127116808) (lf 34636696870935) (lf 34636696870935)) (lf 57730333745223) (lf 2007157) (lf 963877534855512118)) (node (node (lf 385069) (lf 16778559524) (lf 385069) (lf 385069)) (lf 14027432081) (lf 1720445434923302974) (lf 7379409283991684235292))) (node (node (node (lf 112710479093899) (lf 9150566932148176764958) (lf 112710479093899) (lf 112710479093899)) (lf 12416639157) (lf 6241869853) (lf 3350935)) (node (node (lf 117659959279767) (lf 11007172644) (lf 117659959279767) (lf 117659959279767)) (lf 499745) (lf 66527500509225) (lf 3473785)) (node (node (lf 270361) (lf 108861046964236) (lf 270361) (lf 270361)) (lf 128107132035209) (lf 1684415537923154006) (lf 7822122127965194256400)) (node (node (lf 1433647) (lf 115462009143366) (lf 1433647) (lf 1433647)) (lf 64327403610195) (lf 3187075) (lf 9297933718055750565916)))) (node (node (node (node (lf 872488965) (lf 7600977378459460927516) (lf 872488965) (lf 872488965)) (lf 11879686289) (lf 135804116164759) (lf 3260687)) (node (node (lf 113810124972175) (lf 134151224172660) (lf 113810124972175) (lf 113810124972175)) (lf 16845856923) (lf 6376054863) (lf 3391821)) (node (node (lf 50031738740763) (lf 13288611910) (lf 50031738740763) (lf 50031738740763)) (lf 1728707) (lf 140203907735759) (lf 878288798419763216)) (node (node (lf 1324087980348211239) (lf 84672461881366) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 52232104501263) (lf 113643749955257345633878072) (lf 7600977371862391160848))) (node (node (node (lf 110511187435657) (lf 7379472335485979164702) (lf 110511187435657) (lf 110511187435657)) (lf 1387172460931514421) (lf 5973286937) (lf 3522841)) (node (node (lf 114908697059465) (lf 10805673996) (lf 114908697059465) (lf 114908697059465)) (lf 12685058221) (lf 778321) (lf 3375457)) (node (node (lf 51129237069837) (lf 2105594) (lf 51129237069837) (lf 51129237069837)) (lf 179226167279687) (lf 16175145137) (lf 963877533110681628)) (node (node (lf 101716168319113) (lf 15973171226) (lf 101716168319113) (lf 101716168319113)) (lf 5436448841) (lf 1144052860663316666) (lf 6862900447727854010392))) (node (node (node (lf 10403029131) (lf 7822257243650597011486) (lf 10403029131) (lf 10403029131)) (lf 65424633159703) (lf 138003542139091) (lf 3309863)) (node (node (lf 47832447000599) (lf 882787994900373526) (lf 47832447000599) (lf 47832447000599)) (lf 17114325179) (lf 1810641) (lf 3506545)) (node (node (lf 86441664369572614550765582) (lf 127552476479496) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 99135754527527676485877768) (lf 1675405039931916340) (lf 1080981571400237142)) (node (node (lf 385035) (lf 15570108454) (lf 385035) (lf 385035)) (lf 50033618231379) (lf 9445881521099733975230) (lf 8043492070646436053020))) (node (node (node (lf 918820095555379338) (lf 9150485872852442087464) (lf 918820095555379338) (lf 918820095555379338)) (lf 12416622761) (lf 8389369933) (lf 3473729)) (node (node (lf 84628054252200188107210760) (lf 130852889853985) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 401441) (lf 136905372803273) (lf 3219847)) (node (node (lf 1319065) (lf 134149814779916) (lf 1319065) (lf 1319065)) (lf 8560226109437932765320) (lf 140204444672243) (lf 6198817656675055681552)) (node (node (lf 104465417232526) (lf 135253218738246) (lf 104465417232526) (lf 104465417232526)) (lf 14564368595) (lf 3260675) (lf 8043564128240474112028)))) (node (node (node (node (lf 4630618117) (lf 8043744272225569259548) (lf 4630618117) (lf 4630618117)) (lf 16174686353) (lf 9076798002144061571270) (lf 3457297)) (node (node (lf 783713206245908618) (lf 88519813152776) (lf 783713206245908618) (lf 783713206245908618)) (lf 4094124061) (lf 14967070935) (lf 3440975)) (node (node (lf 87421711769739) (lf 14093533217) (lf 87421711769739) (lf 87421711769739)) (lf 46734412128261) (lf 139654084813006) (lf 954870333050617872)) (node (node (lf 1384489) (lf 108861718052886) (lf 1384489) (lf 1384489)) (lf 131405666967751) (lf 136905641238745) (lf 6346382606463792283672))) (node (node (node (lf 109961364504713) (lf 8855211861385427648542) (lf 109961364504713) (lf 109961364504713)) (lf 16443187381) (lf 16711885015) (lf 3440925)) (node (node (lf 12147990681) (lf 693632410155433998) (lf 12147990681) (lf 12147990681)) (lf 16980091053) (lf 761889) (lf 3490145)) (node (node (lf 14832345243) (lf 7231754255613330292744) (lf 14832345243) (lf 14832345243)) (lf 113263121064130) (lf 16443662547) (lf 878300893987373086)) (node (node (lf 128105521160329) (lf 11006165028) (lf 128105521160329) (lf 128105521160329)) (lf 5436416017) (lf 1711438235534524476) (lf 6420223625954293252120))) (node (node (node (lf 24740957921293) (lf 9150422816960100646942) (lf 24740957921293) (lf 24740957921293)) (lf 16577454263) (lf 138003407855771) (lf 3506473)) (node (node (lf 1252047979033116695) (lf 137449759227926) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 17114325167) (lf 1777825) (lf 3211639)) (node (node (lf 122606218043535) (lf 78074720927756) (lf 122606218043535) (lf 122606218043535)) (lf 128106595147973) (lf 136905641074869) (lf 6346364587667236257808)) (node (node (lf 3020201997) (lf 2048038) (lf 3020201997) (lf 3020201997)) (lf 185823505596499) (lf 1056893) (lf 9371657643955939688476))) (node (node (node (lf 25840603766799) (lf 8043618184630142189620) (lf 25840603766799) (lf 25840603766799)) (lf 16711622825) (lf 14832853197) (lf 3178821)) (node (node (lf 101715094462601) (lf 311329) (lf 101715094462601) (lf 101715094462601)) (lf 1564857) (lf 136355549880520) (lf 3441021)) (node (node (lf 24741763391493) (lf 84671925010446) (lf 24741763391493) (lf 24741763391493)) (lf 1679437) (lf 140204444672183) (lf 6862900443329807499280)) (node (node (lf 130854635823246) (lf 135254024044626) (lf 130854635823246) (lf 130854635823246)) (lf 14564368581) (lf 3350935) (lf 8043600157037493141532)))) (node (node (node (node (lf 13745036271621) (lf 9371927859933582409756) (lf 13745036271621) (lf 13745036271621)) (lf 133053390700724) (lf 9076798002144061472918) (lf 3227927)) (node (node (lf 1187857) (lf 130852689346568) (lf 1187857) (lf 1187857)) (lf 8389107765) (lf 14967038159) (lf 3277139)) (node (node (lf 102815008776331) (lf 15570108449) (lf 102815008776331) (lf 102815008776331)) (lf 117111747322053) (lf 139654017433774) (lf 878288798956634136)) (node (node (lf 57727112241189) (lf 135249997512726) (lf 57727112241189) (lf 57727112241189)) (lf 131406606491791) (lf 9445854496202495295672) (lf 7379400274593406222360))) (node (node (node (lf 1138699) (lf 7822203200455068467230) (lf 1138699) (lf 1138699)) (lf 1482917) (lf 14564368537) (lf 3178789)) (node (node (lf 12080873624) (lf 9529729038) (lf 12080873624) (lf 12080873624)) (lf 4228309023) (lf 663585) (lf 3309929)) (node (node (lf 14832345229) (lf 84671522357256) (lf 14832345229) (lf 14832345229)) (lf 48933166964805) (lf 2023667) (lf 954870333990141982)) (node (node (lf 1044936279962452104) (lf 127554355527716) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16174948559) (lf 16980599029) (lf 6198817663272125448220))) (node (node (node (lf 80999653353768227677749252) (lf 8043699237328807100446) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 3825639449) (lf 1126021967399051418) (lf 3391797)) (node (node (lf 100066162573463) (lf 90170758316068) (lf 100066162573463) (lf 100066162573463)) (lf 516145) (lf 1982658) (lf 3342711)) (node (node (lf 8191210140627843072142) (lf 90169349013516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 128107132035269) (lf 1135041812513849524) (lf 5829873768000938803216)) (node (node (lf 12684992677) (lf 15973515332) (lf 12684992677) (lf 12684992677)) (lf 1089990970819895490) (lf 2105597) (lf 7379472334386467536924))) (node (node (node (lf 43432789794827) (lf 8043699252721969889338) (lf 43432789794827) (lf 43432789794827)) (lf 4228341787) (lf 14832803997) (lf 3162439)) (node (node (lf 1269787) (lf 16777527329) (lf 1269787) (lf 1269787)) (lf 1548465) (lf 16980517069) (lf 3359103)) (node (node (lf 1315075283132653572) (lf 107761669537806) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 12249052440094493409292) (lf 1144050661371822294) (lf 8043492064049366286352)) (node (node (lf 3288670225) (lf 135255500439656) (lf 3288670225) (lf 3288670225)) (lf 1761367) (lf 3482023) (lf 7822257242551085383708))))) (node (node (node (node (node (lf 17314168836) (lf 9297996768450533867548) (lf 17314168836) (lf 17314168836)) (node (lf 11879702673) (lf 135256305746036) (lf 11879702673) (lf 11879702673)) (lf 119311441748167) (lf 3293453)) (node (node (lf 96216999387275) (lf 9371927876426256826426) (lf 96216999387275) (lf 96216999387275)) (lf 12819325083) (lf 6376087631) (lf 3424585)) (node (node (lf 50031738724379) (lf 137452108128324) (lf 50031738724379) (lf 50031738724379)) (lf 9445588753034933305504) (lf 16913399980) (lf 3539327)) (node (node (lf 11544101029) (lf 134149948997646) (lf 11544101029) (lf 11544101029)) (lf 990906280989720716) (lf 66528440393833) (lf 8043555114444149587984))) (node (node (node (lf 9740205152083120300036) (lf 8043537107742221467678) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 64325255864357) (lf 5973401625) (lf 3424537)) (node (node (lf 79724190736521) (lf 675616912134291468) (lf 79724190736521) (lf 79724190736521)) (lf 12685107373) (lf 17114587295) (lf 3391835)) (node (node (lf 981886983952621706) (lf 16375881844) (lf 981886983952621706) (lf 981886983952621706)) (lf 1630279) (lf 16175194321) (lf 878304192388087836)) (node (node (lf 89464347826477860678565896) (lf 108861986488346) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5436465229) (lf 140204578660539) (lf 6198817661073102192664))) (node (node (node (lf 122891) (lf 7379535385880762466334) (lf 122891) (lf 122891)) (lf 16443154597) (lf 52232909905947) (lf 3162407)) (node (node (lf 1237015) (lf 130851413434382) (lf 1237015) (lf 1237015)) (lf 12819325111) (lf 2105567) (lf 3441009)) (node (node (lf 52228882915351) (lf 107761266884616) (lf 52228882915351) (lf 52228882915351)) (lf 57729259986953) (lf 68727597867061) (lf 981891933633462330)) (node (node (lf 3959791627) (lf 13153894438) (lf 3959791627) (lf 3959791627)) (lf 14027399313) (lf 14093889002893308837950) (lf 7526983236581629083676))) (node (node (node (lf 95118293082253) (lf 9298140884738121613342) (lf 95118293082253) (lf 95118293082253)) (lf 12416639145) (lf 6241820749) (lf 3375425)) (node (node (lf 1253401) (lf 945846087204503585) (lf 1253401) (lf 1253401)) (lf 466993) (lf 1621361844068098088) (lf 3506553)) (node (node (lf 270353) (lf 115458116829196) (lf 270353) (lf 270353)) (lf 128107668906121) (lf 1684415537923153974) (lf 7895909104260166680592)) (node (node (lf 3154436111) (lf 127556637229126) (lf 3154436111) (lf 3154436111)) (lf 64327135158341) (lf 3195139) (lf 7379481341585722294300)))) (node (node (node (node (lf 2483101701) (lf 8043699236229295472668) (lf 2483101701) (lf 2483101701)) (lf 16174686381) (lf 135804653068487) (lf 3375377)) (node (node (lf 113811198713999) (lf 16778535041) (lf 113811198713999) (lf 113811198713999)) (lf 1126004373065261210) (lf 8523604055) (lf 3457357)) (node (node (lf 50031738707979) (lf 945864784204152902) (lf 50031738707979) (lf 50031738707979)) (lf 1613893) (lf 140203907735727) (lf 878294295977984016)) (node (node (lf 161631296618535) (lf 90170020102166) (lf 161631296618535) (lf 161631296618535)) (lf 12322848423588720590862) (lf 136905775554793) (lf 7896125277042280857616))) (node (node (node (lf 110512261177481) (lf 7527046288075924013086) (lf 110512261177481) (lf 110512261177481)) (lf 11363716799950966136868) (lf 8120901657) (lf 3195163)) (node (node (lf 97316510998665) (lf 945844441829752844) (lf 97316510998665) (lf 97316510998665)) (lf 12685058205) (lf 778273) (lf 3408225)) (node (node (lf 10478164998020239958028) (lf 137453047652434) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 179226167328839) (lf 9445818464106941382832) (lf 981891931620196380)) (node (node (lf 128105521160357) (lf 134150754304026) (lf 128105521160357) (lf 128105521160357)) (lf 7583965261) (lf 1135045111048782010) (lf 7379409281792660979736))) (node (node (node (lf 10403045515) (lf 7896044219945569435678) (lf 10403045515) (lf 10403045515)) (lf 12416639127) (lf 138003542139035) (lf 3326247)) (node (node (lf 1252030385236410391) (lf 891795194289332246) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 12819292335) (lf 2105565) (lf 3539313)) (node (node (lf 87421577519247) (lf 15973023752) (lf 87421577519247) (lf 87421577519247)) (lf 99135754527527676485861384) (lf 139104664576181) (lf 5756068777307456864272)) (node (node (lf 1342104577880981514) (lf 1949734) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 1522266157846528083) (lf 9445881521099197104318) (lf 8855148809891132719132))) (node (node (node (lf 918828891648401546) (lf 8043618180232095678508) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416622745) (lf 6241755165) (lf 3506497)) (node (node (lf 10330573028833030774792) (lf 1098968479837356068) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1056817) (lf 136905372803241) (lf 3375485)) (node (node (lf 1319057) (lf 135249326424076) (lf 1319057) (lf 1319057)) (lf 8560262138234951729288) (lf 136905775538391) (lf 6346391609265000529936)) (node (node (lf 130854635831471) (lf 16778838086) (lf 130854635831471) (lf 130854635831471)) (lf 14832804051) (lf 3293443) (lf 6862999529118679597084)))) (node (node (node (node (lf 4630814725) (lf 8855419025868775440412) (lf 4630814725) (lf 4630814725)) (lf 12550856885) (lf 8191327264458147414166) (lf 3490065)) (node (node (lf 927828394321764490) (lf 10805641224) (lf 927828394321764490) (lf 927828394321764490)) (lf 8389107771) (lf 14967070927) (lf 3457359)) (node (node (lf 102815008792731) (lf 14094180434) (lf 102815008792731) (lf 102815008792731)) (lf 1459208065542299652) (lf 139654084812974) (lf 963877532305375248)) (node (node (lf 26940786663461) (lf 127553416003606) (lf 26940786663461) (lf 26940786663461)) (lf 131405666967695) (lf 9445854497302812360920) (lf 6420169582758764707864))) (node (node (node (lf 109962438246537) (lf 6862972508620426952734) (lf 109962438246537) (lf 109962438246537)) (lf 12685058213) (lf 14564384921) (lf 3473693)) (node (node (lf 14295474329) (lf 738668406630522894) (lf 14295474329) (lf 14295474329)) (lf 16980091037) (lf 1056857) (lf 3514795)) (node (node (lf 103914386186381) (lf 76974940848136) (lf 103914386186381) (lf 103914386186381)) (lf 117661167575234) (lf 2007283) (lf 878304192522305566)) (node (node (lf 828759099802157192) (lf 107763145932836) (lf 828759099802157192) (lf 828759099802157192)) (lf 7583965201) (lf 14020102025498824769596) (lf 7527046284777389129752))) (node (node (node (lf 42333143965709) (lf 9297996769550045495326) (lf 42333143965709) (lf 42333143965709)) (lf 16577388695) (lf 1126021967399051474) (lf 3244331)) (node (node (lf 100615985504407) (lf 738675003700289562) (lf 100615985504407) (lf 100615985504407)) (lf 17114325151) (lf 1712289) (lf 3252619)) (node (node (lf 7010483411371519295630) (lf 82472767504396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 110514274869385) (lf 139104664330421) (lf 6420151563962208682000)) (node (node (lf 11068316686594672459788) (lf 108864805060676) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 120410953392339) (lf 1056889) (lf 6862945485923151052828))) (node (node (node (lf 43432789811215) (lf 8043618185729653817398) (lf 43432789811215) (lf 43432789811215)) (lf 16711622809) (lf 14832853149) (lf 3195205)) (node (node (lf 12416393353) (lf 1318950) (lf 12416393353) (lf 12416393353)) (lf 1564849) (lf 136355549880488) (lf 3473789)) (node (node (lf 29139809902597) (lf 90169483231246) (lf 29139809902597) (lf 29139809902597)) (lf 44535388872717) (lf 136905775308983) (lf 7379409277394614468624)) (node (node (lf 3288719377) (lf 16778936402) (lf 3288719377) (lf 3288719377)) (lf 14832804037) (lf 3416479) (lf 7379535384781250838556)))) (node (node (node (node (lf 22541666230281) (lf 6346436652957855711262) (lf 22541666230281) (lf 22541666230281)) (lf 16241836212) (lf 9076798001593970114710) (lf 3277079)) (node (node (lf 9346855575561) (lf 1098966828892192776) (lf 9346855575561) (lf 9346855575561)) (lf 4094009373) (lf 17114587351) (lf 3293523)) (node (node (lf 837756402579759242) (lf 15570575464) (lf 837756402579759242) (lf 837756402579759242)) (lf 954875284611965122) (lf 1657395039200477232) (lf 878296495538143256)) (node (node (lf 57727112241161) (lf 16778444822) (lf 57727112241161) (lf 57727112241161)) (lf 999913480378695822) (lf 140204713140467) (lf 7526974227183351070744))) (node (node (node (lf 1006739467) (lf 7379508364282998194206) (lf 1006739467) (lf 1006739467)) (lf 16443154597) (lf 16711885001) (lf 3195173)) (node (node (lf 14228357272) (lf 10805690382) (lf 14228357272) (lf 14228357272)) (lf 8523341879) (lf 106390194915959185433296928) (lf 3342697)) (node (node (lf 8117414157133615939724) (lf 7231862342004387381256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 57729259987013) (lf 16846315731) (lf 981891931754414110)) (node (node (lf 1044936280432255112) (lf 15973253156) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 14027448465) (lf 16980599005) (lf 6346391615862070296604))) (node (node (node (lf 86321394720907) (lf 8043735266125826129950) (lf 86321394720907) (lf 86321394720907)) (lf 8120639541) (lf 6241869909) (lf 3424565)) (node (node (lf 117658348617879) (lf 882795691481792545) (lf 117658348617879) (lf 117658348617879)) (lf 516129) (lf 1908841) (lf 3408249)) (node (node (lf 1318945) (lf 882782497342275596) (lf 1318945) (lf 1318945)) (lf 128107668906181) (lf 1135043461982617780) (lf 6420169578360718196752)) (node (node (lf 11611185293) (lf 134153572876356) (lf 11611185293) (lf 11611185293)) (lf 1089990970954113218) (lf 2105593) (lf 7600833263271384809500))) (node (node (node (lf 43433863536651) (lf 8043735281518988918842) (lf 43433863536651) (lf 43433863536651)) (lf 1414164371881811994) (lf 16980353229) (lf 3211591)) (node (node (lf 17044376608779) (lf 13153894433) (lf 17044376608779) (lf 17044376608779)) (lf 1548449) (lf 16980517037) (lf 3383707)) (node (node (lf 1315079681179164676) (lf 108861181181966) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 14027432077) (lf 1144050661371822262) (lf 8855148803294062952464)) (node (node (lf 7583703081) (lf 16779116648) (lf 7583703081) (lf 7583703081)) (lf 65426781003847) (lf 3514795) (lf 7896044218846057807900))))) (node (node (node (node (node (lf 1597579) (lf 9371783744745506291740) (lf 1597579) (lf 1597579)) (node (lf 16174686383) (lf 16779214964) (lf 16174686383) (lf 16174686383)) (lf 119311441748119) (lf 3211535)) (node (node (lf 113809185431691) (lf 88520082333708) (lf 113809185431691) (lf 113809185431691)) (lf 16845889723) (lf 8523604059) (lf 3457353)) (node (node (lf 32437673615371) (lf 13288128545) (lf 32437673615371) (lf 32437673615371)) (lf 1614019) (lf 16107798700) (lf 878285499884830736)) (node (node (lf 12080971941) (lf 135249460641806) (lf 12080971941) (lf 12080971941)) (lf 1695823) (lf 113643749955258445950812216) (lf 8043618164838932889616))) (node (node (node (lf 9740205152083657170948) (lf 6641602572536254922782) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 64325524299813) (lf 5973385289) (lf 3473689)) (node (node (lf 97316511015053) (lf 882782497342234636) (lf 97316511015053) (lf 97316511015053)) (lf 12685107357) (lf 778333) (lf 3490139)) (node (node (lf 1286173) (lf 2048033) (lf 1286173) (lf 1286173)) (lf 47834058006599) (lf 16175194289) (lf 900827138327379996)) (node (node (lf 97318121808009) (lf 115459056353306) (lf 97318121808009) (lf 97318121808009)) (lf 5436465225) (lf 1144052860663513306) (lf 6346391613663047041048))) (node (node (node (lf 221195) (lf 7527109338470707314718) (lf 221195) (lf 221195)) (lf 1499191) (lf 12765570287955625000986) (lf 3211559)) (node (node (lf 30238650343447) (lf 137448483201038) (lf 30238650343447) (lf 30238650343447)) (lf 12819325103) (lf 1826977) (lf 3457393)) (node (node (lf 52228882915343) (lf 108860778528776) (lf 52228882915343) (lf 52228882915343)) (lf 57730333745221) (lf 68727329169461) (lf 954873085252239432)) (node (node (lf 483373) (lf 13288128550) (lf 483373) (lf 483373)) (lf 16174948497) (lf 140204578889967) (lf 7600770212876601507868))) (node (node (node (lf 112710479126669) (lf 9371927861033094037534) (lf 112710479126669) (lf 112710479126669)) (lf 12416639129) (lf 8389369941) (lf 3408193)) (node (node (lf 10330428900450345598984) (lf 945846092506480676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 466977) (lf 1621357445551554600) (lf 3539321)) (node (node (lf 1319071) (lf 127552744914956) (lf 1319071) (lf 1319071)) (lf 8560262142083443769540) (lf 1684412239320891446) (lf 8043483056850111528976)) (node (node (lf 131403519221903) (lf 15973531718) (lf 131403519221903) (lf 131403519221903)) (lf 64327403610181) (lf 3219847) (lf 7600842270470639566876)))) (node (node (node (node (lf 4630585349) (lf 8043708243428550230044) (lf 4630585349) (lf 4630585349)) (lf 11879653521) (lf 122609976533143) (lf 3408145)) (node (node (lf 96217938911371) (lf 725162012505718792) (lf 96217938911371) (lf 96217938911371)) (lf 4094124085) (lf 8523604047) (lf 3490125)) (node (node (lf 10404224882845128286218) (lf 130855171833889) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 46734412161093) (lf 132507191861423) (lf 878296495001272336)) (node (node (lf 161631833489447) (lf 10066640918) (lf 161631833489447) (lf 161631833489447)) (lf 1504253957957607438) (lf 136905775456473) (lf 5829873772398985314328))) (node (node (node (lf 110512261243017) (lf 7822194193255813709854) (lf 110512261243017) (lf 110512261243017)) (lf 12416622757) (lf 14564384981) (lf 3244315)) (node (node (lf 7674638256168252850316) (lf 1098966829160628236) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16980091061) (lf 761945) (lf 3440993)) (node (node (lf 10537361549) (lf 6051162634893771505672) (lf 10537361549) (lf 10537361549)) (lf 118211393167559) (lf 16577896691) (lf 878294296917508126)) (node (node (lf 128104447385737) (lf 135250265948186) (lf 128104447385737) (lf 128104447385737)) (lf 5436448785) (lf 1144052310303523002) (lf 8043492068447412797464))) (node (node (node (lf 84671925944459) (lf 8043618172535514284062) (lf 84671925944459) (lf 84671925944459)) (lf 16577405111) (lf 138003676356819) (lf 3375401)) (node (node (lf 1252047979033067543) (lf 10066599958) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 12819292319) (lf 1810593) (lf 3277173)) (node (node (lf 105014032031895) (lf 134149546344456) (lf 105014032031895) (lf 105014032031895)) (lf 114912455614661) (lf 139104933028053) (lf 5829855753602429288464)) (node (node (lf 1417261) (lf 16375513126) (lf 1417261) (lf 1417261)) (lf 185823237144659) (lf 9445881518900173848766) (lf 9150296715071022415900))) (node (node (node (lf 918828892453732493) (lf 7600977387255553949740) (lf 918828892453732493) (lf 918828892453732493)) (lf 16711622837) (lf 8389369885) (lf 3522881)) (node (node (lf 10268893321) (lf 107756703236129) (lf 10268893321) (lf 10268893321)) (lf 96718788214909369626001440) (lf 132506789159081) (lf 3391869)) (node (node (lf 1351717) (lf 16778362892) (lf 1351717) (lf 1351717)) (lf 8560262142083443769480) (lf 136905775538359) (lf 6420178585559972954128)) (node (node (lf 130853696299150) (lf 127557442535506) (lf 130853696299150) (lf 130853696299150)) (lf 14295916741) (lf 3318163) (lf 8043591149838238384156)))) (node (node (node (node (lf 9592613182895642705925) (lf 9150566931048665137180) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 16308953269) (lf 9076798002144061571222) (lf 3522833)) (node (node (lf 927837190414786698) (lf 945844441561317384) (lf 927837190414786698) (lf 927837190414786698)) (lf 4094074925) (lf 17114587355) (lf 3162451)) (node (node (lf 102814874558603) (lf 14093918290) (lf 102814874558603) (lf 102814874558603)) (lf 1459212463588810756) (lf 131957436039342) (lf 981891930814890000)) (node (node (lf 31338833174565) (lf 15973138454) (lf 31338833174565) (lf 31338833174565)) (lf 131406606491847) (lf 9445854497302812229816) (lf 6641530511643681980440))) (node (node (node (lf 109962438312073) (lf 7379481342685233922078) (lf 109962438312073) (lf 109962438312073)) (lf 1548469) (lf 14564368585) (lf 3490077)) (node (node (lf 14295670937) (lf 882783596853862414) (lf 14295670937) (lf 14295670937)) (lf 4228341791) (lf 729121) (lf 3539297)) (node (node (lf 121506572230797) (lf 78074452492296) (lf 121506572230797) (lf 121506572230797)) (lf 117661570228418) (lf 16846348531) (lf 900827138461597726)) (node (node (lf 1044936280432255140) (lf 108862657576996) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 14027448525) (lf 1711438235534327868) (lf 8043618169236979400728))) (node (node (node (lf 42334217707533) (lf 9371783745845017919518) (lf 42334217707533) (lf 42334217707533)) (lf 1107989974287310998) (lf 999920078253867162) (lf 3309867)) (node (node (lf 118209782161559) (lf 10335035418) (lf 118209782161559) (lf 118209782161559)) (lf 516157) (lf 9445732885817342951584) (lf 3277175)) (node (node (lf 8191210140627843104918) (lf 7305604284502109274124) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128107132035271) (lf 1135043461982863540) (lf 6862873421732043227152)) (node (node (lf 11879686309) (lf 115461874925636) (lf 11879686309) (lf 11879686309)) (lf 981902380739748034) (lf 1056881) (lf 8043537106642709839900))) (node (node (node (lf 43433863553039) (lf 8043744286519220420662) (lf 43433863553039) (lf 43433863553039)) (lf 1531963) (lf 14832804045) (lf 3293509)) (node (node (lf 14563877001) (lf 1056806) (lf 14563877001) (lf 14563877001)) (lf 1564833) (lf 131957033337000) (lf 3506557)) (node (node (lf 29140078338053) (lf 1125990076325855246) (lf 29140078338053) (lf 29140078338053)) (lf 51132458639373) (lf 140204310421719) (lf 7526983229984559317008)) (node (node (lf 3288702993) (lf 15973810280) (lf 3288702993) (lf 3288702993)) (lf 16443416773) (lf 3449251) (lf 7527109337371195686940)))) (node (node (node (node (lf 40133852274697) (lf 6641584558137745408030) (lf 40133852274697) (lf 40133852274697)) (lf 16241868980) (lf 5973401685) (lf 3326231)) (node (node (lf 82209907429036952849072140) (lf 137449759113224) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8389107757) (lf 14967038111) (lf 3342675)) (node (node (lf 981871590655615114) (lf 15570313320) (lf 981871590655615114) (lf 981871590655615114)) (lf 112163609419970) (lf 13577380161131920359472) (lf 878297595049787416)) (node (node (lf 57727649128485) (lf 90170288537626) (lf 57727649128485) (lf 57727649128485)) (lf 1071971074416623758) (lf 140204713140443) (lf 7600761203478323494936))) (node (node (node (lf 1812045835) (lf 8043591150937750011934) (lf 1812045835) (lf 1812045835)) (lf 2007221) (lf 16711884953) (lf 3260709)) (node (node (lf 116560313417880) (lf 9530515470) (lf 116560313417880) (lf 116560313417880)) (lf 4228243487) (lf 1827037) (lf 3285391)) (node (node (lf 1302559) (lf 90169080578056) (lf 1302559) (lf 1302559)) (lf 40136939708425) (lf 2056435) (lf 900827139132686376)) (node (node (lf 8560118009301034107016) (lf 134151425392676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027432137) (lf 9445872513900345000124) (lf 6420178592157042720796))) (node (node (node (lf 95117487743115) (lf 8043744273325080887326) (lf 95117487743115) (lf 95117487743115)) (lf 3825541145) (lf 6241869901) (lf 3473717)) (node (node (lf 117659959230615) (lf 891802890870751265) (lf 117659959230615) (lf 117659959230615)) (lf 499769) (lf 66528037642313) (lf 3424633)) (node (node (lf 270367) (lf 9395552268) (lf 270367) (lf 270367)) (lf 119310502109321) (lf 2023543) (lf 6862891436130552741904)) (node (node (lf 12684992653) (lf 135253084520516) (lf 12684992653) (lf 12684992653)) (lf 1744981) (lf 2105585) (lf 7895981168451274506268))) (node (node (node (lf 43433863667727) (lf 8855419042361449857082) (lf 43433863667727) (lf 43433863667727)) (lf 12685107355) (lf 14832738461) (lf 3260743)) (node (node (lf 32437673631771) (lf 13154656324) (lf 32437673631771) (lf 32437673631771)) (lf 1515697) (lf 16174915757) (lf 3441023)) (node (node (lf 1315079681447600132) (lf 115458251046926) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 14832738501) (lf 1117028513516011702) (lf 9297870661063897497616)) (node (node (lf 7583703057) (lf 16376512628) (lf 7583703057) (lf 7583703057)) (lf 47834326425623) (lf 3547567) (lf 8043618171436002656284))))) (node (node (node (node (node (lf 1589386) (lf 8043681221830785957916) (lf 1589386) (lf 1589386)) (node (lf 11879686313) (lf 16779231350) (lf 11879686313) (lf 11879686313)) (lf 122609976631447) (lf 3244303)) (node (node (lf 96217938927759) (lf 1319041) (lf 96217938927759) (lf 96217938927759)) (lf 138001528610971) (lf 6376087583) (lf 3490121)) (node (node (lf 50029859659787) (lf 13288874054) (lf 50029859659787) (lf 50029859659787)) (lf 1630403) (lf 16913105068) (lf 878287698908119056)) (node (node (lf 12081004709) (lf 16778379278) (lf 12081004709) (lf 12081004709)) (lf 44535523106831) (lf 113643749955258445145505848) (lf 8043681215233716191248))) (node (node (node (lf 92919001391241) (lf 6862963501421172195358) (lf 92919001391241) (lf 92919001391241)) (lf 1387141674337476644) (lf 5973385241) (lf 3490073)) (node (node (lf 97316511015049) (lf 891789696731193356) (lf 97316511015049) (lf 97316511015049)) (lf 16980091067) (lf 778329) (lf 3318163)) (node (node (lf 33537051025421) (lf 2048161) (lf 33537051025421) (lf 33537051025421)) (lf 179225630408775) (lf 132507192074417) (lf 927848736091652124)) (node (node (lf 128104984289445) (lf 127553684439066) (lf 128104984289445) (lf 128104984289445)) (lf 5436465169) (lf 1144052860663513274) (lf 6420178589958019465240))) (node (node (node (lf 9597722763) (lf 7600896314765679738910) (lf 9597722763) (lf 9597722763)) (lf 65425170161703) (lf 1558297154291458074) (lf 3260711)) (node (node (lf 47830836387863) (lf 738672804677034006) (lf 47830836387863) (lf 47830836387863)) (lf 12819325087) (lf 1810649) (lf 3482023)) (node (node (lf 52231030431771) (lf 115457848393736) (lf 52231030431771) (lf 52231030431771)) (lf 57729259970569) (lf 1675407239156768820) (lf 1080980471888609364)) (node (node (lf 368651) (lf 14093533222) (lf 368651) (lf 368651)) (lf 1728595) (lf 140204578824383) (lf 7895918118056491204636))) (node (node (node (lf 774704907479523466) (lf 8043618178033072422952) (lf 774704907479523466) (lf 774704907479523466)) (lf 16711622839) (lf 6241820701) (lf 3440961)) (node (node (lf 10330573028833030774806) (lf 1044925284308811812) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1056825) (lf 1621361843598065704) (lf 3187075)) (node (node (lf 1319069) (lf 15973056524) (lf 1319069) (lf 1319069)) (lf 7969930299079227113608) (lf 1684415537855774774) (lf 9371648630159615164432)) (node (node (lf 131404458745999) (lf 134153707094086) (lf 131404458745999) (lf 131404458745999)) (lf 12544308438262711230532) (lf 3227907) (lf 7895990175650529263644)))) (node (node (node (node (lf 2483134469) (lf 8043735265026314502172) (lf 2483134469) (lf 2483134469)) (lf 16174686377) (lf 135804116066455) (lf 3440913)) (node (node (lf 113810124955787) (lf 738678858701897736) (lf 113810124955787) (lf 113810124955787)) (lf 4094124077) (lf 8523603999) (lf 3359055)) (node (node (lf 10404369013426366930954) (lf 137452241600545) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 46734143692805) (lf 140203773255855) (lf 878300893047848976)) (node (node (lf 161631833538599) (lf 107762206408726) (lf 161631833538599) (lf 161631833538599)) (lf 12322848423588720590862) (lf 136905775456441) (lf 6198808653873847435288))) (node (node (node (lf 92369178460297) (lf 8043555122140730982430) (lf 92369178460297) (lf 92369178460297)) (lf 1515701) (lf 14564384969) (lf 3391773)) (node (node (lf 7674638256168252833928) (lf 675618011645919246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992669) (lf 761937) (lf 3473761)) (node (node (lf 12684861595) (lf 630578717172793352) (lf 12684861595) (lf 12684861595)) (lf 963883583378350274) (lf 16846332147) (lf 878296495940796446)) (node (node (lf 128104984289417) (lf 16778477594) (lf 128104984289417) (lf 128104984289417)) (lf 7583965257) (lf 1711438235534524508) (lf 6346436649659320827928))) (node (node (node (lf 1155085) (lf 8855274911780210950174) (lf 1155085) (lf 1155085)) (lf 12819292311) (lf 138003676356763) (lf 3424553)) (node (node (lf 10256777044239291973655) (lf 10805755926) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 17114325175) (lf 1777873) (lf 3309941)) (node (node (lf 122606218076303) (lf 16778330120) (lf 122606218076303) (lf 122606218076303)) (lf 119310502125765) (lf 139104933028021) (lf 6198790635077291409424)) (node (node (lf 4094009381) (lf 16509747238) (lf 4094009381) (lf 4094009381)) (lf 185823505580115) (lf 1056895) (lf 9297870667660967264284))) (node (node (node (lf 1171471) (lf 8043618181331607306286) (lf 1171471) (lf 1171471)) (lf 12416524441) (lf 14832853205) (lf 3547567)) (node (node (lf 12416393367) (lf 108856349081633) (lf 12416393367) (lf 12416393367)) (lf 1564861) (lf 136904835670185) (lf 3416479)) (node (node (lf 29140078370853) (lf 82472901722126) (lf 29140078370853) (lf 29140078370853)) (lf 8560262142083443753096) (lf 140204444672215) (lf 6641539514444890226704)) (node (node (lf 1071961176731410574) (lf 15973630034) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16443416787) (lf 3326211) (lf 6863008536317934354460)))) (node (node (node (node (lf 1122313) (lf 9298140883638609985564) (lf 1122313) (lf 1122313)) (lf 12483739828) (lf 9076770979996205891734) (lf 3211543)) (node (node (lf 927837191354310794) (lf 1044923633363648520) (lf 927837191354310794) (lf 927837191354310794)) (lf 4094074909) (lf 14967070879) (lf 3195219)) (node (node (lf 120407060603019) (lf 17248698450) (lf 120407060603019) (lf 120407060603019)) (lf 1459212463857246212) (lf 1144046262788145326) (lf 878287699444989976)) (node (node (lf 22542605918217) (lf 134150485868566) (lf 22542605918217) (lf 22542605918217)) (lf 131405532684431) (lf 9445854497302006923448) (lf 6862891440528599253016))) (node (node (node (lf 900812294652559497) (lf 7527055295275178770462) (lf 900812294652559497) (lf 900812294652559497)) (lf 16443220149) (lf 16711885013) (lf 3490079)) (node (node (lf 14295670941) (lf 891790796242821134) (lf 14295670941) (lf 14295670941)) (lf 8523341883) (lf 1056849) (lf 3211625)) (node (node (lf 12684861581) (lf 82472499068936) (lf 12684861581) (lf 12684861581)) (lf 1646665) (lf 16577880275) (lf 918841536971112478)) (node (node (lf 1044931881915941000) (lf 115459727441956) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14027448521) (lf 14020102025498824769596) (lf 8043744270026546003992))) (node (node (node (lf 42334217805837) (lf 8043681222930297585694) (lf 42334217805837) (lf 42334217805837)) (lf 3825655833) (lf 9224371956933029675162) (lf 3506477)) (node (node (lf 118209782210711) (lf 10805788698) (lf 118209782210711) (lf 118209782210711)) (lf 516153) (lf 1990851) (lf 3309943)) (node (node (lf 8191210140627843104910) (lf 7231862344203410636812) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 128106595147913) (lf 1117027414004367540) (lf 7526956208386795044880)) (node (node (lf 11879686285) (lf 127556503011396) (lf 11879686285) (lf 11879686285)) (lf 1089988771796639938) (lf 2105599) (lf 6862963500321660567580))) (node (node (node (lf 25840603750411) (lf 8043681238323460374586) (lf 25840603750411) (lf 25840603750411)) (lf 4094124059) (lf 16980353237) (lf 3342661)) (node (node (lf 7969822190145161576584) (lf 127554154201126) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548473) (lf 136355079848104) (lf 3539325)) (node (node (lf 1315079681447624741) (lf 9529769998) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1495245659191222284) (lf 140204310192311) (lf 7822131135164449013776)) (node (node (lf 7583703085) (lf 134155988795496) (lf 7583703085) (lf 7583703085)) (lf 9003002018649834406084) (lf 3457285) (lf 7600896313666168111132)))) (node (node (node (node (lf 40134926082057) (lf 6862945487022662680606) (lf 40134926082057) (lf 40134926082057)) (lf 16241868982) (lf 5973401673) (lf 3375385)) (node (node (lf 82209907429036952849072136) (lf 639588115115261964) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8389107741) (lf 17114587343) (lf 3391829)) (node (node (lf 981886983952629915) (lf 1949729) (lf 981886983952629915) (lf 981886983952629915)) (lf 116561655931074) (lf 13577380161131920359472) (lf 878304192119652376)) (node (node (lf 57727112224777) (lf 10335076378) (lf 57727112224777) (lf 57727112224777)) (lf 8781650092566125265038) (lf 139105067229371) (lf 7895909108658213191704))) (node (node (node (lf 106507) (lf 6863008537417445982238) (lf 106507) (lf 106507)) (lf 12416622757) (lf 1794139) (lf 3309861)) (node (node (lf 14228553880) (lf 945844441963970574) (lf 14228553880) (lf 14228553880)) (lf 8523341871) (lf 1827033) (lf 3375473)) (node (node (lf 17044242358287) (lf 882780298319020040) (lf 17044242358287) (lf 17044242358287)) (lf 57729796874311) (lf 1990867) (lf 927848737299611694)) (node (node (lf 3959808045) (lf 135250937036836) (lf 3959808045) (lf 3959808045)) (lf 16174948557) (lf 2089087) (lf 6862900449926877265948))) (node (node (node (lf 95118293049483) (lf 8855419026968287068190) (lf 95118293049483) (lf 95118293049483)) (lf 8120639513) (lf 8389369947) (lf 3506491)) (node (node (lf 963870386419859607) (lf 11006148641) (lf 963870386419859607) (lf 963870386419859607)) (lf 499761) (lf 62129453998121) (lf 3449251)) (node (node (lf 270365) (lf 107761535320076) (lf 270365) (lf 270365)) (lf 128106595131529) (lf 66528440148023) (lf 7600761199080276983824)) (node (node (lf 846773498580074636) (lf 16778821700) (lf 846773498580074636) (lf 846773498580074636)) (lf 48933972369477) (lf 3162371) (lf 8043555121041219354652))) (node (node (node (lf 9961448981879765196810) (lf 9150566947541339553850) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 16845873339) (lf 16980353181) (lf 3293511)) (node (node (lf 50029859676187) (lf 13154394180) (lf 50029859676187) (lf 50029859676187)) (lf 1515681) (lf 16980222125) (lf 3473791)) (node (node (lf 99517413531813) (lf 127552879132686) (lf 99517413531813) (lf 99517413531813)) (lf 13758931085) (lf 1144050111280234678) (lf 7600833256674315042832)) (node (node (lf 11879702701) (lf 16510730358) (lf 11879702701) (lf 11879702701)) (lf 65426781003799) (lf 3178761) (lf 8855274910680699322396))))))
set_option maxRecDepth 524288 in
private def p17811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a962ed8a588b13174c2c445878ba6161a2e0c5cf0b8116162e985848b6317442d840a182c60282075c16101d5039e0b080e681cb058407240e982c203a22dbc5d10b6d16be2e885ae8b6b17442da451b8baa146a343c6b30d49198635986868c6f1acc31b40038cc2000a30ec6610c39180e3538602802b1b1c00a46938d8e1a4a345c6c70d151a8636f86a08d071b7c34146a38dde1a8a356c6bd0d991aae37486b68c031ba430044bb8d6a12ea354c6af097519ae35684ba8cd31aac25d45f78d5212ea176c66b05d917be33482ec802b17dc00a40038bde000a2f1c5e300052ace1828a0e813f058c04f414982ba05222a9c5d90aa529fe0b58abe94bb05ac55e429985322aca04ec1630139147e2ea851e86cf10d41b3411782ce045a2eec16514fd02be0b580ae863b0c1418e40ad82d602b209dc167027505660b2815882ab05940aa452b8bba14aa1ebc30907ad0f5618483d483f717540fd431b860a0c6a199c30706650cc6183833087b30c241ec43db86120f6a2ccc5db0b3117362eb85cc8b2f176c2cb45958bb616522c9c5db0b25055e0b281568b97175c2e545c98bae17222dec5d90b79193e36f864e8cdb0bb425d8a5d0cd92b4e09681208c7318e43214ad1951a05e2331c66305d919be176866f0cd92b0e02380a300d50e860a58a84873b012c56141f1874213041ce41ed83da0bcc0f84acf941a18ea516c24507f228b2515c5830ac91b5635e86d48dcf28ac0c746398dce18e40bc4acd941619ca565c18f0bd7000c2f5864895930ff45624ac782960382562c32b0cf7000c33d86e90bc52b0e0a58096945b28b40c74ac1803a07d40288a90957f0824056436b849e087c16380d886d30da4267836a88e30ef423884d48a3b175428e4abd878602b22a9c55308ee16f255dc5d904da153c2ca422d860608b40ef4ab9853e16d255bc42f09320edc26a432189fe0c82095c16300a611ac0954ab582be0a6c028812a9567174423285450b6d2ac6298830907de0f62557c25f08562a9625d8aa501cd220e315818c8beb058c12f842b0bea027a432ca990629215636486138d66184a04ec1fd076602722d9c15f08da16ca31ac6b30c69206629684d8900b215440c880502121f4242ac86510aa03fc4414aad8a6608f410e4865820603f44324aab86a600c2554c15f02552a860b08aa08ccf0bb407486670c471b7c3114a978cce0bb2548c161152d17ee31186df0c1d16ce54886350bf61bd42d946278d66189a548c29f0255150e2a18a90954f12ec552c6230dbe1ab2308c3dd017517e62fc861095470c141904aa181d618bc09546d18dd21b4254fc699079917a62f480028cb7196c1144a9d81da037254dc30507ea0c8232cc6590dde1b6a545c3130c2b2a2c0bd45fd8bfa185254cca8b02f118be31786ef0c411b162fc86c48d13017400346858d8e1a122f9c5f30d120dda54bc0a10beb183c2fa862301d52a561948a93862a19e650d86788a3f07f41d9851e95230a642db4a8f853e11b42c485b70db61bb637786ec951b28c40c64a8b8c7e19d635386748cb7196c36f86f08c5317f43144a8982fe06d2325c53b0c952a1e29e8289043d2a16025812295070f4434cc0030d321af42f44a378512046a2ffc6e70bfd192e2ec85d70b4a114451b462b8c9618ac1944a818096001a239c5d7093e135208bc473022e04ea53fc2c70232055a3f0c4eb0b310a7614e8293051e1f8214ec7d7053a200a19ac30706690d9e1de836694b7296c0954a7d822a001a53dc117000d29e614781d294d7059c5354a778612104a535c47314d529d6165820103d129ce0b382a505860c0a538c2cb14c929be29784d886cf0c641b34a6d8092001a535c49309a9199633282ec94d30014199839a863f0c1418f46f98df20bb2533c307000d299612a8a638a720872530c4d7000d297e024806694bb17f435a46dd8bea1b7252dc4bb0c5e1bbc35546b18e32001a34fc6ef0d3d1a362fd86b10975074e23181d280c301840034657897e0e6a0e9c1d306f2195c359868c8df706fc08646f98cc61b4e37d86f88c2f1ba430b462d8da618b252cc4ef0b31295e10382a902fe077a52ac6df0cb5294e29a84d882a705940a947a382ca05a43d140f7817203dc0604a27944e185a07bc43901ed294611c80b8949f0c140034a4d8a7a136207bc16901ed1916513864494970c144af4a47853e291a303c6d30c0d29262e2857e865f0c1c19745c38b9e170a523c5d108da0bb40958665148b1bbc3174a438a3a0bb436286c70cd1290629c84d88d1f1bec3474a3f8a6a28f618284d89477090c0c34a398c8e186e35e861a946f17642eb84cb098614f42d28455146b0c2426c4a2b94560c9a33fc6a70cfd179e2f38002946700e400345f18c960f442f8869c9463287432145ed800617ae2f685ea945f17c43254a2d8c960cac315c5f10d0117962f2867b0655181631586e90c0928ae33f86a70c9128a633d8a278dd21a5a338c3170bc319c42f085df8bbe000a512c01302f919062f886409447286c34a4a11800628440be469b8d4e1a6a510c6bd0d31287e0cc818c943b1b9c31c4a1b8dce19c250cc0470146025250bc23d0aa928560bd8a138006284631c86e70bbd283e0238006941b1ba433d46538da6194a505c6e90c8907ee1d781fb09be1472504c32d06c9) (ReplayFast.packedGroup 6 0x2c6c57e886309b615042db86f30d8a147a5f0c4d1098a0bd42b88bcf163507ae18082f503d52f7e2db886297bb007407540bd8a9e153405e4bdb802e0db22d5c5350b552f662a8880e97af05ac0b2877103fa213a5eac16502ce214407f8800900705940b3880297a705ac0b2877107660e9c4278509108d21860b2816702d21e5c07f87a8902b205407e886095fb03f423688628f5b05940b381690f5a03f43d04853818a095c57e81489007200c4294bd18a72087a13ec27d043905e60e881788c0b057c0b1815d0eb200a43e0405982be058c01f8058838b057c0b1815d038a0704086860500fd2f3e53785c8979b09b42a88598979701040014bc9808a000a5e3c13f01952f1629a85ac978714bc2dc85aa8aa7076c5d4837f0a0a154c2834bc187c62b925dfc21d04c2087a5ccc2c3030e2e640c24b35899a131459a83c708aa114c01c816702ca28da2f2c5e50d2d2ef62e2851097770cdc0c884f697730cdc0184bb7832e192a5dac04311752cd65da8bb1166a244a5dac04511ad2ece2c58554976300fc454462f81ce188c54b42d585aa0b5c3178aa8975f162c27b4bad8a66086a450c0711141022e1dd808a97570d1c2c183150ab6139a5d4c1db030d2e9e11c81848543086c150821e8bf709840c244bf800a083410080948837097c21580e90bf6027a20bc41b097e105a5d2c4a302b12e8e21a842d066507560ec81d506052e861e68a2394460c522adc6750d710c86190855a973f0ff41e64b9d825a046a24fc2d30946055a057c3bb015d022e101808b015911c624f82cf0b9108fe2488470835308fc0d481848553060c15481849713160c5c484e697370cec18a4471885e11c25becb7d16892e6613182a281af0b3406b849d02b1026604c80948547081c151830294a3059c0b48a50972f010c0014b95832e062c588cb110c852e4e0b3816901752e460b58169005d2e3e29f83d68aa70ab427c855315452e362818505055a2e2e23d85bc87730ee428682050a552e2633f86b886bb0fb4551831f07ae0f641ae849108e11876068832b0c3a1a025c3c5c50af12e1629e821c9707282c50683290abe0632432c01310c92e0629e821a96ff2c6c5bec56d09b12dee21885968a6f102429b83d68d4b09c43524b7988da2dde37685b48baf066c27385d7031918be31780e696eb12742ee4b73887a16625b8c37f06392dbe2908b6d05a214425b6c5210a292dae1c08af58a421412261c4c315e904d626181348807130c201444d89861132143c4c3050d11c62618470956f130c55b41f7898607da535c4c314d529ce2618a7289ab130c26a430389860c0a40bc81710c5200e07f88028d9f1a6c36746158026185418a4b69858217025b3c80b10b203f443c482f88a20472413c7bb105e040c4134b65814600c25b1c19b03152c065808abc902f220407e88168627004c1894a9987c60c52518c12d018124a609e81e1012d0326425883f01921ea21f7c3ef07ad245e2ae85c2862f004c18b46bb8332062a325c01315311766518818a8baf28bc35d44c39252130c325891689970914110821a898717642eb84cb09860f1c29e85a70b4a0a2422a4b4d969a146a5b0ca29065515862c1856096bf06440e68b5296bb0fe453c4b5b838218fc0bc4b59808217b25abc6ed0cd12d5628f885501392d4e009817896a31afc5a7c6d30b812d3636286fe9697188c0754b49871a1a4c37f4b478cf20c9a5a2c2670b2d2d0e09d82ab017d2d0623c82a5027511662378458966f14f459b4b3f8cf60c9a271c58309c52cf619b84f496770fec1954b398dda1992343c2490319197e1fc844587ba0f5a13dc27b088a1a1c32f4b378472087259ac30914d92cce1848a8095af160c27345478b06151a119c53d04662b5a598c6d50c8d2cbe0768030960f0ffc5834b2d87f60ca2595c3b906611be637c85c0965308ec10d4b27847e0612592c3cd066e0fe41994b2387f20caa590c35f063d100e29d83d907ae100c2264b1f87222c1258ec45b062d2c6e133859495332a641894b01960218fa58cc35306652c5e0cd818c87d70fac1ec4b1584e21652589c1b10b291136224844d09a92c4650e8abc961f17841894b0d8266046a585c00d0ce12c261448a46826b04740b3813509a92c1e12480d0960b0d341984b0386a20cc255ec19715792c0600585ec95ff09240c74afd8c6e0bb257dc53d14792be60f1818e95ef0d441994af5863e0c74216847509a92bce218859495e30cdc1ee831e8433088413a821895df0cec1944aed8aca15842e782bb0e031c042e04aeb814600ca574c0ed00692b9e1a1832895cb160c2a44ae3863a2a8c19b83dd15c30ca4514ca2907992b7e0668add8c3617a256dc0ed005d2b660a5809095af09fc10e428785020a1c1814ad5887a02fa2cdc59b09b12b4e166815895830cf41944abf833e2af6005817895731a6c31f4aaf801e05e2547c049149d29e61f183cc94e303b405d47018d1a1c02534c2450ac90f8633783e10975296e29e8289043929662f18a0d0651291e0248ad28fc316fc2b046ef8a7a087a374c51b045b1b1435441f7855208b20e9c1f703a51b7e0af8a5a8d9b07dc53c46c787622b0235ec161155d1ade2e88a8e8d6b098c53846b3809629a2357c15f148d0c8618283208d4f174455c45438ba6150a2edc5db0fc1)) (q (ReplayFast.packedGroup 6 0x27407e877903fa1e1c0b381f5104e13f442c84fb15fa205c14886a70dea18d4095401f82ca2fbc04e80fd0e760a443d6815b02ce007c25384ad0846109c215842910ba216c40a88570ade2f7c402866f179d007e0b28bef013a03f439d87ad02ce049c12b825f04b2210440a883d17c2201415c881715fa16a435386f50dd61b4c16a848b10ba15cc00f8be30f0d0b560b5816517de027407e877902b61a341d985c30f0e157400f42b989a20bec2668abb0a9e2f142de412782d605945f7809d01fa1de414887ad09a2056c0b384d30bde19bc33282ed0d8a1bdc522862717d2215c09382b90cda2bf4235846716ce03ac42d84f9002e0c643c3836f09b6290a15ccbef013a0a44252851b0f0e0ae40b5816517de027407e877902ce13ec55a8826857316d440b412782d605945f7809d01fa1de41488167075a0ecc5b3878709f22de440b409d8e86027407dc53309b102760b487b50572205421585d305ce03ec0b5878502ca21343a18bef02b6059c17d84cd024e21f4317809d11020b042de82bd8b362012093c165109a1d0c5f784c502ce0bd409382c1057a2014437850b052f172c52985cc824f05a43da82b9102a10ac2e982e705aa03ec0b5878502b6059c269830106ee136c29582970cde049c37b886b00a222b403684f917ce205a14bc1690f6a0ae440a842b0ba60b5407d816b0f0a05944268bef02b6059c0fa81f310d621bc14b84fd0a16205c43c880508da16dc1d6848f16ad0dde2e986b70b12220437284fb0cde07d443542b985ce0b5407d816b0f0a05a43da8bef09a20bfc0ad82b906ee22242cc84db148621f42ed84e910ce00dc00d889a86ef2fbc15c82e705aa03ec0b5878502d21ed40b2884d0e86056c0b38bc310e620142e7837710fa07f404e866f095a109c37b887b0b6e153444043778e862f0c43f42e785aa03ec0b5878502d21ed40b2884d0e862fbc0ad816705ce095c12f82590fde20544388be1100a123c1bb854f0aa2205c43d846d084e16dc2d986f500a2014c346886b16ce0ecc27e887c86ef05a43da825f102a095c3f7874309a22dfa16ac1690f6a1d0c268854105aa095c12f87ef16fe205216ac16b0f0a152c43581f501f605a43da8bef02b60b5425984ad08562ad440a863505720bb216ac2fb099a150416a88810b7a05ac3c2854b10d605a43da874317de13440b281670d8e21dc1bb846b08ce2d9c43d831907ee18c629d84d886ef05ac3c281690f6a152c43586c710ee01440fa854101f605944268bef09a2056c55a8aa10c6218d400d862310ce039c3528141102a174c17642d582d61e142a5886b00a207d40b487b502ca21345f7846d06ee2054215825f0d5e050416a43778a8205ac3c2854b10d607d41bb887d0ba203ec0b487b517de134417f815b0b320ae42ed84e910ce21dc12e8be905d9152e2a080fb02d61e140b487b502ca21345f784d105fe0a5c40b85d108da049c17181f903fa219c43e85db09fa205443c842b075a014c55486df0c62050c31180e6824f0a5c40b846d02d61e141bb887d09fa21e41d68053024e05ac3c28297102e0ddc43e84fd10f203ec319812a86ef11b42e880fb02d61e140b487b502ca21343a18bef09a20bfc0ad81670c5e0ecc40a85990572136c28f86c90d961b14309866f17e2095c43387ef0d4a2f8443b88050852123c354429781f605ac3c284fb09fe21f443c805308d60a5c3198aa8852f05ac3c283b3024f1a2c1bb40fb97de059442680fb0e860bec26682dd05be0a6c0938297053e21ac438888109f621f4475854b0a8229342de48eb82d61e141d981690f6a13440508a910c26109c21586c910f6205428e84db1799152e435887102d61e140b487b50e86006c00c88670bda05fc31f817709b2152c4754bf38b6e0eb45ab4a4383fa0ecc521482382ce05ac3b287fd17de07d40fe87df09f61e1a116c3b3045a147a2f9c3ad00a617cc33445af97de217c5e1854102ca059c0b4872310e6201405e816502ce1efc16084871006117c41185ae90bf2f0c2a08bef02ca059c08181090e4221cc4028485056e204c3e782930b62208e5a786ea902705a40b380bc8f0f05940b3881301fa217a00fcbef09a20bfc2cb87ad02d605a427584e9006e208c44e801b003e1e1a411c16502ce1f5407e882290ff206443f4bf18036097405081270cdd21fe26882ff0b2e05ac3c281690f6a13ac2748867006e006c44e4873898a0bd440c85c8902b2fbc40a887e902f2fbc0b28167102d20fe15b85c2902b05940b388148fdf2fbc0b2816710e620fc07f87ee97df05940b3811f11ad2fb6290851297d707f428d46e983fa0ecc3744b698b1613c25a5c58b09e519ae5a5866a8b5717342d585ca8d7b059c0b2872102d21e34211842b0f8e15bc3e644dd8c5203aa0a3c165065a210c26e891a8253123c5b4409d828e0ecc0fe866d05da04a43098627013a04fc073414783fa051a317c1fd0856097c14f86bd028f051c0a1862e8d7b0a7c23683b303fa10ac12f866d02821af215cc74302ca21340b382c1057220145f0887297d3189c2148bdc97cf11b42db4bdf89a2059412e8259104620f42a886a4979f134417f81650e061bdc2e1855d0b2a15042a68bde8adf134426282ff05ea15bc5e7859497cb2f844024be382ca03f40b587790522134417f8abb0b2e) (ReplayFast.packedGroup 6 0xbfc5f4884309de03f204ec01f17de00dc07f8165020605a43d4816b0ee2207c00d809d17862e4444e409d97de007c01b810302d2059407f88510e66134417f859509b215b42b585350192037c468407187660ec442784e9108500de00f8bef09a20bfc0b58167020a16bc04e859900e2042c430875d006e03941d983b10ffe13a43f940e582d6059c3ae87d3003607e4093809e806f05ac0b3875d0fa6006c12e81650f7e0bfc268859909b601bc09f80730fee00dc3ff851f0d92189c0724037898a05ac269816909d2148401b839f111a103c199412782d6059c3ae87d3003607e412e82ff09a2166426d860f0c26188c364851d0ffe13a43f9842901d5042e17f84d1003e16bc2cc84db013a15745f7816b02ca059c0b481090eb21c843c681270f72006c08587cb09d2148401b8898821705940b4816717de007c084878d02d61d6400d851f0d7e1b24369810b0d7a20fc402410b8c4e0974075407197de007c08282ff09a216bc2cc84db02ca059c03886a5028a0424390810a828b05ac0b2815b02ce21843ae87bf0ffe1fcc08384870baa07f41d9851f0852007436486130cc21a34050834b08ba116c008867082170bfc268801f0b5e166426d8bef02d605940ad816702d2042c08487590f1a1f2c3e085d503fa0ecc28f8429003a1b2436286130cc202841a58011000619dc09386a908ba2c72093c01f17de05940b38485090220142b787c6820b05940b38bd502121f3204ec01f09a20bfc2d7859480e3007c26882ff02ce01c440085af0bb501c600f8bef09a20bfc0b2816702121f3442f85da803f2fbc26882ff02d6059c00f872b0ffa1d9403881f903fa1f543c3809d102a176c27580fd9032165a04ec01f00e22fbc0b387fd02d61d940fe8787013a208c40b81f50fbe13f44058469075a0b8c17581650f9205a43d0872b02b610ac07e80e9018a050c3f8868d0dea150c3f6821509b103f600f80711046205c0b3816b0eca07d43ef8bef0ffa07f43c384fd101611a416f8b770c4102f609f8145154e03a204ec16702d61d940fc87d502d21e8417f8301002e007440384ed037501c60b28167003e1f240b487a102d61d943fe8bef01fa0274037813f00e201cc3f4880d024e02f416e828d0fda0ae440a842b01ce059c00f809d00de05943e4816b0eca01c43f48073101a049c3fe8bef100a051415a8b4f0c3d02f60b2816717de007c07e809d00de1f240b5876500e21fa4039880d024e20142e78145027e1ff415a81690f42134417f815b017a052440a81050cc62a5c36986230b8603a42ae84270b2a153440741498856097c333412786020bd428781ee817b059c00f81650f9205ac3b2809d17de051407e87fd056a05a43d0872b02b6006c00e87d5100e02f440a85d304be198c36981270b820af204ec167003e1ff45f7827702d2059c00f87a101fa05ac3b2809d00361f5400e8807017a205412f85d30ffa05943e482b50e56056c33186d3024e166c095c53d0b59049e0b3801f0ffa05943e482b50e562fbc17d84cd0b7a21cc402848f0b8102f60b4816709a202f4352409d81fa02740b3801f0ffa05943e482b502d61d9426882ff02b6027c3098127025620542ca810515762f0c3f6888b051a0bb2095c16702d6007c3b2809d013e184c3fe81650f920ad40b487a109a213140ad85d304be106c17680c3018a031c14687f110221fb420a82151469049e0b3816b003e1d9404e809f0c161b4c30987fd02ca1f2415a81690f422fbc2ae8127102a106c06280c702861fc440885c30aee2012093c0fd02ce007c3fe81650f920ad4395815b020a049c176828d0fda0ae42b484d8824f059c00f872b17de05942e782bd111504160b48167003e1e84395825704b21fc43f68be1057103f604e8167003e1ff45f781650f92041415a816b0eca205c07e84a508d211945b3880f024e20142d4812b0522027c30581490da6245a148c16902ce1e840b58765003a00644038b0f03d70c64481414982ce007c3fe8817052617440b287c9056a05a43d084d105fe056c30686130dda0bb42d8825f0a82165440a412b82ca059c00f87c902d61d9418082f500de01c43f481ef003e059c0b287c902d61d94039880d00e21fa45f78127100a02743fe850d02522d343c3412782ce059400f87c902d61d94093880d025601c43f4850f03d504ae00f8167024e203440b80fd08ca203c0b28bef08d22d9c25287fd0526174404e87c9056a05a43d0816b0eca1cac0ad88530fe22f8440a825f0bde0bb42fc8637013e052400b801d018e201c408832d06cd049e0b3801f102e03f4232880f02ca2fbc2348b67094a1ff414985d1013a1f2415a81690f4205ac3b2872b02b601cc42987f117c2205412f85ef0bf21a4c04f8017003a201c1b38323071503f640b8167003e1ff414985d1013a05943e482b502d21e843958bef09a20bfc0ad85b50dd61bd437b86d30cde095c12f82590fe220543f68be1100a123c2e1868d0aba109c5ec8594813b059c00f87fd02ca1f2415a81690f4205ac3b2872b17de13440ad84b7095e0eb41d98b670f0e13f427c8817053a16d437b866f04ba095c12f87d50fe220542758b7c803f2fbc04e812701fa09e400f40fd82d605945f7809d01fa1de40b385d50ba21e1c43184f909f6216403680531109049e0b5816517de))) (q (q (ReplayFast.packedGroup 6 0x40c0b5875902d21e3412f8075104e10ac03887cf09f61ba43e54075851e07d43374071806e2fbc00f8019020605940b4816702121e3412f842b02d61d642e9815b052616d433786f503fa07d434687cb104e0eb427e87c2803b00dc5f7801f0032040c0b2816902ce04243c6825f085605ac3ac85d302b6121415b801d0f9e117c14985b50dea1bdc346866f075a0ecc0fa87c30f9613f4413401d80320adc00f8485006e2fbc081816502d2059c084878d04be05ac3ac85d302b6007422e87c309f213fc3e5882703fa0a3c37c401d97de007c00c81030212006c15b8485006e05940b481670f1a10ac2e9815b0e01006e0b3816b02ca1d641d683b30f8613e43e54019806e174c00f8bef02d605940ad816710c210ac12f80711786007407f84610ee21ccc4398805090a027400f816502ce2fbc0388bc3003a03fc3998873100a12140b5877108c200dc430842b0ba6056c2f9801f17de007407f816502ce01c45e1873310e62014242816b0ee204042308541006e218412f842b0ba6211400c80fd02ca05ac3b8815b109e0ecc335401982ca2114421816b0ee210ac2e984d109a6005c00d8019103e17b45878105017a0dbc36d83190d3e0f9c424401d80e22f0c5f7801f10c205ac0b281670eba1efc0838075003a00643f980a108ba116c3fa8b0f03d61fe2050c01f17de05940b387bf02d61d7443080750032041c2f6801d003601c45e1872310e6201416084870a8200dc12f842b0ba6056c05080bd0dc61b94346866f075a0ecc3fa87ff09fa13e414e40bd8d72097c21585d302b6162437484e48143059c0b5875d17de007c4308075003a1fcc00d87d303fa1ffc27680c880eb05940b38bef00e22f0c3918873100a007c3df848702d61d742a0803710c2097c21585d302b6028407287ff00ea0b7c0fa87d709fa13ec3fa8bf3100501d60b3815b10c205ac3ae81650f7e121c07287ff058201d405e40e583fa0ecc05e40a197de01c45e1801f08822ac4495407182ce007c5f7807101fe041c43082fb099a039422f845d08b6110440187f90b7a049c5f7801f00e203fc0b3816b0eba02843ff83b303fa00dc430825f0856042c09f80e90c4a1b1428d412782ce1fd4391816b0eba007400c87f3161e136418c853b1201042e0b581670eba0ecc0fe85f481cb05ac0b3801f17de01c407f875d01421ffc243803710c210ac2e980e481930bfc1808017037502860b3801f17de01c407f8487006e218421585d302b6049c08587d3019212ec354868d0bfa18a434586f5028a1f5c050812b0fe90516093816b02ce1d74430825f08560bfc18084fb1006150c3f5817f01d6005c00e81bd09da1fca050c16b02ce1d7426884d303ea01540508379002e007418587f309da0dba095c12702ce13f427c829d0b6a200a064c01f17de01c407f816702161f4c0b5875d006e218412f85d302ca0eb41d383b10fea1fdc3f984fd09da1f5c06481f5100a0b0403a410b97de007c01b886104be10ac2e980ff02ce05ac3ae815b10c2121c093810b075a1fd427c880309fa0a7400d81f900ea16d40a086f10c4603a2093c16708be117440184f90fe9042e00d81f9017b02f425d85fd013d01d60b581670eba056c25783ad0fea13f427c829d100619bc37b85b480e300dc5f7801f10c2097c215816b02ca059c3b887bf08c201d440f801b00e2042c1d683b3108a213c07ec4fd104e0a6c0288aa080e3059403a881f006e007c5f7886102ca05ac3b8801b02ce1efc230873304be10ac17d84cd09ba1bdc038407582ca1ccc0b5877117de059c269830100ea2f5c0fa81f3104e20cc27e8845075a042c07e850b0a5501d600f816502ce1efc230816b0ee200dc5f7886104be10ac2e9815b00ea2014242809d1086041408583ad07660e9c422884f108e13f427c83b9104e200c419829b0b6a0afc59c410b97de007c0b28167100a12143df8461006e218421585d302b60bec266868d0dea1a9c401812b0b7904160b2816b0ee2056c26d84ed0209027600e83b10cd501d600f816502ce1efc230873302d61dc401b8bef10c2097c21585d302b6027403a84db01fa0416116884e81fb131417a8521052d01d60b2816b0ee213440ad84d306020394427852b01922f4c28588470bee12ec419868f0c52137403a838f17ba005c191836d108503960ad86e8813b05945f7801f10c200dc25484830902211c425809d0192213c0b2816b0ee2097c21584d109a6051c5f586c90d962fa426e8bdb1085032626983010a1214aa04ec1650902212c2548733098a0bd426d809d0a3a213c29085cd0aea136204ec16502ce1efc230873305f6133436086ed00e31a9c401859b0b7900de00f8bef09a20bfc0b5816502b6059c0b4803701fe118408187710f521ccc428809d01921a942cc85db1086136c038884f0852175428f86c917d21a3412b848517ca1fba064c01f17de00dc07f816502062144399846102ce15045e18873102620144018485053e16dc37586d301920b642e040c98a8200dc5f7801f020603fc0b288511026200c14f84610b6e1bcc36286eb0da6059c5e1873310e62014242809d02d61dc426882ff01920b5c2e1855d0b2e136c27580710a3a213a064c541006e2fbc00f810301fe0594428881310060a7c23085b70dea02740b2873302d21ea40b5877109a2) (ReplayFast.packedGroup 6 0x184065417f8992169400a80270162060405980ed005205741228179000e0c1439c872d0e6a1cc40b788d3118e236c022830f024105e63978006802b00540b1815d09921dac2d2824501da02c4059817914ea1db40df8771054a04ec188847d0ee905e60ae81630ede1dac0b0815f0ed206040b788d31166231c0228bc700c31864303862d0df601fa00ac16302ba1c2400a80610ee901ae0b788e2802b05740b181790ee20a9410985a504ca13241b8806b0072013c122801701da02cc3bb817f0eda0054188c16302ba1ddc1b8802d0ee60c6c113c30d116a078c476401582ba058c3b7876b05ca0b843b4818102de231c11381210cba0c4400a417f82ba058c3b7876b05c2056c1228a750aae1da40c0877b02de05fc2d788c682f313241b8806b0072013c0b1815d0ed61694132815b048a06fc3b68a750ed203b405880b3026e1dbc0c087770aae05bc3bd88c702f216be18881208993169415784c90b4e017c2d6c16302ba1c2400345a789620b94170816302ba04ec05880b308fe1dbc3bb877d0a8a169a2d5c54509620b9417085a78cb616da2d2c16102c605743a685a709930abc03185a5099204ea2d3c16302ba05843a687a50b4e1ea40df87a70596080c0f445a782ba05840b1874d0e32084c2b5805b000d16960318a7e8b4706fc3d3456b968202fa032c0650ad515a6017826309290f1641d88290ad22082108c3c5042115a60b789c0834b06940c1423b8a6608ec2b44495855e0c0c10384948b3708241068180892b0824017412195ba032a05bc213024e0f6405b811f0242012c06b427784c209da237c5b91786169c24a846f08a90936126822f0435166605c80bf08f204ea10ec5330439162600581970bb205ea1ecc53f07b115d6129857e81bf14dc2048253006e02d406f426b84d603622b7c24b045e085a1b7c11b059a087a04ac09106de02522b6c53f043515ae23e813a842308440564569973208722abc2cb040a0c0a2a7c5210a9b141428082b108ee16f22a5c343167d150e18f8aa3047e0f621aac355165613c2295c1ad174d146e12181848a1f0cf40cb888284db10b41364291852213da286c5e314162be2285c3dd146113ee5af8ac289f30c1c50744ed8b72169205ecb17159a02f21f4c33707d113ae02a802289bb0664568445f8a5e117a25dc3e300060eaa25bc1e1070a2db2259c52d176512be2dc8506895b148427844a987f6122a253c5b90a0512961c28b6088c32834505832708c2062a247c3e315c1122e0098ba0890f0cec549839e890b0cec0cc8882819705740b080ca8907064427a446d87f60f32175c01105d511ae2dc850088d3289c1e644678a4213d2230c1911679117e2dc855888b700fc4a8442b808225f2214cbcb08470f8c1d543a787c60e9a20dca2f031907e657f83ff03f11056314870285bb004416e440f8a5a162c2ab44058b1615e21bdc00d068e2c3a14dc37b05350fa61b8831287770f8c5cb83aa8773028c03443b18d361b5a1d6c2cb03d10eae34e8677074f2c9418a426784ce16621c6c5f70d1e0e321cfc33b05390e2e33d829c86f3004c008895886ef003c01f81d114210dbe250815486db0e145914367866e00d2199c19902910cb60cc86390d750bb61f18b9e85d700f400142e787fa0f8c514829c85c700bc52e803485bf0f8c5cd42dd807a17b216cc2cb0a250b5e0cb82d5951a05ea169c5c50a250b06018802f066e064432542bf867a0f8c14f42bd867a0c9a15cc20306050ade1fe832a856b0ff42f28b9e853f0c5433c829d87fa0ca214dc38109a90a5e12980dc8527133426883f7172509b6219842f0176016c018412584da1662033c16702d6019a087c125021d0a460c8817a851f2e7c006833d14450a361298a8684f30cf4587427785860c0a0eec16902ce02e2099c1330605075e0ee81d7060509660cc8257849206345988a2a845b10141f483d6842b2d1c18a40e5867603920fcc645079907d61ab833283e72b3418a41ef83320cec30a41eb86e20c5a0e9c3f9020d071619e81970c2906f63678548837300345d541b7808a071209ac049026905fe1d581d282f30eac3664149801e05e20a3c2630bf505161d98bea82570fd418f41278a7e0f6a085c1b905fa06da084c5351491041e29a8b8680370b2400d4105886e2f32081c2d31749040621d86a481ff09cc5b940fd8a7e0872074cb8309cd03961f180c9965a0fec51440bd801a0d1c18a40a1877602b204ec52109e501d619d831280e303b454e8b7501b100de29c82530435007e0ff81e8803b0a9c2cf85bc8037168c24a85ca803313140b2816705ea2fbc00f80190206042400e88050036129425484830f8a00dc3e782930b6a1bcc36285ab02ce05ac0b287590a122fac3e5403782ca059c5f7801d100a007c00c810902061c842cd82fb099a21cc2de401b97de006413c816502ce2fbc01b801f0032040c0b481090f1a10ac0b587590ba601c43658075104e0a3c0fa801b095e117c22e87cf0f8613e428d87ca80371bdc0b2815b02ce12ec2da801b0f9d01d60b3816b02ca1d640ad807509760eb41d987c309fa1f2a03ac16502ce0272038c03717de007c00c810302ca05a40b381090f1a097c0b587590ba6056c03a882700e2027622f845d0f9e13fc3e1407197de059c0b2801f003204240ad80370ba6)) (q (ReplayFast.packedGroup 6 0x1c5c0ae878d00c2001c0b1874b00d600ac1e1878f011a084405682030f2606fc3cb85dd0946128410985170f2a166c0b788e8811b057c0b080150e2e018453688b9036e2352035c16102be005438b815d0f1a018406b879f000e1e6401a8a750f2606fc3cb85dd09421e74197802c80c3057c0b0801502c61d2c0ae878d01021c5c003405b864a243a00ac015059a016c03582ab02b60984181808d014e02c408881790412084c03080b28163055c25e813a811b018400a82ab02c2058c10982cd02b609841818131092a02c2043c11102ad01ae030805b002a0b34091811500d604bc2cc814b14c901ae08a806b00c200540b08163054a021c38280b1011a001a043c06b00c2021c00a411580d6018402d8015059a05840b1811505f20a941d680b1015a13040ab81110241045600a812300d6018402d82cd02c2056c09785990606044408a8117040604c6100802e824701ac030805b002a0bf413182e3024604be089856a824700bc043c087010202ce0b0812081631d4c3a881bf0ea901ae030805b002a0b340ad82af092a0bf40a381de80c30054166826501a60184035407f860a140c283847d077e0e0a035c01500b60b3413280d302aa12f409d80b1054a2992030c1130162299202dc015059a056c02d826501a6018405180ab0266054a030c01500b6034c1668061025a0552030c01500b6034c13282cd02b6058c24b84a1093a04b405880b3026e054c1ea8303141e286438884bf0e261c5438781ff030e0f24385806b0e19016e0b0816300b6028c0238705000d016e00a8061015601fc02d8063015605841d68121822a045e003871b037e1c7208ac71f000d01fe166811314e6092c0a94061802a0b340b0815b02c615a4017875104c629d43a981bf0eaa044c539849f02ae083c2508517123d00b61928904802b00b40968014805b058c0ae8161005a1d3438c801500fe1e94104806106ce1eac5408a5c80c305840ae802d00c2051c0b1874d00fe1e94104815b055e29cc0bc87a70e32005452b8a7b14b62a1447c81e3118901fe0ae8161005a1c6400a811514fa1ea403f85a2822b0734030814702c605740b0802d0e9a1c6400a815b03020aac0bc87a7037e29f43d44061802a04bc030407f80fe29d2030c015005a05740b0871914fa0054016815d02c2018403287a502c61d3438c815b0f5206fc3d3817904c60d9c3d58a5d00ff29ec5424065855e077a030c16302ba0584016874d0412080c3d287a7037e1ea400a815d02c200b438c8a7c805b0054132812d026204bc07680b1016600b4090808300ca01841798a65022a05d2030c015005a04b40978121010601940ad826502f200a405980b101ea04c40ae8a7302e2018408b8123078229ac04b80ac805b02c40ae81630ede00b43be80b30b561dda016c0b101da0054097812d04ca058c0ae81730e1201fc3b5817f005a061453e81df05e629920bfc16302ba05cc03f876b01661ddc38480b101da0054097812d097212d400b877302fe0c7c0c285ad14fa012c35a84ff0eda089c3ba417f83be082c10384ff0ef61da40fd877509be1b241868661069501fe0b1815d02e61c2400a8a7d039a058c059815d0eee02c43b7870901da00540b082450ee206fc0e1876d0d6a1da40c0816f118e16b453d804b0ef222cc03f86090c36033c1fc83c907aa238a0b9c0b3016200540978131025a09940ad815d004e00a40b9818100ca05e40ba811500c205c20bac117000e0c140ba406182ba045418f817f02ea01820bcc2cb057101960148027016604c409684b9096a057400b80650096084440d8829105a20c426f81790696198436481fa82f30c2c186882b02eb0f041c14173841204840ef40838412077a030c173061a05d200ac061002a020c032c15d016205e42d682af0412018c013818503bd0056030816102ba005405886b0802b018400a8065014616b2032c061002a020c05985ad015200a40328117839a0574013802903020c6c0bf811704560c3439b800684571ce400341178e6a001a041c06102ba05843584061802a05840ad816302ba011c03081170e9a029c04187a7037e1ea415282770ad505c642181bf1069045e0ae8061002a05c40418265014e29cc02380a9005201940b98027039a03b405880b303020c6c53282ef059e045c09d847f0b5205d40bf830d078905fe45281d111b505d642481bf107105ce41b81bf108905c60308015008e058c0ae8171054a0acc155877d02ba058c3b881bf0eda1dbc17282e101da02cc35a87770ed2151414c816f0de229541154171896a12c417282e102c6057409d80b1016611f423f876f0eee1dd43be854505321bc452a86a104560f9c0b7830d0ed200b43b94061802a011c0b0816302ba01843a6876b055e169a030c015008e056c0538061055e077c08b813b028e11fc5398303059e16a44924121804e02c40c2406182c205743d2802700c1019623e838301660c7a030c15d02c21e9401c824500c203b4466406182ba206c09080610306237a030c15d02c21e940b980b1104900560ae82450b4a132400a8027005203b405880b3030205fc01c805b00c220a44168065063620ac18688a51192236c065c00f024101961e0806505f202b2030c15d00c2074445180cb103a05c409040cb82ea0482030c15f02c6057446988b3118e) (ReplayFast.packedGroup 6 0x2ec1ee803902b60dc4585889282b705ac0b488fd006200bc0c8833702ce29440ee80bb04420f7430a88e0828300e408e405780ae1d42081c16b02ce05a40a4879100aa1d2a036c8fd0206004403641038166050449388d7095e040c1494143828605ba0a4c16702d21e6c0b581690f6601443ab414382d605940b381430f8601443ba414382d605940b3805700aa1d620a0c927016612bc5c980b300da0f740a085050a4224820a0c0b305d619dc0a088e1062a060c19b815e828302cc0b082dd0c7e0bac33b815b062e0c541b98375110e248c48d81d106ee05241a2816f044a088c0ce8143028219b2036c16b02ce02cc03688a882e30ff4541416f82d605940b3882b0f76014c3b5416382d6059c3c4886d00a22022033c0b300cd058606988ce82bf0bfc0b5830102d200c40dd415d833205da0acc0230bfe177a0abc62b031d05562f5818a821b05940b3810c81a705940b480d901a6051e0aa8018819f051c06788f682ab084c0ee41538cfa1b545154147832e066c47341338ec61e0402b878a81a710fc262816502ce13340b480d308aa114c51b8a870096091406d83f9026504de52888e48267244c47988bb0be22be2098c53f146904be009817a82471a641e540b182d6059c03380b100d1034e0b2816702d2034a090c16702d20fb405d41198016065c50a41178c220f3a08ac16b02ce1dfc02b875e82230c1c26c410d80960472081c28908a2006206bc3071499032e0b58165072e024a059ca5101960c0417d81df000b05ac0b38069000a02cc26c40d584ea2e12069c0db07a602ea065c0cb05f60c040ef837f11f9033e0cf819b11b1032e26684d3061602c41c140b583c6062a058c1db06e213f405840b389a213140b282fb09a6133417a853d0a7e114c00c8135051502c60e688e1016205ac0b482c08163224c47082ff060206cc4798bb7066e0d1c27a891a814314e410d408f840e06ea046c2c90515022e2998b28811310dc56a408586762a52035c1850546061a030c43b16350176218812480b710bc5044033885a11dc26a402d876a00ae1c1847b0a0500a613f8b84804f0234334401580660b34015826501a600b40b1801502be0914013870704aa157403784b905b612ac003808f00961d7c0aa84a30ece2d242e1402782be056c01380290146029c04480810606001c18383090e4a1c9c154805b064a1ca424e84330825016e46588a711ba00fc065403382be00540ae802b02c61d6401387b9005a181439084b909560174348806100b61574042803300d50216390806f071e01aa02dc15d02be005401681630eb21c8402d806b80d61f1202dc05d0d221bf400a815f02ba00ac0b18759004e1ee4016860500de12e425a82e505b612ac00b805b0dc2161c3e685c3071e1f442b8803280b71a141a4805b064a170c3e385770fa101760ae815f002a005c015802d0c0a058c3ac80270f7212e425a82e50dba1a0c04287c500ba016c3e8855d0ae21f342708586810b057c0ae872102c61d64035c085000d0186390806080bb1a0c36e801502be057401581630eb2009c3dc802d0c0a01bc13284b9096a0b9416d84ab002e016c2ae85c30dfe1a4c1c783250f8e02c42b985870f99016e019834909b613843e6843d168900ce1328323064a1f1c06a84330832105c12a849105860f6405a80fc805b00ac00a815f02c6057400b805b005a1d64302802704221ee43e584df00661f14050808b04121ef43dd805d0c9e1b0c0fd405d85d20b940d081a303c6074444f403389be05740af84b9096a00cc3e881fb059e0994364866106920c943e380d50aee0952019c4df006500b602d802b002a12c417082db0956057c0b182cd01a6035c0ac81530982125c07c802d00ba1c1c3b18765000e046403540ad840a0eb2019c4b905d20b6c2558b510a3900b601580d3059a054c0ac80d709420cd4260810300b600540af802d042202b453f82030a2e00cc05987270fca1f6c00381bf02321fda059c325121900ce39487dd0fce001c0df81190ff500b619b802b01a60b340ac80d709420cd400a815f02c61d8c3af8325006622dc00a815f02c629d4016875a811b1a8c223406b8eba099453280b504f60f243b0405d805202b453f872504061f6400387e3037e04643f9405b8056016c02e82cd01a612840ac405d805600540af816302ba1d643908605004e1ee402e806189b613843e6843d16f901760af801502ba00ac0b18759004e02ac014860500b6005c02e83ad0f7a078c4608467118501760af815d0f7212e425a82e905ca068432686510c9e1b4c33086c306920c8c0f8815f02ba1ee416d84ab03f61f2c284808c80b7016c0af815d002a00ac0b1805d00c21f1c06a80ab00d502c626d84e10f9a15cc5bd408d8b821f42035c15d02be1c84536816300ba058412283ad0f7a01ac45888af008a033c30c862d021a06fc34487ba80d7078c4784061859a034c06b81530e5229b202ec75901ae1d8a02dc3f9066a00ac00a815f02c6057402d87590c0a1f140558325116e00b41d687bc80b70fe419a802b04ca00540af815b02c60b34069815902a6125c5238a6d0e0e1c9c01480ab0e4a0a1c02d402d83c623ba015c01500c2057c0b0815d0f1a035c3cf81630e961c5c003802b0f22082402e80a114ba1e74197802d0f3100ae0b0815f002a)))) (q (q (q (ReplayFast.packedGroup 6 0x24c2172c197025d03760c0843101b9051e10081b4827f04fc0f1814685c71b4431d41bd87c606f453c405d80ba15ea170c221043609141344153849210040a98aee85b7299c01c82db0d320e9a16dc0390bc10816076820485af19d434d8b2505310b461f183ff153d0ac61588acf15cd0b3e1f184a8852f03b414b42cd831e0e14166426994f20ec4515408781da2cbc01a820d010206d41788269010e02e2102c0bf01722e8c10242cd83c20e720dbc23d036d0b2e19e848e85930fe456342c1845a06ea15fc3e506720c520f5c30714ed06ce13182690ad9057e13181b280fb0f740f5407b80922e7203cc04302bd01de03b814701a2187430d807b0bd101de03b8681065601f403c8aca80ef28bc0018077031d08be1118057045e092c5c042bb808a00fc4aa42b9860e29ba074c34303361aac07441fd80160b5a0d9c2010365027e11c81fd174e028404f81868563067c005817a855b11bc1394279801a09e20e1c34f03850aae1038a88819f0d4c06742a98a7215d20dbc3f5036d0a96141836e854714b42024177802605da14dc24302190a66009831480b70edc02d409f84c6027a149c39706610a2e5158ae50b06138c2a3856109ce0ebc23282bb084a0cac2468700850f01144d3427b8932126c28841db81260e640ed41458026051213bc3dd04e50226044859483b70e4c033406d876a076c036822484e708f422f401b84a60144204801b0a7e15fa12fc5c5011909061838a40846f08c411b8056812b011c0518094841719dc3208673141606340978245041500660d6835f003108fe0968a5e847710bc21884ac84572cdc11c810d1701089e0cc82d4820b10dc0828b450435089629784ec844708d401441758a6216840ba421d8a7e04ca109c53b0265084607680d882d70e540b5420f87fe11a458340cf9632033c198420b84422eb2102c47907ed080e11e8bac815b2ef4056851883fb08e453141fb84722ea20fbc24100ad07a619d8b2c83bb0e741b68ac6814b133c32b4091808e052c0488057018a2c32048c04703ca029404841db89260ed403341d785de0be40f441d595ee2c0c1a880ce83872e8c18f41b78a661564182821d036e03020dfc331066a0d3c2068066837703b401a802f07860d920a2c33d032e2a2a073c199025d00960cf834302f618ec50686010d560ca4012802309ca139c210825f01ce0514362862481772d0c05d41b7854e11fc53e813a81a70b442e4409f8586034a045c51f10aa027a002c0050115068e27a84f1040206861388056833b14c41f7417f85ee05fa0c0c43d04e6165204fc3b3013d040627781010b2e14b42ac417f85f20ab41588187036505e62908510819b092420080cc82ef0034008892c82eb0f4c2ac4173893a10420b7c49d01b2105a0b5c39100cd05a61bf8aa282cf065c005815482cb140410581de813f07f404f413387da04ca05bc451150e02dc52d405f81da02e402f82af0b31058e0a580da82c300fc4ae4149892e12740934147831e28e406840cf89320c741da80ce82870c24318414194c2087a09bc2f704d2166209ac42d082104ce09983d6800b001411d4133800a150a091c00502f100ce002803280d700140354121800a0a6a08fc00503ad045e00281d4822b001411f410d800a2e62081c00506b9034e00282a2819f001426140cb800a100a063c0050899031600282868167001455b4073800a07da036c00508e5019e00284d480af00141814053801a0afa028c25317a100660c1831d09fa13d2002c06d000a05bc00c805300ce01b409080030d3a05a40b380bb00a20c641ee8161098a134c4898b9f079a241c1fc86b3065d014e062801880a3032c45d88a900a2032c03680d309a2131426980b30736050c029807302e605840a18057018e05ac0b3813280a301b4182801902ca059c1918051087e047c05989270a0e167c26c405782d605a40a480570205032e00c804b018b05940b3811d00ce058421f805102ea244c1fe810c80a7059c0b1811500aa014c3ed405180a2019e59a801902ca059c0a0405182de000c03380510d3a01b40b381690242045c48540518032032c059806d07f22bdc025804902d205ac55582ff02ce0c0417a81e90376060c0678051003202cc024816102d605940b380c70189032e1fc81610196031c0b4806d02d62aac00c82ff02ca059c18080b3026a06ec0c18a5f019e03163b487b9018a206a065c3f9019604d4059830105ea07a4091413595ee01b2091c16900da05ac555801905fe059c18081bb14be060c06780518f1e1d3c3d787b10f46014445040cb81962482062c0511151019e062801902de05940b3812300ce012c5d8882f1506244a091c175176a059c0b480bb07ba048c489410d82de2a0a062c17502d201b40b580d3098a1344062841315561334229801902ca134c086813501662ec45c983dd028e048c4558895026e026c0e88782824705bc091414782de2a0c45f40c5898a133422981690f6e05840b2885d018a051c43a401980da05fc26282fb099a0bd414581770031019e023806682ff2bec03640cf819e225c4478199112105de090845682eb0484036416f82de01b4002c37f000905be528816e82e70484209416f91c2003c454415f83c605520adc22106ed02c61b8867080db05a40b384cd09a601b41c188fd0162) (ReplayFast.packedGroup 6 0x13641108a4b04362842097c12f04fd0a8615089ec824f14f4076836b024e08ba13fc0d713c104be097818981ae25ea097c12f01ae0a844f1412f81ae2bec02085df143617b4324863f13a6078c4f281f3066e119c0c8812f058606220f9ca99053209dc4f3416583222b6a03ec27300fa2f0c2dc84af04fe05920c0ca5b03022a1a0f7c1d1032e2c4405a4099833207cc26581ee8047152c5b18023070a078404c42e5846e149425340f586c603d45b240c187ba0f2406042518a7a0944142821e855b18fc32482ad05c90bee00785e30c02065c19e8b0109d609e217ac15b006d0a9e11082a7143d08161228204806b00d42364219801e078c2f686490caa2be412281d106ee08640e542db87ba219216bc3e308d90b0e11082a684cb004c1614229844608f455682030b320a14132822885970cdc56b42c783320b0e2f68a1505631924156c221031a0a9e1228b808543066403c410f83320d0c15884cb110504162dc8273020a285a065c10f01950a7e1fd8a82852b148428142918b062bb2145c385066e0bc200ec01d042d09b65058a0d0b8a06340c5824503c204241b68518836f0fd40b481b6830309140c0426989f62baa0fac5350b1616e41568555050a07d202ec05d0211098e01b825300ba0aa2072c27304160f7414c401b8812006a043c0e5010d084618f84ad08ce0fc458a408784222a7424e808684b7119c58984ac81a705e45b6833504f6034a118cb6d08e22fb210dc1cd041f119c1f48af4841b063c0c681e103222fb404e85bf0b02158a102c221044d07d61398231046e154429484a709e6047c52b41b1866e2baa0c0c22103f905ce1838a5282df0fd41394141866e119a09ec117171a061a09ac24314760fd419040e786fe2b8a05ec3fb158101862338061013902865c48b2c810b05ec31d863d141a1aac36886ad051501de1fd834317122b9a01acaf1165900ce019830505e900ce4cf80bd006a027c4d0899d0066268c07389ab0026021403b8989006e02841108227134d028600980e71356021403b898904a6028203bc2fd07c60bb41fe8077056a1a5c34e8971070a185c505800301a2063c01c8928810b0bf407389ab07c6004c1228135134e021424383f9060104d612280a185fa039c4d580130a7209340508221026a262417683fd05ce1a540de8337143a16041484135854203b454e836b07f2015c24781af066e2ba2093c0ab035e00ba073c52d00260bf411e824d04062ab401b824504a226241fe8485134e162c0c084b3053e0a9c19b8057035e13da019c9a101ce00cc4d540e780260b6c17e40339342004c1018245047a299c01c85ed0c92287c4d3858b03ea103c2598355081600ca072cb2f026a2ba201ac9ad017a26844cf82fd01ce26ac01a852b134e049c07289a2824f0bf44d089ad135614ac4d3812713120f1c11c8204824f0ffc1248268806b039c4d589ad1342267c17e899d002600d44d3819900e2049c19d89a2824f0bf44d0899d0026269c4cf819900e20cdc05e8a6700720b444c48b2f15d2049c09ac20d04c606d2093ca67153a0844206808680e32a642ad8ad6806b268400982fd01ce26ac1f189ad133e02f401a89a307f60b3c19b8071048a049c4c482d1056a07e4107807700720e140f0813d012e25c2093cae9049e06bc11789ae80e3268c4d682fd07f60f1c0388989082e09241688741146501c657480ed153a01c410881b1035e05bc11a8173026a015c26382c7017609b40a04035806a02f2073c12704b626844cf821b01ce269a12dc0bd07ba08f412d820281cf066400980e703e6268c18380fa81cf0bf41228bad0442039c0f7863f05ae268a10dc9ad017a267c101821b07ba08f412dcaad017e03cc161822981da095210dc5330406091408889a305fa0fec1e686970da21594086c58105f5037e17b80f6817b037c4d08939133e02f44d5810d013e2672086c2fd0a72086c129898900a6043210dc2fd07c614e4050822105ca18fc31e869b0d5a15242c08b5d0af902f606f89a1000a15042ae8939001a267c17e899d0406091410d89a7068e02f426e82270bae0f7c14a825b0b0a1964114421b8406094c4c489390a720bf40c0828f021906061ee823d081d037e49c899f135a268417e80df135607144d18181022107161fd82ca81bf037c093c0051339037e06f89ab0302049a0a4c33d059d049e0cb82fd07c6049c110821b048a0634324867505fe0432093c2fd07c6071408640df8a66037c086c1111345037e17e83fb0219006e0938b8f0036094c06f810902910c0654e898885ff0cf414c42fd934a050c4d742fb941a282c1948bbb03190be61b08066821b143c122820281fb08e42b6810d01f90bd626c81818a7a26ba01ac55d03ea0d5c01a81b115e612b44d44035806a060427b42f1895a05e42c087e084cf123c1fc82f1020e099c21d874485e31714083843704cd07ce0c6833b03e500c621c84350061022617882f5058602845d6808885eb0bc45318aad0111024e0a7809285e7284c199414982921162133c57904ce15fa12fc3bd06c9043e1a6825f0635030608780c085df092409f425f876a2c12063c53b08920faa040c53b00ce031c20383da80e3086c26b821701da001c1088071010200c2092c539043e086c12f81250af50ba6174800f001224ea174c9570016)) (q (ReplayFast.packedGroup 6 0x251427c8932825b0054020812d09f2278c4c8819901da2d9419b8071020a279a096c0d712c104764f284f912cd04364f484f912d503e607c810d01ae2642086c04f002a088c02883330c7a1ab406b89e9128a03b4114859913ce08845e0405181ae278a00ac05100822ccc0208051002a009e0258a4e802b0054009800b128601040288015001e004c4af812d01ea009c03440c1821a030200ac015023a01440c08942823b0054028811d0302251a08ec11d0302014208ec05114b62a1c110823d048a253416a8191023a19d454c833708ce252a08ec63f0c9228940e0818e821b07240e38b9480d3012c09683b8804f0484025844f029e047200ac051150e091452d82210082012c00a8189021a009c4b18b09025a03d405182d50896113c034819100ce0ef4575402794b6088400b802712be02ac4c78b09039a0ff421f817d15720f42013ca5b047a2a1c122822105aa06440138b0901ea2bac225844f05f1009e4a9802712d10436028815b14b5009e1fe82ed037a043434b4015950e005452d8221009603e4533823d13a6278448489e707c60ddc01389610c7e028c0be81cd047d02465438a5b04c2093c04840518282014402081950a7604cc02081410026003c02881950612068e507895e832b003c0f68305141e258a0a0cafb028106360cb82ac8283050c0a04167832206c20a0c03300a2275402285ed0c9227bc29080b1028208845c08245031e06340f0819105a601820a0c003028102c613985b907ba02c4280415d94a625aa094cab312d5030658081c102cd01460288afb018204a40204095844614f404a41298016003c009806f1286257c0c480f5141e028c4c783fd13b2136c290812904f607aa060c00f002603040204095849a094404a81e500ad04a63898b550e91030606089d301ab2acc4b040c183aa022627c895e80a301040198051011214f451e8223008a14840ae80d1128606244c7838b15920cdc1c28b6d16de068a044c53d147a2762028c03300820114044800301a2099434e8677032201442f3862d041e119c0e683371422296418a822101aa0302028c94b031226541c582ed066e27f457580508113088c02280d713ca148409489910bc6000c505867703e60cdc23384ad03222854343822113d202240d182d2825306240948944831314f4076836b045e06bc053802e82bb14f40e74129832e0992028cbaf0451009e33a869b062e0a641e683cf0902117420f83a9004d0106020803314b62a1c122822100a2002c0078013025206640c68643143a05740e68afb0157296c54382610a7a250c4af8049044604b411f82a50156015a094c04100660144005800f002604a44eb8a8f12c904a654382890a7a293451e8a4b12862c24093811580f6113c569405180a201040198a5b150e08841228227031225fa04ec5b9054608945b481150a0101460a18041006604a40ca897d14b62a1c1448221048a260416a81910a7a28f44bc8467013a0cdc0f8898300c20b9c028896e83e31544139419d94ea01820cac04100662a1c122818980861432094c189008200cc29e8a5b044204a451e80d713a6010c5cb81419422285433b81408253035c4f2411f839619fc08f41198a7603ae19e800b0006296433b83f9088a0bfa068c00b032e17b41588118819b1a1c1248401019a06542b380d101d6105409441758802096208fc0990cbe2bba073cab1033a2ab411e817481970fb406540418286047c4be811f0082002c49a811f008207c4106800f060a25440738a5307f62612106c01312f107c608f8041002603e44bd81f112f107d62c582a3145a15ea08fc11f00822bec0f6c01313a9047e02081ed15f6047a09fc20304c5047e29e800b001e004c4af89430446078c4ec813f13ae1aec32486470cfe1a6c36a81f513ba1714126825100ae047c2928bbd094e0e1413182b7131d07d64eb88fb0aba0fec5968b3b020a0f441a0833f0712276c2208290827f088c29e8323024e263c1fe82ef027e277412285c5049a0944084857b00ae1634293827b082507c61828353000e2dc402641ed8a7a010400981cf947a017606b89d28083010402e897c820b14f4082412f810e001a02ec12f008201720e5c1990c7e1924153817a80bb0a8421581cb0bc627bc02e8521090609b20e5c9f1085614f400185e30bce19dc36c8a0b0ca627bc51e820d13aa091410f81e300f209d40e581418322086a020c12f008205044bf8045033217b45ad8154832701141634141808a000c33b8193130a14d407c8a3d12f207d41328983032226040a08a9883270fec45e88b9008a0a7c5628a59153e02ce2218441074a10941c64041808204ba02ec337167e29641c283f9177a13a4083404180820b1c29e8b590c9202cc03c8af9032a064c12289f51702087c1108285142207340e782e5123a246412289f703da27e42e2805c83db2f2c34e868100820a7c59d846d048e110c220838707c102ce10c853d16b219245e5804103c601e457c8191048a2e0410f8221050a28440e6823704fe28f452981ed13b214842338b6b021202cc5de41ed8cee1a74191820f03e207b44fe873f14f20c9454c427f8d0209fc51e89dd13b20fec0a0832884ff19dc34e820f13fa0b5c4ff4237894e14a411b42198a7a2f2c33b8b590c92010403c821915f2064412289671702) (ReplayFast.packedGroup 6 0xf8c4dc833b04cd02d619b8467032202d2052c4291409019603281df05ee0292079c19d046103c64dd89bf172e035634086d901a903a6063831481cf0ff41fd899881cb0dfc2a78aa281bf148457a8503171a2e2c15980de81c7178417f409d8a42027206ac3fb16760a2c59640cd8bc22a6201dc03b019903460b581be819b026c0ac40cb8296046a063c3dd07c609cc4de40bb84ee26f2056c245059102ae01f8958814b08d407b4081936a26c40598081136626dc4dc89bb0676270411180ad04a2009c02b852505a62ef40f081ff03ca0e1405280ab094e1b9c1228124815b26e419d89bf020a0fec24789bc810326ec4e080e7137a031c29f8309137226cc19d89b114a626fc2c18153131608b42c980810a4602b4160812f036606d4103825f0a0902b64d889b9021602b449e40b3860a29344e04077833601da056c369033621a2055ca87051a09144c583fd02ad00ae290802b15e9026618384d913a214bc4e6404d9752013204ac0151365023e02280328113050c4e840858a7e044203ec015139501ee0a189c0801f0de44af800f136501d64bb801512e501764c580151319016e02d893f0012256a02dc00d002224ba02cc185011e061a028c1f7030d013e2e280ac808314e4131403d8256084201cc26f026d00060008050805f05dc17440278a72093200ac16d0029009613881008037015c0f2852505a5005601380150026003c10980270612068c02040158036016c0138015043a275a00dc02f004e0c2400a804100ea00e4017801b004e01d405b8033002a013c01e82dd05f60bac2f186490dae19dc30b822301ce0ddc4fa89f704420afc5c08599019a091407180ff13f2074c56f401b804e00bc00a80410036264c012830901a100960cc853b066618ec4ca86ab04da266407480e7126e265c0818ad70676263a00dc027016e0104017805d00ea006c29d83090266068a00dc0750332006c29d800f03a2072c26e8603048a01645c08221004a04cc5c0822113ba23fc4a180e7153a01ec4ed40758a76004c08f405d802a017429d813313ad01761848015008200e400a80b7003627e4009830b0a760c241918041009e074411180e7018e08b409d859300ba042c4a48369032e063419e8ad10cfe21a42af832880bb0c2c02e812f14e2064419b82da804f14f40178027002a010403789ed122a244403e89631566275400980990676072c33f867515de0c9c03a841d09120e8c231838c80fb009c00a808713d901ee1fc8084805f00bc020807b00b60c24009800f0112283c065896080f7009c02089e100b6003c27c896280bb03b40dd8ae9098e10bc21a8163017501460e381c9065900d60258a66804f00d4007805d004e0104028807b060a05bc507896902ea057203dc041060a283c005800f12c224cc1a98293023901460078305002a010401cca0f12c900d602e801500b6014401a8039149d00d618285e30bd228345108a41006a27e202ec02700ba066429e8015008201ec1fe810f00fa004c007894312be025452d8a8705122efc0558245055606c444140958026003c4af853d07fa043c4a181990186010405989db155a080c142824513b2220c04a833704aa03cc5b240b38026003c4af80c302ea277404a89d880fb017429e83fd021e005402082c7039619fc1cf829d056e250c19b8385007e01144af803315d628641448bbf028d01ee02080f9004e017402dc2c7008a016a02ec0150082275c009802f00f6017452d8a8705120884122837705aa25940c88aeb066e2ab417389f680bb00bc03d8013002a0104019828717920e2c132869d0cee0cdc0c882ed15d627dc03e843f02e100be00a8050804f00bc013805c810f003c01f82f2804f01040598027021a0c14020808701a3283c4a940878082043402280d102de066418280151566001c4998969010e0cdc0508a53025102ce1828015008201bc5598965001e00fc0598027804e00ca059c91d12322f24340869d14a627e41fd829f165a11b4059832a80b700cc52d8205150d00be02e80d5025a0664017898f00260cec0e5867505be03944cb402f833214f400a804101e2004c005895f1286283c05180ed16ca0dac0178337045e12fc1c2805b064e2a743408245083503c6191801501e20da409f89430302050209fc01502160664020833b0e7a283c060893281e3072c33f8015008204fc4af8a0f01e227741468141832600ca078c3fb165a0cac19b838516ca2bac07884bf036904fe0e586750cfe066419d8aef03d20b7c1fc829701ca280a096c0150082275c4c9896500f6028c09689f9051a0a1c0b28264825b004c03d801500820fec4fa8091050e09940b38a5881ab0354086c00f007e0b1a06ac0150082275c4c9807b05ea14f44fc80ed06d6041411789f7014e2ee4167405d81ae043402e800f01aa0102086c05d008203e6009800f011302244e9405d80ba28fc02e80d7060a005402089e913c62644507816f03322a044b082bb13ce07441998b010c76251435582cb025d01ee00a8949032e0604143826480bb017403d8197030200cc022826480f7005403d81730a6a26444f282530b8a04fa03dc015008203e4019804b021a0a2409684f900f6052c4c8412d94ce2582086c04b03a2296c110823d144a18f43568a6713d2278c5e089e681f3010407c810d025a))) (q (q (ReplayFast.packedGroup 6 0x65c00b8a3d00ea136201ac9d1007a088401a8037007f04c44f94037806e281c4e889eb00ba0fec00081490a1e01ec502403d8096052c0008197001607f42c4817b048a078431d8061141a07744f54031800214f452d80b700b20a344e382e5147a270c4e789cd029201aa003c0590512012c04883a1019608bc0f28525000e144c2ce807e805303ac4e14027800a08ac4e8401f84c209aa009c39d015e2b62007c019001d000602080050002005400984db009e01bc49e80d70a7a26ec04f8a3d09b2050c29089b3136e017c00f8027137a015c4df83fb00c9009e2a083e3004e00c41fb84750159009e3a3808b0e21007e29e8a3d0152029c051802b010601cc0144013802601040008005002a035c4da401380820004002801506460202000c13100820014500894f138227cc00c89df002600044b6803f03a2007c4f5803d010e17b4340867713f618fc557819108ce0cdc5968a99140e009c502401f860e000c07d84231409000600c89df000a2704009800113d60c1c27c8a6d01f6261c0528032800300144e0801913be004c5008001000617b42f186810cee18fc324801f13f6066435d81c116a5007e00985210086261c0f1807908c206441c2801f041d010e02380a301ea010c063826902720cdc1b0806703b60a740a8899a8087011c1c0812103b60e642518178800300144e08a010086023c0008987009201a44fd80f5024101064e589d1128202244e380510a6a171451e89c3011a01b402082b9044a271421f83cb0d2e283402b8aef1391015e2e2809c808325044e389d100da02fc4e689d10a6a28f44e1808d00da171426d8057008226c44c68013090e29e424589c50d3a0cdc5cb829312ed02fe4e38535147a270c04685c51392035c0bc84a5138902361ee83e3011901b64e883f90b8a035c4e283fd05522632028c9c7139e01441fd806b81ae2712028c9cf138e01440b782b904e616e44e189c507ba032419b833b1392148414a8467095a11ac0e68191035a164423a806d13620bc41718b5280a3273c4e3805100d6272205ccafb138501ae05f89cc80a301ac4e689cf138e035c05c89c5138629e41f186970da20144256825b0b0229a406e406b939a273c4e3898d019e035c05c89c513860bb417383e300d5033e4e389cd139e272405fc5830a7a28f44e182e1037902e6590835f095a10dc12d40ad8b761402032c4db0a4201943a4808b0e25028614a8b8b15e9027e00289b48127001400a89b8804b00944f5408d84e6273203dc245175901d6002810b06d21cf2035cb610d2e0cdc1c286d105e1009e00186810a422da45a5833703220c9c25b81548037088c013825100350196290823b04f61042030c397012d008e2f18a0b004500465068011015a2b02024c04901460e6404940238bc618041a1819b0045017e14285c705b21bba02bc1a90466094402b4059850a093c3774051866e0322026c04b05020abc0654011941a282c16682bc800b03f400281fb045627cc115896d00b2027c008803f009a08ac502899b05a2281a026c0590032014411c81850322027c1158a05140e253c1f181c5037227ac50089fb060e01ec0358007072e0132028c23900a1017600c89de80b3006411589de80af045c0d2805680a306a40768187175202e405f81d9022e166423c83f7085a053406d403d807e0044001403980ea00e42e381170306061c0d381f680732fb403a81e703ca045c0284025802a26d200ccafb043a00940678018804b00e401289c113f6021c4b6403994022dc419b8025036e27041828a41007228144f98a0713f606640504039860a05a41f881b706fe15342918a0f14820f7402e89f3130e27ac50380d101a900960db89c114020394012803912da261c1af81ef129d00e61828a410079009603080648033009411c81850322006404f803913d627cc5028a07133627ec07382568033006403a8039004a154c4f58a0113e6253c4cd896d0a420ff401f8009027a034c5624039811a154c1828239030e00e411c81a9000e017c08b824f0506085a01cc2390072016412580ef0ade02e408980d880d701d411c806b030e085c1278116804b0fd451d812b0a362a6c121813509fe0092069c38516dd023603a8239030e076408b824f042e0b14035808d17da2802067c0d303aa154c182823901be2a04067803881bf08e40c2809f13e6261c50380cf00b209bc05f83dd01ab078c0fc899a81a701745008b1f03860342032c05d060a0394520803d06b20d7c1ad80df00ca019c0f2839916d9018602e83051482148401e835906be0d6c033827b0732054428a80e102be018201cc18500720162035c239050601aa01dc0090075031e02383b880d701d403540b58086116a03ac1ab164d009621d8024803f2dbc00f8b6c809f02d40278074816b25d4027c04f136a035c4e040b385122a1c08a8b0880f71484069405d86fa0fcc551404f80f626dc4d8805d13760c8c4e081e315f6020402789bf01e226cc0f1800f001a24f4093898b018e07e2027c52f0b8a162c0fa857b070a013a02ec07b136e26c44e080b313760c8c4de89b30086078c040805d137e0fec06a848f145e02d202ec9bb0b8a26f41f18a5301ee14845f6817903ae0e1415a8b6108c201741fc85e3020e0424006858f14ea048c56d893c81ef26ec2e28535137a) (ReplayFast.packedGroup 5 0x3c2a08aad04060a6c4d889d10132001c011801e802300140018045016a00cc05989d0801f00140018011001e2632008c0051399003e000800513a2001c029806a800f001405c89d0800b00c4002804f000200644d9800d138204c44db800f136a13e415c80ab000d003e001898b0002014c05d828e800f001400a84bb1379000e00e8003004e003c0098025002a25b44fd8001032e001c0028017002200bc0478021068e0dec02a8158804f000c0e680130022000400b852115ea0a54015802d077a2db45b78467095a08040bf81a0804b000c009895d03a2003a001c003001e00944e880110002270c4e48347033e2afc432863b07ba02343558273138e273429b8ad7139d0096003800f0002023c580400f804a009c0988059045e14940074025804e08ac4d840038026001c04780110002005c2908025004e050c00789b100b6271c4e18039011a25dc0018b9707562712007c027000e004c0478001000a003c01089b7016226f406684bb067a26d2013c9c1000a2742012c00702da023c00080210262009458089d0804b0004005801501ae271c01189c48007000400b80110026016c061895d11e223d40018976802707ec0008021001a004a010c01113be02544e14013800e00cc0fd8001008a004c00f8021136227440118119138d008e000808d01c5008600081fb0026007c19e80070066011401889c1009e26ec5078047061226dc0668a59004626f41fd809300ae26fa00fc0251389004e0fd808509f2013c00989c712ee0eec04c4013800200540cb803480232bec00c89d08007000404d833d0bc6000c13c803b167e180433b837306ea0e240108315084e09745524007804e00f4027804b14ce009c01e804f000e2704026803700022ccc04f89b7002607fc0ef8a8f13660034008833d0ce603a2009c03d004e27040278001002e001c01b809f0096052c04b8ad900260e141048063151e032c4d980c5001a0cf410a801f0a1500f601b8001032e001c0e68abd0c76282c0c5800b0c7e07242f640138096004c1048ad8806f009c4d880010016001c0e689d10a7a296c05b828d0442271c4e7817d147a18ec4e18a0d017a01aa01ac079130d00c60608000800f001c00eca0100fa009c4dd4007804e007402780071381007600e801500610076000800b13a2065c01a8037060e021412080fb13e6281c502801d13f601741a38070803b00740884037806a00044e8819713d604c44f9803715ea0dc400e8a3d13be0cf40a283130442082c13e80a0803b2bd414a847b0a4214e429980f3171a007201bc9eb000227ec01b85390a66281c03b8a04806f00044f589fb0686)) (q (ReplayFast.packedGroup 1 0xe0028003000200244e8898d1396001c00d800d011a273c14783ff138a2a7c27c816080130004007800b0012013c1158239175225b2007c011000a) (ReplayFast.packedGroup 0 0x140008003000e14f411589b1138e021405b8133003e023c0144007807e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17811 : (runProg 6 (evenMask 217) (s17811,get4 s17811 0) p17811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h83 h85 h89 h101 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s17811 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5145,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1232 96),(R (R (R (R Z7814 u37 37) u55 55) u61 61) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2209,Z3352⟩,⟨⟨Z328,Z5745,Z328,Z328⟩,Z1502,(R u48 Z2402 48),Z3651⟩,⟨⟨Z627,Z6542,Z627,Z627⟩,(R u96 Z1655 96),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3885⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R Z7148 u37 37) u55 55) u101 101),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u118 Z1970 118),Z3052,Z4807⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5198,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1307,(R u48 Z2248 48),Z3433⟩,⟨⟨Z379,Z6030,Z379,Z379⟩,(R u96 Z1546 96),(R u112 Z2436 112),Z3710⟩,⟨⟨(R Z669 u73 73),(R (R (R Z6614 u37 37) u55 55) u101 101),(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R Z1763 u66 66) u114 114),(R u118 Z2867 118),Z4124⟩,⟨⟨Z1014,(R (R Z7445 u37 37) u101 101),Z1014,Z1014⟩,(R Z2029 u101 101),Z3141,Z4916⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5253,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u74 Z1350 74),Z2302,Z3496⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6145,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u32 Z1582 32),(R u112 Z2474 112),Z3827⟩,⟨⟨Z736,(R (R (R Z6810 u37 37) u83 83) u101 101),Z736,Z736⟩,Z1826,Z2946,Z4492⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),(R (R (R Z7545 u37 37) u61 61) u101 101),(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,(R u112 Z2071 112),(R (R Z3235 u55 55) u61 61),Z5063⟩⟩,⟨⟨⟨Z282,Z5304,Z282,Z282⟩,(R u96 Z1440 96),(R u48 Z2352 48),Z3613⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z6370 u37 37) u101 101),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u32 Z1634 32),Z2648,Z3862⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7001 u37 37) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1863,(R (R Z3020 u51 51) u57 57),Z4761⟩,⟨⟨Z1148,(R (R Z7769 u37 37) u101 101),Z1148,Z1148⟩,Z2139,Z3318,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5157,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u96 Z1241 96),Z2231,Z3386⟩,⟨⟨Z335,Z5943,Z335,Z335⟩,(R u89 Z1511 89),(R u48 Z2406 48),Z3672⟩,⟨⟨Z634,(R (R Z6571 u37 37) u101 101),Z634,Z634⟩,(R u113 (R u65 Z1705 65) 113),Z2821,Z3984⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7299 u37 37) u101 101),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z1995,Z3078,Z4868⟩⟩,⟨⟨⟨Z185,Z5212,Z185,Z185⟩,(R (R Z1330 u10 10) u25 25),(R u48 Z2260 48),Z3439⟩,⟨⟨Z386,(R (R Z6070 u37 37) u101 101),Z386,Z386⟩,(R u96 Z1556 96),(R u48 Z2458 48),Z3758⟩,⟨⟨Z680,(R (R (R Z6628 u37 37) u61 61) u101 101),Z680,Z680⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u118 Z2879 118),Z4168⟩,⟨⟨Z1029,(R (R (R Z7464 u37 37) u55 55) u101 101),Z1029,Z1029⟩,(R u48 Z2041 48),(R Z3155 u117 117),Z4926⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5261,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1380,Z2327,Z3505⟩,⟨⟨Z522,Z6253,Z522,Z522⟩,(R u96 Z1602 96),(R u112 Z2478 112),Z3831⟩,⟨⟨Z749,(R (R Z6857 u37 37) u101 101),Z749,Z749⟩,Z1843,(R (R Z2970 u50 50) u57 57),Z4680⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),(R (R (R Z7606 u37 37) u83 83) u101 101),(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,Z2084,Z3260,Z5068⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5379,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1450 96),(R u48 Z2362 48),Z3617⟩,⟨⟨Z590,(R Z6385 u55 55),Z590,Z590⟩,(R u32 Z1639 32),Z2671,Z3868⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7013 u37 37) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1867,Z3026,Z4768⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7774 u37 37) u101 101),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u74 Z2166 74),Z3323,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5178,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u96 Z1247 96),Z2236,Z3395⟩,⟨⟨(R Z347 u67 67),(R Z5978 u83 83),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1522 32),(R u112 Z2428 112),Z3683⟩,⟨⟨Z646,(R (R Z6601 u37 37) u101 101),Z646,Z646⟩,Z1730,(R (R Z2834 u115 115) u117 117),Z4024⟩,⟨⟨Z989,(R (R Z7362 u37 37) u101 101),Z989,Z989⟩,Z2009,Z3092,Z4906⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5218,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u89 Z1337 89),(R u112 Z2274 112),Z3454⟩,⟨⟨(R u74 Z497 74),Z6109,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1560 96),(R u48 Z2464 48),Z3762⟩,⟨⟨(R u74 Z704 74),Z6721,(R u74 Z704 74),(R u74 Z704 74)⟩,(R (R Z1814 u67 67) u115 115),(R u113 Z2927 113),Z4204⟩,⟨⟨Z1035,(R (R (R Z7493 u37 37) u83 83) u101 101),Z1035,Z1035⟩,(R u48 Z2048 48),(R (R Z3180 u54 54) u61 61),Z4938⟩⟩,⟨⟨⟨Z261,Z5265,Z261,Z261⟩,(R u89 Z1399 89),Z2340,Z3514⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6290 u61 61),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1607 96),(R u112 Z2483 112),Z3852⟩,⟨⟨Z768,(R (R Z6893 u37 37) u101 101),Z768,Z768⟩,Z1847,Z2988,Z4736⟩,⟨⟨(R u21 Z1101 21),(R (R (R (R Z7611 u37 37) u61 61) u83 83) u101 101),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u48 (R u32 Z3280 32) 48),Z5072⟩⟩,⟨⟨⟨Z308,Z5603,Z308,Z308⟩,(R u96 Z1457 96),(R u112 Z2376 112),Z3632⟩,⟨⟨Z599,(R (R (R Z6417 u37 37) u83 83) u101 101),Z599,Z599⟩,(R u96 Z1644 96),(R (R Z2675 u114 114) u115 115),Z3876⟩,⟨⟨Z895,(R (R Z7074 u37 37) u101 101),Z895,Z895⟩,Z1924,Z3032,Z4773⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7801 u37 37) u101 101),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u74 Z2177 74),Z3328,Z5133⟩⟩⟩,⟨⟨⟨⟨Z152,Z5186,Z152,Z152⟩,(R u89 (R Z1302 u81 81) 89),Z2240,Z3425⟩,⟨⟨Z353,(R Z6014 u55 55),Z353,Z353⟩,(R u32 Z1532 32),(R u112 Z2432 112),Z3703⟩,⟨⟨Z658,(R (R Z6605 u37 37) u101 101),Z658,Z658⟩,Z1749,(R (R Z2839 u115 115) u117 117),Z4056⟩,⟨⟨Z993,(R (R Z7375 u37 37) u101 101),Z993,Z993⟩,Z2023,Z3104,Z4911⟩⟩,⟨⟨⟨Z194,Z5228,Z194,Z194⟩,(R u89 (R u74 Z1341 74) 89),(R u112 Z2281 112),Z3488⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R (R Z6137 u37 37) u101 101),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R u32 Z1578 32),(R u48 Z2469 48),Z3799⟩,⟨⟨(R u74 Z715 74),(R (R Z6785 u37 37) u101 101),(R u74 Z715 74),(R u74 Z715 74)⟩,Z1820,(R u113 (R u89 Z2934 89) 113),Z4228⟩,⟨⟨(R Z1039 u83 83),(R (R Z7540 u37 37) u101 101),(R Z1039 u83 83),(R Z1039 u83 83)⟩,(R u112 Z2064 112),(R u118 Z3189 118),Z5057⟩⟩,⟨⟨⟨Z268,Z5280,Z268,Z268⟩,(R u32 Z1425 32),(R Z2345 u101 101),Z3564⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z6350 u83 83),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R u32 Z1629 32),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z3857⟩,⟨⟨Z775,(R (R Z6951 u37 37) u101 101),Z775,Z775⟩,Z1856,(R Z2997 u114 114),Z4751⟩,⟨⟨(R u118 Z1139 118),(R (R (R Z7744 u37 37) u55 55) u101 101),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z2134 u73 73),(R u112 (R u96 Z3306 96) 112),Z5092⟩⟩,⟨⟨⟨Z315,Z5720,Z315,Z315⟩,(R u21 Z1480 21),(R u112 Z2387 112),Z3642⟩,⟨⟨Z618,(R (R Z6445 u61 61) u83 83),Z618,Z618⟩,(R u96 Z1649 96),(R u118 Z2774 118),Z3880⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7129 u37 37) u101 101),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R Z1950 u54 54),(R Z3046 u115 115),Z4779⟩,⟨⟨(R u32 Z1218 32),(R (R Z7806 u37 37) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2189,Z3335,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z5146,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1235 96),(R (R Z7815 u37 37) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2217,Z3378⟩,⟨⟨Z329,Z5746,Z329,Z329⟩,(R u89 Z1504 89),(R u48 Z2403 48),Z3654⟩,⟨⟨Z628,(R Z6566 u61 61),Z628,Z628⟩,(R u96 Z1658 96),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3886⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7149 u37 37) u101 101),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R Z1972 u101 101),Z3054,Z4808⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5203,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1322,(R u48 Z2249 48),Z3434⟩,⟨⟨Z380,Z6037,Z380,Z380⟩,(R u96 Z1547 96),(R u112 Z2437 112),Z3735⟩,⟨⟨(R Z670 u73 73),(R (R Z6618 u37 37) u101 101),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1765,(R u118 Z2869 118),Z4148⟩,⟨⟨Z1015,(R (R Z7453 u37 37) u101 101),Z1015,Z1015⟩,(R u48 Z2032 48),Z3147,Z4921⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5258,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,(R u74 Z1353 74),Z2308,Z3498⟩,⟨⟨Z512,(R Z6153 u55 55),Z512,Z512⟩,(R u96 Z1599 96),(R u112 Z2475 112),Z3828⟩,⟨⟨Z737,(R (R Z6840 u37 37) u101 101),Z737,Z737⟩,Z1828,Z2959,Z4536⟩,⟨⟨(R u21 Z1050 21),(R (R (R Z7589 u37 37) u83 83) u101 101),(R u21 Z1050 21),(R u21 Z1050 21)⟩,(R u112 Z2074 112),(R Z3236 u55 55),Z5064⟩⟩,⟨⟨⟨Z287,Z5305,Z287,Z287⟩,(R u96 Z1444 96),(R u48 Z2359 48),Z3614⟩,⟨⟨Z565,Z6373,Z565,Z565⟩,(R u32 Z1636 32),(R (R Z2650 u50 50) u51 51),Z3863⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7009 u37 37) u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1864,(R (R Z3021 u51 51) u57 57),Z4762⟩,⟨⟨(R u21 Z1160 21),(R (R Z7770 u37 37) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2144,Z3319,Z5105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5160,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u96 Z1242 96),Z2232,Z3392⟩,⟨⟨Z336,(R Z5951 u61 61),Z336,Z336⟩,(R Z1516 u85 85),(R u48 Z2407 48),Z3675⟩,⟨⟨Z638,Z6574,Z638,Z638⟩,Z1712,Z2822,Z3988⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7312 u37 37) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R Z1999 u37 37),Z3080,Z4870⟩⟩,⟨⟨⟨Z186,Z5213,Z186,Z186⟩,(R Z1333 u10 10),(R u48 Z2261 48),Z3443⟩,⟨⟨Z391,Z6074,Z391,Z391⟩,(R u96 Z1557 96),(R u48 Z2460 48),Z3759⟩,⟨⟨(R Z697 u10 10),(R Z6650 u61 61),(R Z697 u10 10),(R Z697 u10 10)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2891,Z4172⟩,⟨⟨Z1030,(R (R Z7465 u37 37) u101 101),Z1030,Z1030⟩,(R u48 Z2044 48),(R Z3156 u117 117),Z4927⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5262,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u89 Z1389 89),Z2331,Z3506⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6257,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R u96 Z1603 96),(R u112 Z2479 112),Z3832⟩,⟨⟨Z761,(R (R (R Z6859 u37 37) u55 55) u101 101),Z761,Z761⟩,Z1844,Z2979,Z4733⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R (R (R Z7608 u37 37) u55 55) u83 83) u101 101),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,(R (R Z2105 u9 9) u33 33),Z3261,Z5069⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5459,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1451 96),(R u48 Z2363 48),Z3618⟩,⟨⟨(R Z591 u10 10),Z6390,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u32 Z1640 32),Z2672,Z3873⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7014 u37 37) u101 101),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1868,Z3028,Z4769⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R (R Z7775 u37 37) u61 61) u101 101),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R u74 Z2169 74),Z3325,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5183,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u89 Z1281 89),Z2237,Z3397⟩,⟨⟨(R Z348 u67 67),(R (R Z5998 u37 37) u101 101),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1523 32),(R u112 Z2429 112),Z3684⟩,⟨⟨Z647,(R (R Z6602 u37 37) u101 101),Z647,Z647⟩,(R (R Z1735 u33 33) u50 50),(R (R Z2835 u115 115) u117 117),Z4028⟩,⟨⟨Z990,(R (R Z7371 u37 37) u101 101),Z990,Z990⟩,Z2013,Z3099,Z4907⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5224,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u89 Z1338 89),(R u112 Z2275 112),Z3455⟩,⟨⟨(R u74 Z498 74),Z6113,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1561 96),(R u48 Z2466 48),Z3763⟩,⟨⟨Z705,(R (R Z6723 u37 37) u101 101),Z705,Z705⟩,(R (R Z1815 u67 67) u115 115),(R u113 (R u89 Z2928 89) 113),Z4212⟩,⟨⟨(R Z1036 u83 83),(R (R Z7523 u37 37) u101 101),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R u48 Z2050 48),(R Z3181 u61 61),Z4957⟩⟩,⟨⟨⟨Z262,Z5266,Z262,Z262⟩,(R u89 Z1402 89),(R Z2342 u101 101),Z3521⟩,⟨⟨Z544,Z6293,Z544,Z544⟩,(R u96 Z1608 96),(R u112 Z2485 112),Z3854⟩,⟨⟨Z771,(R (R Z6924 u37 37) u101 101),Z771,Z771⟩,Z1848,Z2991,Z4737⟩,⟨⟨(R Z1121 u54 54),(R (R Z7733 u37 37) u101 101),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2110,(R u48 (R u32 Z3283 32) 48),Z5077⟩⟩,⟨⟨⟨Z309,Z5658,Z309,Z309⟩,(R u96 Z1458 96),(R u112 Z2378 112),Z3633⟩,⟨⟨(R u74 Z605 74),(R (R (R Z6418 u37 37) u83 83) u101 101),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u96 Z1645 96),(R (R Z2676 u114 114) u115 115),Z3877⟩,⟨⟨Z897,(R (R Z7087 u37 37) u101 101),Z897,Z897⟩,Z1937,Z3035,Z4774⟩,⟨⟨(R u32 Z1209 32),(R (R (R Z7802 u37 37) u61 61) u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u74 Z2180 74),Z3331,Z5138⟩⟩⟩,⟨⟨⟨⟨Z158,Z5193,Z158,Z158⟩,(R u89 (R (R Z1304 u73 73) u81 81) 89),Z2241,Z3427⟩,⟨⟨Z354,Z6018,Z354,Z354⟩,(R u32 Z1533 32),(R u112 Z2433 112),Z3704⟩,⟨⟨(R Z665 u73 73),(R (R Z6606 u37 37) u101 101),(R Z665 u73 73),(R Z665 u73 73)⟩,(R Z1759 u114 114),(R (R Z2864 u54 54) u55 55),Z4064⟩,⟨⟨Z999,(R (R (R Z7376 u37 37) u61 61) u101 101),Z999,Z999⟩,(R Z2025 u101 101),Z3132,Z4912⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5237,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u89 Z1342 89),(R u112 Z2285 112),Z3489⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R (R Z6138 u37 37) u101 101),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R u32 Z1579 32),(R u48 Z2471 48),Z3800⟩,⟨⟨Z721,Z6796,Z721,Z721⟩,Z1821,(R u113 Z2936 113),Z4236⟩,⟨⟨(R Z1040 u83 83),(R (R (R Z7542 u37 37) u55 55) u101 101),(R Z1040 u83 83),(R Z1040 u83 83)⟩,(R u112 Z2065 112),(R u118 Z3192 118),Z5058⟩⟩,⟨⟨⟨Z275,Z5293,Z275,Z275⟩,(R u32 Z1426 32),(R u48 Z2349 48),Z3566⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6361,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u32 Z1630 32),Z2628,Z3859⟩,⟨⟨Z777,(R Z6961 u83 83),Z777,Z777⟩,Z1858,(R Z2998 u114 114),Z4754⟩,⟨⟨(R u118 Z1140 118),(R (R Z7745 u37 37) u101 101),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z2135 u73 73),(R u112 (R u96 Z3309 96) 112),Z5094⟩⟩,⟨⟨⟨Z316,Z5733,Z316,Z316⟩,(R (R Z1489 u25 25) u61 61),(R u112 Z2388 112),Z3644⟩,⟨⟨Z620,(R (R Z6537 u37 37) u101 101),Z620,Z620⟩,(R u96 Z1650 96),(R u118 Z2775 118),Z3881⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z7137 u37 37) u101 101),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R u118 Z1966 118),(R Z3047 u115 115),Z4780⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7807 u37 37) u61 61) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2203,Z3337,Z5142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z5147,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1236 96),(R (R (R Z7816 u37 37) u61 61) u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2219,Z3384⟩,⟨⟨Z330,Z5879,Z330,Z330⟩,(R u89 Z1505 89),(R u48 Z2404 48),Z3656⟩,⟨⟨Z632,(R (R Z6569 u37 37) u101 101),Z632,Z632⟩,(R u113 (R u65 Z1695 65) 113),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3976⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7150 u37 37) u101 101),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1977,Z3075,Z4854⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5209,(R Z165 u3 3),(R Z165 u3 3)⟩,Z1325,(R u48 Z2253 48),Z3436⟩,⟨⟨Z382,Z6061,Z382,Z382⟩,(R u96 Z1548 96),(R u48 Z2456 48),Z3739⟩,⟨⟨Z671,(R (R (R Z6625 u37 37) u61 61) u101 101),Z671,Z671⟩,Z1770,(R u118 Z2870 118),Z4152⟩,⟨⟨Z1027,(R (R Z7461 u37 37) u101 101),Z1027,Z1027⟩,(R u48 Z2035 48),(R Z3152 u117 117),Z4922⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5259,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,Z1360,(R Z2318 u61 61),Z3500⟩,⟨⟨Z518,(R Z6165 u61 61),Z518,Z518⟩,(R u96 Z1600 96),(R u112 Z2476 112),Z3829⟩,⟨⟨Z739,(R (R Z6848 u37 37) u101 101),Z739,Z739⟩,Z1832,Z2965,Z4564⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),(R (R (R Z7597 u37 37) u83 83) u101 101),(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,(R u112 Z2076 112),Z3248,Z5065⟩⟩,⟨⟨⟨Z288,Z5306,Z288,Z288⟩,(R u96 Z1445 96),(R u48 Z2360 48),Z3615⟩,⟨⟨(R Z586 u10 10),Z6374,(R Z586 u10 10),(R Z586 u10 10)⟩,(R u32 Z1637 32),(R (R Z2651 u50 50) u51 51),Z3864⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7010 u37 37) u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1865,(R (R Z3023 u51 51) u57 57),Z4763⟩,⟨⟨Z1184,(R (R (R Z7772 u37 37) u55 55) u101 101),Z1184,Z1184⟩,Z2150,Z3320,Z5107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5167,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1244 96),Z2233,Z3393⟩,⟨⟨Z340,Z5966,Z340,Z340⟩,(R u32 Z1520 32),(R u48 Z2409 48),Z3677⟩,⟨⟨(R Z639 u9 9),(R Z6585 u55 55),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1723,Z2823,Z3992⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z7324 u37 37) u83 83) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R (R Z2001 u37 37) u55 55),Z3086,Z4904⟩⟩,⟨⟨⟨Z187,Z5215,Z187,Z187⟩,(R u89 Z1335 89),(R u112 Z2269 112),Z3445⟩,⟨⟨Z403,Z6090,Z403,Z403⟩,(R u96 Z1558 96),(R u48 Z2461 48),Z3760⟩,⟨⟨(R u74 Z702 74),Z6717,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1796,(R u113 Z2921 113),Z4192⟩,⟨⟨Z1031,(R (R Z7466 u37 37) u101 101),Z1031,Z1031⟩,(R u48 Z2045 48),(R Z3157 u117 117),Z4932⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5263,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,(R u89 Z1390 89),Z2333,Z3508⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6261 u37 37) u101 101),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1604 96),(R u112 Z2480 112),Z3847⟩,⟨⟨Z762,(R (R Z6860 u37 37) u101 101),Z762,Z762⟩,Z1845,Z2984,Z4734⟩,⟨⟨Z1095,(R (R (R Z7609 u37 37) u83 83) u101 101),Z1095,Z1095⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3262,Z5070⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5473,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1452 96),(R u48 Z2364 48),Z3619⟩,⟨⟨(R u74 Z593 74),(R Z6409 u83 83),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u32 Z1642 32),Z2673,Z3874⟩,⟨⟨Z883,(R (R (R Z7015 u37 37) u61 61) u101 101),Z883,Z883⟩,Z1869,Z3029,Z4770⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R (R Z7797 u37 37) u101 101),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R u74 Z2171 74),Z3326,Z5122⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z5184,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u89 Z1284 89),Z2238,Z3399⟩,⟨⟨(R Z349 u67 67),Z6002,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u32 Z1530 32),(R u112 Z2430 112),Z3697⟩,⟨⟨Z652,(R (R Z6603 u37 37) u101 101),Z652,Z652⟩,(R (R Z1736 u33 33) u50 50),(R (R Z2836 u115 115) u117 117),Z4032⟩,⟨⟨Z991,(R (R (R Z7373 u37 37) u55 55) u101 101),Z991,Z991⟩,Z2020,Z3101,Z4908⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5225,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u89 (R u74 Z1339 74) 89),(R u112 Z2279 112),Z3456⟩,⟨⟨(R u74 Z501 74),Z6129,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1575 32),(R u48 Z2467 48),Z3764⟩,⟨⟨Z706,(R (R Z6740 u37 37) u101 101),Z706,Z706⟩,(R (R Z1817 u67 67) u115 115),(R u113 Z2930 113),Z4216⟩,⟨⟨(R Z1037 u83 83),(R (R Z7531 u37 37) u101 101),(R Z1037 u83 83),(R Z1037 u83 83)⟩,(R u112 Z2058 112),(R (R Z3182 u54 54) u61 61),Z5007⟩⟩,⟨⟨⟨Z263,Z5267,Z263,Z263⟩,(R Z1411 u83 83),(R Z2343 u101 101),Z3524⟩,⟨⟨Z548,(R (R Z6317 u37 37) u101 101),Z548,Z548⟩,(R u32 Z1627 32),(R u112 Z2487 112),Z3855⟩,⟨⟨Z773,Z6937,Z773,Z773⟩,Z1850,(R Z2994 u114 114),Z4740⟩,⟨⟨(R u118 Z1134 118),(R (R Z7741 u37 37) u101 101),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z2131 u73 73),(R u48 (R u32 Z3284 32) 48),Z5083⟩⟩,⟨⟨⟨Z310,Z5693,Z310,Z310⟩,Z1466,(R u112 Z2385 112),Z3639⟩,⟨⟨(R u74 Z606 74),(R (R (R Z6419 u37 37) u83 83) u101 101),(R u74 Z606 74),(R u74 Z606 74)⟩,(R u96 Z1646 96),(R (R Z2677 u114 114) u115 115),Z3878⟩,⟨⟨Z900,(R Z7094 u61 61),Z900,Z900⟩,Z1942,Z3037,Z4775⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7804 u37 37) u55 55) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u74 Z2182 74),Z3333,Z5139⟩⟩⟩,⟨⟨⟨⟨Z159,Z5195,Z159,Z159⟩,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u48 Z2243 48),Z3430⟩,⟨⟨Z377,(R Z6026 u61 61),Z377,Z377⟩,(R u32 Z1534 32),(R u112 Z2434 112),Z3706⟩,⟨⟨(R Z666 u73 73),(R (R Z6607 u37 37) u101 101),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R Z1761 u66 66) u114 114),(R Z2865 u55 55),Z4068⟩,⟨⟨Z1002,(R (R Z7403 u37 37) u101 101),Z1002,Z1002⟩,(R Z2026 u101 101),Z3134,Z4913⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5242,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u89 (R u74 Z1343 74) 89),(R u112 Z2287 112),Z3493⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6139 u37 37) u101 101),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u32 Z1580 32),(R u112 Z2472 112),Z3823⟩,⟨⟨Z724,(R (R Z6798 u37 37) u101 101),Z724,Z724⟩,Z1822,(R u113 (R u89 Z2937 89) 113),Z4276⟩,⟨⟨Z1041,(R (R Z7543 u37 37) u101 101),Z1041,Z1041⟩,(R u112 Z2067 112),Z3207,Z5059⟩⟩,⟨⟨⟨Z276,Z5298,Z276,Z276⟩,(R u32 Z1430 32),(R u48 Z2350 48),Z3568⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6365,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,(R u32 Z1632 32),Z2645,Z3860⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1859,Z2999,Z4757⟩,⟨⟨(R u118 Z1141 118),(R (R Z7746 u37 37) u101 101),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2136,(R u112 (R u96 Z3310 96) 112),Z5096⟩⟩,⟨⟨⟨Z320,Z5743,Z320,Z320⟩,(R u89 Z1498 89),(R u112 Z2389 112),Z3647⟩,⟨⟨Z621,(R (R Z6538 u37 37) u101 101),Z621,Z621⟩,(R u96 Z1652 96),(R u118 Z2776 118),Z3883⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7145 u37 37) u101 101),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u118 Z1967 118),(R Z3049 u115 115),Z4782⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7812 u37 37) u55 55) u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2204,Z3339,Z5143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5152,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u96 Z1238 96),(R (R (R Z7817 u37 37) u61 61) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2228,Z3385⟩,⟨⟨Z334,(R (R Z5923 u37 37) u101 101),Z334,Z334⟩,Z1508,(R u48 Z2405 48),Z3658⟩,⟨⟨Z633,(R (R Z6570 u37 37) u101 101),Z633,Z633⟩,(R u113 (R u65 Z1701 65) 113),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3980⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z7151 u37 37) u61 61) u101 101),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z1984,Z3077,Z4863⟩⟩,⟨⟨⟨Z184,Z5211,Z184,Z184⟩,(R (R Z1328 u10 10) u25 25),(R u48 Z2255 48),Z3437⟩,⟨⟨Z385,Z6065,Z385,Z385⟩,(R u96 Z1549 96),(R u48 Z2457 48),Z3756⟩,⟨⟨Z679,(R (R (R Z6626 u37 37) u61 61) u101 101),Z679,Z679⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2873,Z4160⟩,⟨⟨Z1028,(R (R Z7462 u37 37) u101 101),Z1028,Z1028⟩,(R u48 Z2039 48),(R Z3153 u117 117),Z4923⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5260,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1378,(R (R Z2319 u37 37) u61 61),Z3503⟩,⟨⟨Z519,Z6237,Z519,Z519⟩,(R u96 Z1601 96),(R u112 Z2477 112),Z3830⟩,⟨⟨Z740,(R (R Z6856 u37 37) u101 101),Z740,Z740⟩,Z1834,(R (R Z2968 u50 50) u57 57),Z4660⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),(R (R (R Z7605 u37 37) u83 83) u101 101),(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,Z2083,Z3252,Z5067⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5368,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1446 96),(R u48 Z2361 48),Z3616⟩,⟨⟨(R Z588 u10 10),Z6378,(R Z588 u10 10),(R Z588 u10 10)⟩,(R u32 Z1638 32),(R (R Z2652 u50 50) u51 51),Z3866⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z7012 u37 37) u55 55) u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1866,(R (R Z3025 u51 51) u57 57),Z4767⟩,⟨⟨Z1194,(R (R Z7773 u37 37) u101 101),Z1194,Z1194⟩,(R Z2162 u10 10),Z3321,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5173,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u96 Z1245 96),Z2235,Z3394⟩,⟨⟨Z341,Z5974,Z341,Z341⟩,(R u32 Z1521 32),(R u48 Z2411 48),Z3680⟩,⟨⟨(R Z643 u9 9),(R Z6597 u61 61),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1727,Z2833,Z4000⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7354 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R Z2002 u55 55),Z3087,Z4905⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5217,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u89 (R u74 Z1336 74) 89),(R u112 Z2273 112),Z3452⟩,⟨⟨Z405,Z6105,Z405,Z405⟩,(R u96 Z1559 96),(R u48 Z2462 48),Z3761⟩,⟨⟨(R u74 Z703 74),(R Z6718 u83 83),(R u74 Z703 74),(R u74 Z703 74)⟩,(R Z1812 u115 115),(R u113 Z2924 113),Z4196⟩,⟨⟨Z1034,(R (R (R Z7467 u37 37) u61 61) u101 101),Z1034,Z1034⟩,(R u48 Z2047 48),(R (R Z3179 u54 54) u61 61),Z4937⟩⟩,⟨⟨⟨Z247,Z5264,Z247,Z247⟩,(R u89 Z1398 89),Z2337,Z3510⟩,⟨⟨(R Z537 u3 3),(R (R Z6262 u37 37) u101 101),(R Z537 u3 3),(R Z537 u3 3)⟩,(R u96 Z1605 96),(R u112 Z2481 112),Z3848⟩,⟨⟨Z765,(R (R (R Z6862 u37 37) u61 61) u101 101),Z765,Z765⟩,Z1846,Z2985,Z4735⟩,⟨⟨(R u21 Z1100 21),(R (R (R Z7610 u37 37) u83 83) u101 101),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u48 (R u32 Z3274 32) 48),Z5071⟩⟩,⟨⟨⟨Z300,Z5537,Z300,Z300⟩,(R u96 Z1456 96),(R u112 Z2375 112),Z3620⟩,⟨⟨(R u74 Z594 74),(R Z6413 u83 83),(R u74 Z594 74),(R u74 Z594 74)⟩,(R u96 Z1643 96),Z2674,Z3875⟩,⟨⟨Z894,(R (R Z7060 u37 37) u101 101),Z894,Z894⟩,Z1870,Z3031,Z4771⟩,⟨⟨(R Z1198 u85 85),(R (R (R Z7799 u37 37) u55 55) u101 101),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u74 Z2172 74),Z3327,Z5127⟩⟩⟩,⟨⟨⟨⟨Z141,Z5185,Z141,Z141⟩,(R u89 (R (R Z1301 u73 73) u81 81) 89),Z2239,Z3424⟩,⟨⟨(R Z352 u67 67),Z6006,(R Z352 u67 67),(R Z352 u67 67)⟩,(R u32 Z1531 32),(R u112 Z2431 112),Z3699⟩,⟨⟨Z653,(R (R Z6604 u37 37) u101 101),Z653,Z653⟩,(R (R Z1737 u33 33) u50 50),(R Z2837 u117 117),Z4052⟩,⟨⟨Z992,(R (R Z7374 u37 37) u101 101),Z992,Z992⟩,Z2022,Z3103,Z4910⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5226,(R Z192 u67 67),(R Z192 u67 67)⟩,(R u89 Z1340 89),(R u112 Z2280 112),Z3465⟩,⟨⟨(R u74 Z504 74),Z6133,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1576 32),(R u48 Z2468 48),Z3794⟩,⟨⟨(R u74 Z714 74),(R (R Z6771 u37 37) u101 101),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1818,(R u113 Z2933 113),Z4220⟩,⟨⟨(R Z1038 u83 83),(R (R Z7539 u37 37) u101 101),(R Z1038 u83 83),(R Z1038 u83 83)⟩,(R u112 Z2061 112),(R Z3184 u54 54),Z5042⟩⟩,⟨⟨⟨Z267,Z5272,Z267,Z267⟩,(R u32 Z1419 32),Z2344,Z3533⟩,⟨⟨Z557,(R (R Z6318 u37 37) u101 101),Z557,Z557⟩,(R u32 Z1628 32),(R u113 Z2518 113),Z3856⟩,⟨⟨Z774,Z6949,Z774,Z774⟩,Z1854,(R Z2996 u114 114),Z4742⟩,⟨⟨(R u118 Z1137 118),(R (R Z7742 u37 37) u101 101),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R Z2133 u73 73),(R u112 (R u96 Z3300 96) 112),Z5091⟩⟩,⟨⟨⟨Z314,Z5712,Z314,Z314⟩,(R u21 Z1474 21),(R u112 Z2386 112),Z3641⟩,⟨⟨Z616,(R Z6426 u83 83),Z616,Z616⟩,(R u96 Z1648 96),(R (R Z2678 u114 114) u115 115),Z3879⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z7099 u37 37) u83 83) u101 101),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R (R Z1948 u37 37) u54 54),Z3044,Z4777⟩,⟨⟨(R u32 Z1216 32),(R (R Z7805 u37 37) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2183,Z3334,Z5140⟩⟩⟩,⟨⟨⟨⟨Z161,Z5197,Z161,Z161⟩,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u48 Z2247 48),Z3432⟩,⟨⟨Z378,Z6029,Z378,Z378⟩,(R u32 Z1535 32),(R u112 Z2435 112),Z3708⟩,⟨⟨(R Z667 u73 73),(R (R (R Z6613 u37 37) u55 55) u101 101),(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R Z1762 u66 66) u114 114),(R Z2866 u54 54),Z4080⟩,⟨⟨Z1005,(R (R (R Z7415 u37 37) u83 83) u101 101),Z1005,Z1005⟩,Z2028,Z3138,Z4915⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5247,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,(R u74 Z1347 74),Z2295,Z3495⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z6142,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u32 Z1581 32),(R u112 Z2473 112),Z3826⟩,⟨⟨Z735,(R Z6808 u83 83),Z735,Z735⟩,Z1824,(R u113 (R u89 Z2939 89) 113),Z4392⟩,⟨⟨(R u21 Z1044 21),(R (R Z7544 u37 37) u101 101),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u112 Z2070 112),Z3211,Z5062⟩⟩,⟨⟨⟨Z281,Z5303,Z281,Z281⟩,(R u32 Z1432 32),(R u48 Z2351 48),Z3595⟩,⟨⟨(R Z563 u67 67),(R (R Z6369 u37 37) u101 101),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u32 Z1633 32),Z2647,Z3861⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6993 u37 37) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1860,Z3009,Z4760⟩,⟨⟨(R Z1142 u85 85),(R (R (R Z7747 u37 37) u61 61) u101 101),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2138,Z3317,Z5097⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5744,(R Z321 u3 3),(R Z321 u3 3)⟩,(R u89 Z1499 89),(R u112 Z2390 112),Z3649⟩,⟨⟨Z622,(R (R Z6539 u37 37) u101 101),Z622,Z622⟩,(R u96 Z1653 96),(R u118 Z2780 118),Z3884⟩,⟨⟨Z920,(R (R Z7146 u37 37) u101 101),Z920,Z920⟩,(R u118 Z1969 118),(R Z3051 u115 115),Z4805⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7813 u37 37) u55 55) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2205,Z3351,Z5144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17811 ok17811)
