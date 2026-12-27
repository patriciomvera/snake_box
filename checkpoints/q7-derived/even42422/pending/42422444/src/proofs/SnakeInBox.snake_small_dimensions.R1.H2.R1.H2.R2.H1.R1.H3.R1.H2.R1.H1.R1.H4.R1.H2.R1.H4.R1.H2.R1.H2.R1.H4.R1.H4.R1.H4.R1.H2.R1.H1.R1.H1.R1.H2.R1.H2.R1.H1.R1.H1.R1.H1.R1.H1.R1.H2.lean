import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s42991 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 675614712641273864) (lf 90117)) (node (lf 3959808045) (lf 878304192522305566) (lf 16778215474) (lf 3959808045)) (node (lf 128106595147973) (lf 7379454319987958022172) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105561) (lf 9298113888429124780108) (lf 2105561) (lf 2105561))) (node (node (lf 918828892453732493) (lf 3260715) (lf 882782497342373900) (lf 918828892453732493)) (node (lf 64325255864371) (lf 1117004865827602499) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965261) (lf 7600896314765679738910) (lf 7583965261) (lf 7583965261)) (node (lf 1648386740299874350) (lf 1157560353292206088) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1237015) (lf 3359063) (lf 9076743918260092289038) (lf 1237015)) (node (lf 8254873651) (lf 6198808653873847435288) (lf 8254873651) (lf 8254873651)) (node (lf 65426781003799) (lf 9371864818334892130348) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1157560354231730198) (lf 2023543) (lf 2023543))) (node (node (lf 52228882915343) (lf 3416479) (lf 13288128538) (lf 52228882915343)) (node (lf 466977) (lf 7379517368183718068248) (lf 466977) (lf 466977)) (node (lf 6241869909) (lf 9298077846437966217268) (lf 6241869909) (lf 6241869909)) (node (lf 9372076526007534436538) (lf 13288874054) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 22541666230281) (lf 3244303) (lf 9127215112) (lf 22541666230281)) (node (lf 1062952877965025420) (lf 981877083783847976) (lf 130855037943876) (lf 1062952877965025420)) (node (lf 8560262138234951729288) (lf 7600896313666168111132) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361844068098088) (lf 8043744303011894837332) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 96217938911371) (lf 3326259) (lf 130851279847436) (lf 96217938911371)) (node (lf 34638307680279) (lf 1080983764853276739) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033618231379) (lf 9371864810638310735902) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1157540562351046668) (lf 1974385) (lf 1974385))) (node (node (lf 100615985488019) (lf 3539297) (lf 747680004871340054) (lf 100615985488019)) (node (lf 4094074909) (lf 7526983234382605828120) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 9150404811357684154414) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 141303082745882) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1318945) (lf 878288798419763216) (lf 1108000964973576218) (lf 1318945)) (node (lf 2105529) (lf 7896107267041817853976) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 9371846809433940754486) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527069) (lf 17248911468) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1138699) (lf 3408153) (lf 134149546344456) (lf 1138699)) (node (lf 131404458745999) (lf 918841538447507508) (lf 134153707094086) (lf 131404458745999)) (node (lf 130306960629901) (lf 9298140883638609985564) (lf 130306960629901) (lf 130306960629901)) (node (lf 137454927315179) (lf 9372026973210245202010) (lf 137454927315179) (lf 137454927315179))) (node (node (lf 44533509398537) (lf 3293509) (lf 945833992576516110) (lf 44533509398537)) (node (lf 1107989974287311014) (lf 6862873421732043227152) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8929206034056095482002) (lf 6715425583125804515368) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445818463007429755056) (lf 9529729038) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12416393353) (lf 3244399) (lf 115458787917846) (lf 12416393353)) (node (lf 1564735) (lf 7600815246673852039192) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 9371864819434403758126) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 1125991177113255974) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30239724216359) (lf 1135014318145765392) (lf 9224254833649393369126) (lf 30239724216359)) (node (lf 11953832472922519257092) (lf 9371873814539030609944) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114587355) (lf 9298059835337991585850) (lf 17114587355) (lf 17114587355)) (node (lf 140204578889919) (lf 1071984265468428392) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 81000833945388945089052676) (lf 3490079) (lf 82472767504396) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 981886979388497978) (lf 9224444009022999085138) (lf 11879702701)) (node (lf 131406606491847) (lf 7379472335485979164702) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104396091597) (lf 725156514947497992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 3490125) (lf 8781532962685419290638) (lf 14161207443)) (node (lf 12416639129) (lf 7822131135164449013776) (lf 12416639129) (lf 12416639129)) (node (lf 16443416787) (lf 7896107275837910876200) (lf 16443416787) (lf 16443416787)) (node (lf 1675407238955171892) (lf 1157516373765963798) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 33537051025421) (lf 3309943) (lf 1125991174495322138) (lf 33537051025421)) (node (lf 12819292319) (lf 7600842268271616311320) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195859) (lf 9372026949020989390894) (lf 67626341195859) (lf 67626341195859)) (node (lf 1702428837122097210) (lf 141304022384690) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 89464347826477860678582280) (lf 1143997876692082712) (lf 1062957271447273522) (lf 89464347826477860678582280)) (node (lf 963883583378350274) (lf 6420178592157042720796) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 729169) (lf 9372062984415078187066) (lf 729169) (lf 729169)) (node (lf 2105599) (lf 1157562559697469558) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 891787497707880456) (lf 1204363)) (node (lf 163830319906826) (lf 954849988058832926) (lf 1126015363751493682) (lf 163830319906826)) (node (lf 128107668906183) (lf 9297933718055750565916) (lf 128107668906183) (lf 128107668906183)) (node (lf 9445732885817342951584) (lf 9150566957436944203852) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863553039) (lf 3440941) (lf 1044912086343630860) (lf 43433863553039)) (node (lf 1387172460931514421) (lf 1144026468625399884) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7583965201) (lf 8855274911780210950174) (lf 7583965201) (lf 7583965201)) (node (lf 140203907735759) (lf 725157614727577612) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47832447049751) (lf 3391835) (lf 9224416950041839468558) (lf 47832447049751)) (node (lf 12752224443) (lf 7379400274593406222360) (lf 12752224443) (lf 12752224443)) (node (lf 103367511432038939215052822) (lf 9372026947921477763116) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975031351) (lf 107762944606234) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431767) (lf 3539325) (lf 1107994367903711258) (lf 52231030431767)) (node (lf 96718788214909369626001440) (lf 7896026202248525037592) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 9371909858729212428340) (lf 6241820749) (lf 6241820749)) (node (lf 68727732019293) (lf 1157554859894734918) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 9740205152083120300036) (lf 3375377) (lf 1071931485487251464) (lf 9740205152083120300036)) (node (lf 7449468967) (lf 1116987273641484332) (lf 8560235113882099269700) (lf 7449468967)) (node (lf 59928551661581) (lf 8855274910680699322396) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803241) (lf 9371927890719907987540) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927828394321764490) (lf 3522871) (lf 8781596011980690964492) (lf 927828394321764490)) (node (lf 65425170161687) (lf 1117024657037197379) (lf 65425170161687) (lf 65425170161687)) (node (lf 1522266157846519874) (lf 8855419026968287068190) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 111225898279995991999184944) (lf 1157559254048997388) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 963857191877664914) (lf 3260771) (lf 8781397859094644441110) (lf 963857191877664914)) (node (lf 8389107741) (lf 8043492068447412797464) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 8043618181331607306286) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050661371822262) (lf 141298384650278) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 270353) (lf 900799095143686160) (lf 1108016358136594458) (lf 270353)) (node (lf 9445588753034933305504) (lf 9298059816646293913624) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 8855392018564662329398) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 17248977012) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1812062219) (lf 3522841) (lf 8707809033486695284744) (lf 1812062219)) (node (lf 1071961176731410574) (lf 1144013269854871604) (lf 127557442535506) (lf 1071961176731410574)) (node (lf 1062970472298815628) (lf 9372080982320913285148) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129722466349) (lf 9372063014101892137072) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 3260743) (lf 91268994875406) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 7379400270195359711248) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 64327135158341) (lf 7379517376979811090472) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348531) (lf 1157552657113350158) (lf 16846348531) (lf 16846348531))) (node (node (lf 32437539397643) (lf 3441009) (lf 134150485868566) (lf 32437539397643)) (node (lf 8523341883) (lf 8855193843688383250456) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 9371873826633658515502) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554777) (lf 409633) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 161631833489447) (lf 711652308504789016) (lf 115459861659686) (lf 161631833489447)) (node (lf 954875284611965122) (lf 9371900836136794882072) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038111) (lf 8043708259921224646714) (lf 14967038111) (lf 14967038111)) (node (lf 140204310388927) (lf 1126027460996972648) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 112709673787531) (lf 3227943) (lf 891789696731136012) (lf 112709673787531)) (node (lf 11879686313) (lf 1135009369000796218) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200838) (lf 7600842271570151194654) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1135039063399416012) (lf 1157516372826439688) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12147990675) (lf 3457359) (lf 108861181181966) (lf 12147990675)) (node (lf 16711622837) (lf 7379481334988652527632) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 9371846801737359360040) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 17248206870) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020239958042) (lf 3424633) (lf 115454224252954) (lf 10478164998020239958042)) (node (lf 17114325151) (lf 8855220865286147522584) (lf 17114325151) (lf 17114325151)) (node (lf 12765696389844770185298) (lf 7379517383576880857140) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 139105067229371) (lf 13154394180) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 11342766217) (lf 837755297094647836) (lf 945864778902454322) (lf 11342766217)) (node (lf 117661570228418) (lf 7379409283991684235292) (lf 117661570228418) (lf 117661570228418)) (node (lf 663585) (lf 9371873840927309676616) (lf 663585) (lf 663585)) (node (lf 3162371) (lf 9076428662987640897544) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 872488965) (lf 3227913) (lf 1071931485487054856) (lf 872488965)) (node (lf 7315365933) (lf 1116979577060089886) (lf 1099009158747635762) (lf 7315365933)) (node (lf 114912455598217) (lf 9371729701549977747484) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 9298276018015710412876) (lf 1990851) (lf 1990851))) (node (node (lf 9961593097067841052682) (lf 3457327) (lf 7748515293456293724172) (lf 9961593097067841052682)) (node (lf 16443220149) (lf 1144027563506122819) (lf 16443220149) (lf 16443220149)) (node (lf 14027448465) (lf 7527172388865490616350) (lf 14027448465) (lf 14027448465)) (node (lf 140203773485231) (lf 141296639623180) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777044239291973655) (lf 3539291) (lf 891795194289274902) (lf 10256777044239291973655)) (node (lf 16778756283) (lf 9371648634557661675544) (lf 16778756283) (lf 16778756283)) (node (lf 135804250415303) (lf 9150395804158429397038) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684415537855774774) (lf 1318938) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664369572614550765582) (lf 3441023) (lf 15838576666) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 9371765728147973521432) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 7379535399074901999670) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 14093533217) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 110512261177481) (lf 3490065) (lf 9076680864566774104072) (lf 110512261177481)) (node (lf 61026049777679) (lf 900827139535339566) (lf 9224416979728653418564) (lf 61026049777679)) (node (lf 12249124504285802504204) (lf 8043681221830785957916) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136355549880488) (lf 9372062998708729348180) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1187857) (lf 3408193) (lf 7305586271203111387150) (lf 1187857)) (node (lf 101717107859607) (lf 1135043453861691459) (lf 101717107859607) (lf 101717107859607)) (node (lf 133605361361107) (lf 9372026940224896368670) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107241) (lf 78067540377614) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 3211625) (lf 945838390623223830) (lf 1253401)) (node (lf 16980091067) (lf 9371657641756916432920) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 7600959373956556062766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 11141390374) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 927820693310562320) (lf 882796790993535014) (lf 1319057)) (node (lf 680003) (lf 9298077831044803428376) (lf 680003) (lf 680003)) (node (lf 6376087583) (lf 9298140897932261146678) (lf 6376087583) (lf 6376087583)) (node (lf 69827243729007) (lf 17249026170) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9530605707) (lf 3293467) (lf 7231763265011608305676) (lf 9530605707)) (node (lf 3288719377) (lf 927841584031490102) (lf 135254024044626) (lf 3288719377)) (node (lf 61028197523471) (lf 6715371534432717832222) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639371844329504812) (lf 88520216551438) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 114908697043081) (lf 3424585) (lf 945833992576712718) (lf 114908697043081)) (node (lf 8120639543) (lf 8043483056850111528976) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230532) (lf 9150404808059149271080) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2007157) (lf 1098966829294845966) (lf 2007157) (lf 2007157))) (node (node (lf 50029859659787) (lf 3539313) (lf 882796790993436698) (lf 50029859659787)) (node (lf 4228243487) (lf 6420241640352802766872) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 9150548926545760272430) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302006923448) (lf 115454224252961) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11678318759) (lf 878297595049787416) (lf 134151559610406) (lf 11678318759)) (node (lf 1630279) (lf 9371909843336049639448) (lf 1630279) (lf 1630279)) (node (lf 778333) (lf 8043744288718243676218) (lf 778333) (lf 778333)) (node (lf 9445881521099733975230) (lf 1126029660020228204) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 95118293082253) (lf 3375401) (lf 1071933684510310412) (lf 95118293082253)) (node (lf 16174686377) (lf 954873077803057219) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 7379508364282998194206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399170220) (lf 17248092168) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14295474329) (lf 3227987) (lf 9076689875064563744782) (lf 14295474329)) (node (lf 1531963) (lf 8043618164838932889616) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 8043744278822639026216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028021) (lf 1157552657650221078) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832345229) (lf 3539321) (lf 135247849472026) (lf 14832345229)) (node (lf 516145) (lf 6715425574329711493144) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 7822320306140008218676) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578791643) (lf 945863682545041476) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 128105521160359) (lf 981870486714081308) (lf 1107994367903711282) (lf 128105521160359)) (node (lf 40136939708425) (lf 7895918118056491204636) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 9150566955237920948296) (lf 1827025) (lf 1827025)) (node (lf 3227907) (lf 7231763262812585050120) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 13745036271621) (lf 3195149) (lf 91268592222216) (lf 13745036271621)) (node (lf 15906250925) (lf 900812289283219496) (lf 108864805060676) (lf 15906250925)) (node (lf 128107132035209) (lf 8043600157037493141532) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 9298239990318203011150) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96216999387275) (lf 3195187) (lf 9224254819355742208012) (lf 96216999387275)) (node (lf 31339772796967) (lf 1144030862041055299) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 8043681222930297585694) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374702) (lf 1157532865769537548) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118207768879251) (lf 3440993) (lf 1071939182068449302) (lf 118207768879251)) (node (lf 4094124077) (lf 6641539518842936737816) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631447) (lf 7600878309163263246382) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204444672215) (lf 115459526115354) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 999887088878010510) (lf 684626312694005776) (lf 16778215450) (lf 999887088878010510)) (node (lf 1548449) (lf 8043618169236979400728) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 9371783759039157452854) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 15570575464) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 109962438246537) (lf 3277079) (lf 115457848393736) (lf 109962438246537)) (node (lf 131403519221903) (lf 1080959575597277230) (lf 115462009143366) (lf 131403519221903)) (node (lf 130306155323533) (lf 8043735265026314502172) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117024664621220008) (lf 9372026971011221946454) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 26939175854089) (lf 3522881) (lf 9076473702282449567758) (lf 26939175854089)) (node (lf 135802505322663) (lf 5756068777307456864272) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929206034056162730178) (lf 8043564134837543878696) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464107210014928) (lf 78068681285646) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84628054252200188107210760) (lf 3342697) (lf 107762206408726) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 6715371531134182948888) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 8855337970971087274030) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 1157554857747251238) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1409192) (lf 981863889644314640) (lf 1062940778772709414) (lf 1409192)) (node (lf 1613893) (lf 8043708241229526974488) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 9372062982216054931510) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634616894) (lf 1157560358258262098) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42333143965709) (lf 3473693) (lf 8559928838321111941132) (lf 42333143965709)) (node (lf 7583703085) (lf 1144014369366499382) (lf 134155988795496) (lf 7583703085)) (node (lf 12322920488879407095822) (lf 7822176178857304195102) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 132507057873069) (lf 141303082745889) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7674638256168252850312) (lf 3375437) (lf 107761669537806) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 6641539514444890226704) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 8043618178033072422952) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 1125988427059118094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10404368998033204142090) (lf 3211639) (lf 1062940778772611098) (lf 10404368998033204142090)) (node (lf 12819325103) (lf 6715398552731947221016) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 9298140893534214635566) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979451) (lf 141303082745906) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 26940786663433) (lf 900827138058944536) (lf 891820483057057842) (lf 26940786663433)) (node (lf 1468216364308684866) (lf 9372062965723380514840) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 761945) (lf 9371927876426256826426) (lf 761945) (lf 761945)) (node (lf 1056895) (lf 1126030759531855982) (lf 1056895) (lf 1056895)))) (node (node (node (lf 774704907479523466) (lf 3522857) (lf 747674507313201164) (lf 774704907479523466)) (node (lf 168228903354419) (lf 1135017070347386952) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436465225) (lf 8043600158137004769310) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 1071945231127920648) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116558702772370) (lf 3375445) (lf 135249460641806) (lf 116558702772370)) (node (lf 4228341811) (lf 9371864802941729341456) (lf 4228341811) (lf 4228341811)) (node (lf 65427317907539) (lf 9372026945722454507560) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135043461982863540) (lf 1157555956185153558) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 17044242358287) (lf 3277179) (lf 945863679390810138) (lf 17044242358287)) (node (lf 499761) (lf 7896017195049270280216) (lf 499761) (lf 499761)) (node (lf 137453853442267) (lf 9371846808334429126708) (lf 137453853442267) (lf 137453853442267)) (node (lf 9372081034555501134010) (lf 1157560357318737988) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12416524425) (lf 1144021518205829148) (lf 15838576690) (lf 12416524425)) (node (lf 99135754527527676485877768) (lf 9297870667660967264284) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810641) (lf 9298276015816687157320) (lf 1810641) (lf 1810641)) (node (lf 3293443) (lf 8559928836122088685576) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 675614714251886600) (lf 548869)) (node (lf 3959808011) (lf 900806791725080606) (lf 1044950569250865202) (lf 3959808011)) (node (lf 110514274869385) (lf 8043537106642709839900) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777825) (lf 9371900864724097204300) (lf 1777825) (lf 1777825))) (node (node (lf 1171471) (lf 3309867) (lf 891789696731332620) (lf 1171471)) (node (lf 64325524299827) (lf 1135019264605519939) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448785) (lf 7822257243650597011486) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735787) (lf 1125988426656464904) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 30238650343447) (lf 3424599) (lf 9224317870850037137422) (lf 30238650343447)) (node (lf 67623924949019) (lf 6346382606463792283672) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907479) (lf 8855364991469339918380) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511255) (lf 1125988427595989014) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 52231030431771) (lf 3441021) (lf 945864778902454298) (lf 52231030431771)) (node (lf 1056825) (lf 7527091320773662916632) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 9371864822732938641460) (lf 6241869901) (lf 6241869901)) (node (lf 2072701) (lf 17248600134) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852274697) (lf 3260687) (lf 945830694041829384) (lf 40133852274697)) (node (lf 1433647) (lf 1080956277062393896) (lf 134153572876356) (lf 1433647)) (node (lf 8560262142083443769480) (lf 7822257242551085383708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 9298122900026426048596) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113810124955787) (lf 3391797) (lf 135249326424076) (lf 113810124955787)) (node (lf 30239992635415) (lf 1117012562409111619) (lf 30239992635415) (lf 30239992635415)) (node (lf 12470404365078758056002) (lf 8043708244528061857822) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 62129856946281) (lf 1157552656979132428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145171) (lf 3162467) (lf 7231871356900223533078) (lf 118209782145171)) (node (lf 8389107765) (lf 7600770210677578252312) (lf 8389107765) (lf 8389107765)) (node (lf 122609976533143) (lf 9297978763947629002798) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805995245751) (lf 141303619682330) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 270367) (lf 756683906732064784) (lf 1126015363751493658) (lf 270367)) (node (lf 1450145) (lf 8043681219631762702360) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 9298077847537477845046) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 15973228654) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1006739467) (lf 3424537) (lf 135249057988616) (lf 1006739467)) (node (lf 855780697969049742) (lf 1080962874132160564) (lf 135253218738246) (lf 855780697969049742)) (node (lf 1062970472298815684) (lf 9371927859933582409756) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1941613) (lf 9298276025712291807322) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072140) (lf 3342661) (lf 1071934784021938190) (lf 82209907429036952849072140)) (node (lf 1107989974287310998) (lf 5829873768000938803216) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1744981) (lf 7379508369780556333096) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 10805690382) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 127553416003606) (lf 7969822190145161576584)) (node (lf 4228341815) (lf 7822176175558769311768) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 8855364992568851546158) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 1157562554328760358) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1324087980348211239) (lf 1143993478645571600) (lf 108862791794726) (lf 1324087980348211239)) (node (lf 11953868501719538221060) (lf 7896161310237346398232) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 14967070879) (lf 9371846811632964010042) (lf 14967070879) (lf 14967070879)) (node (lf 140204578824383) (lf 1157555961688080488) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 81000834017446539126980612) (lf 3522847) (lf 747674506507796492) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 981891933633462330) (lf 9224480053213180903534) (lf 11879702697)) (node (lf 122609439662223) (lf 8043555122140730982430) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104396091565) (lf 1157502079175065608) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537345171) (lf 3359055) (lf 9002893891570336563214) (lf 10537345171)) (node (lf 16711622839) (lf 8043492064049366286352) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 8043681228427855724584) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028083) (lf 88520752775190) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51129237069837) (lf 3342711) (lf 107756703334426) (lf 51129237069837)) (node (lf 17114325175) (lf 7822203197156533583896) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905947) (lf 9298276001523035996206) (lf 52232909905947) (lf 52232909905947)) (node (lf 1702429936633724986) (lf 1157533969039278148) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10920940896786848227336) (lf 711654507528044572) (lf 1107993268392067122) (lf 10920940896786848227336)) (node (lf 963883583378350274) (lf 6641539521041959993372) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056857) (lf 9372080998813587701818) (lf 1056857) (lf 1056857)) (node (lf 2105597) (lf 5239505895649074839560) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1597579) (lf 3383707) (lf 9127018504) (lf 1597579)) (node (lf 163831125213194) (lf 981871586225709086) (lf 1071984262045827122) (lf 163831125213194)) (node (lf 119310502125705) (lf 9371720694350722990108) (lf 119310502125705) (lf 119310502125705)) (node (lf 2900034) (lf 9298140910026889052236) (lf 2900034) (lf 2900034))) (node (node (lf 43432789794827) (lf 3457325) (lf 1107962482066341900) (lf 43432789794827)) (node (lf 1515701) (lf 1080977167783411779) (lf 1515701) (lf 1515701)) (node (lf 14027448525) (lf 9150422816960100646942) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735727) (lf 1157507577001721868) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1252030385236410391) (lf 3440987) (lf 9076870019049658892302) (lf 1252030385236410391)) (node (lf 137451705696443) (lf 7600761203478323494936) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748167) (lf 9372062976718496792620) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537923154006) (lf 141300398063642) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 52231030431759) (lf 3359103) (lf 1126008766681628698) (lf 52231030431759)) (node (lf 1564861) (lf 8043600154838469885976) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 9371927873127721943092) (lf 8389369941) (lf 8389369941)) (node (lf 68727732019261) (lf 1071965573770756166) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 9740205152083657170948) (lf 3408145) (lf 1107960283043086344) (lf 9740205152083657170948)) (node (lf 4228243471) (lf 1135001672419401772) (lf 9002956971651933814852) (lf 4228243471)) (node (lf 59929625468941) (lf 9150422815860589019164) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789159081) (lf 9298239993616737894484) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837190414786698) (lf 3359035) (lf 9224317869750525509644) (lf 927837190414786698)) (node (lf 65424633159703) (lf 1135039055815114819) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410953392339) (lf 9150566932148176764958) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 675618011645919246) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870386017198226) (lf 3309923) (lf 9076545764274534137878) (lf 963870386017198226)) (node (lf 12685107381) (lf 8855148807692109463576) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 8855274920576303972398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117028513516011702) (lf 1157532867514368038) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1319071) (lf 900827137522073616) (lf 1126030756914511898) (lf 1319071)) (node (lf 1597507) (lf 9371846792941266337816) (lf 1597507) (lf 1597507)) (node (lf 6376087639) (lf 9371900852629469298742) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513899808129212) (lf 16510099574) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 122891) (lf 3195163) (lf 8781596009781667708936) (lf 122891)) (node (lf 8781505959783715618958) (lf 1144021519816441908) (lf 129756465823826) (lf 8781505959783715618958)) (node (lf 1062970472097415308) (lf 6346436652957855711262) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792233005) (lf 9372081028500401651824) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 97316511015049) (lf 3293511) (lf 882783596854001678) (lf 97316511015049)) (node (lf 1515577) (lf 7600761199080276983824) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 7600878305864728363048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 1062938032275816462) (lf 16577880275) (lf 16577880275))) (node (node (lf 50029725442059) (lf 3457393) (lf 135249997512726) (lf 50029725442059)) (node (lf 4228309039) (lf 9150341748868272947224) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 9150539919346505515054) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 1318962) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 161631833538599) (lf 878288798956634136) (lf 127554489745446) (lf 161631833538599)) (node (lf 112163609419970) (lf 8043744270026546003992) (lf 112163609419970) (lf 112163609419970)) (node (lf 17114587343) (lf 8855364999165921312826) (lf 17114587343) (lf 17114587343)) (node (lf 140204310257855) (lf 1157562558757945448) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 95118293049483) (lf 3260711) (lf 9395453964) (lf 95118293049483)) (node (lf 11879686289) (lf 1144016568389754938) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378695822) (lf 8043564129339985739806) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1135039063399415980) (lf 1157532865501102088) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14295474323) (lf 3490127) (lf 7748524301755060109326) (lf 14295474323)) (node (lf 12416524441) (lf 7600842263873569800208) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 9371864816135868874792) (lf 14832804037) (lf 14832804037)) (node (lf 139104664576181) (lf 945838390623084566) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663781805736280076) (lf 3449251) (lf 127550328553498) (lf 85837127663781805736280076)) (node (lf 9371806279240076607646) (lf 9150368770466037219352) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 12765570287955625000986) (lf 7527091336166825705524) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 139105067163867) (lf 17248583748) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 15637749927) (lf 878304192388087836) (lf 1044943972181000242) (lf 15637749927)) (node (lf 1646665) (lf 7526983236581629083676) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 9150539933640156676168) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3187075) (lf 9224002615577585745928) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630585349) (lf 3260681) (lf 1098953083653931016) (lf 4630585349)) (node (lf 7315234829) (lf 1134993975838007326) (lf 1108016358136594482) (lf 7315234829)) (node (lf 128107668906181) (lf 6862999529118679597084) (lf 128107668906181) (lf 128107668906181)) (node (lf 16242262210) (lf 9372062994310682837068) (lf 16242262210) (lf 16242262210))) (node (node (lf 9961593105863934074890) (lf 3506479) (lf 8560172032700990390284) (lf 9961593105863934074890)) (node (lf 16443220149) (lf 1080980466318344259) (lf 16443220149) (lf 16443220149)) (node (lf 14027432137) (lf 7600959365160463040542) (lf 14027432137) (lf 14027432137)) (node (lf 131407411798191) (lf 747686058225090572) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1252047979033116695) (lf 3318163) (lf 10066542614) (lf 1252047979033116695)) (node (lf 16778772667) (lf 6198817661073102192664) (lf 16778772667) (lf 16778772667)) (node (lf 119311441649815) (lf 9297969756748374245422) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672243) (lf 1056794) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 122606218043535) (lf 3473791) (lf 15972810778) (lf 122606218043535)) (node (lf 2105535) (lf 7379535382582227583000) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 8043618185729653817398) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419772) (lf 14094180434) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110512261243017) (lf 3522833) (lf 9224254817156718952456) (lf 110512261243017)) (node (lf 91277957943850287122137102) (lf 918841538044854318) (lf 9076861041537218084932) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 8043699236229295472668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131957033337000) (lf 9372081013107238862932) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 9346855575561) (lf 3440961) (lf 82472901722126) (lf 9346855575561)) (node (lf 135802102669479) (lf 1144050653250650179) (lf 135802102669479) (lf 135802102669479)) (node (lf 133605361377491) (lf 9372080983420424912926) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192107217) (lf 88520215707662) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 48929945346057) (lf 3228009) (lf 1071939182068645910) (lf 48929945346057)) (node (lf 12685058221) (lf 6346436649659320827928) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 7822320302841473335342) (lf 1777753) (lf 1777753)) (node (lf 66528440393833) (lf 17248337958) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12148121769) (lf 954842291477438480) (lf 891803990382493734) (lf 12148121769)) (node (lf 1614019) (lf 9371864807339775852568) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 9371927874227233570870) (lf 8523604055) (lf 8523604055)) (node (lf 69827243728991) (lf 1157552661676752978) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1155085) (lf 3375389) (lf 7305550241306580729868) (lf 1155085)) (node (lf 7583703087) (lf 963877534855512118) (lf 137453047332946) (lf 7583703087)) (node (lf 61029271330831) (lf 6862945487022662680606) (lf 61029271330831) (lf 61029271330831)) (node (lf 1639378441399271468) (lf 10805583898) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 6493974569610265067656) (lf 3457353) (lf 1044913185855258638) (lf 6493974569610265067656)) (node (lf 3825639449) (lf 9371648630159615164432) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 9371765736944066543656) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867093) (lf 1157559254183215118) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738740763) (lf 3178869) (lf 891803990382395418) (lf 50031738740763)) (node (lf 8523341871) (lf 7379472332187444281368) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 9371909855430677545006) (lf 14564368537) (lf 14564368537)) (node (lf 9445854496202495295672) (lf 141301337702450) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12215189671) (lf 878300893584719896) (lf 135251071254566) (lf 12215189671)) (node (lf 47834058006599) (lf 9298140881439586730008) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 8855419042361449857082) (lf 778329) (lf 778329)) (node (lf 9445881521099197104318) (lf 1157562559026380908) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 112710479126669) (lf 3424553) (lf 1098955282677186572) (lf 112710479126669)) (node (lf 16174686353) (lf 1080973869248479299) (lf 16174686353) (lf 16174686353)) (node (lf 1071978770998018190) (lf 8043591150937750011934) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 1157540562082611208) (lf 1957999) (lf 1957999))) (node (node (lf 14295670937) (lf 3277139) (lf 115458251046926) (lf 14295670937)) (node (lf 33539064487963) (lf 7600959357463881646096) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 9150548923247225389096) (lf 1761367) (lf 1761367)) (node (lf 136905641074869) (lf 1062938032812687382) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14832607389) (lf 3187075) (lf 137447141163034) (lf 14832607389)) (node (lf 516129) (lf 7379508360984463310872) (lf 516129) (lf 516129)) (node (lf 1126021967399051474) (lf 7896107282434980642868) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 138005018534075) (lf 1157552660737228868) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 128104447402121) (lf 981891931620196380) (lf 1126008766681628722) (lf 128104447402121)) (node (lf 57729259986953) (lf 8043492070646436053020) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 9298140907827865796680) (lf 2105567) (lf 2105567)) (node (lf 3252619) (lf 7305550239107557474312) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 22541129293829) (lf 3244301) (lf 9076545756577952743432) (lf 22541129293829)) (node (lf 12684992653) (lf 900827139132686376) (lf 115461874925636) (lf 12684992653)) (node (lf 8560262142083443769540) (lf 9371765730346996776988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 9372026966613175435342) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431691) (lf 3227955) (lf 108861046964236) (lf 113809185431691)) (node (lf 31339772796951) (lf 1135024766928781398) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027399313) (lf 9150485867354883948574) (lf 14027399313) (lf 14027399313)) (node (lf 1080995317913600174) (lf 10805673996) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 100615985504407) (lf 3473761) (lf 1098960780235325462) (lf 100615985504407)) (node (lf 4094124061) (lf 6715326495137909162008) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 7822239238048180518958) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672183) (lf 115457378631706) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 999903581619609750) (lf 878285499884830736) (lf 1044950569250865178) (lf 999903581619609750)) (node (lf 2105533) (lf 7527172385566955733016) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 7822320307239519846454) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 17248878696) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 109962438312073) (lf 3293463) (lf 127552476479496) (lf 109962438312073)) (node (lf 105015105872015) (lf 1116988373153112110) (lf 127556637229126) (lf 105015105872015)) (node (lf 130306960629957) (lf 8043744272225569259548) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 9372081014206750490710) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3547567) (lf 78068681228302) (lf 44531361898505)) (node (lf 135802505322647) (lf 5829855753602429288464) (lf 135802505322647) (lf 135802505322647)) (node (lf 8043744303020015894674) (lf 9150368779262130241576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9445818464107210014896) (lf 88520215904270) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10330573028833030774792) (lf 3178861) (lf 108861718052886) (lf 10330573028833030774792)) (node (lf 16980091053) (lf 6862945483724127797272) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 9150485876150976970798) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077785) (lf 1157555957258895398) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1474728) (lf 1080943082922860560) (lf 107763280150566) (lf 1474728)) (node (lf 46734412161093) (lf 8855364980474223640600) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 9372080996614564446262) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186097745982) (lf 1126015366369067090) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42334217707533) (lf 3490077) (lf 9076437672385918910476) (lf 42334217707533)) (node (lf 3288670225) (lf 1144021519950659638) (lf 137454523727976) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 8043537107742221467678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639757) (lf 141303619682337) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674638256168252833928) (lf 3391821) (lf 7748515294555805351950) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 6862900443329807499280) (lf 8120639513) (lf 8120639513)) (node (lf 14832804051) (lf 9297996775047603634216) (lf 14832804051) (lf 14832804051)) (node (lf 1675407239156768852) (lf 1157562552718147598) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404369013426366930954) (lf 3228023) (lf 1071947978161569818) (lf 10404369013426366930954)) (node (lf 12819325087) (lf 6862972505321892069400) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 9371927869829187059758) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 141303216980018) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 31338833174537) (lf 918841536568459288) (lf 13153894450) (lf 31338833174537)) (node (lf 1468220762355195970) (lf 9372080980121890029592) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 761937) (lf 9298239979323086733370) (lf 761937) (lf 761937)) (node (lf 1056893) (lf 1126034058066739316) (lf 1056893) (lf 1056893)))) (node (node (node (lf 918820095555379338) (lf 3162411) (lf 7231871351402665394188) (lf 918820095555379338)) (node (lf 168229171789875) (lf 1144024264971190339) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965263) (lf 9371765731446508404766) (lf 7583965263) (lf 7583965263)) (node (lf 69826438094895) (lf 1098966828892192776) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313385106) (lf 3391829) (lf 137448483930126) (lf 116560313385106)) (node (lf 4228341787) (lf 9372026932528314974224) (lf 4228341787) (lf 4228341787)) (node (lf 52232641470487) (lf 9372080988917983051816) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117027414004367540) (lf 1098966829831716886) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 34636696870935) (lf 3342715) (lf 1071964470836232218) (lf 34636696870935)) (node (lf 499745) (lf 8043591147639215128600) (lf 499745) (lf 499745)) (node (lf 137453719216338) (lf 7822338320538517733428) (lf 137453719216338) (lf 137453719216338)) (node (lf 9372081034555501002938) (lf 1126007669787672644) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 15637881001) (lf 783713201077731358) (lf 15972810802) (lf 15637881001)) (node (lf 99135754527527676485861384) (lf 9371657643955939688476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2105565) (lf 9372062992111659581512) (lf 2105565) (lf 2105565)) (node (lf 3318163) (lf 8781289765007005958152) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548875) (lf 3482023) (lf 82472499068936) (lf 548875)) (node (lf 1342104577880981514) (lf 918841536971112478) (lf 1098993765584617522) (lf 1342104577880981514)) (node (lf 128107132035271) (lf 6862963500321660567580) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105553) (lf 9298122895628379537484) (lf 2105553) (lf 2105553))) (node (node (lf 25840603766799) (lf 3326251) (lf 9395650572) (lf 25840603766799)) (node (lf 1387141674337476658) (lf 1135019269370642508) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 7583965257) (lf 7896044219945569435678) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090831) (lf 1157562552315494408) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47830836387863) (lf 3539287) (lf 8781695092272004923406) (lf 47830836387863)) (node (lf 8254873627) (lf 6420169582758764707864) (lf 8254873627) (lf 8254873627)) (node (lf 65426780905495) (lf 9371873825534146887724) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 1157562553255018518) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 34636696838159) (lf 3473789) (lf 1044943972181000218) (lf 34636696838159)) (node (lf 401441) (lf 7600878297068635340824) (lf 401441) (lf 401441)) (node (lf 8389369947) (lf 9371900851529957670964) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084845) (lf 1157552660871446598) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 40134926016521) (lf 3293455) (lf 1044909887320375304) (lf 40134926016521)) (node (lf 3288719399) (lf 1116985074618228776) (lf 135253084520516) (lf 3288719399)) (node (lf 8560262142083443753096) (lf 7896044218846057807900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361843598065704) (lf 9371909876321398472788) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198697611) (lf 3424565) (lf 8560235083095773691916) (lf 113811198697611)) (node (lf 65424633258023) (lf 1135026961187029059) (lf 65424633258023) (lf 65424633258023)) (node (lf 1522263958689046594) (lf 8043735266125826129950) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 62129856946257) (lf 1157554856002420748) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782210711) (lf 3195235) (lf 7305658333195195957270) (lf 118209782210711)) (node (lf 4094009373) (lf 7822131139562495524888) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 9371765740242601426990) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 141303753916442) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270365) (lf 819734301515366416) (lf 1126027458379579418) (lf 270365)) (node (lf 2105521) (lf 8855337958876459368472) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 9371864823832450269238) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131228) (lf 17248927854) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1812045835) (lf 3473689) (lf 137448081276936) (lf 1812045835)) (node (lf 1071961176731410598) (lf 1135006070465912884) (lf 137452242026566) (lf 1071961176731410598)) (node (lf 990906280989720716) (lf 9372026939125384740892) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930637) (lf 9372063002007264231514) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072136) (lf 3162439) (lf 1098956382188814350) (lf 82209907429036952849072136)) (node (lf 1107986675685179542) (lf 6420169578360718196752) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48933972369477) (lf 7600869298665473605672) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 17248141326) (lf 16846332147) (lf 16846332147))) (node (node (lf 32437673631771) (lf 3375473) (lf 129752439291926) (lf 32437673631771)) (node (lf 4228341807) (lf 7895963151853741735960) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 9150512897748741242926) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955257345633878072) (lf 141300398063666) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1324087980348211239) (lf 1144021517400522768) (lf 8781541983078813581350) (lf 1324087980348211239)) (node (lf 11953868503918561476612) (lf 8043735262827291246616) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967038159) (lf 8043699252721969889338) (lf 14967038159) (lf 14967038159)) (node (lf 140204578693311) (lf 1157559260223012968) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 86321394720907) (lf 3162407) (lf 76969169600524) (lf 86321394720907)) (node (lf 11879702673) (lf 1080966172667043898) (lf 11879702673) (lf 11879702673)) (node (lf 131405532684431) (lf 6862972508620426952734) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057627309) (lf 1157503178686709768) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147957907) (lf 3408207) (lf 9076680867865308987406) (lf 12147957907)) (node (lf 12416622761) (lf 9297870661063897497616) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 9150485872852442087464) (lf 14564368581) (lf 14564368581)) (node (lf 136905641320661) (lf 141297310908438) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478020867438799962124) (lf 3375481) (lf 108856349179930) (lf 10478020867438799962124)) (node (lf 12819226783) (lf 7895990173451506008088) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195803) (lf 9372062977818008420398) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140467) (lf 13153894433) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 11879653543) (lf 878288799225069596) (lf 1126007667169984562) (lf 11879653543)) (node (lf 113263121064130) (lf 6715326497336932417564) (lf 113263121064130) (lf 113263121064130)) (node (lf 729121) (lf 9371864833728054919240) (lf 729121) (lf 729121)) (node (lf 2105593) (lf 6124949611188743929864) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 945830694041632776) (lf 1597587)) (node (lf 163831125229578) (lf 981891931754414110) (lf 1071986461069115442) (lf 163831125229578)) (node (lf 128106595147913) (lf 6862972507520915324956) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990891) (lf 9371927886321861476428) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 3506477) (lf 1125976880844259340) (lf 43433863667727)) (node (lf 16443187381) (lf 1117005965339246659) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 9297996769550045495326) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 88520081489932) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1252047977422454807) (lf 3473755) (lf 747680004065935382) (lf 1252047977422454807)) (node (lf 137451705696443) (lf 7895909108658213191704) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415315) (lf 9372080991117006307372) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537923153974) (lf 108856349040666) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 86441664369572614550798358) (lf 3383707) (lf 14093533210) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 9150404799263056248856) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 9372026952319524274228) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366109) (lf 1157559257941311558) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 92919001391241) (lf 3440913) (lf 107761266884616) (lf 92919001391241)) (node (lf 7449600047) (lf 819750794189783086) (lf 9076743947946906239044) (lf 7449600047)) (node (lf 12249124504285802504260) (lf 9297996768450533867548) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136904835670185) (lf 9372026969911710318676) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837191354318991) (lf 3350935) (lf 675618012786769934) (lf 927837191354318991)) (node (lf 93696104730989123407855638) (lf 1144046255204073539) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133605092925651) (lf 9298140884738121613342) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991730552880) (lf 725162012908371982) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870386419859607) (lf 3342691) (lf 882787994900512790) (lf 963870386419859607)) (node (lf 12685107373) (lf 9150296712871999160344) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 9297996778346138517550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050661371592886) (lf 891803990382395425) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319069) (lf 918813493921603600) (lf 1126034055449444378) (lf 1319069)) (node (lf 565315) (lf 7600977376260437671960) (lf 565315) (lf 565315)) (node (lf 6376087631) (lf 9371909859828724056118) (lf 6376087631) (lf 6376087631)) (node (lf 9445872510601273245884) (lf 17248993398) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 221195) (lf 3244315) (lf 9224317867551502254088) (lf 221195)) (node (lf 3288719405) (lf 837769590745808950) (lf 130855977467986) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 6420223629252828135454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441600868428) (lf 9372081032898448162936) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 114908697059465) (lf 3342663) (lf 891790796242960398) (lf 114908697059465)) (node (lf 3825655861) (lf 7822122127965194256400) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429731908) (lf 7822239234749645635624) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846315731) (lf 1157554856136638478) (lf 16846315731) (lf 16846315731))) (node (node (lf 50031738724379) (lf 3482023) (lf 137449020801046) (lf 50031738724379)) (node (lf 4228309023) (lf 9297915701458217795608) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 9298113871936450363438) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812360888) (lf 1056818) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 100617059377319) (lf 878294296514854936) (lf 129753513033766) (lf 100617059377319)) (node (lf 116561655931074) (lf 9150548914451132366872) (lf 116561655931074) (lf 116561655931074)) (node (lf 14966972575) (lf 9371873833230728282170) (lf 14966972575) (lf 14966972575)) (node (lf 140203773386943) (lf 1157559260491448428) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 112710479093899) (lf 3309863) (lf 945832893064888332) (lf 112710479093899)) (node (lf 16174686381) (lf 918844288233209928) (lf 16174686381) (lf 16174686381)) (node (lf 1071971074416623758) (lf 8855220868584682405918) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1080994218401956012) (lf 1157533965012746248) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14295670931) (lf 3539279) (lf 8560181040999756775438) (lf 14295670931)) (node (lf 16711622825) (lf 8855220860888101011472) (lf 16711622825) (lf 16711622825)) (node (lf 16443482325) (lf 9150512894450206359592) (lf 16443482325) (lf 16443482325)) (node (lf 134706483601589) (lf 1157540563022135318) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020239958028) (lf 3473785) (lf 129749620244506) (lf 10478164998020239958028)) (node (lf 516157) (lf 9297942723055982067736) (lf 516157) (lf 516157)) (node (lf 12765696389844770185242) (lf 9371765743541136310324) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 139105067032763) (lf 945863679390810145) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97318121824393) (lf 900827138327379996) (lf 1062958370958917682) (lf 97318121824393)) (node (lf 44535120453701) (lf 7600770212876601507868) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827037) (lf 9150548940839411433544) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 5534662808028219293704) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 4630618117) (lf 3293449) (lf 1125974681820807176) (lf 4630618117)) (node (lf 11068532865974057410572) (lf 1144001175226966046) (lf 1126030756914511922) (lf 11068532865974057410572)) (node (lf 119310502109321) (lf 8043591149838238384156) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 9372081008709192351820) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105864873598986) (lf 3522863) (lf 9002893890470824935436) (lf 9961593105864873598986)) (node (lf 2007221) (lf 1117009263874179139) (lf 2007221) (lf 2007221)) (node (lf 16174948557) (lf 7822320294045380313118) (lf 16174948557) (lf 16174948557)) (node (lf 140203773255855) (lf 88520081686540) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87421443301523) (lf 3375457) (lf 945838390623027222) (lf 87421443301523)) (node (lf 1548349) (lf 6346391613663047041048) (lf 1548349) (lf 1548349)) (node (lf 122609976631495) (lf 9371756733043346669614) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775538391) (lf 2105370) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122608365592719) (lf 3506559) (lf 16375513114) (lf 122608365592719)) (node (lf 1548473) (lf 7600896311467144855576) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 9150422830154240180278) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658288700) (lf 14093918290) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92369178460297) (lf 3211543) (lf 108860778528776) (lf 92369178460297)) (node (lf 97318524477583) (lf 927848737299611694) (lf 9224434994127162933316) (lf 97318524477583)) (node (lf 130306155323589) (lf 9371864809538799108124) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355079848104) (lf 9298140915524447191126) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 26939175854093) (lf 3473729) (lf 7748308128972945932302) (lf 26939175854093)) (node (lf 135802102669463) (lf 1144052852273938499) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410953375891) (lf 6641611585233067819048) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507057856721) (lf 747686058359308302) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330428900450345598984) (lf 3260777) (lf 1107967979624480790) (lf 10330428900450345598984)) (node (lf 12685058205) (lf 6420223625954293252120) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 7896107279136445759534) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393817) (lf 1157540564095877158) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12081004712) (lf 963849490866397200) (lf 11140481062) (lf 12081004712)) (node (lf 1630403) (lf 7822347312344609701912) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 9298239977124063477814) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227999) (lf 1157554860700041298) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 24740152582149) (lf 3391773) (lf 78074720927756) (lf 24740152582149)) (node (lf 3288703017) (lf 1080963973643788342) (lf 129757942218856) (lf 3288703017)) (node (lf 12322920488879407095878) (lf 7379454321087469649950) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 139104396091627) (lf 2105377) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674566190327676371080) (lf 3490121) (lf 1107963581577969678) (lf 7674566190327676371080)) (node (lf 8120639541) (lf 6346391609265000529936) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 7379535391378320605224) (lf 14564368595) (lf 14564368595)) (node (lf 68727597867061) (lf 1107974028549603342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738707979) (lf 3277173) (lf 11140382746) (lf 50031738707979)) (node (lf 8523341855) (lf 7600833261072361553944) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 8855419035764380090414) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 127554154201138) (lf 2056315) (lf 2056315))) (node (node (lf 12215238823) (lf 878301993096364056) (lf 137450094542886) (lf 12215238823)) (node (lf 12027664488512367419458) (lf 9371927857734559154200) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778321) (lf 9150566947541339553850) (lf 778321) (lf 778321)) (node (lf 9445881518900173848766) (lf 1157559260625666158) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 112711552868493) (lf 3457321) (lf 1107962482066145292) (lf 112711552868493)) (node (lf 32439284441139) (lf 1117002666804314179) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712209) (lf 6863008537417445982238) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 1157552656710696968) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295670941) (lf 3293523) (lf 127552879132686) (lf 14295670941)) (node (lf 4094124059) (lf 7822320286348798918672) (lf 4094124059) (lf 4094124059)) (node (lf 48934106587159) (lf 9298140890235679752232) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 1157554856673509398) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282853224588) (lf 3219847) (lf 891820483057057818) (lf 990895282853224588)) (node (lf 1056831) (lf 7527082313574408159256) (lf 1056831) (lf 1056831)) (node (lf 122060556427474) (lf 8043681235024925491252) (lf 122060556427474) (lf 122060556427474)) (node (lf 138004481663163) (lf 1157554859760517188) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 11879653513) (lf 1080949679992627228) (lf 14093533234) (lf 11879653513)) (node (lf 57729259970569) (lf 8855148809891132719132) (lf 57729259970569) (lf 57729259970569)) (node (lf 1826977) (lf 9371927884122838220872) (lf 1826977) (lf 1826977)) (node (lf 3260675) (lf 78074452492296) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 40133315338245) (lf 3293453) (lf 882780298319118344) (lf 40133315338245)) (node (lf 15906349229) (lf 918826688061136936) (lf 127556503011396) (lf 15906349229)) (node (lf 7969930299079227113608) (lf 7379535384781250838556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 9372062995410194464846) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96217938927759) (lf 3277107) (lf 8560181039900245147660) (lf 96217938927759)) (node (lf 65424767508503) (lf 1144031961552699459) (lf 65424767508503) (lf 65424767508503)) (node (lf 16174948497) (lf 9298059819944828796958) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788145326) (lf 17248124940) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118208171548823) (lf 3490145) (lf 1107967979624284182) (lf 118208171548823)) (node (lf 8389107771) (lf 6862900447727854010392) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 7896026214343152943150) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775308983) (lf 141301337702426) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 999903581619609742) (lf 878287698908119056) (lf 1071972167417741338) (lf 999903581619609742)) (node (lf 1515697) (lf 7600959361861928157208) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 7896107283534492270646) (lf 14832804045) (lf 14832804045)) (node (lf 139105067245789) (lf 15838576673) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 900812294652559497) (lf 3326231) (lf 129751499767816) (lf 900812294652559497)) (node (lf 131404458746023) (lf 1135002771931029550) (lf 129755660517446) (lf 131404458746023)) (node (lf 121509793800333) (lf 8855419025868775440412) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846266603) (lf 9150666044325327929434) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175837705) (lf 3178821) (lf 891790796242763790) (lf 26939175837705)) (node (lf 135801968320663) (lf 6346364587667236257808) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 9297942731852075089960) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107209818288) (lf 1157532865903755278) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893321) (lf 3244397) (lf 9002902903167637831702) (lf 10268893321)) (node (lf 16980091037) (lf 7379454317788934766616) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 9298059828740921819182) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 1157559255793827878) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1474732) (lf 1116971880478695440) (lf 7748515307749944885286) (lf 1474732)) (node (lf 46734143692805) (lf 9150512885654113337368) (lf 46734143692805) (lf 46734143692805)) (node (lf 14967070935) (lf 7896107285733515526202) (lf 14967070935) (lf 14967070935)) (node (lf 115457138711701987074490430) (lf 1157562557281550418) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 24740957888517) (lf 3359007) (lf 9224011624975863758860) (lf 24740957888517)) (node (lf 7583703081) (lf 918841538850160698) (lf 137454926381166) (lf 7583703081)) (node (lf 131405666967751) (lf 9150341752166807830558) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639725) (lf 134151224172660) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237139) (lf 3440973) (lf 8560172033800502018062) (lf 1237139)) (node (lf 12416639157) (lf 7379409277394614468624) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 9371783751342576058408) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407239156768820) (lf 141297310711830) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10404369013426501148682) (lf 3252619) (lf 1098969576328445978) (lf 10404369013426501148682)) (node (lf 17114325179) (lf 7379481339386699038744) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278171) (lf 9150666020136072118318) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243499579) (lf 141303619682354) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727112241161) (lf 963877532842246168) (lf 945863679390810162) (lf 57727112241161)) (node (lf 1468220762757849154) (lf 6198817663272125448220) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1056861) (lf 9372026955618059157562) (lf 1056861) (lf 1056861)) (node (lf 1056889) (lf 1157562559563251828) (lf 1056889) (lf 1056889)))) (node (node (node (lf 918828891648401546) (lf 3195179) (lf 8707610877302113878028) (lf 918828891648401546)) (node (lf 168229171806259) (lf 981896882039767116) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436465169) (lf 7379535385880762466334) (lf 5436465169) (lf 5436465169)) (node (lf 1648386740367253550) (lf 1157559253780561928) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 116560313417874) (lf 3424597) (lf 8560235084195285319694) (lf 116560313417874)) (node (lf 67624193450011) (lf 9372080975723843518480) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003847) (lf 9371765739143089799212) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513849524) (lf 1157559254720086038) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 52228882915351) (lf 3375485) (lf 1107993268392067098) (lf 52228882915351)) (node (lf 1056829) (lf 9371756720948718764056) (lf 1056829) (lf 1056829)) (node (lf 137453853434066) (lf 7896125296833490157620) (lf 137453853434066) (lf 137453853434066)) (node (lf 9372081034554964132026) (lf 1157562556342026308) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 15637749897) (lf 819741998096760862) (lf 16375513138) (lf 15637749897)) (node (lf 114912455614661) (lf 6420223628153316507676) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 9372081006510169096264) (lf 1810593) (lf 1810593)) (node (lf 3326211) (lf 9076437670186895654920) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 141841429250052) (lf 3514795) (lf 74770146344968) (lf 141841429250052)) (node (lf 163831125229612) (lf 927828389891956766) (lf 1108000964973576242) (lf 163831125229612)) (node (lf 114912455614601) (lf 8043555121041219354652) (lf 114912455614601) (lf 114912455614601)) (node (lf 1712289) (lf 8855419052257054507084) (lf 1712289) (lf 1712289))) (node (node (lf 43432789811215) (lf 3391789) (lf 945832893065084940) (lf 43432789811215)) (node (lf 11363716799950966136882) (lf 1144026463994478659) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436416017) (lf 8043618172535514284062) (lf 5436416017) (lf 5436416017)) (node (lf 132507192090799) (lf 639588115115261964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447000599) (lf 3359067) (lf 9076842997451894620174) (lf 47832447000599)) (node (lf 94905178124558541550665754) (lf 6862891440528599253016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 9298140892434703007788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440148023) (lf 17247387674) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52228882882575) (lf 3506557) (lf 1062958370958917658) (lf 52228882882575)) (node (lf 1056817) (lf 7822239225953552613400) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 8043744285419708792884) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084797) (lf 1062958374515998790) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 40134926082057) (lf 3326223) (lf 1062924286098292744) (lf 40134926082057)) (node (lf 3154436111) (lf 1134999473396146216) (lf 137452107808836) (lf 3154436111)) (node (lf 1679437) (lf 8043618171436002656284) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 9298140914424935563348) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 783713206245908618) (lf 3359031) (lf 8707809035685718540300) (lf 783713206245908618)) (node (lf 65424633258007) (lf 1144034160575987779) (lf 65424633258007) (lf 65424633258007)) (node (lf 1522266157712302146) (lf 8043744273325080887326) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 62129722695761) (lf 1098966829160628236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 819742003801809042) (lf 3228003) (lf 91269531746326) (lf 819742003801809042)) (node (lf 8389107757) (lf 7895918115857467949080) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 7600896323561772761134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371822294) (lf 141304022384666) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 270361) (lf 878304191582781456) (lf 1126029657402867738) (lf 270361)) (node (lf 2105505) (lf 9150485864056349065240) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 9371873831031705026614) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 16375513121) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 106507) (lf 3490073) (lf 8560235080896750436360) (lf 106507)) (node (lf 1071953480082833550) (lf 1135014320561684532) (lf 9224444002425929318470) (lf 1071953480082833550)) (node (lf 1062963875027648652) (lf 9372062967922403770396) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 68727060930605) (lf 9372081016405773746266) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849055752) (lf 3211591) (lf 1125977980355690510) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 6862891436130552741904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995625029) (lf 7896017203845363302440) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 1157540562485264398) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029859676187) (lf 3408241) (lf 130851950936086) (lf 50029859676187)) (node (lf 4228341791) (lf 8043537104443686584344) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 9298086850338686091310) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554793) (lf 108856349179937) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 161631296618535) (lf 878287699444989976) (lf 9002902911963730853926) (lf 161631296618535)) (node (lf 117111747322053) (lf 9298113859841822457880) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 9371864826031473524794) (lf 17114587351) (lf 17114587351)) (node (lf 140204310388959) (lf 1157560359734657128) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 95117487743115) (lf 3211559) (lf 882782497342177292) (lf 95117487743115)) (node (lf 16174686383) (lf 1116994970222878778) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491791) (lf 7379481342685233922078) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104127393965) (lf 725162012505718792) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295441555) (lf 3440975) (lf 9224254820455253835790) (lf 14295441555)) (node (lf 12416622745) (lf 9371720687753653223440) (lf 12416622745) (lf 12416622745)) (node (lf 16443449557) (lf 9298059825442386935848) (lf 16443449557) (lf 16443449557)) (node (lf 136905641320629) (lf 10805755926) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164982626875817996) (lf 3408249) (lf 409626) (lf 10478164982626875817996)) (node (lf 17114325167) (lf 8043564126041450856472) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694811) (lf 9372080992216517935150) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204713140459) (lf 13154656324) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12416524455) (lf 878300893853155356) (lf 13288128562) (lf 12416524455)) (node (lf 117661167575234) (lf 6862900449926877265948) (lf 117661167575234) (lf 117661167575234)) (node (lf 1056849) (lf 8855365006862502707272) (lf 1056849) (lf 1056849)) (node (lf 2105585) (lf 76974940848136) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 13020315786) (lf 3211529) (lf 1062924286098096136) (lf 13020315786)) (node (lf 1417261) (lf 1080950779504255006) (lf 1126029657402867762) (lf 1417261)) (node (lf 128107132035269) (lf 8043564128240474112028) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 9372026965513663807564) (lf 1925315) (lf 1925315))) (node (node (lf 9961448981879765196810) (lf 3359023) (lf 107761535320076) (lf 9961448981879765196810)) (node (lf 1548469) (lf 1135020364117164099) (lf 1548469) (lf 1548469)) (node (lf 16174948559) (lf 9371783745845017919518) (lf 16174948559) (lf 16174948559)) (node (lf 140203773485263) (lf 76974471200780) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1252047979033067543) (lf 3490139) (lf 82466727739414) (lf 1252047979033067543)) (node (lf 137451705696443) (lf 8043483061248158040088) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748119) (lf 7822230230848925761582) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684412239320891446) (lf 270362) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86441664369572614550798350) (lf 3408255) (lf 15570108442) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 9297978751853001097240) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 9372080995515052818484) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366077) (lf 1157560357452955718) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110511187435657) (lf 3457297) (lf 7748515291257270468616) (lf 110511187435657)) (node (lf 7449468943) (lf 837765192699297838) (lf 9076843027138708570180) (lf 7449468943)) (node (lf 12249052440094493409292) (lf 9371783744745506291740) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136355549880520) (lf 9298276022413756923988) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 927837191354310794) (lf 3375425) (lf 7231799294908138962958) (lf 927837191354310794)) (node (lf 93696104730989123407757334) (lf 1144046259834699888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211795902611) (lf 9371927861033094037534) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225898279994892218925104) (lf 1157507577135939598) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 963870386419851410) (lf 3178857) (lf 10066739222) (lf 963870386419851410)) (node (lf 12685107357) (lf 9297870665461944008728) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 9371783754641110941742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280234678) (lf 11140382753) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1319065) (lf 918841536031588368) (lf 1126035154961088538) (lf 1319065)) (node (lf 581699) (lf 8043699234030272217112) (lf 581699) (lf 581699)) (node (lf 8523604059) (lf 8855419040162426601526) (lf 8523604059) (lf 8523604059)) (node (lf 2089087) (lf 16778215457) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597722763) (lf 3277083) (lf 5534662810227242549260) (lf 9597722763)) (node (lf 3288719401) (lf 918841538581725238) (lf 134154512400466) (lf 3288719401)) (node (lf 1695823) (lf 6641584558137745408030) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 88520082333708) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 97316510998665) (lf 3408201) (lf 9529868302) (lf 97316510998665)) (node (lf 3825655833) (lf 7895909104260166680592) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230546) (lf 8043600163634562908200) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1126035163149394130) (lf 1157555955648282638) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 32437673615371) (lf 3506545) (lf 9076870023447705403414) (lf 32437673615371)) (node (lf 8523341879) (lf 9371702677753190219800) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 9371900848231422787630) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812229816) (lf 2105394) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100067236446375) (lf 878296495538143256) (lf 130853024677926) (lf 100067236446375)) (node (lf 116561924366530) (lf 9298122867041077215256) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114587295) (lf 8043735281518988918842) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 1157560360003092588) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 112711552835723) (lf 3326247) (lf 1044912086343434252) (lf 112711552835723)) (node (lf 11879653521) (lf 927851487487967304) (lf 11879653521) (lf 11879653521)) (node (lf 1071978771065200782) (lf 6862999530218191224862) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1135037413930401964) (lf 10805641224) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12147990681) (lf 3195219) (lf 8781541969884674048014) (lf 12147990681)) (node (lf 16711622809) (lf 9371765723749927010320) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 7896161319033439420456) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 1044923634303172630) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12684861581) (lf 3506553) (lf 130849266090010) (lf 12684861581)) (node (lf 516153) (lf 9371729699350954491928) (lf 516153) (lf 516153)) (node (lf 138003542139091) (lf 8043618184630142189620) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578857179) (lf 945863684692525124) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 101716168335497) (lf 963877533110681628) (lf 1098987168514752562) (lf 101716168335497)) (node (lf 57729259987013) (lf 7822131141761518780444) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 9371909869724328706120) (lf 1827033) (lf 1827033)) (node (lf 3219847) (lf 639585917232857096) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1122313) (lf 3326217) (lf 7231871349203642138632) (lf 1122313)) (node (lf 11879686285) (lf 783718698635870248) (lf 1126035154961088562) (lf 11879686285)) (node (lf 128106595131529) (lf 6863008536317934354460) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642313) (lf 9150666037728258162766) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 87420906365067) (lf 3162419) (lf 9076680866765797359628) (lf 87420906365067)) (node (lf 1499191) (lf 1135023662652096579) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 7896107270340352737310) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788374734) (lf 141296639819788) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 100615582834835) (lf 3408225) (lf 1044917583901573142) (lf 100615582834835)) (node (lf 4094124085) (lf 6420178589958019465240) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068499) (lf 7379517380278345973806) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775538359) (lf 115454224113690) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 855771900802154638) (lf 3539327) (lf 16509747226) (lf 855771900802154638)) (node (lf 1548465) (lf 7896044216647034552344) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 9297996782744185028662) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672121417788) (lf 17248698450) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 109961364504713) (lf 3227927) (lf 7748524298456525225992) (lf 109961364504713)) (node (lf 131403519221927) (lf 963865983540813870) (lf 9224480030123436720196) (lf 131403519221927)) (node (lf 114912724033677) (lf 8043708243428550230044) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621220008) (lf 9150666042126304673878) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 44531361898509) (lf 3506497) (lf 8559964868217642598414) (lf 44531361898509)) (node (lf 105015642742935) (lf 1144052856904466556) (lf 105015642742935) (lf 105015642742935)) (node (lf 133605092909203) (lf 7600842277067709333544) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507057856689) (lf 1157516373229092878) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10330573028833030774806) (lf 3309929) (lf 1125982378402398230) (lf 10330573028833030774806)) (node (lf 16980091061) (lf 6641584554839210524696) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 8043681231726390607918) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393785) (lf 1157552658723962918) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12081004712) (lf 963877532305375248) (lf 945847186716246054) (lf 12081004712)) (node (lf 1728707) (lf 7896134288639582126104) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 9372026953419035902006) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711704186634747966) (lf 1157559258746617938) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 24740957921293) (lf 3440925) (lf 7748272099076415275020) (lf 24740957921293)) (node (lf 3288702993) (lf 1135014320695902262) (lf 130857453863016) (lf 3288702993)) (node (lf 12322848423588720590862) (lf 7527028273677414498334) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057873101) (lf 141302814277665) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7674638256168252850316) (lf 3539273) (lf 7305793436785970806798) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 6420178585559972954128) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 7600896320263237877800) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528305913909) (lf 1157560353694859278) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10404224882845128286218) (lf 3162487) (lf 945847186716147738) (lf 10404224882845128286218)) (node (lf 12819325111) (lf 6641611576436974796824) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 9150566940944269787182) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979483) (lf 141302814277682) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1384489) (lf 878304192119652376) (lf 9076870032243798425638) (lf 1384489)) (node (lf 12027664488512367419458) (lf 9372026936926361485336) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778273) (lf 9298140900131284402234) (lf 778273) (lf 778273)) (node (lf 2105473) (lf 1157560360137310318) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112711552966797) (lf 3506473) (lf 1125976880844062732) (lf 112711552966797)) (node (lf 1378133375436881971) (lf 1135017065582231619) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465229) (lf 7379517371482252951582) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574767) (lf 1157554855733985288) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 98966516727954) (lf 3342675) (lf 134149948997646) (lf 98966516727954)) (node (lf 67624059232283) (lf 8043681215233716191248) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232641470535) (lf 9371927866530652176424) (lf 52232641470535) (lf 52232641470535)) (node (lf 1135043461982863572) (lf 1071945232067444758) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1302559) (lf 3244411) (lf 13153894426) (lf 1302559)) (node (lf 499769) (lf 7600869289869380583448) (lf 499769) (lf 499769)) (node (lf 1126021967399051474) (lf 9298059832039456702516) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9372081034555501134042) (lf 1157559257807093828) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 15637815465) (lf 1135014318951071772) (lf 15570108466) (lf 15637815465)) (node (lf 99135754527527676485877828) (lf 9150296715071022415900) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1810649) (lf 9372026963314640552008) (lf 1810649) (lf 1810649)) (node (lf 3285391) (lf 7748272096877392019464) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 40133852209157) (lf 3162383) (lf 891787497708077064) (lf 40133852209157)) (node (lf 15906218125) (lf 927833887450095656) (lf 129755526299716) (lf 15906218125)) (node (lf 8560226109437932765320) (lf 7527109337371195686940) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361844068098120) (lf 9372081009808703979598) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113811198713999) (lf 3309875) (lf 115458116829196) (lf 113811198713999)) (node (lf 34638307680295) (lf 1144031966183538774) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 8043699237328807100446) (lf 1728595) (lf 1728595)) (node (lf 1144045712696787118) (lf 945832893064945676) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 118209782161559) (lf 3514795) (lf 1125982378402201622) (lf 118209782161559)) (node (lf 4094074925) (lf 7379409281792660979736) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164759) (lf 8855256906177794457646) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 141302814277658) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140627843072142) (lf 711647910458277904) (lf 1098993765584617498) (lf 8191210140627843072142)) (node (lf 1515681) (lf 7822320290746845429784) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 9150485880549023481910) (lf 16980353237) (lf 16980353237)) (node (lf 139105067245757) (lf 15839010924) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 900812294652559497) (lf 3375385) (lf 130851011411976) (lf 900812294652559497)) (node (lf 131403384938639) (lf 1144009971319988270) (lf 130855172161606) (lf 131403384938639)) (node (lf 130305886822541) (lf 9150566931048665137180) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 9298239996915272777818) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361882121) (lf 3195205) (lf 9529671694) (lf 44531361882121)) (node (lf 855785096552431766) (lf 6420151563962208682000) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8929206032956583854226) (lf 9371729708147047514152) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445818464106941382832) (lf 891790796242821134) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14563877015) (lf 3211631) (lf 9076689879462610255894) (lf 14563877015)) (node (lf 9298010295745849426076) (lf 7527028270378879615000) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973385241) (lf 9371846805035894243374) (lf 5973385241) (lf 5973385241)) (node (lf 66528305946681) (lf 1157560355305472038) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1368103) (lf 1134986279256612880) (lf 9076680881059448520742) (lf 1368103)) (node (lf 11953868503918762827842) (lf 9298086838244058185752) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967070927) (lf 8043681238323460374586) (lf 14967070927) (lf 14967070927)) (node (lf 140204578889967) (lf 1157554862176436328) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 42334217805837) (lf 3408159) (lf 675616913275142156) (lf 42334217805837)) (node (lf 7583703057) (lf 963872580610580538) (lf 137455463252086) (lf 7583703057)) (node (lf 114912858267791) (lf 6862963501421172195358) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 137449759055994) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1728659) (lf 3457357) (lf 8707745986390446866446) (lf 1728659)) (node (lf 12416639145) (lf 7526983229984559317008) (lf 12416639145) (lf 12416639145)) (node (lf 14295916741) (lf 7822320299542938452008) (lf 14295916741) (lf 14295916741)) (node (lf 1675405039931916340) (lf 747686058896179222) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1286173) (lf 3277175) (lf 1107976775717404698) (lf 1286173)) (node (lf 12819292335) (lf 7527055291976643887128) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978075) (lf 9298239972726016966702) (lf 67626206978075) (lf 67626206978075)) (node (lf 1702429936701104186) (lf 141303753916466) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10920724719606218145800) (lf 1135014318682636312) (lf 1044942872669356082) (lf 10920724719606218145800)) (node (lf 118211393167559) (lf 6346391615862070296604) (lf 118211393167559) (lf 118211393167559)) (node (lf 761889) (lf 9298276008120105762874) (lf 761889) (lf 761889)) (node (lf 1056881) (lf 1126035157578367094) (lf 1056881) (lf 1056881)))) (node (node (node (lf 918828892453707914) (lf 3244331) (lf 9224119711366920847372) (lf 918828892453707914)) (node (lf 1482805) (lf 1080976068271767619) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 7527109338470707314718) (lf 5436448841) (lf 5436448841)) (node (lf 1648379043718479918) (lf 1107974028146950152) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 116560313417880) (lf 3539285) (lf 8781596013080202592270) (lf 116560313417880)) (node (lf 3959840795) (lf 5829873772398985314328) (lf 3959840795) (lf 3959840795)) (node (lf 47834326425623) (lf 8043618180232095678508) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982617780) (lf 1107974029086474262) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 34636696870927) (lf 3391869) (lf 1126007667169984538) (lf 34636696870927)) (node (lf 466993) (lf 6863008534118911098904) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 8043699249423435006004) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 13288128545) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8560118009301034123400) (lf 837756396606275614) (lf 16509747250) (lf 8560118009301034123400)) (node (lf 119310502125765) (lf 6862945485923151052828) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 8043735291414593568844) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 9224011622776840503304) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p42991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5349a153618c22057c99485ef0bee17fc2a98557033203f462a8c95079a16340d9808118c20c949b0523782be04049ac936316262c7c07c80f70dda153c0d980810b3a0f1c24984f1084a1b2c36684ad0c5a0b0c91b8b27165a1c1c58d53638c22057c99493470bee17fc2a985570102318464a83cd064a16349b0c44302da190c42d8215100e22329a8c31b05960b9c17582e1189e31442eec275068617741425347835e4ca430085530aae03f462a9325866609a41d451bda6b24d2c196935098ef4bec0af801d0032006c0098017264a4d1c0af80b100f2002c040815f02f20404041933118ee05348de934326c203e458f854f09260f1c9a4842503d62c4a9b0c0f32652153425e85ef0bee155c2ba8c98a6870e44041819906ca17bc2e185cd26522d9c0448bb8a37b4d649a19331237a03e458f935f8a9e124c9aec3c7269207ac21251bd851e06bc99491bd0c024cb29acc1ab032d31de0809331051e05e4041934b26aa4d0c0809331051e4d2c9ac81eb18ee03e458f935b8a9e124c99ec3c7084931de1c7810101e64ca42a684bd0bde17dc2ab8575079a325c63e8c9519320c441ab84a1267a31dc8ee82a724594d668de80f9163a2c7c2ce831109260f1c22193578c7a184a8dec0f32652153425e85ef0bee155c2ba83cd192e325464c84a123794d561c8808303320d6c1b285ef0b9a4ca49a9cb9501122d6a9a5c3092696065c9a8cb1d265631f29a7cc5305d62c729a6c85b0712201c45b534b835606bc58e5347851603dc9a2c2eb03754d062d187ac99cf2d349958ce6a64b005c041801b00320074080817902be086c9928217268a4d04998934703660d849a1534985fe46c29a2c0170106006c00c801d020205e40af821b264a4bec9a2933b25f6005c041801b00320074080817902be086c9929345266206cc0e9534785fe3d3c7a583a8a68b0bfc8da533d8e5e07541b387bf04914c96992933d071a0e7c145819701ee0bac629532586124c941c6933103664d0e62a932b16254d0614582e101ed4cfe1ab8308a67b4cc40d98b3b2656335299dc28b2673079c0dd533181ee4cc407e533798ce4cac58b530f87664c3a99ac94311014cce1078208a663154c994532f8766003a996c1e507514cae0d7855702854ca60d78142a64f20d43f7887d04194c960d5835b032d4c8e19493168f7b257441044fb8fb216cc3de44f589f613d42f553218f7e1cba98fc0df001d20e61558838a63b18fc30943e1876a0f8298dc7d90b6e1ef298cc7d90f794c5e3ed8593071205b4458931593022152989c7df0d5a4c461c4894b129a22d2987c4df097d4c3636584c09073042c41c87f710d60722985c981128d4c26478930792ba25da982c98d1201238e4c688e2a60721ec49dc97312754c0694b8208a5ff1fac49d864ca5fb0a540de52fb8036089c00192f9a59a071a97bc9250c15177645188a51002200c4588857071217740b652f58386042c979c86b25e3250c41c4e198fce1f8c3f08e1f0cee3862977c605074e0e9403a80d6a5731b2c95c48cb9226232a3f8c7f1000d4bb6025822704194bae06480a8a54349e49444885a54221323ffc7ff11094ba644192e7800e1fe63fd87f8a5cb1ffc43752d98ffe2332962c51d025d4ade95b81ca896b0e4c25a863f0fc61f841cd92c525b14b8e1d787e70fca18bc31883eb03ae0f640e388cb122621b2970c3eb07de0f2c7bc52df8d8a1bda962c393096a18fc3f187e10bf617cc1cd85750d9a4b1296ec0e1001d4b6e3f387e10d2d4af6463897511dd12d63f187e107360e4c25a92bd25b30c243be52d7878a4b5645e87eb0fd31fa400352c98762132496444a78762129a494c27d12522272969c3b10daa1b4c13d92c1094d4b4648988f4a59f250c47952bda57a17ec2f9857492531fdc49483b10c154b36305886712ea2492965c0dd001d4b2625392c791e61fdc95752c586121de2961c3b1095209f4960c8f51226227a95fc0dd025d4af625a87e30fc21b349458778a5770a94952c60b254a09f295cc7e50fc20e841c987270e52147c15f52b790ce1fbc44c827ca56b09e444c87ef10ce0722959c2a31e014ac6152827ca55f24a430552a981be4aa2956c0e9001d4aae952860aa553137c07e52a78fca1f8c27086f6a54b24a4951c94311394a864ae87f0a5370edc94d529f841e4a7693c820aa537137c1e752998e12359294bc87d0fde219c0e344b58fc61f84306863d251612d43bd529592e622f2949c7e50fc2146c3935291809e03240554fd79fae0a947ad528f878e110a51bc6050be6038428e83e9025e11bc051800e896b17ec2f98575037e0e4c1d282450c1a1f943f08f151f4a3e840268229252628dc39387290a3e13cc25a82971dd2072c433886b0fde1fdc43e88390412044c10981791d3a4a3c7624a37837e1f943f083a107263eb43059269147e28ec9488703058e147451b5293924e1fcc43f928905fe3d3a948c7e50fc228b451f870514754a3e307928d809e003a945c39b07260c22944c04d04194a1e492928592ea231a941c60b24ee0832940c95d10fd49fe3f9927d924e182a93dc7f310fe49aa93cc60b24ef21fc93ac95d124d49ce114926b24e3072c937c87d24db25d4433526b809a08a41065269875e3e0a933c2291f85128e1d884a2a4cb121412e861b0d59) (ReplayFast.packedGroup 6 0x4cdc18f87df01122c8c9a4923702ea15fc2d085a50b4e2c945908b2f0db2192c10a8799111625344c25237835a05c491b53498fbe0c7c00085a90b9617145988b2706a619dc9a4810b106a1fbc425820102ad4d261668709268b0e2498c9341915e4bee4c6898aa46f123458c86090a6615242aa854f164e2cb407d8b2505aa037c36b8c770b0215d459451bd80021f5c3f087e30fca2cc45978b2d06461b5416a828911462004458838906920d3c0ab810b109642564ba8834a1231f5c3f087e30fca2cc45978b2d06a6420619182d510731b5483c4197802e004c0d480bb0172006c00c801d02f21da41158101010606ac0cb819906c20d941b4935506820e2c2f685ef0be217242e68c6102ea324464a87d9050a31c474b8839166a02245a04e9796ba02245ce4839872620e264ec7050e122f3241cc0f501d2006400d8013002e0a549b58c9b084a07ac396934910720a8c8f14c9b87664cbc03683ce850b0c5c166827507123a5c1424c979302228a64acb6f01122f02648cb5901122e12638cb5701122dda630cb0501122c2a115c101010606bc99485330bde17dc30085530aae15642a6819918aa325c64a8c9b17d21f740778c710dae0b541158c770b12162c6488c9d067a0ea40ba834100ee318418f907985120e2474bc8a3130222c263bc7dd09a223ec400891712ce17ac2818740845709a41318c61266e0c7c14488a3100222c411583888ed305e40808019003602e40d4808300221da43aa8c7705960e341ca93591d2e2c4c17282df16322c6c2ee830f269d3a5e1ca838d05d64d441878c5298ef1da497d81790202007400c801b017202ec0d480830026004400b923718ee2c4c74b9078a0fb15543a85079963e004c008801720f242441c9838f07161d540af81b3162a425407c907d210241ec1818b1d21270d5c1ac81d4a1230e4c1c7838b0eaa057c07b80ff2126037c2a7907d212207ac2b38425165217c42fc8576a0f3004400b9079002e46f28e0c15d11e221364ae884ca37b06f418291bc9d2f005c00c8101246e05e400e8011002606a405d801b0ed231dc8e0838b1d2d41f61c9838f071613ac277907d0f520ca45974e978eaa0c4474b51c1802e006491b934123820cac74b51c18eaa47029a0c0190eaa06f410d91c1861e3a5e1828b1c98ef040499493650aae47041c5875506220c1463e4769a5f605e4080801d0032006c05d81a90106004c008876918ee0e341ca839d07424d6474b8b13163e0b940f3909396320c840af907b20fa03fa74bc2e7268931de3b492fb02f2040400e8019003602e405d81a90026004400b92371d2e0e2c1c7839318ee4d945898b1f21262c540de9095864a00340768b250b1a05b442c88051116237c84a8214a65b14f42685095852a4cb40f59095085e2c8284ac64309264d043609094a65b190c83d81ff079e18ac9a090959656191c5975093836605e40809365163e2c64190800d07260e3c1c5815f01be03fc2a7907d213241ec84981eb084a17e430986c509e1424e1c7838b0c7a088283ec4eb078e13bc590859102da216440288df0866190c3d68b2f0c8a2cac24c862b0d8131de00b8011002606a405d80b90036006400e92fb0ed2040491b8e9707260e3c1c5817918ee2c4c58f932d02be03dc07c854f162a272c14a907d03d61d4c596907f212a108421290930bf2123439984f107d2146c84b507f864a13ac1e38b210b2205b442c880511160854321864b0f5a2cba83ecb1520f607fc83f83c70c562c845958649268e41f2996c019002e040491b81790036004400981a90176007463b8b130366005c00c8101246e05e40088013035202ec00d801d18ee057c07b4c7782be040499485330aa6155c2ac854d01fa315464b8c95193616343ee81b318c20c9463b4e9782f20404041932d26ca2c4c74b907903793a5e9b28b1f02be020c0d98b1906424d7474b833b165e1f6c2c9816d10b6201c4c387950da21b6436a8b25165a153c9b5c62d0ea54d7e59786d516594d7658c87e30fca3a645978b2d01fe1b542778ea8a65b057c08091c1162603dc83cc28f1d2f4d2c74b9079265a0bfc74a507985fe41e274bc2ff1d2d4d1e31e866ca383057c0809329268e14cc2a985570ab215346308c97192a326c192858d0fba31de0b6885510ae2004401891711fa13d42664769a5f605e4080801d0032006c05c81a90106004c008801718ee47043b445dd864217723b4c0b102be002403d80790352020c91b935d26ca2c4c58f815f01be4dac0d9815f163203fc3b4935f16394dae0d9849301fe153c2ce83c7084a13c431686f90cce110a9b2d32926ca03942ab832118e14da60d793290c020ea29aec15f237a0c6c9b28b1326ba2c7a9b3c1b301fd4d760d9849301fe153c9ae5365a652039407385570ab231c464a8c9b05aa163436b936382da0a2442b936192d622929a1c6c90c2548de04181ab2686065a63bc1790202006400d80b90352020c0088c7723830b2c1c6839526b20c249a7831b26a22c4c17282df1632177458d4c7798ee4bec0af81790202007400c801b017206a405880830026004400b923707224d849a18b1323822c7a3b7c76f0af11da6190838b06820c441ab876916362cbc1669316a38303e407b86ed0a9e06cc04084930b3a0f1c21284f103d61b348e05343a6aa)) (q (ReplayFast.packedGroup 6 0x319c1f1835f22ea1cb427f917d054e367264dc017020206640ac801d0026004499485570aa602c40418c9b264a03f474b8c668edf040405880830ede4ca42a685570bfe17bc8de93290aae154c2ff85f726f7325499881bd001a0f34833807b26a7087c2214c95992a4d060d98078a64b4ca42a685570aa618042ff85ef035e326c07e9325192a01e48dec00b19270f9c235476f82024ca42ab80b118ce0d9c3b74c67992602240438c669927324c0428d308edf04049948553193603f43b78e9784c63a5a64dd3290aae154c00680e5037a09a49b4821b079a419a3b7c101265215342ab85530c0217dc2f781af01fa4c9464a807900160f8c74b8c9b09761dbc25e4e97851e4da264dc1e5079a45e48ba915109fe089c69a4c95a0ce312e1d983cc8333040404191bd033122ae3dc8307a6820e220cccc4b0356040400c801b01064dec1b28199166a02249c58b40833306ac080808327160c1c9bd836906ca0d841ad83930716312c0d58159003a006405c81a90026324474b8c9526a61f643b68c71033217b42f785c90dce3274396817501d203d42eecc9b22f906660d5810101060662183d37b06d20d941b0835b07260d0462581ab02b2007400c801b017206a400885dd167a2c045a78b3b16722cd43ec831b011205945a0885310aa1734246880b100222ac458838905a20a6c5a583070aaa1d743ac8609168e16645a645dda6f6312c0d581590202007400c80b9010600442ee9385271717340cc538586d20d941b0835b07260d049c2538996122eac5c98b810fb20c6c0b2885310aa202c40088ab11620e24168829b174e0c1c3aa875d0eb22e8c5d486f10b321ea29c3c501054e2e229c2c1a919223a5c64a935318c21f6418d816510aa2004458838905a24e0c2aa829526d54e0e5de808916d517769bd836506c20d6c62580190172020c00885dd0b9a4e0a9b8d37117554e0e0809381835606629bfc3ff08d54df61da800e8bbb06a4648935318c231c416685dca6f704040419358a6eb0ed421146e78c5a4dac3a886e70e5d2d565a8808916a92f663ec87dd17b14dce4048920a6e31f649a65355839a0afa9a6cb8116e61db45c94c4b8202020c00b8c4b237b0e349ac4deb83a6090a6cdc673049135c6401896898b3059c62bc5eb10aa260448b4c4b8356040499485ef033122366f58d711b361f7414242a98b020aa2425d34d02c91da62bf859b0b422ca459282a98b564dea0acc1a9017602e400d801902f21da40ac808302020e349ac82a916260bb459682e516320b7c58d87dd0eda4d3c1ca83088edb0d0c142437d939603ac00742a9872a0b2c009800105ce0bac17082ef17ba31446278c5d01e2316436b853d032e0c7c18b8c4b02ae4dbc4258c570fde162441a8c770219065e3ee828911462004458896707120aa43a0415982b246f41c9838f071605e400c80170022004c0d480bb0172006c00e87690456065c57f81ad163e2c4c07a8b2503662c549aa8b210eda0c9c1be8b2f0b4e05d23b6c58926ba2cac24c862b0d82190c446437da6aa005c0098019003a06a405d80b9003605e43b4822b032e2bfc58991bd02b206cc0b880f5164a2c842c48b15020200041be8319064e2c740ab8b2f06ba0d644258b31266e1fbc0448835164604342d9937b165216fc3b68578a6ab05e400c8017002606a405d80b9003600743b4822b032e2bfc8de838b02b203a40d689cb26a94dbe0d685a500ee05d20acc017002606a405d80b90036006400e81790ed208ac0cb8b19037a46f41c581790032005c0088013035202ec05c801b003a1da4115819715fe06b49b78b2502b205d42bf859b0b4a169c5948b21165e4dc43ed86d926e61d6c3ca8985100a237c217415982f200640cb8017002606a405d80b9003600743b4822b26de2c9458f8101237a4d9499b8089164612341c98aff035a00040b88077164216249b8937305e24dd4598836b0fb20a5c08588350fde212c0ac85af26f62c9c2a485c50c114dee29a84a10bd613349bcc91726ef260447d5375891a0e4c1a083630b962c6c30482850aaa1f7459653738682000458e815706ae0d744258b1b16621fbc16687d9106a0e2408688b70a6a16cc48ec807123a17aa9b2c35926ca2c729b8c589237a065c00b8011002606a405d80b90036006400e81790ed208ac000837d062e2c740ab835d10962cc43f78835021a14d42d985eb122e200446d842ea6df46f41c581790032005c00981a9017602e400d801d0ed208ac0cb8aff035a272c2d080eb26db05d4035800ea6cb0d041af836716362cc49a5c7d9050946f60bc8019002e004400981a9017602e400d801d0ed208ac0cb8aff237a0cd40d68b131396020c07480f5164a06cc58a8889075209c4595934b26ba2c849aac5a526aa05d29aec5890c9222329aac06d001d4d462f7846aa697005c00c801d0202006c5898aff066a06cc58a8319269522263f187e50fce2cbc5968b2b0b160c9c369853d0c8e134410a88fd12d622228dec1790032005c00981a9017602e400d801d0ed208ac0cb8aff237a4d2619c81bc91c314cc2a485550a9e2c9c5968b2505aa1b5c2c58c76911b0854219888d123e23828dec1a9017200640bc8769002e004400980bb003600741158197163246f457f81ad163e2c4c08083a904d209c41318b151656) (q (ReplayFast.packedGroup 6 0x70c1a58b13160202140c28087166a2d04626884b06422cdc16e8dea989b12341d0839d0fb21f743ef8b4f16962d2434a8bfd8c4e1afa1a5c2cb01060b9c17082ef06960e741c68dea96b30e541c68308869706a41a58085030a32d45fe887f19750d2e5ee8c4f18ba314462683210fba0d2c4254b33830a21fe19087dd109520d60448087162d070e0b282eb05be0b941ce838d0332056400c80b10106004400b80f701fe00240e1807b20ca21fc39fc1e70485070e2a78493078e07ec212416583320564080801d0032006c05d81a90022005c0e18165167a31546009329030e14cc2a9855919be33942c687dd18b105960e1819902b2040400c801b017202ec0d480b10106004c008801726562c4c0428185030e021c59a8165168113d61ac83a882cf1b14309416582024cac5808b1302ca3a3474890671d1e06ec0dc8247051e09845a383a920ca161c1b3835906be059c5a78b3b1672214c3ae82a71016262c3dc416582024cac0b2848d06be2ce40848b45053b17141ef846a82cb1234080932b16022d646488b3b06360594429885510b2202c4008805131622c448b888b09ea002406f807900f6098414e8333087a20d42ba846f168e19cc346869516922d3c3ef875d0f7513d6080932b16022d646488b3b0636123407c8c711666098414e806f09ea13bc59f87d70fca3c8c2c8838916961cfc2f54b339666020410a83c70b3a190c22144f5891a098414e833300de20d41d484df167e11ac78c8e530b220f7c27a8b4499230cac1844c718a9e12349be807b18c30f1c20e4b5981ee03fc00481bd00f609841e3829c924b16fc304428185022c42123c3b30b7e091c99248678b7a1822360c7e709321b0241ac5f30bea0ea23fdc3c70b3a11123f7c5bf091a0e4c1c885970c1211bc2358409047a07fa1f1c7e70d810a060448087266d091e2ca8597079d070e1f1819902b2040400e8019017206a405880130022091c00481c3163e02140c28b5d050203b464a4281837a1dbc5b98b09050203fa3b7c36706b20d7c9b842818642059442a88011162098c14e935509d613bc5c082cd26460e245d487d70fbe0cec3d686631749070e140827f0ede091c00483e30332056400e8019003602c400980110006037c3fd844f2682419c832906d038621fc1b38b5920de182c49189250fd61fbc49788c70c4a219c398906907be20d25acd06d020218b42098401106a1714294487f98c236723fdc24701be0a0413f876f00120f8c0ac801d0032006c008800300022d64832906d052a41cc0e18c7104460d9c3fd906303d641bc3058923124e1fac3f9892f10fe189410687310e660c0483a90770d921ca2638cc9118c30a8c0ea906296b302c49a04b11964602145b048f591620e22140c76f07260e441a0824707c6056400c801b017206a4009801101be03fc2a788f520ce3a3c832906d09d613bc839936b16b2123430485a90b7e172c2e2883506ae070c1408283071222bc458880b1002262c42a8165161a2c445878b070a021d743dc4b5982b2004447a83e301fe3a3c2a781bd041e1dbc00c80b9002e000c0008c7104462d563059277041123d61f180ff048e02c400481bd00f6124c1e3859d26a51dbe123800907c606640ac8019016200443b788f5036601e47468101237923d69a08e908edf004400981590162091c00481bd04d20a741f180ff078e01ec835429d9e16419c784876e848f0f8c0cc8159003a006405c81a900220a741a0838b0726091c58f808516ba0d9c1ac835f27124dc2433c00309fe0f5a3fdc2a325ea021c5c24247a6fe09fc14e839307220f8c0ac8019003602c40098011002e03e42a787fb091a091c833829509d6137c9b590650c1241b42e585c5038620d6396938720e9070e14b827911321fbc41a8867021e042c280808520ea070c15c9062848f123407c854f07260e441c7808311ea326c212841d036607ac04082470b3a118430448f5891a03e42a783930722040464d8425083a06cc14a81eb076a0f7c040916322a2167411382a309e218245ac85bf261a0b123fdc3e301f2153c261937f053a0e4c0cc8159003202e40098011002e000c9c1906703660a541d984df26d641b45aa836706be182c49587fb11ea129427984ff0a021cb41f4918896ab0e4c1c581a918c22d5483f808522e94e0e07c854f07260e440588c9b03660a5403c80810016124c2ce8609083a13c428a83e8a6ff0f8c07b537b8d4619fa649c109170931c61c9838f068206a46308c710642059442a880111620e2416682d519224e0c3168751057207fa14ec3e30332056400e8019017206a4041801119262c7c5848085030a061c0438b5d173a03dc14e8b5383662d4a14ec263064a05944298855101620044c588b1048609240e686730d2a2e045d587d926320a741c44c9387c606640ac80190026004400b8c9301ed4c96246937f0c11324e08080b101f2324c7468e91237b0a3c1d4906504c6079483182bf0546367658d808516b1324e6ce81b3192602028bac08716c136767858c9b83660f1c0404c938a9e124c1e384251e120a3c0fb83a88edf086c1d443e383320564080801d0026004400b93290bde17dc2ff85530aae15642a6876f1936020c6ce800900160f348b18e9722f2324c1f14e97897612f436685789b3b0404058937a87c7) (ReplayFast.packedGroup 6 0x17ec0848b91171a03a438185dc90cf2e1c0848bc28dcf098c19a81ad02020ea41b3835906be1b9c5ec886716ae2f045ca8b85177a1c1416880f5176a14f45c18bb90b3616f4304849309322eb45dd85890bd6245448b891910162004401898b11b625a498c8b010865219e19a81ad04c60ea41b3810106b20d7c3738bd913a6123427a80f50fde2e245e68bd1172e2f0c5e5853d193a2e0a3f7c109170e0aa45c546e78c5a4dac37986e70ea21b443788b570e022efc5e08b95176a1f6c4704281830e021408081a901060a044108b6501ea2d8c29a87ef0fae1f8c3f28b6d16d620e6369858b0fe717ac9bc84d08fdf123427a8b6705521f6c3ee8b6d16d61bc49b543158352020c4e5883916a2272c5ad8b1b10ce2c8c5ab8b27062a2cb438387f30fde2c9a433cb5b1636219c3eb87e10fc61f943f38b31165e2cb459585b7069e0b4438286752632262c40588af07120c9c492486796b62c6c1318335035a0ea41a0836706b22cc458e85b716e22dfc596870501ea2c9429e8b2117062ca42cd886697071f642c0875d16bf17ac5af87b896ff1f64316936b0de61d4436886f1164a1c0459788e1863a1d642c588e096e30cd40d6826307520d9c59887d916b62c6c59387090dce1cb407a8b2505522ca42cd80e90bbb0cd40d685dd02e92c862db87d9092612645908b2b0b1219d45b7c5eb26322d7e97d89149073272c0d48083050220e45a8c5ef0bee15242aa854f164e2cb459287dd05522ca4444c0e9045520e62468821164e20e459687dd01ea2c941548b2909ea2224492c1b3162920e624687e526d61bcc27a86f1164a2ca459787db05511fce3f0872d1e491fbe59687dd091a13d459482a901ea2c9227ac1ad12490c5624681ad0fca18b49b586e70de610942e583cf0b4a1822142c0170022004c05d80b90036006400e819902ca070c0ac81a901060a140c28187010e1fcc41c85330c0215242aa854f16be274c5ad8263035a1fbc5c48bcd17860b343ee86d70eda065c5cb831509e91fbe13181ad02122e345c387dd05aa2dbc36b82a9075231dc5c585890fde2e0a4e9cbb716b6324a41cc2630202274c41c848d16a22d5c5ad8b7096af17141ef8b5716ef0edc2944b71835a2dc45c48bcd0fba1db45cb832f06b20ea43f0872d17a21c147924b7182122e345b78b710fc22e4439687031e492dc60d683a906ce0d645c88b7f0e0622ac5c589258b3624925b7c2d50fba0c5419e8389171e22c436a8b699002228c1444b51891a18b49ba8b509073098c0d68b5b170a0b345b48c01177a1f743b68b95065e0ea43f18839177d2da61b3835917824d2c5ca49d38202274c5bb8b5716bf2de40848b7116b70d7c6384b57891a17141ef85290a5e11c436586930c252d4613187e50c5a4dac6008a310ea21b0c1b3835f0e5d1fce04281ad020206a4041828116ae12343f985330bde17dc30085490aaa153c5b28b6b16c60b5436b8c770b122d7c992844500ee06f23f9c48d010a061c0c281a901061fcc5b587dd05aa20845b281091b3a2d6c5a887e316da20e6191883896a306b45a8860896b7166c2d08b6705522d8a5a8c53905aa1f742df85cb16ce2dbc38188ab16b62ccc134827116a22da418f8389115e22c4459880b1002200c4c5888712d24c6410a8b018d461d0a455c2d50fba22aa410c48d05391fce246808513a2061c0c281ad0352020c3f2862d26d628c43a884250da22d943808109048e36745b3871b16de1f641548b630dde2c045b64285802e004c05d80b90036006400e819902ca070c0ac81a901062c64142822304c64d946388b1b0fe6300459647f382ca06b40cc8019017206a400087dd05aa1db462a8b1d012a0cbc41083a90fe61f8c41b8b2f021a0c8c36a8539032d31c61318c59839a090a62ac2d50fba06b43b68b1d065e0ea43f087e30fce2cc45978b2b069e1c141918675060e4c6a600c1ad0fca4d241d44285820206a40418281050a4cda580c3230b0a1d5c470c7b90f2a212e4c5898d12f90a1658c9091035a0a142f785f711c22cbc19e923702e91da62c4936f16410a160d68b1921220a1459687dd091a272c5188b2710962c043b4860896030b543ee85a90b7e172c5948b310e060d4c5808b33163a22ae18b875d11552cce0d6832f06ae0ea2580c35305aa1f741348271162a2cac18f8677268928c624681ad0b8a0f7c304841d0b4222362d283ce90972c640d69091050a2cb43ee8b1b0eda2c7416a848d164e14e44258b250dae31dc154857f124a2ca2425cb2d16362c9c383848d035a168430485cb0e5a03ac19785a1035a05d48be932f069701ac0de4285891a272c2aa862d26d61094211875109de0f7c3618247164a2c9c25c8b2909423c6c15441c3820206a4994932b01de03c407185ef0bee15642a681c3010a06141a58263111a21fc4258285059a0b546cf487f86be4d52142c84b10fe0a143ee8ded0212367a446c32f06b24da2142c285111a0c5c6cf86d720f121fe6c881091b79212e6b481091ae50d2e0d48d331a6a28c469d87dd055234dc115ce970ae9070e0af822a82cb06640ac801d0032006c05c81a90022059416581c306962cf462a8c0105ce0bbc0c28cc310fe33921a5c2cb05ca0bac1768b73163e2c245998ba6838705941ce838d059606640ac8019003602e40d480830022)))) (q (q (ReplayFast.packedGroup 6 0x202442444f989f21f843f38db70fca36e430b8da10c32334c44586430fc636ec3eb866b0cd206cc6b686d5064627741dc83c71b5614f42c587991306200c47e84d093bb1f843f28db90fce36dc30b8da10c32334c30a86050c0217ec2788425006603fc03b883489f31f843f3888b0c86296c3f18669084e277430987e10fca36e43f38db70c2e368430c8cd30c0a1854300842500662e442a282db00622bbc244825f0352005c36887e31b761f5c2fd83a7073613e43768d6d064604ec42088431002200c4bf882d0f32031c2c98053143705d460d44f98fc21f946dc854505b61f9c6db848904be06a436886170fc636ec52c87d71b56162c09d88411086211c4008803100e23ec416891912de134426780c70bd61d0400a83c109f21c4445e897312ad27763f387e3111619a433587e11b6e1f946dc86171b42186466989d9878e274e0d986fe9117190c3f087e51b721f8c6dd87d7111635b40de86d506460b5432f82891b4a22942c7880313061e62445c9d3111618f43f087e51b721f9c6db87e31b7618141cd83930616366443786d31b5627643fd86710366334c318861913a927663f0839307360c2c6cc87e51b721f9c6db8da10c5e185c4eacf5706023f2a4e9c60d139b1f943f1898b852a1be2492c30b1b3122ae0a6875b1e4d22366d385b918f5222e31e80530c861f843f28db90fce36dc3f18dbb07360e4c10f8cfd037a0964193821511160c2c4028d9910b221bc3698dab01e603d45c88c1b034e22262c9816c90df3f741808f5c90cf0f0441cc60b117a25cc491480d81be037440648358bf60e9c1cd8174904303740cd480d9dfa3edc3f086010be63e3429484ff1b591fce76987e10c0a0e9c1d28e7d01b202cc57747ef87360e4c25a830c8edf0e6c1c986cd06151da63f387e51c12191471e473f86024b0a373c7e70fc618ec33445dda50223c227acfd30fca1f841cd83931e420c3c1828d931bb21c146ea437d92e620321add2cd03950c7e43792d907b50c5615192b6859714740cb42858fc2172c30442818b3605d20e1c35b033906d631487528333066418e83191811066660283271859065e1da83e882cb124c630415998ae05b200ec3930be6067200dc01d0032006c05c80bb0352020c0098017033205940d6815905960e840e1819716262cf40428185030e021c59a8b41189a12341408b430bba14cc2f785f70a9215545a28b4b02122ce416e8b370dae31dc2c48b3f264a111403b81b4850312341d081ad0b42153c30484f50b9617145a38b4f168a042459c82e305ba2d2c59b870311562cec1ca933e832f020c0cb839d071a1cfa0cbc2df0386020c41a8d9d1622065c042810916ba20845b24197838620d458882df1b3a0bb417283a1072a0b2c0d48b1f16322cb43ee8281164a14f436b8197063e2c541428549164e1da463b4285891a272c51884f5164e0aa459442818b420b941ca81ad02ea06f4035837c838706a417382eb05c20bbc0e18187010e0a046618cc919ca1f743b68b5919a90a0617782e105d60b9c1d082cb0202155c0788281091a13d414286e70b8a0f7c5bb83148dcf331c6798cef19e21f7429e86d70b021fca142c109199e33046668cd10b0214f436b8c76850333b46628ccb0fba1db45ac8cd683870bbc17082eb05ce313c6288c5d0fba1db45ac934e82b305940cc8101003a006400d80b9017606a40418013002e05640e18b13167a02140c28187010e2cd45a08281050a1f5c3f187e519ce2d2c07a883916850a164e6828501ea2d0c2ee85ef0bee15245a282a911122d1a140c101166e0a043eb87e30fca339c8408b4a85032cdc59e848d035a040414282811686177429985ef0a9215545a28b4b02120b5436b8b3918ee0d7c2c58b4d067a0ea42378237057d17765a1848d139a13d418a8b4705522d12140cb3d0a9e0a02142c7dd050a2d2a18ac48d035a17141ef8609111a1072142c48d0fb21f7c5a78b490d2a099c5fe4281967a12340d685a10c1217145a2810916720d7c14083a904c206d2140c3390369070e08081a926524cac07880e30bde17dc2ac854d1436337c6728ce10fba0aa41158ce282b305940d6819902b2007400c801b017202ec0d480830026004400b81c30502276458f8085030a061c0438b5d173a098c14283350bba0ea418a836706be2eac5c081091742152c5d387050a8e17fc2f783cd22c645f4151851122a208f423845dd8fae1f8c3f28ba9174e03d441c8b9e862b0cd413181ad07520d9c1ac835f17562e4c5c08315174e1c1407a8b9f0a7a2e0c5d184f5091e122c5d28b9b0bba2d4a18acb8113b203d418a45dd86324d7218ac3cd052a1d4c8b181eb05464542142c263035a2dcc3b7828507521f5c3f187e5175242045d342858ede098c197833d17521f6c62c934c8503005c0088013017602e400d8019003a06640b281c3035a056408081a9050a0cd418a8185030e0a0429985ef0bee18042a485550a9e177413183a906ce0d641af88670dce27745c48bd1172e32745c1888917951b9e1b3835f17b204243f789d51111177604281a913a22d945b58b630fba0aa44448b668503021c0c38185020206a404182810dce1f5c3f187e501ea17745ab8bbd177e2ed441cc53d107123869bc85ea8bbb2d6c3f287e10e5a17745c48bd1193a3c922eec7e50fc2) (q (ReplayFast.packedGroup 6 0x13e43f08a590fca1f8c30085f30dfe1bdc13f86c30d8e3f3c7da8f5904f2225c3f588bd16723dd42008f890a4e13f46d64b3980260f0259bc4f90c0a17ec9474b358fc21f946dc87e31b76296c3eb8b1f001e03b40758d6d18360b545884b3189f21f843f28db90fc636ec30285fb0da64a3c6d547f389f218142fd87f308852c86076800e963f1f843f28db914b615145c880e7001d20363f187e11b760ca42c987e71b6e122412f81a90fca36e43eb83a70e8a259c4b4880110062154416891902d6030c2f581810106007463d47f38fc21f8c6dd8b310fca36e43eb83b9078e36ac369853d0b161fcc30a874512ce200447d84d08fe71f8c3f08dbb078e36ac2c587e51b7214f436987e71b6e1aa400b864719fa2c045778489035213e43eb83a7074a0e841cd81ff036607546b686ff06463f143518fd5047e088476987f300ee306c791801d02b2060463d46a989f21f843f28db90fce36dc3f18dbb0c0a180435486150c32334c4068e77084a191c3228cfd1b4a06cc1e38d6d0dfe1b5473e480d8fc21f9c6db87e51b721aa430c8cd30fc636ec58f803300622e4457781a7091220346d2858f0c8a274c02980c71056286e40088db0861274e3f087e71b6e1f8c6dd864509f20e941cd8ea500b6088467e480d8fc21f9c6db87e51b721aa430c8cd300622bbc0198b9116422c7c27c86050bf60e9c1cd8b35089a0f1c59b880d19fa015c50d480d8fc21f9c6db87e51b72186466987e313a6203259bc7e30fc236ec3f28db91b561b4c27c87e71b6e3a9475486470dfe06cc67e4b358fc21f9c6db84890fca36e42a281a700a62c4e063888b905a200c421813a831304043f187e11b761f5c2f983a70726164c19485eb071206240cd8c7a8d5313e43f087e71b6e1f8c6dd86050bf61aa4323864519fa36945988b1311161134029807500ee2bbc60d81a904be164c194876f1056200442a816c96631f843f38db70fc636ec3238cfd0fca36e416c82d519a606cc6b64b2d80de003a589c7e10fca36e46d587e31b761b4c3f38db70d52191c67e8b131cea39f437f8b2b836618c2589c7e10fca36e46d5853d0fc636ec36987d70e8a25b4402887512d2200c41687e71b6e1aa43228da50c8e33f427c86050bf62c7c3b7844d082e3f140f186ff0366334a3b7c05300ea2bbc0d4876e8d5313e43f087e51b721f9c6db87e31b761f5c73b8fbf081a105c58f86a91292200c4b48b21162636ac369853d0e892c4e3f087e51b7213e473b8b211f7e103420b87e71b6e2c7c3548949100621cc5898545172200cc0f18cd2964f4a544624b2185b20b6c669803317212c4e27c8e771f7e103420b87e10fce36dc58f86a91292200c4b488431cb21f946dc87e31b761f5c3a287430daa2c4c6b6813916411aa627c87e10fce36dc3eb86050bf617cc35786a9090211ec24486731b4a369c577844d019211c258fc25d04be334c0188aee9627040438084f90fc218042f98fbf081a3e2429785051b59222e27c87e10fce36dc3f18dbb078e36943228e77082e3efa3b7c489018d13e627c888b0c861f843f28db90fce36dc3f18dbb0fae18042fd85f30cd619a43b78b130bb2178429c853d0a8215146d68dab1b422e441e384f10da203c40798c1b0df20ca436187990a5625fc09e88011602251c577825f0d5d2c4e3b787e70fc6222c33484f90c861f843f28db91b761f5c30085fb0be62c4c36886d30daa36ac6b684f101e603d41dc83c71722306c6d081a70b260ca458f880110aa25fc0b487970aea36cc2b38f96963f1f843f38db7090a1f946dc82db034e1f5c30085f31082233c4b3813707ee1d0c08085050e0214ac6d64b1389f2190c3f087e51b721f9c6db87e31b761f5c30283a7074a2c4c60d81a50b260ca4588879906fe0b6416d897f130e334c5c88801100e251c42d86af02da121424480531b422bbc01980da96271f9c3f1888b0cd219ac27c86430fc21f946dc8db70fae2c4c3a2896712d225bc4008803100e25fc4a48847163e2e440d3813b002e2c045778b2384be12243574b1f8fc61f846dd87d701e203bc6d58d6d0b162c6e191879896270b6c16a8b9101de35b2588c3290b261d143cc8967146326044bf476f8fc21f946dc876f19a60b6424f87e70fc6222c334866b09f236ec3eb8a311b562c4458987450daa35b458d8b1f16022bbc0108b2181e62e42580c605074e0e945804b1f8fce1f943188e7496371f843f38db704ba1f946dc82d909f2190c3eb801703c621cc43a8803100a252442286af0bd21214244813b1b422bbc0178b9096271f5c3f187e11b761f946dc84f9093e1dbc66982d9146236ac4458a5b0a7236b4256861296231f843f38db704ba1f946dc82d90fc6222c334866b09f2190c3eb8605074e0e944b4896d100620144a488750d5e078c244801715de2c0603a80da94631b4c29e858b0e8a133c9bb8966924b1f943f3863091831b1c953486f922623023b7c7e70fc6222c33587e10fca36e46dd8a5b07360e4c51886130d9a06cc6b686d510de249227cc88b0fc2296c27c876f14631b1c309476f89f21f843f38db70fca36e430c8cd311161f8c6dd8a5b0cd606cc6b686d50c261dbc366886f1b31277635580831b3520363f187e11b761f946dc8dab0da61f9c6db86171b4218646698033080620340d980fa9093) (ReplayFast.packedGroup 6 0x360c0d98d010c8e0c9c10a41858fc222240198bb300622be43f28e130fc6385436a818491131fac3f087e51c261f8c70a88890daa1b4c6c18e03036603d44eac605074e0e94040807f009e0362444c7eb00a61f943f08e130fc6385430283a7074a222457c80d9009e275461a807f0b260ca40d98d8305aa2cee0d2936293ab1fac40687e10fc638543f38e0f00e22752444c80d0fc21f8c70a87e71c1e22240d98d010c8e0a547e648898fce1f84707848904be06a43f580530fca384c3f18e150fae360c19182d5030a2ecc14488a3114a2004401882b1162215c06183891676222461a4b3b81061f943f187e1074e03c400e86ff194205fc79141858fca1f84709854505aa1f8c70a83230fce383c244825f03521fac02987d70be60e9c1c982891146200441588411162030c09b8389010604040c2819f19411fae40683a5073608843f54aef8a8a04ea3f5c7eb0fc21f9c707880d0fc638544eacd010c8e4bf47e647eb8fc21f9470987e71c1e275430b8de50c3233ac59d8af9101a1f8c70a86d50da6360c70181b31a021fac5774b3b8c0a0e9c1d2803101b5275640687e50fc2384c3f18e150fce383c4ea8d8316862d140d98b3b1a0230d43238fcd01ea1b4c7014b45901a0e941cd822103712d0e3f089d5052a360a59dc7e113aa360c59d880d0fc638543f38e0f0c0a0e9c1d281b303fa340406d87eb15f12d063f387e503d618c24eacb3b101a1f943f08e130fc638543f383a1072609fc36a89d51f9a1be47ac86c30c623f3c0f58b3f967e3ce24eac7e10fc6385440687e71c1e0e941cd89d4967f0b0459ec2a503112cee1cd880d074a1f843f38e0f0fc638547df89d58c8e088468048f3913a23cc13c87070949248e491860a901b1f943f08e130fce383c3f1839b072619c440686690c7a06cc3188ceb061618644ea8dc6967333ac30c86311f8920363f187e70fc21f947098e151b062cc436a86690c7a20347ee4b318fce1f943f186f90c1a19a2577c0f51869274e42a89811081234e402894a911b019c007480d8eaa1f843f18e150bf617cc1cd8393061e15e46e3875b1c191fae0af820f0c8e015c0408ea48edf1f9c3f28fc503fa18da354ce6d1cd60fbc73a4639929a234a27cc21f0cd506263f087e71b6e1aa46d084850fca36e430b87e31b7618e467e86470fae0964357894b100a246c45a89491006210c44684f91f9a1b546b689d317220b6c0d387eb0a8203d409b8189183518e63f087e71b6e1f946dc86a91b42185c27c87e31b76203436a8d6d0ede36943228fbf0fce1f940d986388edf1f843f28db913a62e4416d81a70d5236842a087e71b6e12145988b3900ee01d460d8aef04be1dbc416882f1006201442188b51236062409c4b3996621f843f28db90fc636ec40686d51ada274c5c882db0fce36dc3548da10c2e150424284f90c0a17ec22683b903660fec66988d704ba2cde0f18b35901221e2406c7e10fca36e44e98b9105b622343f38db70d52368430b8541090a13e43f18dbb0fae18142fd8fcd0e8a19144b68da5100a234c59883fb101a0ee42264b318fc2274c5c886a91b42005c0118b0115dd274e3f587e10fce36dc3f28db90d52368430b85410fc636ec3eb89d301e635b458fc32305aa1d145b4896693a71fac3f087e51b721f8c6dd86d513a522363f387e50d5218bc446480d80a61f843f38db70fca36e43548da10c2e150424287d705b61d144b48803101a069c4168c1b00e22bbc12f80c6901b014c3f087e71b6e1f946dc86a91b42185c2a087e31b761f5c588880d0c8a2bbc03a8da4911b1b443f587e10fce36dc3f28db90d52368430b854109f21f8c6dd86050bf63efc323864519fa3694446844d00a601d403b8aef1836203416d82d51722274e0798d6c911b13bc3f5c7e10d52296c1e687e11b5617ec30284f90fc21f8c6dd87e71b6e1aa46d087eb088636923f9c7e70fca18ba3f5c64507763dd2354c4f90fc21f946dc87e71b6e1f8c6dd87eb1b4a19143548dab0da622f47e646a98c0a1aa400b8601111a108c30a87f307721f843f38db70fd6369424087e31b7619142c787e51b72296c3eb83a7074a274c029843311b6237c4008805128e2614357837904be1e6457786d501b235b44eec0ed251922363f983b909f21f843f38db70fc636ec3f58da50c8a3964240858f0d52005c3f28db90fae0e941d0839308023efc30c8cd303fe07544e98053166210cc58f88db100220ac48b89470bd62234577825f13ba030a446c7e10c0a0e9c1d280d9013e027444649d38fc21fac6d286a9002e18141d383a513a51fce3f087eb1b4a1aa400b8605074e0e943f989d381b6274c57747f38d52005c3008605083a1fcc598c7e10fce36dc3f18dbb0fd6369432286a9002e13e430283a7074a0024027801d1e4203647668c7b15de05e40438ef51b4e0f7c09747f38d52005c3008605084a18543f087e71b6e1f8c6dd87eb1b4a19143f28db914b6003c59a80ed0daa35b23f5c6a9002e1f9c3f286050c021fac3f983c70c6210923f9c7e10fce36dc3f28db90fd6334c30c82d909f21f8c6dd87d70c0a17ec6d586d30a7a162c3a28967100223ec26883b908851fae354801709f21f943f186050c021fcc5988fcd0fd6185421283c7117b0a5437f47eb8fe613e45988fcd084e3efc59b86a907d6))) (q (ReplayFast.packedGroup 6 0x1f9c72587e51c9217cc1c9804f033e32c45da8c4516a303c45a8806d00d638b40c286711a121b4c5dbc64b1f992ed60d180530fc61f843f38e4b0fca39243eb839b0b260ca45cb8855100222c45da8d09176e33e416c825507120d341a38189267e37725dbc7e10fca1f9c7248033005a37dc57d825703152ed63f187e10fce392c2c981a300a62e5c42a88011056013c00b83a50726019c0378afb030a120c063825104b6358467c81e90485062e3f387e10fc6392c2c984870fae15040d289170bd616d471c88b110560ca430083a1018e030c00b802303162f5c1c4932905a2047c0c44bad8fc61f843f38e4b0fae18142fd85f3074e2e3c029806f00da013c0348d09188a007457d8443064e164c6588487174e39042bc863d0cd52e9e0d281470b62315c0b54ba585b61d0409d896f1747247c4234ba1a4ce3cda5cfc7e70fc208fc34c4b9d8c761a5a5bbcb771f2d2e6e08f9328972f0ca40b64b958fce1f8424084771c352d1606f84bc96371b5458d46a9968a1aa47b183f31ee52e4e40381a7108e04ea5aec7e70fca1f8c37b860d0cd52d4e3f387e116a6185c5ae4b538fce1f845a98df697232e0c48a4b8f8c0a2e362fd8444971717ac5c4c84312d624625c3c04f00392e16402882e9707263442e4b818c0217cc06f80dd0a512dfe31d869896ef159c78a4b7187660f3a5b6c13b13a605b25b5c89912b325d44ac4a9f874e075409380a100390d2e1a587e30fca22f227ac3a7032e04a4051801c869706143f387e30fc218042f984c309c20d2c1d583b50c1e2abc55b86690c8a3e247da8f5916ae149c7e784fd153d0d2e4e688f3069613d43768b6983d206ea5abc7e50fc61f8436187270e521be4279829704fe12945a6d2c104f12a2641c83c28feb1fd400344f589ea1384479834b030a1f9c3f185fb074e0e6c4068189139a183436186ed0cd22cfc58f8a89027a03749b680f6951318042f9852b15122ce24c5c7e50fc21ca2406c7e50fc20e841c982bf05821b0c292872689eb23cc3f287e30c0a180427a841b101a1b0c4c5480d91e60d2c40684e1030a18042f983a10726149c1608189168e2ce45448b57167d2d1e09e8b3181ba04aa27ac4e111e60d2c0c287e50fc618042f983a107262d5c14a81bb0df207f40f486c30582149c27a8b3f03122a247e392e11f1d2a263f387e50fc22d32479c3b311e50d2e0c2834b15122cc45a28b57168d2d6630c8f9a968f1804302841d0fca1f8c14a86ff0df2138436184f4968b1aa41fa8b4489eb17cc30085270fc213d46f78f891f6a13f47e74b3186962a243008605083a06147358f631ee60fcc27a8b571ee913d63f387e30fc237f43228df686971f9c3f283b509ea18c45ac8b3106963d3a58fc7e70fc61f8458f8b471c950d2e3f287e313160a541a54b67860209ea1a5c6c3074a0e6c1a5822103790d2e5b38009069603da5b3c3a10726003c06e82c303123eb41538ee896631f9c3f1867103662cc239fc5670e7d2d663f387e50fc62d64598866901e62d9630686f696b31f943f384f50c620a540c28b590fca1f8c37c86c303d62cfe7ac8fcf07420e4c59f4b59874a2d4436887e70fca1f8c3f08605074e2d647258e49188a163c19482951b1a0b5459d805300b2036c57d4b59874a2d4436887e50fc61f8430283a70c8a39346248591052a363c16a83211676014c02c80db15f913d60c286050c0210945ab84f516b12d8e14a81ba96bb187467c44f5874a0e4c1cd83a126d22d441da86d10fca1f8c2fd85f3052a06f437f86f907ce138436186c5023e062411080530aee2d742c78b630c8a3ed47e78fd31e42159c27a4b638fce1f943f08e49188a3634168832916752d763f287e30fc239346c78e4718920b44190858716752d663028601084a0ed43f287e30be60e941cd8295037a1bfc37c83e709c21b0c29580dd001e03dc035822096af0a545984b538c3233a25a8c7e50fc603c407786fe969f1f8c3f087e51c9a1f9c72586050c0210946fe8617004639d25a6cb490c8a39245a5c7071c712d263f287e30fc239343838e3a968f19246864b1f8fce1f8458f4b4587e23e125a1c7e70fca18dc3f08e4917ae33e46fb861d004e39d259ccf5f25663cfa58fc6450c96342257cc7e50fc603ac07486fe95131f9c3f286050c02107431748f389de0f3a444c2bd0e5920ce20b83ca901b1f9c3f281f30c611fde40488328fd705e4764422d85b6222a0c2c185045a06e21eac3d505f34a1c305422d845a0a54444422d91121fac107827f0fca1f8470987e71c1e0614675861904ba0b64029880d150e2a243f18e1515f21b4c7018b1f1f7e395c3c2878f1f9608b46a089dd0c7e184c36486cd1eae3f1c7d980f511e630d43fb931711020be410349dd874a0e4c4ee8248845b1f943f08e130fce383c0c28ceb0c32088c116863f1f8608a40e88f36845b088c3f287e11c261f9c707818519d6186472b888904ba0b643f580530fc6385434c8fc3045a03d498b8c34963f1f943f381850c612be63f287e11c261f9c7078185167122260dd81858fd6014c3f087e51c261f8c70a87e71c1e1f5c0c28de50a82121430b88891a0206cc6c186d5163d222612c8647064e0854357930b110d06163f580530fc21f8c70a87e71c1e222400b803115f206a412f8489018e20ac4008887030a) (q (ReplayFast.packedGroup 6 0x77c3f187e10fce392c3f28e49003a363436a8aaf031a003c06e8af91df9077e3f187e10fce392c3f28e49003a363436a8821196204545eb82db0a8a014c3eb83a107260404081818905861c043a089671002215410a81df188908560d38593172d077e3f087e50fce392408a8bd705b615143eb87e31c9600746c686d502022084658810303120e841c982c30e021d044b3880112fe228c1918aaf07360a1c0c6800f15f203ac7918e2d0b161e543aa8303162506363f187e10fce392c3f28e49003a363436a806b00da3424338818506962eda0c5c1451bb900763f387e5031618c43f087e7031633e44108cb1022a2f5c3f28e49003a08540dc818d0d51007600e87e70fc2062c302824d0c020c9c21181d103a6221c67c882119621f94724811517ae0b6c2a281a70fc6392c3eb83a107261b440ef82c30e021b0c39387410dee0f7c4b483c71c36200c0c285b908ee246442941df803a06fc3f087e50fce392408a8bd705b615140d38aaf02021bb457d802104b604e40ef884510eb253443a46ed8c0a0e9c1d280d9177a4a340918196864f221c0c58115002e00d419380c9175a062c3f087e7155e06e403892ef188a06141e786ed0fc61f843f38e4b0652164c4108cb1003a1f94724811517ae15140298aaf0fae17ec2f983a50726074430982490c7e1a4c2b98b95174e3902443c18b049a1f843f38cf9003a18143008425002e074c19386d1110d22ce0d38b6c910f1f843f287e71c9204545eb8545034e1f5c1d08393042a2e94402c70105850c9e3f087e7031633e44108cb1003a06fc3f28e49022a2f5c16d8545034e085409d86a9108a06344028d0910ea09540ef424d822a00ec5a1418d803a1f9c3f081d30e022d0467c882119621f94724811517ae15140d387e31c962abc3eb86050c02087c0c681051c721c8c309824d1c5a1b4c7e28ba516a6005c010842515f601d41e7424d803a1f9c3f081d119f21f94724811517ae0b6c2a28053155e03b44ee800f0d26019c0378e1b15f6061423b802104b6202a0c6c7e30fc21f9c7258efd031a1e3477a42158fc21f9c4108cb10fca392408a8bd705b615140d387e31c962abc3eb839b0726040406e8137001e210c40183091166377418e83470712096c12a8afb00ce34220c5c7e10fce2084658801d0fca392408a8bd705b615140d387e31c961f5c0d98d09064e062c08080dd026e049c42181cd100635844598351049a0e220c5c7e10fce0a540d98d09003a07a45a08821196204545eb87e31c9608540c58e2d0b1606344438b5083171f8c3f087e71c9634241938821196204545eb81a700a62abc3f28e4901da03d40078c4513aa01a42c9816d078e2bec42a8df704ae26040c546a987420e4c161818902063bf477887331e0108563f087e71a121f8c7258aaf0fca392430286010bf60e841c98425042a37dc36986a91c5a0f9c1f284f1179a146c1614b4b8fc21f943f38e490c0217cc780852b16952eb63f287e309ba1b1c37b48878fc21f9c00e839b072607346b08201177108563f187e10fce392c6848327104232c400e87e51c9204545eb82db0a8a069c0298aaf0fae181430083a1072610946fb86a907ca0f9c5e681cd1ac20d441268389116222cc4008803110e25a410a8741163e1c040c282c3175a048c0074bcd8fc61f843f38e4b064e2084658801d0fca392408a8bd705b615140d387d703120754081834d177a2bec12b802317830e2409c88b3177f25ac4214bbd8c0a0e9c1d2809f01b120865c387e10fce2abc410800e977731142c98b9713a604da5dac8b307112e1e1d38b86904317cc1d3839310412c4e1868ddc803b1f843f38bb5155e0074965485d8eaa15dc720401d8fce1f8c3f083a7074a0e4c0278b13048600746b08cb1010a2bec0348067030a19c458f885d1e712ed63f087e7022a2f5c77487e70fc217cc1d383a10726066c15f8cb116a3040c0c44b138fc61f843f38e4b0bf617cc1cd8393009e3adc25a830f0af23b6c6ee875b1c8122a6232869c90bb1f9c3f083a50726020c12182271ac1214e2c785ea9017069c58942af908625ac416418d8fc21f943f38e49022a2f5c16d8545034e014c3f18e4b1dfa04dc36986d5108238b46c6880101ea21545cb8c44822b014c5da811502021f9c3f087e31c962abc3f28e490fae18142fd83a7001e013c5a8801d188a32c40d2859306522e5c42b885b1006201c47e8987023206345de879903120d2c321811f088638e41dc84ef0a72134471641198fc61f843f38e4b0fca392436986d51c5a03cc6c6411582021f9c3f087e31c961f9472487d7022a038c08c811701c232c46228e3903121cb429c870705a20d347928fb91ebe051c0a292d31bba1d043f78971055e2024454418d8fc61f843f38e4b0652164c0d287d70bf617cc1a68bbb02d6214c42d880b100e21744c3818d0f2a16c43aa85791c812eee3f087e707360e4c5dd48a7931a229a5dec7e10fce0e9c00e8cb107360e4c7918bbb828a2ee61848ddc976b0e941d0839b07262ed49b44b518fc61f843f38e4b0fca2d447244bb580a61f9c3f08aaf176a003c1d387e30fc21f9c72587e51c921f5c2fd85f30726037c07380e501c6066c7168d8d0dfe3114658858b0da60c8c72d8b971e46216c0a388071c82261c2bb87550f292ed61d387e30fc2) (ReplayFast.packedGroup 6 0x13bc45e401d8fce1f842fd83a70736007401f8175188902ee2018036816b18f43be403f803a1f8c3f087e71c961f947248605074e0e941d0839b072600fc08080bb01b64da457d8bd7016a061402c8e63004233e41a58ea90daa36340d981198ce22c7c75240b58fc21f943f38e49074a0e4c1cd83a1007e040405d936917ae0b6c2a28605074e007406d8afb0fc6392c194859302321b4c71680b50ff637dc011816882330464302801d0fc21f9c1d2839307360e8401f810101764da45eb83a701b62bec0af8e7d1d52008c01080571bee33e468487fb26cd0466302801d0bf6111422486430fc21f943f38e49074a0e4c1cd83a1007e040405d936917ae0b6c2a283a701b62bec3f18e4b0652164c0d287d70c0217cc3688bad0f3225fc400891712ce1d04380852b1c7214042818ea11ce602fc2f540bb8fc61f843f38e4b0652164c3f28e49002e02ec71680b502322f5c2a281de82d306940c54119816a1f8c3f087e71c960ca42c981a50fca39240798d8d02d2215c40188a5031902d601f81010fce1f842fd85f3074e0e4c0cd8cb1028a051c6ee8e410af215d43ba8773016a2f5c08c92a71f5102ee01f81010fc61f843f38e4b0652164c3f28e490fae17ec2f983a707261b4c29e824d033632c40a38e410af215d43aa849f0f2a260c40180ba849b1f843f287e71c9214f43f18e4b0da60ca42c981a5003a1f5c30285fb02d2215c42d8803100e23f44c384d10f320ee42228185069610a475441df834a0b6c0c5c13b13a605a2076c39b07260c2a05dc8fd099d02d63f087e7072617cc01f8101074e066c6588aaf0c0204140818e39031212ac29587230c2500fe3f387e10fc6392c19480b5100225fc2c987d7007e190c3cb875510aa06941cd8393061605a41828ddc807f00fc05a880111f61f8c3f087e71c96164c00e87e51c9218142fd80bb089a0ee41e38e2d0da64cb205dc7e10fce1f8c72580b51002061442a8593034a00741d2839b172e017c1108d08807f02d4400897f11f61f8c3f087e71c960ca42c9801d155e1f9472487d70c0a17ec6fb8541007e38b436987990c860f3422681850776134201fc0bb016a200445188550fc61f843f38e4b0652164c0d2801d155e1f947248605074e0e941cd8393172e05a40c68d8d007e2bec06b80ed001e025c184818b196100fe3f387e10162015c01f8d08831b1b5416a8288807f06cc079803e817702d440088550fc61f843f38e4b0b26069400e87e51c9218141d383a501b62bec0c68e2d03be1b546c68b9700ae34240d980bb01e62d0a05dc01d0fc21f9c30283a5074e036c57d87e31c96164c0d280b5100221545cb8059030a0634716860101764cf20efc7e70fc202d4400818d1c5a25fc42a87e31c960ca42c987d70f2a1e6432187550fc21f9c30283a5074e007406d8afb0fc6392c1948593034a17ec2f98b9702d201640c2844d09de137c2bb8fb70ace39020c6c7e10fce18141d283a7003a036c57d897f11f621543f18e4b0652164c0d287e51c921f5c2fd86d30a7a1e643218b9709a201641dc844d030904562c980b681771f843f38605074a0e9c00e80db15f602d440088db0fc6392c2c980bb07720f1c0c28059090610ba05dc7e10fce18141d283a7003a036c57d80b5100225fc42a87e31c960ca42c987e51c921f5c2fd8631016e015c02c8d09030a06cc2268d8d0c862c6a05bc1a502d902d63f087e7034a1f947248841016a2f5c2a282db026d02d63f087e7016a36344b387e51c921f8c1d08393016e04640798efd1c5a14f405d82d103120b0c36186f681770e8408c8efd07261f843f287e71c921f5c3a08701058606244608b4a816f00743f087e70c0a0e9c1d280b715f604f406d40b78fc21f943f38e49031a38e429c891710be1f8c7258593034a00743eb811506de0b440c4811b027a32c42da85eb032202ec05b8e62822b259c3f087e7016a36343f28e49031a38e429c811511621f8c7258329034a1f5c1cd8393071204643a087070312046c6588347177104563f387e1022906363f087e7016a363445887e31c960ca40d2801d0fca39243eb8605074e0e9408e811f19620624168834d071204f406d8afb022b096c12b8cf90366342205ac8b110be21043f187e10fce392c19481a5003a1f9472487d70c0a0e9c1d286d505aa04545eb818d0ba614e429e85411c7238b46fb824d023a047c6588189069a0e240c8808301ae2bec05a81de849b00741268efc816b1f9c3f0860107420dc412d80b519f206440198cb1023a4ca20efc7e10fce1f94724818d0a8237dc29c8e390ba6210408a8bd705aa22c442f87e31c960ca40d2801d0fae3a2c08e811f196206241a683890322096c05c8cf90066398a0c6c7e10fca1f9c72482d50fc6392c36a87d712ce1d14420811517ae245c0c687e30fc21f9c72587e51c921b5413f801d03be3bf437f824d869613bc5c741df8c2a1f843f287e71c920b543f18e4b0daa09fc1948593034a057c00e87d70c0a17ec2f983a7074a04f406e80db15f601640c281df1bee121c2f580fd05122e3c45284df1006215c4c181690f2a159442e41df8c0a180421283c701f906363f087e50fce392416a87e31c961b5419485931675045616a81a50a8a04da00ec7e30fc21f9c72587e51c92014c08a8bd7034e151416d81df1776))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c0ff86150d5a19cc125846f11f51dbe2f087e10fc618141d283a70a82036457e81a903e60f4430085f307420e4c0a1819f17b632cc01180211bfa33ec28483df1c3e23ec0438eaf020631646dd45098fc61f843f28e4d0a8a0b6c1a583a1072638ec08285b51dfa04dc41f898d12021424380873316923bc46dd8b41058d17862a081f30fc61f843f28e4d074e18041d0876f02862f6c2a282db0bc11dbe3b78b41106a222620087f2906b1dbc41a851d106a1f9c3f2863103ae39a43f187e1156a210c7408b4910f34b340e44855925a182a421c6cb114520d6735834b1cfa1f8c3f086010bf639cc27884c91c651dbe1a58e7d0fc61f843f28e4d003a0e941d08e750c321ccc67d8e8103fe149444445e1803a1f843f18605074a0e9c2a080d915fa122412f81a90fca39341c981310276202c423891f129e178430a86170c322d3c6fe8cfb10aa19cc1248e650fc21f8c43c45e1803a1f843f18605074a0e9c2a080d915fa122412f81f30fae39d435787f3080220d22a0c7e30fc21f94726801d002e150457c85e1006200bc67d8bdb0c3227322f0c54103e6100c2f08af9002e0d2c3f187e10fca393400e87d7074a0e4c57e81a90ede186467d803303d22f6c4218f3d05b6151409d880b1da6211c41a891f129e249435548438fc21f8c2a087e51c9a00743b7861919f600cc5ed81e915fa06a40f984030bc22be400b87d7074a0e4c39e873b0276202c4238843123e25ac4a7882d018a20d43558673049621e61178d66906b014c3f187e10c0a17ec3218835089a312402c8e148edf1f843f18afd035215042f08af9002e1f94726801d0fae1dbc33986ad129625444a688bb108a21e416c87eb99f600cc5ed82db15dd0b6616c81e28edf07cc2a0840d074a0e4c3b781e9049207423b7cfc31d921f8c3f083a50726229479b4541802e07cc1e8834b0fc61f843f28e4d003a1f5c1d283931bfa121430b854107f21dbc46a891f129e1fcc76487eb15fa00e412f81e90d5a3cdc492c673114b08c44b447eb8fe61f8c3f08dfd156e0e9c30283a501ae1fac49288a48fd707cc3f187e1156e1fac1f34925879a0f2c0348075164206f2452c01d0fc61f843f28e4d0c2e0d2c30085fb1ee613c44528e328fd707cc3f9801d0fc61f843f28e4d1bfa185c55b80df0a3a003c3f58ef0914b00743f187e10fca393430b8ab70776132470a8fb300d24c7a443c6cb252507ce3f187e1074e17cc1c989dd0fc61f8430283a5074e07cc06c8afd0be611ac70f80871d8907ce3f187e10fca393400e801703e6185c30c8dfd19f62be4019803117b62bf416d85450912202c3f087e3003a1f9472681f30c2e37f430c8cfb00622bf401986050c02185420d8af9002e07a44bf867310ab014c00e84890fc61f843f28e4d17b6151416d81a70fae04ec423891f129e1aac41a8c4910aa01646868e1503660f1c41a80fe83e71f8c3f087e51c9a2abc4438aaf114a1f843f18ae715fa06a400b81f3123e211c3f28e4d124a33ec0198aef17b524960eb892483e71f843f18ae715fa2abc45285e115f2005c3f28e4d003a1f5c43b894f0d5a19cc4bf81bf03e633ec16c81e095cf2abc57c80170fc61f843f28e4d006200bc67d8bdb139b0b640d385450276211c48f887703c5178600b87e30fc21f94726801d074e18141d285e10bb612242408afd1c2a035c018802f00ea01cc0298cfb17b6343462482d9064a22ca452caaf15f200743f187e10fae18142f98ec91f0a2b9c45286ad08f611ac70f48a5802e1f8c3f0894b129a22945ed813d13992296422896d1cae3e143f187e10fca39343eb86010be60b6c2a2874302721c04282810111492be600e87e30fc2097412f8cfb00622bf2573c7e30fc218142f9867308a211c470f497f8c0a17cc1d2839312fd2abe3f98f9a93bb067465949d5810a090c6b349cd8fc61f842f98393074e067c6598ec91de205e478f497f88e2092c47d49698496359a47dc7e30fc2387c00e8d670cf21f8c3f08e1f0fce359c34e80891d9d22c648f88309157097c24480c2914b14bc71d48a38fca1f84393442f8b0610ba3f5c7e30fc22e1c0278cb30fd63c7a443c2d905b633ec0198bda90c73ecc77884ff1c750d2e97e834b007d208637c8b210ded0d2e3f087e3069601dc624806f0fc61f8455b800f0fc61f8455a87e5074e17ec2f9839301be03742ba819b1c8e32cc0a3885d1e3a3c1c361882090bf1b0c4e6485d8fc61f843f28e4d0c0217cc1d083930a560b0c71d81890e0e042478048098b262e5c404879890b7147409441198fce1f8c08c818490ab00743f187e10c8e015c6244853876a100c1e5482196ae130c37b4809930e201e48f885a90071b0c3094801880600ea0efc1df188630bc0a98bfa83bf077c64781471bb11dd61e3844c8a07140c3b9c30505fe3d8205ac7e30fc202d2376c7e30fc217ec2f985790aea18f436687788d5326240c785399012218a281cf2706023c1a267c6050bf611240c28b1f1f4105a63f387e3030a19c458f8168864f4c4435742d1880600e2126c01d0fca1f846f0861919b9077e0a68145195d062e3f0818b18210636182820a83171f8c3f08d671ab622ac69741698fc20e941cd8ea5044205a4569805f15cd05a602c805b1815057e79b8fc7054a3d5a01fc7e50fc618142fd834b088a) (q (ReplayFast.packedGroup 6 0x27543f1818913ba1d646d84b518fce1f8c00e8e3f0eb2374a493c7850c161d849838926914b1f9c3f088a4969f25744a04b4ba4da22fa4bbc76324fe25da579c56715e52d2679d8f5b05463be23fcc0070ff221b25a1cf6105463c1259fc759256d2ce630580070ff224aa58fce1d1a8a19dc70b4aef95de3b8459c82a71e512c4e1d8835a95fb1d5c5794afb8fc61f8465f8cbd0eae32e257cc9250fce1f846e586771b99231e14b92a48fdb001c46389750fd92bce96384a895df2ce415282ab1dc92bb615192a495cf1ec434048478fca1f844238ae70e0a1c0c68e4ae78fc21f9442381890e0e354a557d2e9041924fe4ba893e82bf0e841c982c102be062254fc2291e7d27763f181891b261d5c6cb49d58eba1d6c02f49cd90fa08224bfcf15060a4a824b4c04d2539252e33a8aed010e31b2496ccff0eb2341a492c67b0cf20072480c087011231aa47dc60b250e0f62452cd311bd219dc6f348a398ce2bca445c1a505ae04ea442c02304ae015c40546e98dd2184a431c26b01ad21762e087d4908f348494c8d50884349bc103441f883e17fc2104835867a1eaa418c4930b2e1822356c7df0d5920be24d80d68fd71bd42cf87a88edf1f8c17486f10e9d1aa619487968bc316143ed85b103460c743ad8153068e1aa43cb45418bda17c4224453d8a92171424686088a1318ec34f44cf8bd62e440c8448182a61d6c13a9172879f199c1e7416d835201642c8816c874f0694192805702d90d2e3ed858b0db21e620b4c007110a055a0a1c6c7076e037c27084be823b0b6c2a285eb171204da02fc05f023a013c3f187e1156e0e9c2fd85f307360e4c00780dd01be0c240cd8de31966140c42e86c90aea1dea02fc5fb0c0a050c222805e82331b243bc405f8fc61f841d385fb074a0e6c70a81690442343408c805f02ea31220b4c01d0fc21f8c70a848102d21f9472683a50726190c373834b15fa133c01881fd03d237f412286171742359a267c7e30fc21f94726801d0fce33ec3188b58869705a400b811d01061f8c3f087e51c9a00743eb81a904be0314418882f123e25344a788451646185c30c87eb1bf905a60a187e30fc21f94726801d074e181430083a50736036c57e81690a1208841a58425099d14263f087e31c2a343402d811886971f843f18169074a0e4c3738b41048a359c799822d84523e920b4c605171a050e3f087e30bf60474116839b074e013c0ba8c490c0a0e943f287e702860d2c06d8afd003a069404187d70c2a05a43218b23129e247c41888ab00ae343402c8e150012222430085090c6205940d980fc82d318142fd83a50736088422481688a131fcc0a1434b882e18ba116c7e30fc22adc116800e863f0c7c0e4422d828622243f187e1074e17cc1cd839301ba037c5c0819b1966217445186c9061a140c6f14143823a020c3f187e10fca393400e86050c02050c2848e330a7a0d2c30b86191bfa33ec21180310066005c57c8afd17b606a4244822d01890d2e1a581430fc61f8455b8f850a82003a284c1430a1217841a587e30fc22adc00745e19f0a1f8c3f0854181ba037c5c088628a13050c08e80830fc61f843f28e4d003a181430086170c3237f467d8423078e00c400b8af90066385457e8bdb090213d60d484f48697050c08e80830fc61f843f28e4d003a0e9c30286010bf60e6c0278175189206941a586170c3237f467d84230062005c57c803315fa2f6c24484f585b6151444580c48287050c00e87e30fc21f9472684cf9bfa185c1a54143823a1f8c3f087e51c9a2adc00e83a507360e4c201834b0c3233ec0a1928d0612378c28181f30442133a0f9c6ed0169050e00483a10fc61f841d386010be60e6c1c980dd0336050c6598bdb034613d476e81f31dc913d63f187e1196604741e883a10726040c2848dbb07be4d54057434b9eae1f8c3f0839b07260d2a0f9c30903e50d2e1848f1f03e70bfc6f1411d8fc61f843f28e4d003a04746fe87f30c2e3e6a08ec4f502621dbc2f081f306961f8c3f087e51c9a2ad43f383eb023a20d4200863103ae15047698ebd002600ac40b88ad11860f041e184270dae13246c78ec7036614744218b1f0ce22cfa2a0c7e7106a1f940f98631080204741f584f502621f8c3f08ab70ede037400785e10c0a0e941d3854101b22bf41c980b3108e2e1c4ea8cb2908f075c1a587e30fc21f947268ab51d323aa4009802b102e22b446183c10786109c36b81190366363a41ac11d09ea1f8c3f08ab70ede037400785e10c0a0e941d3854101b22bf43f28e4d003a18041d0842503fe33ec0dd81b90c3203cc76483cf016601bc751411d8c0a0e9c2a081f30c0217cc1c98b41084a04741ef819d168213d43f187e1156e1dbc06e800f0bc218141d283a70a82036457e834b0fca393400e8cb3025e0af441a80b3010a359c0e68cfb037606e430c80f31d4601bc1e7411d968207cc27a876f0fc21f8c30283a5074e150406c8afd06961f947268ab71c3e0fa408e85251966021c41aced31d921ccc76b44f58fc61f8455b876f01ba003c2f08605074a0e9c2a080d915fa07cc5ed8023004237f467d883509ea0f7c47d81cd153d13d606e84f4906b1f843f18605074a0e9c2a080d915fa06a43b781010fca39342a282db026e211c48f894f0bc2008467d801d0912097c3eb85f30742) (ReplayFast.packedGroup 6 0x7f420686329bdb12946f5c3eb09e60f9a6f4c4f307b9379e27987109bcb0bfc4a04de3882e312a6eec51d05960f9c24683e71a8610246b04dcda5461fd26e5c6cd097e12f42858d609b8f117467c485d8efe1de41b1885c878b16041e24dbd866e1eb26ddc2e30e9d36e622e840507c936de3668b449b6705bc07b4db1a502082a6d6c40307cd0b2625c84f318a90b16164838d0589369e17f92b09b4b075c97c4da189e60f6a6cfc4dd189536760ee81c89b37037c26d84be9b33135c6304d978d9a037c26f8b45097e0f2428583fd1ac1364626f8c4a9b1f109c5b84d8d8a9214ba6b3c4990a9e106a6b0c56f0ae218226adc4010795354e49d89229aa313745b84d4f81be13026a2c6cd0c25350e36684c09a834b541e04d3b8c7e059a69bc27f04f134d600987f09a67123c35e4d3183ae342268ec8cb07b5343631f8c0a9a131a8c3114825904a220a683c74f0c61340626184a699fb100c6254cfb85b622e267cc3fd07c91df620083e48ef71df4306877a99ef08bc1044cf389160f2a678c22719df0aac0e545dd8bba0822676c861071133ae4ba896099d3089c0e54ce7a4e20822672c8e9122d338e20083e699c34bdc305928525a2129497383bd07b5337e17c83da99bb312c1e585470b3a182266bc6330c5e0bb466ac54b0e9d334e0ee92f899a30fac667c4c3189533361da86129997089c1044cc987de0f6a663c0c90071331609e803a99870fcc1ed4cc1852a2da265dc20f197632f60eb81b89977109c32483cb07d6188a65cc1e9036d32de39986de996b25d43054cb387b632c695e84a499434bc43fa4c9d80264b9a64dd2e7113e09e264ac4c30949324e16f82c299231b1431f87810efe1f0c3cf83a898f70a3499c4c77851e06f23b2c7650c25259e4b38a310f2931c611b8c6d83ca0742630c43d16e1317613f81b698b3228413c4c5789d62dc262acc4b18a30fac1ed4c4f87e20f6a626c48f04e20f8a624c29703a9311611f81d0969b2d342524c438446082261ac297041a088c0ea4c2f87d6306e22783e4974f088c5d34c1185fe2272605c3b302cd302617f8a3698031ccc5fed2f717b325643874bd78c7e0ed40b34b598992129259dc3b30c252c6e09e80f8962324744ca4a3784f6082c13f898d841e06f24c0c44f032d25d696884a492e70fac21383ca92d71aac4aec8d3122d25561db8a3682b306940ac4885890e22124a5c67b129504760d3811c90130694404495386422cea4a6c7db162121fe16f887e92870edc74b493d834a4c5a498c67316b1247e0d29322911714fc44543cf87660f3a354c7db0d51244e3ee8b1a836b1f940da490f85be4d5245dc7e526d50efe1d683be878b0eb41e247458fba1d123a1c7dd0e8505ae0d2816a8f731f643dc47bb8fb21eea3dbc7d90f6d0f0e1d683c287830eb41e047418fba1d023c9c7db0f250f5e1d783d687b70ebc1ed40c78352031a061c1a901851abe3ef86ae8277069c09d4137834e04da09ac1a7026904e60d381388f2b1f6c3ca47998fb61e623c8c7db0f211e5e3ed87968d571f7c355489591762252475c91f121d235648f88ea915b247c46a4861923e2182003c8ad000d228645688a0907b22b441e4817915a205a428c91310a120ee489883a903b244c40e481592262052474c94d11d1237e4a688de91232534448490392d6240a47ec96b11f923464b588d09213260448448db9302236a483c98d120d24be4a18954909f250c427492b92ba24f240dc95d103524864ba8930901f25d4407491b92e6254a48cc973125d182e495860a8bd724842f54917923617aa48ac9190bd522de48b85ea916b24542f54389916e0e223fec8b50711001e3fe8006894b0ec425244a9876212a25e6c3b32519063e0d1818e818b06a406243dd875e0f720c8c1a3032121763f0885c8fd71f8c3f54bbd8fca41f241ac7e31069218e0d88862905f06c4417434b86460d2a455c1a911552c8e3ef8b22968b0edc5a241658a9e0592140c1ad0501070e0d581c28ff7124c3fd4bbb924a386206dc1b101b503560d880d481a706c406940d9836203621e5c3b30795035e0d880d682eb06b40ba419f8356067a0cdc1ab03351afe3f386be8d7b1f9c35e46bb8fce1aea35cc7e70d7112f61db84bc89770edc25d44b9876e12e25dcc7df24c90f261d983c887cf0ed41f343e5876a0f9225fc3b7097d13061db84c08f5b1f8c3d647538fca1d4a3eac7e10fa91d463f287508e9f1f943a7474d8fca1d323a5c7e50e9506760d5819c8fa71f843e947d18fc21f423e7c7e10f9d1eae3f187aa8f531f8c3d447a78fc61e9a3d2c7e30f4920ce1d98832976f0ce49b7487392d621ca44ec27d113a082a45cc3890bd64dcc45c4ba78d421a6a457c8af07112e961c488bb1171250613e820d113b4cd444e43e9876a11941f444738c1649d44a0446d88e617c42364ba1875e0c7a447c98d111d2e5e14b827c972b3eb427e8f9696b32d6476241198fc61f8408c4827915a209a412c91310492e463f187e11a4e35246a38d190eb22d0e5a18f42971f1f943f18df90eae37c25c6c7330e1d2e263698d4e970f1c3c464895f9286257a4bcc94312f12e063f387e5196e351430c8d4296b32d647d24b6da4f24bb25acc4511f050f661d783d896af1f943f0801d1c8a186467b4b538bf617cc2bc49dd93ba))) (q (ReplayFast.packedGroup 6 0x1f9c3068669170222940af81d5052e074433586cd03663eb444487e50fc62e246b18a3d1a261c0c39986d70c1625d47d94b8991122e243998f9a97131f945a18a3b1a960f1c95783e712be13cc3874b438da62d0a5c0c06f1ed52d0e36c8d1095fb1b143618f7d0f623de2423c6d5036634520afc06f114a1f943f086010bf6211c02f8d6502be221c3618afd114a22247cd8b3d91121f943f08d65003a0e941d08b3c82bf1f943f088471aca007403788a5074a0e840af8f7911122cf47e3415f8fca1f844238d65003a01bc45283a507422bec444815f167b186430b8cbf1cae34fa57ecf7709e22e2257dcf2b07420e4c1608b3d1e89211e4238af9896a3cca423c06f114a0e841c98847101a12dc160888707ce2be43f185fb0be60e6c1c98573061a2ddc69487591ab12be67be8f431f7a222420183b11f96334c742484780de341445287e70fca1f8c57c884709e6149428e8b431a42347c691867515fa34647be83df11122e4468b4847914a01bc3f287e10bf617cc1d283a1108e1cb41f38f791fc23cfc20188891d0207fc7e381dd0af22bea5a1cd05114a149459f87b11f592cfe7a18fe1054a3d8257ecd0503160ec457e4af980de34143f187e7114a1f943f085fb0be62be444386c30e5a2cfc68d8b431702357c3ab85731aa92e065a184f30fce1f943f186751702358c6a383df0c5e34f430b8f371de20a8c7ab4b818fca17ec2f98757170215cc6ab4d1b9eba3bf41518f3c97031d5c3698b811ea6343e1d892c709452e063ab8ecd1dda0a8c79a4b3f8fce1f943f18d211a3e348c33a8d1907be18bc68b86171f963ecc7e28f570eae3b3257cc7e70fca1f8c30085f315de34846918b3f0f62211c7be852b095a2eb45c08af8967f2bbc7f08f5f167e3cfa5c8c6171f952be66d486771a3512de3918d270a3a1b3a0f9c6d51a1d062e7dc87b11f7901be5bf88a507721f8c3f3860d0cd218142fd84450cd601d403784b7076a003c03b8d050be60e6c1c981f30d9215cc1858f8d1f1e11bc0cb87230a06075457c8b91031619d46954f8f876a003c7c685f307263e3a7c6c7e50fc218142f985250e5a065c0908f8c83e72dfc45283b90fc61f9c30686690c0a17ec222866b00ea01bc25b8fb507360e4c367830903e53e3e0cd80a6896f0ed400786050be60e4c25b80e11f1d3ed61dc87e70fc618343358669114a0ed45bf86050c0217ec2f983930d8e1b0c222807500de003c06e852b1f1f066c0cb8f8d814e11ba7b9c301008e227279dc3ad0c152d2679d82970fca1f847eb8b490a4a1cb2766c75925a5349e1d083930585340e39992f712421892452cb7f114a3e925c0c6d31fb922965c088a4972f4a8c5cb4b818fca1f9c31881d70c5e49a43f186050c022d040fe8f331ce2107411481c710da21a494089310ce210fc74e804712ff00449734931841e087c79c8e9c914b49a43028b7f0be611a43f387e31f4a24c474e804712fe19ac10788a51d223ccc5aac22916a922967c18f9b0c0a1804738842307e622924bfcb7f1f4a18142f9846907360e4c31e8b810cbe25fc681820106162be24bfc63d1f6249a44bf4b819ee618344988e9d008e2dfc7d28f9b1f0649a430285f308d21f9c3f287e30fc21804338820f07960fac2118d2703a23ccc1148b810412357443e928524da0f6c0e584f30e0e1c9c7d64d2783ae07a47668f3292632dfc7b98fa50c0a17cc23487e70fc6180421f8669079618f42118fb125223b14498822f1a4d3e2646989929f0b156c178877a9eeb20b46a4cbbf02752e4e5c983889a4f1f8c6a387e11a920e6c1c98759061e349a6aec9250fce1f943f08d5d0cea35927b9c60516fe17cc2348601083634147ac88a49ec718f40b34f599f363e0c1f78f6a9a7318143f387e30bf611143344d0596fe3e92681c9250fce1f8468186771a0922963f387e1114a249469c86751a7d3ce6023820896ff1f9c3f08b7e9e53038c0074f278d2a1f52792c2e30ea13c8e0d48917122a2e145df80c506fe04ea790c175066a03ea78fc5a1065e05d278ec5950af13c6e19c82209e330d940ce4f0b89c63c261ff8c4a9e0f1a8c6a986509e0b038425e47ed8fda0f62780c7330c413be61f586329deb02bc0548eef84ca036a624c22318913b9621285f10a553a8e11182011d453b860f58e091dbb074c0dd82dd1db70d7c1614ed78b9611a2769c3eb07cd3b3e7788eef07513b3611492f89d931e54763ca3111e934de14b8d369d7b07ac0e94d3383fa10346f781b907ca09b46994eb78c5a1bea757c1d31d53088c14b89409d4b0a940e44ea3918e0752750c2ab03913a6627984c309793a5e2e6819c997b083c65e4e9183d20742747c2a704f93a361db8e8b8c7e351273ec19b015d39de1998261075139d60f481b89ce71e043bc85991b7939b697482089cd7083c6d281b88dc313243704c5d83ae3172734c2a504f1399639986dc9cc7082410781b903ae071a72dcdf704e20f2c72cc49507c5395e20181fe9ca717f430381ad0362110c03d4e4d84da1af2725c27f037539261528e418392075c70f4e3d83fa06ea71cc7310c6938b64af886a9c3f34dc0dd4e1b82ee044a70cc78f0b0a22e2709c20f0371383e27e83da9c1b123c1f24e0983d60742183c3070f7537e626490c49bef1b04138826d037137c614681ba9bdf) (q (ReplayFast.packedGroup 6 0x1d5c3c28a491f522eb47cb92af259e3404625403f8fce1f8c3f0803f1f6218f494587790d9a19ac7cb83b101d900fe05a927d2502249401f822325123c52076c03f044649f49408930816b1d5405a8f9b0fca0e6c1c983b1075a49a47cb8f6b110e27747a7830b0602299a05ac0b507d61fca05ac03f074a180405a888907262d0412280ed089e088c79992e31f0502d605a8f9a8ddb1f943f188208c0302d47cd87e70fca181430086310c5e1bb40fe841c8ddb2d0454f4119a59e129a05ac0b50bf617cc42f86ed1e9e4a2c08c8fb11f52231c1268573076e1b2c30948c7807e1f943f088c71f2e1b2c95c81cd0e51231e08c8fb1060200fc11187e70fca1f8c3f088c70e5a13cc335820f040e220c44092d12546129413d86d90dae377a463c3b1118d1bb605a803f0fca1f841d2839b0726183431d863d0e5209140e6830b1f621bb412649758bf617cc25585729183071c27cd2e5127103b63f387e1173902d605a80ed1f6218f427c8d38816b03b47d887e30c7a1f9c3358669087e3a74107803f0446011c10487e301da3ec431e87e11f5a0ecc0b38fa90e6623043bc8f4f0d9a3e5c05a855b10fa220c440892125a24a8c31284a903ae25540dd8a9f1a6e074a460c63d0fce1f8c3358669087e3a74107803f04460bc4023820510fa22047a789212546189413d86e783ae392a076c39b07261d5446080ed06161b9a452c63b0c251b9e01f82230fce1f943f189751f5a1ccc45287b11f4a18ec373866b087e083c74e8f39250249f45338759156125d64ba8a4987623e5c5d68fa892eb00fc11188550ffe3ea4498897493bb0ec47cb8fad175a27663998fa892eb1f9c3f18671078e2d72452c7e50fc224946f040ed91821d5430a803f0c0a180420d8a9f16a603b412681cd13ba2294524897513b129263f287e313aa1d5c6ef89758e0a3eb2452c75501da2d4c3f0897514922a9c4524a498eaa2d4c07689750fc2275453588a5914a1ccc7d6424d9492093254fc03f0fce1f841d28393048a090c31d84650d2d093612689d516ad29263f387e50fc629244ea87571bb6377c30c8cda94931f8c5a889d90c3233d43ac8cd893b31f943f18e430eb237524bac7e50fc239144ea8de089f31f9c3f184f8918323043aa87e50fc217ec2f98fad0e6637ec2bc8b8e91833ea446087550bf617cc1cd83930ae625d4186898a92eb1d541cd8393061a27543f187e112e9262e3f187e11b7e37d43ac8df292eb370c3ab8dc092ab2e547c14929a52a0f0a452c03f0446248c42a92950ffe3dac7d488a5041e081c492c3011e9d22963f387e30ce22d7421384c3077d219e7c486aa908f1ccc385480d87de23ea386c8cb07b117764bc888087430fbc433406f8992128a01fc03f0c7a01bc66688a4807f00fc7d841898452071a01fcb7f007e3e920afca31116d00fe01f806f02be3eb44c582971e9e3dac18083ad2549057e03788a516fe1c043d883a103aa0624577895502bd0e863aa85fb0be60e841c982c302be038428e84b78af213020afc75507360e4c18587e10bf617cc2b9850316ee376201fc06f114a0ed41d0839b0726184c31e830b0e1a1c0440684b7052e0b040e88d050f62057c01f85dd1eb900fe03787e70fca1f8c37c803f036610fc33845dd8f621f841808a6b254912de406870d0bba22941da806f0c2618f41cd839306162dfc3f285fb0be6075425b8b491eb6277418085731b2a2eb43998fd4896f1c3440685dd114a1ec425b8b3c901b22941da806f0c2618f47d8415f8e1a1c040af470d914a0ed403786130c7a3ec47d6806f114a262c14b88871e9e3e5c18089288bbb22944448f9a896f08a4799435b9aba1f9c3f287e1163d07ce114835a82bf22941da806f0c2618f444487e50fc23e6c7d68fb10e661ec4559815e831719d46af415f8e661ec4091c70d12be4aba037c7e30fce183409181d5052e19ac107806f1e9e01046088f1480df34143f187e70c1a19a45c0866b024622940e881e9160201bc0d981d703aa057c1da8b7f001e3d3c4448297124a1f9c0f98677096e17744918919031618847cd418b8fce1f8c30285f30daa1b5c5dd818b1c5517763f387e50fc62aa436a8aaa896f09e452192aa83e70a5c3f081f304f2292495541f380be1f943f086050be61b5436c8e1d1c62062e23783c7014e0f9c09087231a4d048e7998d050452057a037c06f1a0a3ea4091818b0d862bf457d8f78831722947d48123101a1b0c36386c502be34143f387e30c1a19a421f803f0bf617cc2b9818b167e1ec454f418b8cee1f9c3f18db51b5e1d5c7d8412380de3dac45281d103aa1b0c36386c51a0a1f9c3f1860d0cd6083c33487e5087e00fc0c589d907260e8416183b518960f9c26184f30246003c02084a50a0636c4478415f8fce1f8c306866b0cd21f943f0815f03a22e0421f81f300be359401f88471f5107ce0f987e30fce18343348b81114a057c0e881d51a0a19ac10787e507420e4c7d48c0b0d860b0c4ec8bad03160ed41f38c4b09e6048c261800f0082177425241f3970222940af81d103aa1f9c3f1860d0cd619a43f284b70e4606cc1f383c703e6358c68986d71a9907ce5a181f2896f1b443f187e70c1a19a45c088a502be07544ba84b683e707cc6a544b78bf617cc1d0839305861b3c25b80e107ce0f1c4a149758fc6) (ReplayFast.packedGroup 6 0xd6a185c01d044608fc762804b045a3e6c185885f1f620e4c42a87ff0a0608321c9c03f1f421f943f183ad0ed22ac47b5878514910c2e00e823f1d8a012c116822309463eb418586cd1f2e3d3c1d888550ffe083417f8f1486173e6c01f8fa10fca1f8c1cd83931f6211cc7cb86c71f523d3c18587330f0a0c046ef44a3803a08fc762804b0446221c1268f9708e73d3c7d883b1074b0c04941424d8d92217a116cb410039017e39986a31551007600e83a50726091402f801d13ba11940cb84f304463ccc2398fad049a0b2c77482ab039621ac93692e512be4bdc116870f0ed23e6a126c05f003a1bb47d882231e661f9c3f285fb0be63e5c2b983b125f2075c3188f9b0fde0932239c05f003a277423292db0c1a088c79987e50fc2221c3948f97052e2c4a116c05f111211cc7b5405f803a088c79987e70fca17ec2f983a507263e0c0c282451f3618c431792e303ae0fac22781c725b621b4306863f11960f6c32084f300be255477480e1096d007679987e70fca1f8400e822d24d23e0c0c28f9b045218bc7d283eb09461a72239c3ad10a908b64ee801d1e6608b43f387e11151007679987e70fca00740c28f9b0c62075c0e3886925023c5425a87732511017e27984ff0a0a3e5c4218fac803b28bc7d2803f1f4211cc02f8f33076a18147cd86a3003a12d430046059e661f9c3f28a9e88e73ccc5178fa50fce1f9430285f308d211cc7cd8a9f8c6222240eb8f6b075a4be2239c44f007e3e843f386a326f628e42394a2f93ba3ccc3f387e10d3a11942278f83030a4b8c7cd49dd9e660e941cd83931d8a090c1138af91f620c2c7a78301145e2db24eccdd7028a31024eac51d0981262e06f930e92eb35c448a493188e62b9a492c4c90785231e95792a304f1209632583be8317012c049405f80be1f9c3f1818b1a8d208641280948fe7321463a810716391e263ab8c8e8c431e3c45c44a3889e23ea0c2c06f24d200fc7d08f830946113c3108fad25ee4abc9428921125e231c7d292db0c7e3ec40c28fa90f0a1ccc36e86e70c491c260eb81ba830b01bc7c186211f5a00fc7d0926925ee4a1493689210946113c3c488c71f4a1f9c3f0869d10424b6c31f8fb10446182c437927d25021f943f185fb0be61bdc261870900be191432383bf030a081c7b583c705e227545d6857313151c261118fad1f061fcc4928ec5047e3ccc0e5870907b5249601f8fa11f061f943f186050bf6012c1ed820d041225543ac8649175a110c70848c7807e3e8403786a31043007430f87f38e060f6a3c4c03f1f421f9c3f0860d0d2e4bdc7d289210d46187c00e87330f623ea43628fb08c43128c2278f83007e3e84934806f0fce1f842fd85f307360e4c31086410c1a1b24365869725ee3ec418585731f4a2484698824c8c831f943f08da10e4d188693482f8894701bc25143d58e060f52300cfa5007e3e847d886410f621e143098fad0d863ea2251cf8324d223ea1adcf4f00ef0c04952406f8fce1f8430285f307d601dc934860100de18fc34c8697044611ac5cf809f1f063ccc1f98e711b4a00e2037c077074a0e4c03786050be611a47d2835b049200fc93483eb0c2a1f9c3f285fb1f423d647c186a31896385c26184a3255e0f4c22492cf094a38dc5e684af1f2d01de03b8fb107d618843f387e10c7e1a641f384f325b6119411188211f2e3b141d8804b0f1118861f5806f1f4a20847cb83b118361fcc351927d25ee2d3c490937b0c42088c11481d703a23cca410c6cd10be1fcc03783eb10423e943f387e50d46306c554927d25ee2d3c490895907ce4dec31084f30446075c38781d103823cca42fc3b5263920864438fac8fe700fc7d047d7854e2ff23c4c7e30fc2215495787ff259e08347c284a88ddb1f9c3f0863f0dda1a5a037c06f00ee3ec42ad87e30fc24a2c3bd476987620eb47cb8f6b110e2772376c7e70fc20e941c984650c7e090c34c46db8e021ee2300c0771f61128e1f583cb1eb104660f4803a80df00fc7d0807707d6185430285f30232109c1e58fb109463d647b583ad08524abc74e92cf07ce0f94279806f1f2e1b3444386131f5a18fc399846f1f52013c37644a3876a3d6208cc0771f620fac01f86050bf6128c2218c4b098618047d48a49175a4abc08c8f968c03130c3f287e10e663eb4364872709e6137c6878f96894701dc7d8861707d618543f387e50fc629fc70392af07964b3c7ac8f6b07ce13cc0378f970d9a221c25586f713b23eb2037c7e50fc6128c03784c325be3ea203bc60100ee00743ab87550bf617cc1cd83930af20c3c5a846018fc61f9c03b875507360e4c300830f1bb518063f187e700ee1d544ea8b531c7d12163d8870a81db354c32940b59236248a03bc6170eaa0fac30a803f0fca1f8c30285fb07360e4c03b8f591ed6110c1f380b51c220eec71789751c8627541858dde816b00fc7d087550c8a06143ab8b530ed101de01f8fa11caa185c242875507d61f943f087d70c0a17ec2f980ed0c8e1e243c587850c8a02d45248fa91a1606145d692af189611247cb8573259e130c02980771c8a311c2b3856102d6129498a8537116d03b601f8fa10c2e1d541f587e50fc617ec2f98ab110aa4abc49188a1125e24ec62584c30db63ea45d685731c8627541e584270ca6083c0de827f04f63d3a05ac03f1f42)))) (q (q (ReplayFast.packedGroup 6 0xe643aa87ab1bae164c0d58c870b7606bc5cc81b115e229843ec81a10e0615146e8891d0e8a121c23e87851b7e0f546e483df1f0d3d160d08ba512a206bc5cc81b115e2180c1cf84890a6222e430a85450ea237527a1c1ab190e16ec1aa81af173206c457887d90c060e7c0d082d7059e0b6c1698cd91b2637546b78f3f1ba612247a187511de21c0438e8dcf2632374429a8b109e87185431686ad1b7e253c2a1891c9e7f181c1d1862907c53cf62fe83990eaa1eac0d581ad03be3cd47998c271bae0ca464385bb06aa06c457887d90c0e0e8c33986bd1ba619dc12f84890bf606bc5cc81b115e206ac64381a107460e441228249010633b46c981cd19b2008416b8f37818a2e143fe4ced82060b3c67681909e6b06ac0d6875d0eb21902799c1ab035a1d5c302c6051919351e7748d469997012c6654f2b834a06a40d18ac3005e2fa2793c5bd0a513c560d381a309fe043266fc3af07de337a77ec7d11a761f52778c2e90de61d4a274c26b01b5138e27184e907513bb602680069dd30f9c24681969d9b1b2431e8780904320841064ec98c7a1b143cd877e9d8b165c2244b77843e37cc21f866d16ee19ba478c89b11e209ec253827f098603f274ec5cf0fa1346e2cb8c4b0926346a742c60d0dee0ba437e4bfd86ae06f45fe81ba9d03134c6254e778a36065a738c4a726121d8272bc59f1cab168c5b84141828200d2725c5a30f49391693e8b4f26f5390e20086329c7f1efc34b4e37836206bc01b4e3187d6075c31a4e2f836206ac0544e2b80963b0a42dc1ab035e038442d4e1f809a3c4270ec6cb0e5d385e0238e9a81db1e1407649d3826e2efc5da436d86da0dbc4e980b69b9b0ca43ca49299b9a09f2462c9291189384626180fe9c1b09fc07f409f8922027a703c2e505ba074a6fac60d06660cdc3374df3843e06f201fc3ad07e200fa6f0c5670951377e20683e49bbb00d401d849b10c5376e79882ab1dcd376616e81ba8a63097c24486ac855f0b6c2a28139055e0312296c5310bde14b26e5c08506a206426e1c2db0e8137061d692189b6b159c2534db38a9e151c1f34db18bda17e42374daf843a08641894da9842e086c1894da586c6171c39287d49a2f2c7c0cb47eb866e1faa1e6c3b507be345c1e5859d079936860cb869b0d3a18fc5804d979a0a383435f46c18d8238341f14d6587ca065c2a484249ac7099c5af8d0507c90f3e1e786fe9ac30a3c1894d5f8a961d2a1bec37d0051357615b81d49ab313fc2524d57891e1ae26aac1e91c1206ec73a8d5383a60d7c16e801c9a9b0b840e94d4b806a20bc08c4d47884a0f9a69fd0cf23f611448f34d3d898603ea69cccb905ba15ca69bc28b036d34c60f582e303a5027e132809f01ad0f061f783c09a5f15542a883cc9a5b1dec3c086c50f5934ae483856a9a4f172c691c3630fa1348634b869f1a3f099c1f14d1b8b7a0ea42a485470799345e29e85c5079a151c1d44d1587ca065c60dc5bd1835344e17082be9a23057c3ca4d0f8516342e0fc81ba9a0b126435f4d0183d2334a67ac23f03a933768f583f123bd336e1478db299a706e419981ba997f1494095444b891611ba223c44b0bf2111a648c7290e5e152c3a94c8f8b961f4a40fc02906fa207a631c5cb1e4d317e3998b5d96ba1892626c4c30df5311e19d8312983715243b94c119e4a1c5c3094bfd85be0cb2092c361024a2eee2e4819e975b0d842e6846d08de067c246812507cd2e7e2e685cf0d3d0cb6134832d06252e560f58634972307ac0dc4b8f836206bc0f480349713012c0034b81836206bc01a4b7f875e00fa5bbc3370cc21fac5b84b6d8cd619b419b85a30f512d7e247868d04ce1afa5aec8cb126d2d5e24c86b896a717249c04b518f7e1c9a40cc6990d3e31340e8406380c600a44078818969336ec38b935696871c746dd4b418a961d4259fc547095614aa59ec5d90bc617943ac83491d912cce070851f0d9612f245dc2ed117505ae2c98a31262a1e5c182816a85ab0b5436a87409603171c5804b1f815a2c4e2e4812506c2066a580c3630e4a1f4257ec33b0cce1eaa57dc27301b513e60ee862509f2072257cc5490aae04aa343c6590d0e1af2577c6bd153f1eac31f8a4982ce1eb2517c525032d274e4e9813693bb15643a949558dd60cdc309863f0f5522a621f83ca91131ac444383670d2d221e358869a90bf17dc0b884db108703f407c82e72651007600e8e76906300746cb47ef803a37723f3c01d19211f9600e8cdc8fc700746e547e1803a35823b9c01d106114f600e853c848f00741234769803a2cca304c01d26490ea600e8608862700741d4431186220e2c18946ed80ea00e2320c9d9195918160a38c2c8c03010c9734207997a081a2fdcd2d1a5e1d5c69445f3914209ea2b9c1e903a5140e1098f38896f16ec1aa8b5e896b0d543dd4473a5ee2484684435b9866327c0a28dc4863f2f7c631814d18bd0c2e0648036845b07740e34185a60e4a04105864b0ec101be182820c807f1414155831e803b007401f818506b500fe239830b1f4a08b47cd806f007e3e8400e8f4f09474abc49192a3123234240eb81d3052e387a239c30b1f4a00fc7d0822d1f361a8c3f387e50ed22aa21cdc86f07850e4e111933286170074185835b96823e6a185c7e70fc20c2c34c863f1f620e4c00e81d5052e) (q (ReplayFast.packedGroup 6 0xc6418b82f3180e30540d98c030c323d522dac1ad03622b44244825f0a8a0b6c3ee86d10bea06841c88ba5115e0e244b889511706223c45887451b86185c30c870118621f5433986ab12ca06b40d88ad103562fcc30186070b7216d40c08c37187603141ef8b2b802e108a4b2c1ad13e221542fa83910e021f5433981ad03622b4412f81ab17e64b943ff8965181e08246318213186e021c45549659b9602147508232920b06b40d88ad10746181c1568c4112ea30fc16d85450f1a0f8c61e825f0fba17f41cc87ad0da206ac5f98347018206840ef85bb05ea2e944cb89710f761d143518f9e8f1b06b461f87dd0bfa0e643d587ad0da206ac5f9834703622b444f981a10c0e0e8c30a8d3b0e8a1af44b88c3d04be2e9418c8317180e2cac60a478b8bea0e443b388031df90ab60d581ad17e60d1c0d88ad112ea181c3c1831d055a30fc16d85450f161dec3c68615120a095c128825f180e303c61e868b1c9924163c1877b0a8a0b6c3ed81ad03622b440d58bf30bea06841c88ba512e223b44a887430e021f543398f23262630f43448c370b72021c22c478d8f060b6c2a2878b0ef61f6c0d681b115a217d40d0860707460e441f18c3d04be12245d2838912e22e8c3c6874326261c0433987d48f1b26240d683a30c0e0f8c61e80c1035617f430b8c310f1a1e4c3cb86d30b1e30e4947835a8f1b06b41d1860707c630f430b8c3103622b44244854505b61f6c0d58bf3034219141ad878d0bd6240e0be81368f1b06b430385fd0b164a3c61c478b8fb606b40d88ad103562fcc06085f50342181c1d183911fa21e2c3e881df0b761e3430a83e3187a097c35183068f1b06ac0d68bf30b761f6c0d88ad10342240c61e825f09122e9445c89710f1a1d12481c1ab035a2fcc2dd87db03622b440d0860707461af433987bb132226544cb8d71174a1d14128878d181e2474346847d186d1e2e3ed81ad03622b4406081ab0342181c380878b0c2a1d0c4b2897125f62e9412b825104be301c6078c3d1c9a1a2c33987b703bd1e2e38080c11fa21f6c0d681b115a2068430383a307c63f2461e825f0c32191c5d28c03180e25c416a81b318290ab618e87db0f0606ac0d68bf3068e06c456889750182180c1cf81a10c0e0e8c156877b03be3f443c583e30ea21d4c7e48c3d0e021b44351825f0f6e263c4cb8a31174a1e54169858b182a229e3798c388f1703040d681b115a20f547418023004230c43168c0287ab06c40d78e370c5a00d217ec03d00423a0a156c7830c0617d41cf8391055a1f543e8874f0c7e1b143bf42ad863a1f6c0d581ad17e60d1c0d88ad112ea03040d08607074606bc380871b0e3230640968103059e3c0c3df86bd187a097c17f88af114e0ab2060c5f507221d541ea87d105fa1c6c38c80c1060a06ac0d7812d0bfa0e643aa87ab036206840d686070746321c5788dd7184e2e646e88d930fb6164c19481090a7616d4167834d1de61e1477d874707c6374c12f8489117103063aa85f507221f4438087d30bfa0e643d581ab034206bc2af85670aca17ec7a186050fb603040a38f450fe6321429d8787922a141e481850681831f6c0d581af025a06c40d081ad17ce2b1c60b8c2502060b3c1a6853b0a0e3bcc48293050f16212445788b5018204e22fdc1ab035a1e1a17ec3d50bfa0e643aa87ab035606b417e85fb0f0f054c0a6875b17f117ee3aa85f507221f4438087d3036206b47ab85fb0f0e3d140a38ac7091211f4614868918411e1e7a1854505b617f41cc87550f5618143ed85650abe06c40d081ad0c0e0e8c496891d0c2a25bc1f187410f0e22e47a98147158e097c6144f53836206ac56d825f191117ee2fe83990eaa1eac3028f430bea0e443e986730fa21c047a985fa9eaf06ac0d68c8b028e30aa302c1ab035a18127a9c1b1035a3d140a38351158e3034244868b18513d160d881ab15b6122423e8c890d1232027a1c1ab035a06bc5838147163917ee1b8836f06ea15942af81ab034206b430383a30a8a24b448e861512de253c1f187410f0a1aac644814718510bf63aa85f507220f543e986730fa21c042fe83990f5606c40d581a10c0e0e8c0d785fb07c63d3c17e8c8715e2375c5cc8dd51ba61f6c19482db0a8a097c2448f4310922e940bd813685fb06c40d581a105ee0bf44ba8145195632b45718f4519513d3e0d881a1035a06bc6138c41187e2b445878c3d05ee0bf47a2c7db05b6151412f8489174a3d0e4b889510e821e1435545fb8eaa17d41c883d50fa21c043e985fd07321eac30a83050bf53cf661f814519553c8e33981b1035a2b44298847d187a1a2461b4a61828a164c6564975835606b40d78b29028a2c3a496c7dd05b615144ba87428bf719cc0d881ab034206b40d78c8715e2375c6138b991baa1f6c2c982db0a8a1d0c4b6896f11a614c46e986891b9216e423e891c87ab17f41cc87550f5606c40d581ad0c0e0e8c0d781df0fb23cd47998c8715e2375c6138b990b76164c79e83d504ae097c12d8251125a374c66c85fb1c9a0f8c314862b0d1a37546df8dc90a8a008c24380871e450f560d68c270bfa0e643aa87ab1bae164c19481ab190e16ec1aa81af173206c457887d90342181c1d18f4307122e944cb897126321c047a28dd307c618541ea8dd50c4e36fc243854311710f560d68c270bfa) (ReplayFast.packedGroup 6 0x31430c8103039200643fc4691835a0e642fe8585185a1d043d544cf8292051c0d6817f0bea0e4426741c582fe05240a385f5035a0e440e284cf8faa1f4c38084cf1eae1a442c28c2d0e831d9c1a6469182923d0c2a282db036206b40a38ac70912097c3ef817f0b6206841cc85fd125a22e448e861912de2ffc3a086d10f5a18140cc83230d0f06cc60944cf8bea0e443ea81b1035a051c563848904be1f7c4f585b11e860e7c0d581a1073217f41d181af1622374460b812d184a040c1678ef30a763bdc3518ecf0e8e1eb477d8e190c0907160d881ad028e2b1c24487df13d616c47a181a10ce61a4434a8c21010e0d340e28f571622374460b8c25020614ec26741c58a8a07121a6c1ad13d60e642fe85850b0230b461182ad8dd21eb20e2c1b1035a2b1c244825f0fbe180c0d08607123a22d42f5894f11c61fdc356845b018a185430b83d1002e108c60e417f836206b40a48147158e27ac4f481511e8603040d5837106aa05fc0bd8351069a077c6068c1705e62c446148f5709120abc010801925ce2ffc43681cd038a1a1c7a087bf141505260d581ad0292321c3c58dd3055a0d541a881df05e634a2156c1ad0292309c0d58c8714c6181c1d1878b1ba61af44e989d90652164c33981af17320ab46ea854505b6222c0d88af10182068452481df0b761eec4ca8997123a2e9423e82511b921a346944a498c0e0e8c35e81b115e206ac64381a105e61a246948dc904a216e423e88b8896b16ec25a496792ce1d124e9c3990bfa2a7a3c5c1af02922e641568dd50a8a0b6c44581ad184e06c457881ab190e06841cc85fd04be122425b89d90f561eb43c5818306420c940b08d6f19fe202c481c021036633623c5ca630356321c0d683550f16077a0c1c1830912097c45c838902c622c45d188ab02f204da0c1c25f030512de12f854505b60ca425b8183830605f44e944b78652164c244825f0a8a0b6c45c817b02390ab6445814914c606bc5cc81ad184e06c457881ab190e0304301839f03420e642fe8c3f055a0b5c16782d319b2364c6b78f3f1622374c0ef84890b76240c3d6874f117627643808dbf0b26150c25b4903835e2e640d68c270356321c0d086d10de61bc46e789d90b1a14fc688488b8292298c0d58c87018206b41cc85fd0fb21f6c72f81df13b21d9c52442ad829238dc61f82ad035e2e640d68c2703622bc40d58c870182180c1cf81a1071223d45da8ba3146221cc4818cd90042222c6e78c410ea618540f14903829238dc61f82ad03622bc40608f3f120612246e94e3794c606ac64381ad06aa0d340ef8b111b2530fe0d68149184e06ac64383990bfa0c841948d6f187e2762481c1af173206b461381b115e206ac643860303420e2447a8ba3146232ac6df88bb1882373c2c6853f120622e2655cba30a862592620c6d10dde27642c98794855b06c4578825b04be336479f8dd2829303040d881ab034206b44ba82ad028a0c6c5068ae30292174c2f185d90a7e14ec2a18545194a329c64c8cab188237440ef88ff1c222e9412d825f18b62e4c6544e118c0606ac16b82d318b631cc37988ba91ff180c1cf81ab132e26243dc87010e9e1b4437788fe9ba3180c2fa839f07221c646e1cefd0e9d31060d58a0d035a0d0c1a48c79120b2c440ef414983560ab40a281b115c6283418d8975034206b40a48c5b0042096c16b890503be310465487df0b6a0d0c63c8b111956186416b825b004204ec422887505b116d616b85b4988306c40d58ae30342181c1d186bd0d120bcc65180ad18d611f448083451ca23cda482c97505ae06c40d5814515c60c6c0d087d9069216d20a4c1ab055a05140d88ae3141a25d406081a1035a0e642fe890502920dbc16782db05a631e46558c731e7e32a42448b1103be1ed4380871d194e16cc3dc8995123a298461fc6f10f591ed60d581ad028a283458881df03622b8c244831b0c060e7c0d0876f0ea236ec5308cad0ef618543688fdf0f2a26144c388d3123a1ed42984b118c0617d41c8871b1dfa36ea0a4c2fb0291282e1cf839105811a1e1d18391048916de3c587ac85e7181c1d1868b0d7905261568145120a06c40d58ae3018206840d683990c0e17f41d1814904ae094412f831f18d632a434386bd172619cc346868b1932328c0ef8d2d090e16dc3d587bb14c22c420a4c2ad028a24140d881ab15c60c6c4ba80c10c0606845d28bb513122efc4b28c9905e631cc0a48cab11761b443788a6111ff1e546564149855a05140d582f318e625d40d88ae30342241418d8bb5177e0e244b28c99172632a44038ba511fe26245058149073217f461f87ad0da21bd4652858d09a10bce0d082ad028a241418d8bb5177e25d4179813a89a304ec0b684d10032350261fc2ad0636051406081ab035a298465686a90f2a1b543238c7303660c7a5c9c607074618ac1f14965804604ea482c1ab0fbe1f746548f3f19550bce0d582ad028a28341cc86070bfa0e8c17987df0fb632a45778cac85e70ab40d5814512ea06c45718023193209fc18d81a1035a181c2fe8389100e05b41ad82f3251e3292179c1ad035e3842156c1ad073217f40d782ad18821eb4179878d8de21bbc07f45b58042096c5c942f38bfa0e640d682ad18821eb40d58bf3029e0d1c4ba8607074630fc16d85450f1a0f8c61e89050b6a))) (q (ReplayFast.packedGroup 6 0xe245d288b1132e1eec33b8be10492020c4558053089208845f5805b063d08560d681ab0bfa0e643d589e5035e1d9c37480fe838b052408a8153035a06ac0a685f5072216ac2d785630b5a2fc40ef8bed05fa06b40a48115029a054c0d589e5073217f40e2831d062e2fe45f189550f59071608a814902a605340d581ad0b5e077c2d68bed0d2a2f841a28673035e2bfc4f285ab17e237445fb82db0ba606c4561817f17ea122412f87df0c06068430393130712185430b8ba317d20f7c2118017027505fe0a48115029a054c0d581ad0c0e0e8c35e817f0b5e16b40ef868917d905fe0a4811502a605340e2817f035606b44f2860707461af44e98bf9063a16143ed81b1158606bc57f80c10c060e7c0d0891d0bd6261c42487950da208545f4802305e62fdc79f874f007a3a0c3df877a85e706ac0d781ad15fe0b6c09d4215838a06ac0d681b1158606bc57f821517262fdc5ee82db004204ea0e2c1ab035e06b457f85430a8a2fa410a8bf682ff04540d5814902a605340d689e50c0e0e8c35e89d317f20c743ed867303622b0c0d78aff018206842ea847d090e2fb45f482f30d1a08540ef8be117ee0d2412882db060d04560a480c1036206ac0d081ad0732181c2fe83a31e8605fc5008be715b60f540e28f5705b604542ea848908fa322464086bd05e61a34577867303be3194302835304a20ca41834115835606c40bf8adb02923d0c0d68be7038a3d5c16d854507aa161c0d0811503be16bc2f5844d0032052c4ff8b38822b0f540a48f43038a3d5c2a281ab035a05fc5f38587034204542f582db029606c456d89ff089a133e00c8b38889b212409d4115829207147ab81ab02fe28042fa83910b56158c2d68c8519020bcc6448115089a1a3c26884cf0fa21c7c30944cf8f7e133a268c1ab07be31f430b8f98899f180c2fa83990bfa149c29786cd01c21dfc15684be889b17d41c882fd8faa17d430384690a363e4a08ac17f035605242d68c8105e616ac6428f43038a3d5c2a282db03622b6c2fa86070722185408a87d50e021d0c4b78cab18fa0f7c76b41158c2a05fc0d58c8902923d0c0e28f570a8a0b6c0d68be70b0e06c456d8a01018219cc4e985310c0a253c4a38329100e28c44b386a90da61b543228647190631bc63f8115063d0bce30383a30d121af20e2c3d5035605fc5008149035a0bcc17e81c50b5616bc6428dd103bd0f560d5817f140203040d683990bfa1f643ed8e5f03be16dc64642fd835605fc0d68be7140205247a18603073e14fc29d85431906321463e8dd103be08547a982fd07aa1d443a98ef10e3a1bbc6378c750c0a0c8c169834f12790f5610a8f530356322417981b115b60e8c1c886150c5a314c01082d7018e20b44588873129e078435681bf0ce619dc1228c6485fb06ac0d88adb035a2f9c30385fd00a601643ba8c7e842b181c1d1821485e706ac0d88adb0c0e0e8c2448487191231f410ac62707c507160a481ab035a05fc5f3858703622b6c7a181a10c0e0e8c48e88b70bd6261c43b931526ee21240e28c8907c63cfc3138c5318fa0b5c4b241c5829206ac0d6817f17ce052c2c381b115b63d0c0608603073e0e6430385fd0d42097c0e286d10f5a1d4c30286150d5219143238c7f063e0bcc641811518de0b4c10a896500a61dd463e4115835606b45f3832905fa014c08a42fd8c0e17f422681b3078e18ca179c1ab03622b6c36c8c6f0366314c01082d703c507160d581b115b606b45f389ff073217f46e68c8d0f5a1bbc3788c8318de0b4c190896509a105fe0a481ad073217f40d7817f0f5a07143c68f56838b17f41cc817f038a1eb436881ad0292051c1798c290356077c3ec85b11e86181c16d854507aa3e6430b8c1d05fa06b40a4814705e630a42d881ab038a077c3ec81b1158e12247a1854513d2054406081a1123a265442a84b50ffe19dc10643d58e6206c40d68ac7185212240d086070bfa1854317874512de247417ec5830b02307c9478c2282ff0bf40d881ad0292051c56382f31852122412f81ab038a077c3ec817f0b623d0c06081a10c0a1dec2c28fd11fb21a8c7e483d51eae0b6c2a288b9123a1e3c4b7874487ab06c40d68ac707aa3a0c0118021183a18b45ff42fd836206b40a48147158e0bcc614848904be06ac0e281df0fb205fc2d88f430182180c1cf81a1073217f433987bb1326265446986ad0c2a0d343d586050b0a24742a28f5705fa1d4a1a6c3990bfa18fc69642fd8da2263c5188995034206b42c28795123a0c8c29f8c130de6308a179c1ab035a07140ef87d902fe06c40a48147158e27ac2d88f430182181c1d181af0d7a0f8c339861513a61eec302877b132226544cb85851fa235c41798f571e7e189c17e8bfe85e706c40d68ac703420b6c2a28745123a1e3c23e8ba5184209443468c0c838b05fc0d881ad0292051c56389eb0b620304301839f0356068430383a3038a30a435e82f30d121a0c4e98c0d184202b41a6860504a2021423e8ecb1db21f6c3df8d3b1daa1d3c7688f570e6a1cdc31041c582fe06b40a4814713d63d0c06086030bea0e7c0d58391035e071426786911eae2c446e88c17025a040c78187bf1b851a4633981b1035a051c5638c0d010a122412f87df13d205442d88f4303421514348891d116a17ac449894f17061fdc11986ad1b96) (q (ReplayFast.packedGroup 6 0x180c0d083a71166215c4038021177e336409b88bb02f6191c3ee838882b306c457880b719fe015c12b81af173206ac6438f110b260564323854505b6247c0bd836c82b31b440d88af1016e33fc12b87411ba61f6c19081af17323c44301839f03421d4c71b81b50c4e33646df82d719560e2205bc6d1064206c457881af173206ac6438f110182180c1cf84310c821f6c2c9880b06fe096c12f8cd91ba606d433286471b8a15142418059016e056442b817d177e04da405c4310c8206c457881ab190e03042fa86070e82374c3328dc5090601644058b850186020c04280871a523724346846e901706c457880c1086219043a08dd30cca3714190885902d91d062c987db064206c457881af173206ac6438a631e2203043218603073e06840d684b70912191c3a98e370c2a2c8c4a7895111a622c45d28741059e336431088bb162236fc0ef85430b76245a218c32103622bc406086630cce374c6e280590b2210c442c80b6886306c457884890182190c46f843086433c44060837706f20c940b08321065233fc6b78dd70cc6374c48181b115e212240d78b990182190c30180c7101622c429f8545129e373c32386af0c2a3bc2481ccff1ade06c457881af12062e62455c7990906057a193c25f09120c9a449c1ad03622b446138f110182095c12f8c070cc61e22445c6611e651e46244895d16451e362418059143622da37acf110ff2030476486d10c8606ac0d681af13d61a440ef878d035606b45f383550b6206c45638f430c060e7c0d786051e6616143c8897d130a4bec46987b90f761c0433987510c2a2c8c61486290c4e1bd45ff47f981823b243688f110c86180c1cf81b1035606b40d7814d02a62b0c4f28aff0d22077c3ae85af06921e3c5fc831d0f2625f44c292fb11a61ee43dd87010ce61d4430a8b2317ea18a431386f517b91e3e0d781ad0f191e2e0d581ad1e22030476489f30d22077c5f9834712ea1b440d082f71e6a0c0c3788c1505a623d464b82868f1306ac0d68c3d028a32a2374c1ab035a3c442fa83910fa2077c301839f0ea225d406081b1035e1ac43148627007a1dd43748021004e2bda3bac1ab035a300c0a28c5a8e6f1b5439b474180420b5c063816117491cde301839f0ea206c457881af1732030435886290c4e336437ac03d00421ba67418e7f0f6239e236ac60707461b0c3a388a50d7d1a462fa83910fa61f44341c63b1005191e78886471ba9190678881ab035a190233ec3490f71191e0d581ad1e79188678881ab035a364c63a8147182d16de060863d0efe1e042b1c63d0ec914c631d86b10d310f56365851b09810d36452824485e706c40d582f28687097c35543078caa184a179c00b01510b5612f848912d50ab62a28cfa842b1ec438841c58b0a1d6c2b6417f83fa06e20a4c93f0cf9045608a875b0eb232ba08ac789190d03067888603073e06c40d581a1035a0e642fe81af0182052408a8153029a2bfc561817f17ea1f7c12f8489038a085433982ad03be0d341a487ab0f762fe44c7899325f6161418e8a3111a622d43ca86ad0a8a1b4430a875317ed0ab610a8673038a06b40a4811502a606c40d5814d158605fc5fa84890fbe27940d083990bfa0bd41568531129e24742c2858117f22fbc3d587ad0ece1ba2156c149022a054c0a682f5042a07140d681b103562b0c0bf8bf509121f7c0aa80c10c060e7c0d083990bfa185415687010f7e1eac7e88bf90b0a0c7432388b7122a0c7c5188d710f2a1b443a98bf70c320b545ee81b317c50ab630a81ad035627940d78aff0c0617d41cf83990bfa0e443e887510c7e2fdc16d82f3060e16142c08bf9055a2fba183c2f5035a06c40d58ac309121f7c0d78aff03420bf66a4891485e706b40d881ab158606bc57f89e3099d08560e281ad029204540a981b103560534561817f17ea122412f87df035e2bfc06083990c0e17f410a87ad17f2161418e82f303be1dec1a48fd10c8a2fac17e853f0a862fbc9478be885fb06ac0d781ad15fe180c0d088b511724bec16782db0f722f945fb87011b750bce0d68149022a054c0d5814d05e62f8c2fe83990f5a2fe418e8585038a06c4561817f17ea122412f87df035e2bfc06081a10c0e0bd445b891714622e143cb86450c8e2fac18f844900a606cc063802117b90bce08a81ab0292054c0a681ad0bfa0e643d68bf9063a16140e281b1158605fc5fa848904be1f7c4f281af15fe17d40d0839105a60bcc3ea870105ea245445c8d7106860b545f28b1117ed0bd60d681ab13ca06bc57f853b0a8a2fc46e88bf685e7052408a8153035606bc0d6814d15fe0b4c2fe83990f5a2fe418e8585038a06c4561817f17ea122412f87df13c603040d081df0ef60d247ed838911721b64475853b196a15a210ac1c5035a052408a8153036206ac0a68ac302fe2fd4244825f0fbe27940d78aff01820684368821517f2161418e8795130e247429f853b0a8a2fbc5f88bf70de637445f181df05a62cf210ac1c5035a052408a8153036206ac0a68ac302fe2fd4244825f0fbe27940d78aff03420e642fe87ab0d8a085437886f517ee2fbc30982db0a8a16043b3891d03be0d2417a8388842b17f41cc81c5035a052408a8153036206ac0a68ac302fe2fd412f87df035e2bfc06081a10c0e0e8c1c88be3062e0b4c10a81df0692) (ReplayFast.packedGroup 6 0x30e0d681ab016e2fcc0d88ad113e617d41c880c3186e05940428c0f0d2a318c3e986c90b6d059605b81ad018630dc32082ad0b1630e40d58f110b1e0d6c2e88c27063a1f6c0b58bf3068e06bc58781b115a227cc0d08ced18322c4432382db0ffa0e245c28861018a064400b8023020a30c461d83df02c9030e0d680b70c820ab42c58c3903563c442c7835b0ba2309c18e87db02d62fcc1a381af161e06c456889f30342021c6768c191622191c16d87fd170a0314061802300a61fec618431b835a02dc61383051e210ab60d680b7184e190418e87db02d606ac5f98347035e2c3c0d88ad113e63c440d0831b0eb2077c0ac8c37010e16e467682ad18322c4432341598eaa17d41c881ab035a3c4432080b7184e1d640ef87d10e021f4c33989f302b21a3c7a783218e26184a18dc1ad016e309c18e87db02d606ac5f98347035e2c3c4f98f110182190c301839f03421e5c4be898713124bec5d282cf05b60b4c60c8647182a2c440ef85bb0f722474380853f114e1d3a0b5c1ad016e309c0d58bf3068e06bc58781b115a227cc78880c10c86180c0d085e70bb6120c244847d06b61e2461b86650cae1984320819902b21e5c4c48ba505ae0b3c16d8c031832191c3148c1082b33c442fa81ab035a0e443aa8759028b077c34487d2816f3c4405b816b028a0bec0ac4183839a09120a2c1b103563c4405b814515c603040d687df0fb61e2465686610cc6327c04080591c9d05ae0d881ab1e2202dc0a28ae3018217d40d6839104ae094412f831f18d61e2432c866302d61a2c3e987d502db1b243bf416b836206ac78880b7028a2b8c12f8789018206b412b831f0cca327c3318a610c820c6c32181150d52261c403816c82b306ac78880b7028a283418d8975034206b41cc85fd02b2174c2ec853b0a7e15142a18ca7194a191c64c8dd11c22077c5d288ff0eaa3cd437787a882b306ac78880b7028a28344ba80c10c8606b40ac82cf05b60b4c63c864718e62c440ef815f0c8229843bd8f350d52261c4be92fb02d616cc653871d0dd21ed43c4416b836206ac78880b7028a2b8c0d0891d09121ee43c487010dd1057e0608603073217f43b786f11d9a1ea20acc1b103563c4405b814515c60c6c4ba80c10c86180c0d081ad0c0e1ff45d288f50712234c4c49315174632ac64c81590b6a057c0b588b914c216442c6835b027632943308017078e1e242128615064d05ae78880b7028a06ac62d8c9903622b8c18d80c10c86181c1d185d102d61aac3c4862b0d7e060c3208797022a1a2434589011945060e0d881ab1e2202dc0a28ae3018206b433183a7063d05ae04181ab1e2202dc0a285f50c0e19cc229846f1945058e2b1877e82bf068405b831b11ea05645d289890ffa234c5c281b103563c440a28ae30182190c2fa81ad0722058c06185d100ae016418f835b0cce199432087890f2e0d0c3aa81150ce61f4a0acc1b103563c4405b814515c60c6c0608643035a120c244835b0f1219843328641063e015c0b540b79e2203041cf81b1035606840d6860707460e440d78a63190e2e645788321016e05641b686470fba15140af8ec90d22077c1aa85bb0306374c1c186150d7e19cc31d84b71b922d7c694880304a202143fe8ced1122188411981bf058112de0d08f110356321c0d88af1035e2e641b686470fba15140ac8321035a03040af8a631d921a440ef83550306374c2dd80b70c8611f4043816304ae33fc33186410b2624744c3879882c71ff445c8b8502c6030a0afc1af17320db432385450fba056419081b115e206ac6438a631e2203040d081ad073217f40af8dd3096e060c6eb83550f521bce2b181de82bf06ac6438a631e2203042fa81ad0722057c1aa835103be34a434585e38fa61f54218c6c926ad057e0d78b9906da191c2a287dd02b202dc19081b115e2030432181a1035a181c1d183830c2a1afc0af8ba51016262467f80571d4e020433086410b261e620afc1af17320db432385450fba02dc19081b115e206ac6438f110182190c0d081ad04ae094467f8d290862199434586411b8a077c2c98799090616ec0af43838fba190c4a687451bae25c43318ba504ae33fa1b6c159016e0c840d88af1035e2e6478880c10c86180c1cf81a11c6e0db472e87530c2a0c9c6e981b50c4e336401e80211cf50db67888e3702b202dc19081b115e206bc5cc81ab190e298c0608643034206b4764869103be1f641b68dd304be060c5d285d90a7e26246e787990dde375a1b6c1ab035a3c440608a631d921a4439b81de82b302dc19081b115e206bc5cc81ab190e298c78880c10c8606840d68383059e0b6c16986210c8e35bc58881df0b76056437886f30c82373c2c9853f0f3220244c3805700b2247467f835b091219946e94159835e2e6416d8647059e188416b8cd906fe298c0608603073e0e642fe81b51692374c3d487410c8102de0d78b9914c6030430183990bfa1b440ac8dd70f5202dc16782db0c422d2432340b783622bc405b8cff04ae0c840d78b991e2206841b685e30bb215141d38647100e38dc1c4436d81820e642fe86d102b2375c3d4863d03622bc405b8cff035e2e645318f110c0606ac0d688851b7e0db42c8858d06b6373c1e38d4509e10db60d88af1035e2e6405b8cff110a36fc02b82570da20c840d58c871e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b47648a010d22077c3ec811503422e9409a834f0c4104d63ec81ab140206bc58e81b115b6180c1cf81a107460e446558ba518fa0d4c3168c650ea20734361834c822b02dc78880b9028e06ac0a68c8b140206bc58e81b115b603040d68c530042045476486910f1e077c7998b811d05045678880b7017205340d781ab028e2c740d88adb0042096c6458a010182190c301839f035a1d3c3a980c3026a031c02b8059063e31fc333865f0c26181438987170e2a1b2408a87f3025a3c0a09ac1ab03622b6c1cf86030ea6030c30a81af163a008412d82d7105a22c45df894f0d5e3224313815918f9030e24484871912189c63e40b9816e3c4406086430c060e7c0d881ad026e1bd406187530172053c7a18ac7026a057c24484871852189c60e415f836206b45638bff0042096c0af80c4826b06c40d68ac717fe008416b81ab17ce0e7c30187530c2a190c0418179010e30840b58c291646253c5d1813482d717d40d88607035e189c358803d08e2399c0b2c52507cd057e0d881ad158e2ffc010825b05ae0e7c30187530c2a20b44588bbf129e1abc6148627183a05662a1813a829f0e7c30180b70dea1d4c30a80c30e023c4406081b1035606b40d781531586279457f814f17ba0b5c12d802102b22fd431386b1007a2fa473c8543090e057c43b81e102ca3dd40624165837e06ac0d683a30722020c118824b17c1057e0d681b103562b0c24381af15fe150c2fa8607116222b406283f901060f44228847117d905660d581af035a3c4405b815315fe06c456180210182190c5918945129e4bec0ac82f503be1d7433e415997460b5c09d40b99e2202dc09b839f0c061bd43a986150182190c0d581ad017222ec0af815313ca05620afc1b1035606840d68f43158e27a45f38c29183a05442d887df04be122459185430046253c45888ad123a031c1fd85830b02005496b4159873e180c05b86f50ea6185478880c10c8606c40d581a1035a06bc0aa81531586278c57f8bf517d21f7c12f84891646150c011894f11a622c445680c707f6005400388c3029e245c2c183c4829f02dc78881ab035a16bc2d581df1ba22fc209bc1ab035a3d5c0a98bf6818702dc301839f0dea1d3a05cc0b70c060e7c0d680b918561bd40da40b9816e3c44301839f035606b40a98bf70ff206d205bcf110182180c1cf81b1035a02dc4f98c2715a2030c12d825f18061e2405c8647036a18a436a87508173030405b80c31e2206b461381b115a2097c3c480b904b6300c1288c0f06fe06ac5f981af161e0e442a2813702720404081890f183104de05b80c3112619040d681b115a2095c60380c11e22309c12f87890cca30cc2c7848306f20e1c0d58bf30c8606844208bbf146224543cb85b902b230da082c179030202f65c58138817306b40d88ad104b6300c1288c0f04ae301c0d78b0f073e181c1d18017004602f405c8c310c5607fc35f821f047e3a22061c1ab035a02dc5f981af161e06c45688c271e22030c082808302f202140438c0f186e05f40a78377062e30540af86470a8a04dc06081ad016e030c082808303562fcc0d88ad1010a303c0438c3702fa309c0a78317182a057c3238f110632301c331878903be06440c0816b068e190c41f884525f6234c15686af0c321dd20a7c1ab035a3c4405b80c3020a020c5f981b115a202146078087186e05f40ef87d9032206040bc8c27068e06bc5878603073e06840a782af0c8e05944578bb525f62efc3dc81390e0214fc3a786ef18710abe2a282db178105f61d183910d2a09220a7c1ad016e06ac5f981b115a23c44613814f035e05f458742ad835a0e8c1c887b90f761c143398c19039a092a0c8c1ad036202dc56881ab17e6041478881790186309c0a78347035e2c3c4f889f3018206841cc85fd0eaa0bdc3d4869103be1f643c586470a8a0b6c5da8bbf099e04e2082c0c302d606b405b8c271e2206ac5f9814f068e06bc58781b115a227c44f980c103420e642fe81050eaa0bdc3d4869103be1f643c5864705b61ff45c284cf018904160d781ad016e2c3c0d88ad1020a309c78881ab17e6053c0bec9f100324b9c0d680b713e2182a082c0c302d606b405b8c2703562fcc1a381b115a20304301839f03420314458810502fa191c3a781650ede3b2460a8e5f062e0e220bec1ad036202dc568816b03562fcc0d78b0f073e0e44157810102060b0c60c4105835a06c405b8ad102d6031441492fb1162309c0d58bf3068e06bc5878f110e02064432382af020604140be8c1918761ee439281de8323030c0d680b7184e06ac5f9834713e603040d0816503220e2418c8317180e305432e832102bd06460d680b713e63c4406081ab0fb21bcc72f4165835e06b405b8b0f13e60b3c1698c19182a2c440af40c382d606b405b8c271e2206ac5f9814f068e06c45688641055a17442c7858b06b630e418d80c303be1dec0b2836d018a20a40c892fb0db50db60d781ad161e06c456889f1004600646188d41078e3dea0c8c31b035a02dc6138641063a1f6c0d58bf3068e06bc58780c10c86180c1cf81a1105622c451883890f260b6c368874f0c8d05960d581ad016e2fcc0d88ad107460e440418085181e092405b81ad03562fcc0d88ad1010e30dc0428c0f1e22030c0ef831b02d6309c06086430ce61a3425a88670f11) (q (ReplayFast.packedGroup 6 0x2fac5f786610cce2fd418f825f06320c9c5d286150c2e265c5f487bb0f720f1c33a870308362fb41ef8bf08187030478880b700aa05340a9805b069216bc3ae80b9035606bc0d68aff05b615144f181b1158605543ee839f03420e4445a85eb25f621243dc87010e0a2f94267813902020b0a02dc1ad036206ac561848309122fac3308bf480ab02dc0d581ad1e22030402a8ec900b6051c500869103be16bc0d88adb0b0e02e47a185450fba190c0d0878d016e3c4402d8147035606b406080551d92280434881df0b5e06c456d814b0b0e02e47a182db0a8a1f7463f80c3026e06ac0d88adb0342322424482fc818706ac4ff81b1099e2b6a02dc0b71e2206ac0d68be703622b1c7a1805b003205444f48b3880b706ac0d68f110182015476489eb0d22077c05b8be70b6206c456386d101723d0c16d85450fba190c0d0805b018630a4062837904ae30143328663183e22ac30240c5835a06847a181b1158e06ac5f385b1018630a41aa811d090604544458c1e8187097c244811c80b73c4406080551d9202dc2af855d02863eea02ac0b91e2202dc7a182db0a8a1f7406081b1034206b406185b1028e2b1c02d8c2904be122402a8c05018a04742c285830c0a199c60f40c5835a02dc78880c3028e06c456389e902a2133c7a14055835a02dc78880c3028e05447a180c1073217f406285850b0616042ae8605183e308c3d4865b026a3c4405b80c3028e06b40d88ac700b630a4244825f13d2054405c8f4305b615140828179027221145c280c700aa2ce209ac1ad183e27ac4f481b1158e008c00c8c1d1a82184c1e386cd1edd04160d881ad158e122412f84f4818b06c40d680b71e22030c0a38ac700b630a4244825f13d216c40a880b91e860b6c2a287dd034217ac3fb84cf020a031202dc1b1035a02dc78880c3028e2b1c2d880b91e860b6c2a287dd0182190c2fa81ab03420e440ac814517fe04d42f58917123a1fdc46f898702be301412b805b183e19840a7860503321d543ab88b903be0d443e9868b1819057e0ac81ad0c86198c30289130d0d016e0d881ad158e180c303825700b6031c219801700460ee460e862b0849053e0ac8643035a199433081990f2e181209ac0b71e22030c0a381ad028a2ffc0d88ac701723d0c16d87dd018206ac241847d090e307c6108c1d0cca18ac602813504ae077c1aa815f022905160608f11016e051c0ac81b1035a2b1c2d880b91e860b6c2a287dd0bea06ac0d08391029e120c23e8c1f1842198430281630eaa1d5c0a24163828e06b40d88ac703423d0c2d88159029e120c60f86610c0a19940cc802104b6190c08a879702f6260c5df813882b306b42c285830c0a198460f414f8042096c08ec1050bd61fdc0624115836206b456386430342176c2418c1f0cca19840cc8605174a26243cb40c381723c4405b8f4305b6151406081b1035606b456d8be70b0e0454629802101860474241848918fe322409bc665063e0c9402b88b2818706ac08a8c5303622b6c05c80b71e2203042fa83910186120c2448f4518fe32243ea87d30cae19840b640c39e8606ac0d88adb004206b45f3858714020b6c2a287dd0c8606841cc85fd089a26242f58565018504560d58a0103622b6c78880c1035a181c1d181151ea6095c128831f18ca199463f8483023a053c34586be822b02dc0d581ad17ce161c0d88adb01723c447a182db0a8a1f740608643034204540ef85af026e31f40ac815f023a120c244847d18fe322464086650cc22d7c18f860518ca0c943cb83531d8d047678880b7035606b40ef815f0b5e2f9c2c380b91e8615143ee80c10c86180c2fa839f03420e642fe8391035e24744c386a90c0a1ea431e8ecd0f021b3408e8101058614ac3f9415f873217f43aa87a91e6505660d581b115b6068430a862b02b104de011848705f9045605b81ab035a2f9c2c38a0103622b6c05c8f111e860b6c2a287dd0182190c0d08115026e18540a781598f2232220a7c5f507221ac42f14137835628040d88adb0c06068430383a3026e322435f81350ce63d143458c81116a17ac63288e310921134044845b12ca005c1e8842318f904de32185f503420e4416a86730bc504560d58a011e2202dc7a180b90182190c2fa83910baa16b42d58c81190a045409a8c89026e1f543e9871f0c7a058a09bc1ab03622b6c16d85450c06181c33984d10686253c4a88cab089a2cac63e41358c0e0e8c34486be822b06ac2d58c850baa280432185f50722185408a86af19121ac43ea87d30e3e4d5a08ac1ab0aca06b45f385871402190c1cc85fd128e28c4061c6a90c0a158c3d440b9816e3c4406086430c060e7c0d881ab034206b40d780b9028e161c0a68adb163a28046458115026a22ec3a981b518fa18540618c890a861f7c591894f1956247416785af120a188209ac115016e3c4405c8147035605346458a010b0e030432181ad0c0e0e8c3688ec90d221e3c0ef86050b5e3ccc194879912fa4bec09a83711ea61eec31486730d7d04d636880b91e2202dc0a681470356322c3c786050652161c06086430f322614469897d25f606b47648a010d22077c79985af022a06c456d8603073e04d41b787b90e021d4430a862901861abc64441358da202e478880b7029a051c0d58c8b0f1e181419485870182190c3cc8989130e) (ReplayFast.packedGroup 6 0x102c1f34141a0e2050480848c186be090a3bac7330a021f5a10bd1c1094d05065c781e91d22074c1af821704921dd406481411b51085e0f4821704ca32e407280348f170fd42394169a32a0bfc02683ad0f1622c482090f7002605a245dc27f118d22e647b88c3116737b41e1429b8a020bf20b4c17905fe013497387f102d2220c44f884d0d2209f413d815d04260a6a458c00907d208fc67a8465162602ba457c2ff15d9229e93c82ff114d22ae17f83ad10aa1ffc453c6911d464a22449cce508a9157611492b685370a6c2ae895291230d8c647488b854e0852444c51107cd1e062ba8780910f0374887488585c61d4a401c0df1005219e06e912e90c3037c8b4485981be47d242bc8d111b9211606f915690830c041064691809a1a4241fc0df01ba450241ac04d0ec920be1f785e687430ebc1d0482d81be466a415c0dd222520a646585e69043037c8c6480b8426082a404cb87018d201e0238b389007037489847fd8b9a066a3fcc44f1bd11fde3df87808fe713246ac47e78bce4af46ac47df89fe132465885e68fbb159c18189268fa700d4417803a8f7723ac4c347b5909226223c9c3af0c150f0621483c08f230114973478f81221ef493e478d82ba214444f478b9d2207a47574315844e0c523c4c6a30eff077446086228eeb1aa46b08cb88edf24643124765875e2ce23aec88319951d1639886248e830c144b44737a2fe0bfc8f2471f80962ce237ac22319dd1bce22883af045e3912377c1d505be0742374c7d110311b6e06480348dab07a462246ab89fa337a354c1f91a6d0b3e00082ce8d230bfc105468983ae3a92343c1d31d520742167c4ff075e3382086c10d02260b3c09d467da52a0ebc4914667875e23ea32fc4ff15e5191e15e81d28c8322844bd4621801218821eec4ff07b918de96a81348c43032494880a90c0b0d940cd45fb87862c9c2f3c4ff07b516de2db80f88bc716fc78e45db8a3a0f9a2dac3ad0b6917661d68a888ba7127431b45d1881a00ea2ddc2e90ea516de173854d265116d641c81348b2706b40d88078889b0fbc2264333846e073a03fc335066601fc1cb83350666036403c45878f0a1d822bed2c1094915ee1d68b388acb0ae42b1c23d03a9157e1b3872880ff01fc24b80788a8b0d5c189453b83aa324c0e84513880e00da27ac5f91b623592268c855254a1ffc61a44cfa1e21ccc87644b786ca067a25ac0df09b605c407e448988ba1acc6d04487835e06b407b44098a1610241f3447d85fe4a22238c223039d114e2cc87a4889b0fc47fc443385da1d4a217c22919dd0f16182926a874f142c1f3438789fa0bf21c1c4090a260f9a1bfc2ab039238b45c6437981c2143c26a84bc86e3205c49c436f826200aa1b4c60b06ab21bc1b4835486db1cc40b6436989e60bf21adc40d07cd0d5676983c286a72d2c1e1434d89e6337a1a4c2ad10a90d1e27f8cde86871cc439543278aee0152190d329265615341f0431f89920bf218dc04d18110c660f48d4a80c7004403142fd876232d217dc3ad1a810bde025882085eb25546de42db8766346a16ac3ad1a690abe02a87e684a70ca4404405b84a6016a156c3af000d097e16f8dd884b718fc9a1425788ee10ba061c6f1018502e617680b884a313bc625424b8c7e38fa0efc4131d0106d607089d4833318ec44341918b7a2cfa0c0c63b111105f6364932082db1b245a8416b85da06d20b1c3691d39057e1d78dc082b32e3c6aa41558aaa22ea0a8c2ef13b9053e1d98d2e829b152c5a1414b893a2bea0a2c5a315f904de2d38834826b004c1fa83c2823b124406b41158d6218c2082c57d0bda15ea063c50507b5031615e81d481870cdc17487a90bee1d4a060c261048502e62a881b4816f087c0dc405b8cf21ab202ac5f5035606b41c880c10c863c4405b8055029a054c06181df018a016c2e885d50b5a2fb405c8bf9063a1e5c4c288d3018e1f4c3ea863d02d9031e0d681b103562b0c339868906862fd205cc1ab035a3c4406181df016e01540a9814d018227942b183990bfa02e2062c1ab035a05340a989e5073217f43aa85fb01731a443d4405b9e22015417d81ab035a3c4406181df017202dc02a814d035e054c57f854503622b0c4f287dd0182190c2fa8391018a2544063831f0632095c02d85db0b0a160c5fc8beb0cc22fd435586730ac61f4a02dc9890c8606ac0d081ad0bd61e5c02d8bf8818f06b40d881ab1586068406385eb090612245f5866517e9031e0d581ad0209031605c8f11016e01540a681ab035e06b40a98aff05b606c456187dd01820684063831f018a04162c2858317f2199c5f540c59e2206b40d580b700aa054c0d080b90fba05340d88ac3035e2bfc16d80c7063e030c0ef854513ca030432185f5072203145fc865d0cc62fd416a86730eca1f4a063c31904ae2e92062c0b91e2202dc02a814d035606bc0d6815315fe0b6c2a281b115861f74060864303420c743cb8ba5130e097c12b891d17ea0c7c241866517d5030e05c8f11016e01540a681ab035e06b40a98aff05b615140d88ac30fba030432181a10eba16bc1a480c317f2161418e8797130e262448e8ba50906122412b8beb17ea199418f40c380aa0d2405b85af0eba02e4788814d035606bc0d6815315fe0b6c0d88ac30fba030432186030342181c06185830b02))) (q (ReplayFast.packedGroup 6 0x409c5638985237120fe13780d886ff171c3e740798282237c03c857b002620fa03cc8250202237c004800d021205048fc863b0c2647dc45991b50af6005400990852042087c05b8df325fa075c07491fd00f200c406483e7219e13cc0bc837f115e47fa459c82502020034084814123f218ec30983b9075a22cc8678179115e47fc28082d511ee3bb400988c3958e408216acde1094a480426482d523f922be006825b121e22bc18881052702159c46148df8282459a461c305190d22ce23283e919ea08fc47a83e50a921224212483f81ca4082412c14110cd1e8e35886328c8319043b141858df2342c0c2473f83ae3be213bc3ad04ed188613f81d7256905064bd814110410efe3d186fe85ab00347b1429b8f3625d476442178f361bf20c2c5510ea105c62808171094905060a089dd104905c615182d4828320940b8814123a6455408491cd0a020a9c006873f030a475480c8f6301ca474410b91ca82e3050441f817102023b84563918f030a40ea0b8c83f158e05041df8ac7075a003431082a705361dd44538077098646548cc817102cd18868cb818520850efe0849191077e1882455c57500a91a1e02390548cbb0eb464e414192f605044104621821218840c2903c8c430eb417f804d1252042456391cc877f004c81e4141904a050445582ff075a2bb457741718c1a0a5497e865d0df905063438013002a0504412800d0c261b0c45981710c42402c83583ad0c160bf443784f307ce0fac1df84270012087c05b803100f918861d684c91bf2404c563891522b905c645989172016230c080906b02e21884788891c8d0f05043434859845e0832343c00d0c261b0c1d6919509920da20a0c82510b2000400a8013116618ec193814111be1a1c0df89688d0f4554180868703d2402a46fc3ad202a2b1c4b3916082830eb48d581410602237a4b4c55d22a922ce08483ad1166403a4a3cac72015237e576915a91672b1c4b391588abb0a8c2ae48b1899222ca42cc1091162237c1d68301255e2ce4951804704f62164835455d8602157246fc109232122c68cc863d2321216613f8df2907f22ac415482592f620aa193c00d08610c361c885fd07320c34193479196da06f2037c04d00dd1e2e06f91a28e3f037c8ce463781be4682217d2f724da10ba251c93b0c9d0bee424899685ab23bc47b926d114207243738e6884ef00543c842178992237a0c2c013075a28020b4c88313e1042613b883f0212209441541098c8600241dc84a30212261c32183b9001225a40f286c1158e0eb40b49193201625bc009871f217d05a656383ad02d240848fb804d00260b5417d86370992298490083050ace06120b4cac70f1622c424f83b90012190c4b481e7158e0eb410b84c9009a0bfc0b48bd725fa0c44082820f00aa1a4444e888325020a5c97382d503aa00547f3823d1b51085e1d6804d05fe085c42c903a842f00341d6829b042e004c31b42179fea410c0bc825b042e159c822478b875a282c81f4109801a473c8aa91b505fe04248ea8bd704b647448e984c90a0215f47474109a2aa0bfc026849f128e159c8e892fd041e1a44441888110a24b44951815d1bc205dc08444a395de0ee4004864312d207ac0eb8ac70f1622ac80584a3231d1e2e1d690210f1647da577c3ad22aa25748da485980262162251c3ad07ea128a563cb8f13d129263618a48928f13244a34a9f81ba44da531c04d04524b9c43688831cc529263a386fa92730a5452492fc84ef09dc4158277104b0eb44ae886684ef09dc41248af8d924802412c3ad12ce459a13bc83f104a22bc2648277128e4802457c04d075a24e48fe920125fa0c1494f4825907e174400688af099209dc8fd825b053647fa13bc4c9009a0a8c17f827704fa227443792d1112e083c252891b037a13cc13f83e70dc20fac41248af875a22bc530d1fb17ae47f2524c1bb041e075c9804a1b8452398a506c7470e4d282e0098a01809a21624f8c89f063517461d6898481cb07f40dd80e50ba127a66808e9103d239d40e981bb04c20d7c703831293bb0eb44b349d99bbe1a146f749d588ca377a4e9ce0903d606ec6a981b8932b124c6b247098e12072200ece07003926261b182be930f07ac4b448918e561c9c448819690b30b543fa928125460c6a41fc82110b2037c455883e92cf4b344b34985809a08a47358b5492f70eb44ae483f90b20eb442a92e5107e259c8e449758eee25c61ae87d492df119411f8da119e925ae14881bc92d306ec0dc8cd303a60744703826104420d7c7298da892cf0a8c46386e70391259637e86f705d22d024aed27d10aa4a04450831a92ab1e0c13f86fc929b0bfc1519272928f159c3c283051ce1251629283e88d2b0d9c34a8c8e8cff113c33f493d8546326a49cc3ad115d24a6151892884ef227c441886d05fe1a4413b820f18ba072217dc01307ea0bea496c17905fe08bc17b491fa606194248ec46308be0ea248bc52108c6065a220c5c9015105c600480c902e2110403d478d8f1a09f248ac2a312274b34674490f8a42241623081968af701342bd4903808e41aa3aec04b25ce1d72480c33b0ef123fe1178e6c82131d541808105062209f40848c8691f70c0413e48f587d2119411f8cf5188a2c7c01883e491d7113c04a48df8a020a9c6758b8c91a74b444b048c38a22) (q (ReplayFast.packedGroup 6 0x1734077816f26b20c4c9488261037901960718361034e06a403280c9009e266c01a800f0242066c2e6887f252101960718361034207140388065019e01cc2ef8313067a2bf40d3860f13b6273c4ef866f0c963e722efc0e3038a2bbc0328071019e0d840d3935902420ac4460824315fa0a264e7820113a1090e4eb800e838b038c1b081a7034206a45878035157a2d6c55f820115de2b02074c3bb1ed9038e14480e901c603bc4d0802d037503a62ef82890486069c0d481a313962aec58a807101960ce41408175165216842d3825f001e2c94597876901d22c740e28b188bbf0a240d381a30bbe03bc4e592ac8bbf0a2412181a70352068c2ef80c9120e2aea2efc2890bbe038c3bd89a18352068c4d0800e8ef7083c01681b68bbf0a2412181a90346069c55d80cb15de2c741008b1706be177c1ca89cb041e4b2c3adccb9057d177e0d08175062616842d382e30dfe282c7d342898486069c0d081a90346002402785df05122aec0658099162e080458e832f0a8a2c42144c5df051200b41078b1e8513177c1078243009e06a40d18289065e0cd456d820115ae04f443f81b685130e041bd81a9034605d407780f10b4a169c56c8ae115be2b9432586d90696260c9b082888bbf090c02781a70352068c3ad8abb15aa0ce42ef475b8486013c0d381a10346032c5718339050205d412f85a70ed20c4c1b1877b16462ca45978b1d0eb63eba591c02d01de06ea571c1a703462c5401681b88487090c5718b23005a2c7a591c1a303522c8c5778ada96472b8c0d481a315aa090c1008ad716b62c7e07781b695c7090c19c8b1f0bbe01ac483c1a90346268479445df8352068c140817501de03c457185a715b22b8457281c5267e2b6a0e2c6d90bbe0e041bd85d70eb61e544be8983120e4d8414382ff0389090e0d381a903462aec1218b1f867201c443185f902e9090e0d481a3034e2aec0d08b1515de2c741008b1706be09941218d3906260cd465c486380e2218a588cf1f01f52bf60648afc961f00d416f8a9e95fb0d849ac8afb8242003a4bac1d1057d127624e897495ef07d40dc4a9f86720c4c1348a9e95e709a478d4af184d606e2577c32f267d2a7e135803494c332840854a0b834e068c9af8b18940313644b449f185c22e6a406c3af101927a60ee83f316fd151616e854493bb0ec4973491f846a31b246fc23d1ab91c5648f8208898b04f46ee435b876a0d6c46f84c50e2a184a4ecc0f701f616840ba4997927e2b9a4c3c0a70ffb1ff405549858b4e05d24bdc13d025125d613980d692d31b1c25f495584f2226494280c692530d7c1338312922b15543a548df93b234cc6f781fd0cb206e2334c66d0cd20cec2cf87a8918b1b1c26e84bc916b16542a385bd0751221e6258b71183612fa04ac17701291f761d887dc878300541e0485f875e4b9a3f6c3af0fd90b6e16d8b7084a7037c42f41db8fb6094a02dc47b00b507660ed81d920f112a608784a904f1212614a80fa905f010459c4777876a4a32310c1bd0c4206e239fc2710d811bde362863d199915ee134833b044114e63cd8776898f36745a58134898b07f42068634895309fc09880fa88f34ca42fb8174884301040074375852e3af203cc07906ea20aa1eec6b10c5d0dd64bd807910cd0b3e46488cd25464b9472442a189fa108210bd28524da0f6439f81c6831f1324659408b8d8a085a03cc08b00f215ec494808b059e022c009857b00f2237a086d2a325ca1c22045c6f709fe15ec1508755075a0bf4957860b1672131c26292f1259e232c78a84a907ba179c2d6847907e215b44888907109214e445a810d06ea022c0c7420385464bdc59c92a524da080c0e546f780f246042bdc6f7059e15ea37bc57b002601e41d68f81206a27a48f38967238515f61f788c5105d129637e86f704fe1cc413c8b6b0e1d108621084a511de23dc93688a10afa39a21a4c3eb1c710a86150834923310a861a48079054224544438929859e459248ac2a100020eb4180927d255e23d694092a3146d237e1d6900912ce2b1c8a947098546390232fc229040d15f613f82750e11108627e857d2561081e210827f04f6226444d926d2502081c0e34421837606f40eb820f0842071a2f5c1bb037a079c6d443ed857208ec0ea410b8346069c08542a1869220ac1a491670cbe13fc1a483ad060201dc305927d10aa0bf415088cb10764b449838b89098e13142f38f1509520fc41f6856111be17ac4248539031e043246fc7d90fb61d7a459c635115f09c435e465f80f246041a4c3490cbe25ec54f474189fa12921a4c349059e1d02428c2950ec307ac0dd434986921d0632f807912f647ca32fc74112f6197c4334349809a0eb41a4465f875a197a3a0c76100f20eb442891ef25fa083c3a04761875a229c45780dd00f20c142b3804d1166449497e820f031a22744418881054a4b4489f8761094d22ce03c91c3009a0a8c44e820f25f922be06e856700f24b248e389dd227921462b392c8904b1b0c3a386f68ec3130c36192a312f209ec4aa8760831b01340c6479d8ace491203cc49f00f10c9e3cd866885ab1e743bd415b843e4bf203cc141104a01e446f88af021201341d68f4d1e7649f442892d1260e0b5428091ff064e48041828db50ace056c3b084c904ee094a457c04d02120eb49068f3b0cba) (ReplayFast.packedGroup 6 0xd840959380813b0cdc3d44099859a09d4143408f8b661d643dc884b0f2901ce2458445088e168c3354065a3021e7491c405b8b0622dc484856c805f038c170802f06c2046c15f80e3005e046c1b0808f05c2016c016807280b7038c017811b05c206a40d2806506c2023c02d8099001e039c14b8acd013a25d406f82231626066c56785c315a212847758f171ea2042c02682ff264d0276071802f02360d840478099039a1ff204cc1bf01c600bc08d8361011e020c17080650bd20e141b985d7034a06a405080a3012e2b144ba8acb1626066c56780330b9e2b2456983d30cf6116c119889511d9016e4ce802d013a0742017c08f01c60b8403281a50352068c00b8ac313ca3cac016802f0192032c066805b06be027c04c8bed001e045c06881bf188a0b0c0d281a317ba17a42f28385070203bc5fa86bf0c2a18d40f0871d10ee2fc445683d307f103be38081a5034617941c283810c3603bc0f0894910ea2ee44b686750e862fec38d8bf681a3045c1af8d1280b7069403281a301c606a4561802d17ba023c06680cb1e56279404185e90bca0e141c085d7002e016c5fa811d11ce04840888701024a07440688bed0136003c08b82c4824b0fe459b88d682430b8430a81c302421afc5f88bed0ce60f4c22d4111823a26440d181a500ca005c071808f1e5606a456180c9005a2f745f089e513c617a42f2838507020dcc2eb829702222fb404d800f022e039c5f7812507f601e41de80df1d3e3bac0238a60824b045c17088d7166a07840df8229263226245fd4111823a239c4c88065034a068c5f080e303522b0c0168bdd011e3cac04185e90bca0e141c083730bae005c0e8812512da1d0c5fb811111ae2cd40f082292632116c5fd871b01a104461fc811107a61c745f8412590ea18e40f083f9022208a41e9931917e21c945fd411d83460694032801701c6023c79581a9158603340168bdd00b62fd406585e90bca0e046b888d1024a2fb40e8811d02222fec380871b17ee18743a14125834a068c077812193ca185430e812481df21cc077411d91a235c403281a503462f8407181a9158600b45ee808f1e56020c17085e90bca0e041b985d7002e074433d81110e024c644c988e908b60f4c5f881c30e3a1d0c5fb411181a20fe430a861d17ee156479240d187a62fc408f82c480b706940d18be10bd217941c283810c36078c30d887710e622b44a483f900b62ee41e88bed0ce619dc76b8bfa811f038c03285e9070a06940d481a3002e023c0908ac31e5600b424e8bdd17ea186c0688bed023a027c1358be117be03bc439894917721abc11782131d0d03be1c2838103c5034630d81a90346069456185e90bca0e141c080d117f60d8c077805b17722f843398265049103be1b182e1129e25444568b3507f207841e981bf17e2047c39282c681a3186c0d181a513c617a42f283850702069c14b86750d5a253c4a888ad166a0fe40f083d3255e21545f892f125ca047c0888ce91d55033e132869c811f038c04780cf06c2046c2e6819e819f023c0718065034a06a40d18ac313ca3cac01680d1019e2f7407786150c3618745fa812597ee1afc2ac8685182103be0d280650346038c0d48ac3005a033c795808f002e03bc0df88c117c2089c76040ef834a068c5ee85e90bca0e141c081e110e221dc439888f115a25241fc83d108da06940d18bdd13c6113c1c28373035219cc5dc8bf50d1a2f84119804b0f1d023e071806501de3cac04781a50346019407181a9024a03bc5f8811f005a2f7406782e1070a0e041b985d7002e070c0ab81bf03a207841af81a10491070e30a861d17ee1c745a041a18ce60d7c438887325f625245dc8bf50d162fec402931882af068c0d281a7052e23045f081a11d623aac0268111106e21340ab82ff1d7106861138f2e824b2b0c0928ace811f13cc0cb80e300ca06940d181211e562fb41e98ebf01c606a403281a3034a2b0c01681a10096023c411884f1e1a3d1c17f81568343088c11381d11e59048607180ef86c2046c9ac40e380ca069c0d281a315fe0d84071935900ca038c0d281a703462bfc1b081a91572271c090800f01de2c0c13580670ed103be0d281a70352019455c80ef0062271c0d18aff0242038c0078041052e3b0478781a11bca3d220d0c223044e074479740ef834e069403281a315fe038c0928b0d161200ec5ad8b0504022c1c0e185cd16160f841e98f7e81c706940d3806503522ae40d18aff138e025c57d825f034a069c03281a315fe0d840d48ab9013a0712032c06501c603bc1b08121033617b40ba833506720e543ad40ef81c60d840328243066a068416e831301de032c0ce85ed02e903be07780e3066a069c0d48aef06c2068416e831305be2a7c2ef424384c232e4077806513b2192c144826101de038c1b081a703520cbc15f82431336177c05092ca84870984077824301c5192e13080ef00ca038c1b081a70352192c1cb832f1182177c3b4c0d70be20672325c0ef00ca276216fc26300690a2613080ef00ca038c1ce82df0fa62c4401a8243813a025c0d382430512003a2efcabf157a0804560426181de038c1b081a104be2a7a077c0e300ca0d84170811b033617b40ba80ef06721d6a0e2c2bf03d225d2039c09d12e90196071806502360d840cd80e300ca046c17083610342)))) (q (q (ReplayFast.packedGroup 6 0x383a2e7c49101c5164e15382a32035154e2a9901d203e0fbc812455399ba0fcc1fa91d88a8b117410042d3887e2dc2154c4a11ee20aa204fc09f033904ee169813a88b316b423b84588a7b14f4907830522d914f618082ff234d13c617f917689d313a484682ff20ed13a6182830120c9016e2d6847700b513962a880fe89c7037c26f801880cf04f426280670069121e004813d01ee01ac19c89d888b716fc2ca84d3061208041218cf2881b0b2c28e828507790fee0e583f9a5e6044a0a4c6a302924bda0f7c0dd12f507b60f681ef03e90f4e364863f0fed0f362e283cb091609d21dec4bd0bc613021d4c6c709ba00621d1c3b703550e7e1da817f03fa0394446839087330f2c21b82748723103401c4385872a0b944ec4019803212f21c0ca6d0c25006600c8886803b006400e41a38032068a0abc01902ad028600c80a086e7006449441a580320692197c01911690cb600c8544822f006408b410b8032042a189c019153d0c3e00c85ea861b00644e9430980322472179c01909c50b8600c8d1485bf00646d442dd803236ba16dc01918350b1e00c82da857f00645fe428980320f32143c01910610a1600c87ee84eb00643f2426b80321f8a130c0190fc1093600c8772848f006429e42438032091a119c0190509081600c8608840300641d441f580320c4a0f1cccf05f901d603a84e8836306e41e586650c6506be10c8271037106b61af80ac80371b3425c40198032006c13540558046024200cc6070bfa01542228443003206bc14441ab8d9a4d5a053c227252e332a02acf6703c6005400980551cc23a5400c80a7171e3a4c15183ad25fa22ec0d54055836206b402a41e3875a06c40d680190102385c59c41e182f227fa0e2c3ad04ee182a0d7c00b0b25029e0538ee68037037c00d41ab8c0606b42fe81af01fe13c406f848683531b24395412d9192257c5c6410382064bb2060c011000d029e0e2826b01c206ac0d681af050d015600c8080803706b40d784df01f1006600c805504ea096c1d9800d076e07d200cc019171e015405385f50c0e11a406083a30722092470480c51c56090c1078ee71d8604b400d8f8b1cf206a47e0401b836208bc47f8e6f00362baa060c055036206ac1cc83a301520bcc027827508620882053cf4b014e0bfc78840a79e96006402a80c1041e029c11181d5052e387c44e40c18d961b2415f40a780aa09ac053851b1301029e00c8b8f1cde0ed402a820f1c3e09d4135820526ae146c43e88831f3e24fc32e8f6719c609347cc937b1f45015613a826b0d9a0edc02a83990746029c02782c6814f09ac366801900aa078406f839907460ed494682c680ab006402a80a704c24b7413540a784ea00641cf83a307220b0c0ea82490c7e03041354055801200640f183a3072209240048019073e06ac0d78055058604a40058009035a06bc07c826b095a029a0f1c23303a106a630185f50c0e0f441f9846b0846078a02ac23303a5006600c80551e61006600c8009073e06ac1c881af024e04a4160851f04d5015602a8ee6814f029c309405580320104005800900aa090c0d881af1e96121c13f81b3006a39bc49e801100263a6c7b38b2d0351070e39984f8825b3e042288fa2820749bc67440a78bea17f431f82008033006408181b103560e641c880a701521a4c0e185f50bfa09d42ba80c1876e351200cc0550486083c1c88e2b01823e047988ec3044e3c4400c812d10fa081417f8f4a825b089c0d881ab035e4a149368ce9038e0a5c0eb812d170213cc16e8e6e80333c447988227036206ac0d78ee702f22c5c56b820910fa220c93692e7038e00640eb8b811cdd0b761ed8027004a2afa0d4c3990722070c2fa85fd253615d2081c5f50c0e01542348e2f07460e44122820f0bea181c2348f811e623e8c7618451046228d412181ab035e3e047988ec308a208c43ae8b6118d206a408192cb1dcd015613a83b504d61b3498e80551f450afe2fa830c80ab0afc1d183910ce609141da85f5036206ac1cc85fd061201542bc85750d9a216c9ab822105ba013c05342dd9d6a3aec759894d1d590afe2fa86070ce6020c23782bf032e146c13542c7a6ae088215fc5f50c0e19cc041846f076a180c16382bf1c9a196430982750d9a14ac0cb42c790b609ae2fa83990bfa0e4413542bf872217d433987d5045e181c041846f074609141cf81ab035e0b1c15f8b6118d234640818eff1dbe0a9477142bf873e0e4416381b10356252c7d58ddb1a490a2613a863d0c2609d42fa85fd0d9a15d40e24287825212ac07c42758bea17f4100c579040109ae18488aa84c3180c2fa81ab035e0ed400683b7024e04a415e852684870ebc7c041e3836206ac0f142338366121a100c05507320e4418741f58c0606b42fe81af090e03e414a84f083c7319c0f18ae9011a2b720f1c1b10356228a0f0c5f5036206ac30380a7015208fc23441c587320e440e1c30900a906a60008ce6834b068c6308f090751068e27284eb07510686176819f84d207fa0cdc14f02aa10042dd81ba82af06ec0de81e5188d04962e2852a8243053c3a8410b821607541b28312823b07d4578803c822f06ec19681bc822324bc49a410b83a6098c0ea40ef8c7a2172073c54d0aa612f2071c26f01b503460d986fc81971afc34183e28143151c2cf83a8813f) (q (ReplayFast.packedGroup 6 0x1b2c38987170aee026400b80ff067207d41a08059005e16042c585891c1500be03880bd005e023c1a5897d13064bec5df87b7263204ec3ab85b31795023e0478b7916f62dcc25080e901e1023e0d3808f0baa11fc98c8d731ad235d44c884a1020e141a047c7d9011e2dbc2d78d86805f04e498c8991177e00bc0d3813b060e11fc6bb402f979e00bc5e98ba9094203a404741398b5e16cc71a40bd817a391c5ed8dfd1c76069c15440bd8fb602f45be8d8b1b1235e46b681a708fe041c32c40bd86961b644c18bbf02762f445ea8bab09420eec915407180e2360c5d980bd1c2901c60388d811c0a2ec46d181b7027501c60388d7f175e02f609d87b5069501c62d787572632263c4c88a31177e1e5c1a583771afa2dd46b581070271016619c81f5068219cc32180591bfe380c7008d7b0b0a16bc3ab93190646212c3cb4059867207d41a080170ce6190c0ed80bd00b201c40ba40bd817a388c7108e2517861f6c2d781a716dd02f60ff8e291c662f246d58d850b561f6c0d382cd020e02f20ffc5b3011e4c640d3837b131e2f145e38a310eae1e5a0edc5830b1e389a078cb7516e60d3c5be409983fe158c16e408f8b660c1a02cc47f09062bd2017cbb108fe2ea2016c0c30c2200b437e815104d900b605c84ed05da09c435f81bd07c615441da83b31ace1d4407880b90da20034061820101ee00bc0168df301c500be332863b0c860bb417d821d0f8e16a438086110c7619cc321827103ea0d04017837306ca0d6439787790b7a023c04c8a571382291c4fb82cd00b216444a940998b1e02644d389eb00b2076a04cc31d0f3225f44c192fb26c24c64525809914b5023e5208a85140a29f452e8481149d00be1a087c70b521c04308863b0ce6190c5cf85090b8a16fc3978357057207fc017808f150a26bc5198a0514fa297404285e0811f0ca44f389f313ee27bc4fc89eb0646160c047432988fe1644194805903b62a6c55b8537060d0ca64e089a7136e2714194808e85f718441c089ed05f601644d540f1867216840fa820101e2002c43180370aca07fa005c00b08ce065412080ae85f727b40ed8a7884db003407d40c38196030c0de40cb84da198c1f140c381960cdc17480c30de20bec3a985f70a9636f433181b90bde17dc1db86110c1e09c435f81f50f7e05f41ab8780860f1f645b7413b8a7e04ea17dc2e90de21d32177c55905de1d42065c65501961b2417d8397073a13943a985f7060e1eb2272c0cb0caa1e6c12d86b885f7032c32a825b0d7d032e32a80c301961b0c0a882fb072a0cf42728752869f1f642d9847f16dd0bee0a880c30f52167c2d380fe836f0bec1a784fa8197032c18383e3072e1e9a065c0c30caa1d24065875904da06da32ac96d0ea21d342fb86e30c2619541f186b9072e18fc4b4496d873a0ba417683e30cc606da154c47f07760aa24b4c7a90f561b8c45249558be217fc2944951887610d4100490388be0ff41f045398d8a18f429c445b945e14943658b33036a116c481494f89ba25a20d0c29525fa2d8c0d086fa92970fbc0634949898212fc49ec51509ae080249ac6c709c524ae5b88c4b1253124c224491d8c1a1bea483c48d093602a2092c3e7024a0f92481cdb31a8e1036070840c91ff165410048ed8d9a138a093c13d024d239e06f8bcc8e8b1d14395454588c2151246bcdad079a0f92460c59d040122d65c68113115b20f44b148ab8f920ae464848a38026402c81084d185fe000c00084d0912b075c2f4488f9a8e17dc2f784d51285221e99d8886911b08f440c836303a9221e187887f851e07d243bc2a712a920263998505054e20221fdc2ab07f521d6026890290e717fc9a848718b863c6242ec17709e604ba42dc51b10b31304426c4bd065b065c77485bf0b2a36cc100432b86560cb2418c5bf09160802411c7cf0b82171c25d48058aaa1d3a3fec5c504e91fde200851b07cd12a697892a309511fbe02588588fcb338c3be87e388020f323f0cdb3189509be15982b905bd034e13780d28fa70a5497e86c3028a1bf2088c7331cca044431247bb87ca065c1ff85230401047617581fe81af124c21140bb8796312c24581a280d30f1c09e80bb023a125c03480d70346148c3dd4335976e16941d9800f037a01b419a47bb827a07bc01b8193019a068a3dcc26f01ad1e766fa81bc866b0cd40ba413f87ce07bc094813f08491e5615e80c51e3204ba20dc13d098207bc04b85c3013d00ee09e803b006a126c20d478f8d66117434d871b0d2d1e1e15281c2816b02d436f477b8ef6452c28e92428ef7146c28f913a8ee73c8407c47698a9a03e23aec1971dd208ca022c3b1008a00443fa475b8d3e065c3d78de68eb309c40b5862901951d0e3df863f0d31177e2a483df0bbd0676027819c8e4b02340438a2d134a099613280d68e3b16fc237471b86ce1f42357c4d716e11ab617681f48d271b1c2708b448d1709c43158d048c4f189c5de40cf84e6033a342c4131895196625085ab0f0d192e2ce86398926080203ac49700e918262ac82ef0e9d181e31681550ea21b0c37e46038b0a1e543dd85688bfb1d4c0ff826925f917d66d081d48bd71a8c6848651125624ca2f4c1d103a606ec0dc801d86be00722f2c6b1173910266dc84090402178e28a890489a7134c10045df891a108a2ebc3af05f2) (ReplayFast.packedGroup 6 0x146c91289a51602179427cc9c30f6248820a5c0db01c6052c1ce8d0688ef0eb4913922502ee058c08985e508ab20ec9108961042902fe1d691db000a02b411187371281014e3f787e107620ebc029843b087e10d415482010b5214842e285c70b921f6428a909f08ee493c1f2840108061fec924891520721ccc5468aa31566284422a8a951162160451d85691dde24344de88e9017e021c22b447784a20ec43f787e100a610d421d82010a2a148c8a08521075e1f6421f840108061fec81c8257117a1fbc3f08053086a10ec1008515076210049248521075e1f6415485c50b8e14e492985232282100c81c825708aa1ce421f87fb0da23e547c885a9075a198432d8377249a1ec45488aa715322ab42c0847b11c2132a22ac3b115462acc3ab87b1156249343308b9c84af0ec492483eb0e622ef479282ed03a6472415584f880a72dc43f787e107960ff449e84ef11661fbc1e583fd065e218c1d8924f11a6066c02983ad075e2a8c5468a810b5a11dc12b88d911c61154339848291a71fbc1e58401076249241fe873324a214840d148b38fde0f2c1fe832f0802218c429819b03461fbc32183ad07620ebc2d485210b8e1f6428a909f20724924927873315462acc5468a810b0611dc458842d1476236477788e3137a02cc22b48b18762088c284867b2499218e2e2813890970ec484f9039016643ca3f7c7ef10830ebc1d89238907f0cdc0de47ef875a0ebc90c87ef086a2dc441cc3af075a137c90c47ef8fde04c41d683af24321f8427984df09c623b45b887b71896479c36392450876490c12392410402171c28c913b054e043c3f5883b0e66258491d888b1063179491f47ef875a0ebc90c87e10fde137c4a88b708fdf0eb41d79219076213cc28b85bd0b8a171c3ec85192276137c1d791e7054e0ebc8f383ad243223b406f8143248a03ec920827f04f222644ac8215171a48fc2f2923a8fd7043c456870e8fc315242a38c4b07620eb40af850b24351f6e1d588a48fb3494428a924285fb0bf466885d68f8f0fac6c8470d8f26114438647b78d96138a3dac5b303791c863908d22864303f419080f88f3f00540098fe28e7f18ac39f4769845a2e9c3b4469184261a423cbc7971a411cde39b8799860a0c048b147978e361f4434d838f1cb10c5618083148eeb0aac3ba8cee8f030aac75087759c5a1c423b4c1dd0c450c8617383208eb70f940cb85230c7101fe00481f500fe0c3a3acc1e503ce07d2149c1e503ce0a4c187475188021392171c14d05c620141f3474d9a0637ac60047498d8a1e7c37c46ad84d21ab2392c3b1243504b61558505025a332237ac6f50eb51c5e17c8c4e8e272d644698b8c8dfb1d7439346f18bee1dca376c3ad25991b9619e89848dc70bbc37f46d987e2063a1bccb011a4e065a081c2a50602040a01dc37900751a0e41c89248ccf10dc1e4466387ca255232cc49701a914a62a4852883db07b40e841238e66048a1e6c3e5079a0f9a32ac305034d0e9e1ff83a68c9707740c4462783a607540eb82230c4d1776182818d0bba1d7a320c3ff111118d65a993810b9a065a317c2eb1a9918a68fa85672401189e7228c2f08e5184621e83c88c0b037c8cf45fd96ae355c1f2426784ce1aea1fcc17907f11786024817911d50d0e27983428bab09bc0e945b78012065c22080708b672edc07f45af81e60a2c9958c4a8b5722cc31741b7836e03f22d0c3b50d8a22922c8c525145e07bc09e85cd013d163e0518e968b17165c2a0857884db16fc252826d0b2e250a2c4c2bd025d15de31a8499083914fe04187248a6f0ec43ba453387fe1f82293c2ed0bf90a6e31e829a86830d040de43598be20d62283c3af12fd00b6314802c89f71b0c50642bf852a0afa142c0e10509139623283e48983165c41844a58a9e192a14dc6c50535128639585c70e51120e454843f043e02dc6f9868b268e0d02240c49b006220fa222c8550ffe33da1cdcd6303a10d060dc8b7107961fac338866f0c761a2a054c009015e02a41cd83411ddd009e942802707b50eee0269154873700244838ef4804f49b484a810f004e072200fc01f021d0e062e285c70d3d0dee17f8aae86ef17142e3869686e7123c34f43658f7e32421acc5ff12aa0aec2934357854a0a9c894434f8a8e1da21a5c51104010d0624b83ca8673182c1f8839a865309846a1432386ce0d643bc431d8b8e25c2183c2a709490bee86c807921e50b362fb85ff0889022e14a808a8553165c2de820085270a4c0fa426d8b2e16fc2ba42639a3a1e4a0ffc5bd0a5e17dc2bc41db85720acc0fa41b78b6e12f20d8c6411d1d069e3f7822f132e21f20c1c6a307d62d5c511847282ff012c117884082d721bc96888b082a3248c35192fe82771b2c260413996e20f2c24681a2820f20cc20b817f03fa1bb2078c40311ad03a61d6912112ba4432061c29501f902f61f98666817301d407180ab89360f2a04cc26306be060a047c1fd082e06c2038c0a90c0a02aa02cc3b70d962292017c365177500b60de802d04e21afc1f182ed00b200bc299816b0d061d4202cc2ed0c4e1a0c0aa402f84e20f8c01686bf05da030c01780590dca229202cc6fd0d860bbc3a885f701fe0ce46f98174805f09c41f18665005a1afc339864305da030c0a8874d0ea602e438085f70bde152c1e488a50d92))) (q (ReplayFast.packedGroup 6 0x14840b091c9075a1c94029924b0d4609d41f584030efe40e21a5c3b1045247220b0c1a7076205848e4431d8756096a0b0c11702c214941d681a70e4a0ff4679866284cb1f949244161875a069c39281171b8e09943f283b1034e493492880532496016c92792491abe1a8c399816084cb0ec40d38117075a1c946e382292499069e08b805b09e6142c28e85150a36069c23d826504010ba66e3820085af0b545548a750c36289216ac2d51432185c51142d58c3a1864539426588ba0eb41f28dc7080e489489c858104c9069e3668389034d0a6e1468087137a1b4c4df428d94221b4c50941a791da069a133c179140e267c04489fa834f045c28585150402146c28e83ad22720eb4912811700b613cc2c081a7080e0996010902c834f045c02d805307ca123c66b8d5f034d09761748cd484230ff462541a7875a48749109223244a017c90f41918a92151c62541878a420d2a0bdc4010b55058651d82671551045e08b8840829b10441004117875e0eb4476921880b70eb41d7805b022e053490c84dd02f61d9c31f8b650e3205820bdc14d075e0eb4605921882c30ebc0a6816124764604029923d00b6171c91f87d5063a1a8c1c786bb23ce0bfc5324161829a0ebc08b83ad2432016c3628b3b09ba171c3b3877116ca20944a7854b01c214ba0a6c11700b6171c3d783ad075613cc28e851b02c23a3477e8da506ce07540a681678802367a0b0c6c500b6045c28d85c70756058498e87d482c31b1402d81170a3614743d783ad075613cc1c683630f860d9c5a081d50c261d9c5b284dd029b489489c91bb244208a43ba411780b60ec41d68725075e48e42e386c50756184c3b3811705e605ec0a6411796ca3a1438c8b410802094202dc05b0d8a138c08b41539aa224a46cf411780b6045c0a9876b0285054e02d8143075a057c28d92250a3a44e436284f30956058208bc3ab02cd016e02d83ad1a1a1c9202dc841075a016c7858724811b01c406d8eef071e39f202dc3ad0762486c04686d10eaa016c17888f3084e17142de85a90be2014c1d8924b249a045c3be9248822f00141d886150d461ae45568a8b154219ec106871510f6084449d86030c99016e04685230b9217142de85210d8a1d5402983b1075e492c7c88f95249a1f648a083e50efa100c5ab924920721a8c12b8a651516283c5508aa902a61ce402d8a7f07624504926924b0fca0f9492485fd04ae0f1c35186fb15522ab454587050cf629541468edb147102360468117029a05ec10082a905a905ee2458cf8829b2dc417983fd0795045e1d68724811b0ec4926808d23920bc41d88229040e47d2046d0930bd2079c3ac8291022d014e02987ef0fc2190c1d683ab075e1c9428a851b244a02340bd8187244606449138457040215fc0d3921d029a33344528cd724420dfc32b87b1150e29ec4f0847f085a182446e8ab311a21cd41fb41a789e61fbc02983ad0e4a147489c851b244a05ec0c392230e6616043f54191875a0e8c39241878fde0eb402987250a36145428e81870b42022c0c8829a830f0eb402987250d8e1fbc28d92250a3a44e427991db034e13643d0830682f7014c1d687ef0e4a146c912851d227213cc132817b04ca15fc0468053075a1fbc392851b244a190c1d583af030e48741d19227029a33344528cd724420dfc32b87b1150e29ec23f8543085a215c1fb414d80a60eb49139223011a1fbc392851b244a147489c851523b60a9c16b814d19aa0e3417687d10f46097216bc3ad00a61fbc392851d2272146c91291db054e12b4913808d09e60f74910837f0f62222c5598a9912c61b5c62c4187875a014c91182650afe02343f787250a36489428e91390fc20ec427986150e661d2c53a85430ad20b5c27290d90fb612b425991db152a2a8c15388b5099a05e40c38d2b11f115a61328053075a1c9423dc6cd071315bc6cd4265811a014c1d687ef0e4a146c912851d227214543f084f3040209949118389243a0f94184858121b222d423bc17922ed115e02983ad0fde1c9428d808d0712487428a82d70c761e3a16bc053075a489c91187ef0e4a146c91287e124420dfc3d882d687131ad466b42d78c2a1ccc3a58ab284cb0eb4029872509c2022c0d3c053075a489c8ed8265075a014c39287e10fde1454100851b244a113c184845d21b2488418081a684cb1fbc04683e484bb48843d88a58811b014c1d687ef0e4a1454046825d09c2050c045857884bb13cc3f78053075a1c9428e91390a364894046817b8d8e13643d08161860e476a046c7ef00a60eb4392851d2272146c912858107be0fac28a87e10c8613cc9118477205a377c203921d122a080439988b5171a15fc54687eb12c2255c098881d1232189430f81d705ae11ec12e8569006a0eb484780b102c2020c0468265147505862dc83ad1eca3da400283af0006115c47288d522ee236c0bd842d071205840304569875a00d48bb80c902f2436223bc3ad00a61fbc392851d2272146c91285810a2a1f84279801700420804129847680430eb491183eb244a101424d921d122a1ccc5c687eb137a255c010876e88ef0eb4029908f002e1fbc392851d2272146c912858107be1f8427984250746052c23b85688b030eb415391da8ad3014c1d687250fde0e8c1ef8569016602fc86c456980a60eb491387ef0e4a) (q (ReplayFast.packedGroup 6 0x40b406980b3133226b4099842b071219cc22e89b107321ecc2dc89c302c6267a1ccc3af11250e261d6922500b6489c1bf84f886ef057c203833b0922144a19dc3e502bd00be02f84df00be00bc28a851d0a1633f462584010bbe0ff41008b710643169406f8320866f166c19041378d8e25942d18d508223496c92a878524b100be044802300be075c02d8053075e490c0aa802f1bc648ec17282f5248205841f58033010e044409b8e0c85eb1b1c6a88019189615040708d8c85cb0ebc029923d00b649143c1878524821b1c4b2402f82aa0ebc011909b21d240d406980b300be016c0298935005d0a6e05989be810f0ebc9209243082e2454043415589be017a044c7b700bd00be1d7923d248a49043c289bf1caa1e92011c05f00b6014c1d683af0046146c28b851f0a1a491490c923d21d20bd49208785063a20e417285f90f4a2a5c333840f0bbe12040aa8a8f137e0a6c044802f14790c761d7805f0a36145c28683ad2432137c1d783ad243236640a68c4a85eb13746a88d990c72312a179c0e107520bcc1724087810e48ea179c437082220cc0b04289875e490c029923d00b6491402f829d0a92105c297923b0bda16f40a1891505110a766c8805e84cf142c28a8403066e080426f86668047008c14e805f03ae0eb427981e904ce057c91290d92376147489c82ab1d420fe48bb426780460a740fe81e900be0ebc2798d9905e6152420184110062091c8749243238608042e48519230244ec0bc826704460fea179cc4b0796151c26e84ab095e12b421b894902c10a7602f83ad075e40d481682f30639015621b83ca8047017c00b8023053a0bd418e8054866f135c308431d8a16147428a84df04a6199c100405580460eb486c805f053a147489c922505ea142c5a9917702f2280c00b800509e60f942c0844f13fa044c4f8883713921ef402a42f580be008c14e85150a3a142c00b805b075a13cc1799225227210942c085f9004300842bc814285e7145428583fd05cb3664100429d802e017c02d8053075a0ebc9229219247a490c91d82650a92108c2fc84371aa2357c144d2410f4a07c2132c26500bd05861d7923b2486014c91e83ad2432016c9228d5f02c24902132c3af075a364490c41f18f0a021e3998ab08047017c0eb83ad075e008c90c92431b3236441d683af2432077c874805300b613cc1f5840f053a08042de85c90a3244ec26f83af247a491400191e7054e037c0a184a90f4a4904409878500522a3c0438a128047005c02f850b0a3a1454011840504a60802011c05f0a2a099428e8023002e094c2044023875a016c913805f0a3a44e491285150a16005c0eb84f306fe48843d88a7b0f0246ec1f281f108de4ca424889e10046270a132c4010731092e1d68725075e0ec43f2923880bf0ec41d68725075e48e402f877d075a1c941d783b124721f8c02fc3ad0e4a099427783b12492017c02983af2472092c39f817b04ca0eb4392840320720ff41ef854924a2016c1d582890f7608048a0837704ae0b8648e82f516c90a261d687250bda2dc42d1879716ca3a14090417b87624944029924b00b605ec929426587620eb4392805f24a24924029924b00b6494c9278d5f0f0a1ccc5588e570f49092e1d8805f24a249241d6872500a6492c02d92530496493c6af81618f0a1ccc55887a50b3e0582125c3ad04a21c920bdd24d06fe045e35187b11559017e02f83ad0e4a09441d6872507620ebc91c852100b60ff417987d316e1017e029805b075e0ec491c85210a2210cc02f924b24a6493c3c2924902f649342fe86a315522aac3d287a70bf20cdc08b8a4282f7014c1d687251cb60ebc1d89239075a1c946e381870a2210cc029924b00b6494c927878502f62aa455885a30f4e2a0419d8649145105ee1d783b124720eb43928dc7030e014c02d85210a2210cc02f924b24a6493c3c292491f2a3e4439d811702f60f7c0d1857f1caa0eb41d88aab152e2a3c52286a7036628ac266864926ee2a0c45b82e10b5a2a920bdc3af076248e41d687251b8e09920b0c5a30791045e1d783b12472061c029924b00b6494c3c2827f0dae045c0b086171556167c549416194ee167c5384117875e0ec491c81870a4a14841d6872508064cac0d180ff0b4e2a5a02fc3b12496494c927878524920eb439283af24720e741ca82e50f4e291455886d7152e1b0455586a3249a371c0d1405b834e014c08b816102f60eb4392805f1b8e016c06cc3e31a3e09c40e8405b875a069c392805f0c7e045c1bb8289022e017c0b0896f00a605ec31f888d075a069c3928dc70762492402d924f049617d41f292511abe08dc201873301b226f4443884a85130f7c05d405f834e045c1d6872500be0ff46798cf880bf045c02f85210762069c926817b249205841d6872500a6492c0d183cd034a2dc41f5909f084e084c44a85ea82f7045c1d681a70fca1c920b0c1a7075a1c9408b817b08020584132c28907c905ee1d881a704ca494408b817b0c7e05848e483ad0e4a014c02d924f24920a2469085c723ea09d41f584030f0e40e2132c31d02f70584132805f875a069c392811700b6014c02f817b080233541ce82ed0d7a18ca02fc3b1034e494492680532496016c92792491abe1ae402f42658762069c92681a707620eb4392811704ca069c1d881170696) (ReplayFast.packedGroup 6 0x232043c493053a045c13382e5082a021c1268ec50b86013c9754087875e48f436884b900361b2c9228785010d0b9624984230bee239c224429d822e065a094c117032e04a2146c5970b3a12ea094c267022e36441d791e701c223141d583c7097612f459985970d9a490c922918104560c0c0c985c1062204a452f8a6b0c121c0c533411784ce0ebc029805b01be045c146850f0a32147491e9245053a0aa4100894f0b460b8692091810f0a0c0c1888a68853b0a3428e851904ce037c010805b00a60ebc2fc8493092e00e481a80250af2253a08bc05b00a6099c1d791e723f2480473b877d0a2a47fc03791f7092a371c8fd87cf022d0a36133828d0efa33e4037428d84ce20e402980df051a2f342a0428d80b6014c14e805f0cce17fc2c5828c853b0b6c2a4828d897e1b2c29742678756099c02984470513013c98f4267875a09961d781972431095e249833a804b0ebc02d9245004248f492087a50f0a26fc53b8025144d07c618889fe83631ec40d8419189260f820b0c145107e1eaa0afc15f05fe0c148f9415fa2ca0c048c5415589be02fa087c4dd0d8e12e205dc4130175034e0bc826681932acc51d8677155102fe06f84ba814305e4509406f80be1524037842307620ebc91c87b7075e0f1c16d83b12472479c02d924500a60b9492180870d8e253c09b896501c21eac89d918107160e5419882a706060b0c52640879c96021a037c05f078e152467e83df00de145428e8321040101be02f83c719fa008402d8053076201bc0c385a320724924929924b0112289c3e98785249d02260ee85e9239101be037805f07be0f1c02d8053076211242a0924924a6492c92885a31bee05ec3cb860d011225946af408987622d940f8924e80df017c1ef83c719fa152402d8053076210f481c924924a20224100875b0b8e450412b806f0d72396469083970f562d92037c053075605ec170869680bf312c2a3859d04021ff402f83e500dd02261d8925100a6492c02d925324921e949278d5f03e101be1d883af2472367c28b816080bf1ff43be8c4b00630ec41d78839247100be49e8b7080470cbc5b8402183ae016c02983ad09e6017c011808902be489c28e85150a3644e4912802107be1cfc2c0802f12de0ddc8dd87af03921a744348223250201bc8bb402f8112057c1d6805f0a36489428e913900421604029873f07be016c91381d709e60dfc91087b10f022a4452c8aad237619e40e68a3e8043008404483ad00be057c28d922500461454285805b244e014c90f84e506760dfc910845f06121ec405088af0b3a2ab455a8645150d008604483ad00be057c28d922500b6489c029921f005e008c1d883af004215fc2fc803109ca0dfc91088af0f62278453d8a99155a150c35186a507ee233c9bb84cc8063075c02f8023011200841d6815f0a36489428e913900b6489c029921f09e60f7c39f80bf205a00c48bb85b70eee423c109818d10fa49b406940bf82be0eb491291390b0217e4913801701be094c07180c9097e02fc306817702c61a5c22a81128193037c19b4021875a057c28d92250a3a44e428a850b00b613cc18482010676101c81685810041022602f80890a161524132408980be043c26b8c4b0112043c02f815509ae03241ef83210321099e1468a088323017c357810e82ab017c08785ed01921edc297410f821e008c027805f0267037c997410f82aa014c49540cd861233e410040c980be137c011805f01c22f3402f83af0a3a426c029923d00b6491428f82f5248246043c28213031a21ec49d8d8f0ca50226017802300be014c1d780c9019a064404481010a3a146428f877b247a426c10081551bc604dc1728213247610cc92081610e66021c2bd8a288113008c01780cd00be022426b893d0402145c144408999fa022414440cd8822033401b40c9804600bc02f830b009e0c7413380c90a9204cc29785c5088100be011805f005e239c08741338a320bca087c02f0262017c0eb83af0006043c0999035053a0fac015881523ce05a48c0413380be04cc28f802f021e014c0aa803305ea378c0b04133805e0bac2a6805f2652137c0198c4a821f0bac2a6851d2652137c67e402f85d61534098802300be016c1d684f302be489c28e851b22724ca4912803309ca48842c08215115a043a011c05f03ae0eb4279802f02be142c28e851b22724894011813105d64ca42c0810f25e221ac069cea103d246ea011c02301a61ee402f802f02be145428580d304020eb428d92250a3a44e4011908f00a6111c86c805b244e0e241ef858107321ecc0998037205904ce2bf83ad1eca3da41d880b3133226b44d4813308fe22dc26d9377099a26ca1ccc02f075a017c0af851b244a147489c8023211e436402981d7000613cc3c087112376258440a81e903d6079c816921d01b22d0405989bb137a185c014438981a600bc1d6805f02be146c9128023211e436402d922700a6487c1cc837f244222bc1c487b1155a02cc351902d1bbe48721ccc02f01a60cec279805300b600bc02f815f0a2a146c1d6851d22720ddc3d7922521b2008c39f85810d3a12dc5ad89fd0a7e29421bbc15f075a48940eb878123760f9439f85810bea1c6c0e68a5881a700bc1d6805f02be146c912851d2272008c8478053088e436402d9227243e3d947b4847506ee))))) (q (q (q (ReplayFast.packedGroup 6 0x248474592270602227403e8721010d01f610783ad075e48641d8921b004a0eac42c88a50012487c03e8213211d021e0eb83ad0762486c30686cb0d8e1a6491292230d4218ac780921c80c70eb4278827c80bf0eb41d792190762486c272846507d239dc16584f300a6016c28a92252272489c2c0805f0d3a126403081770226425444c88fb23b5018605780ad009e09cc06d8ddf0d81017e1d683790fa20d7439b8a4c806303849624023804600c403040398c1a1a6a011c06f00460ec4926802f804a017a011c02510a6088c01081d100b6014c01c806f010e00bc01283b10046018c1ef924d2496494c8e490390d3a07743d78a23143a288450f82270c8a19242c184590b5a177447289090ad5008e031802507fa008a043c3b1249101be26f806080c700941e5405780420f9a017c057004a018c03783e91b8e0e9c017406f8072021c48186b9035e1afa031c05700c601bc043c039004a014c5ab83ca80df065c774871d02a9018e2f18dc7074e080426b8061804a2dc202bc03907624934012805700a6017e0cb84610271015e6e383b100ae43cc06c82272391015e27283e900a637da01ccd5b004b0ec41d780252472015c043803919c5015e01c83b1004a0ebc91c80871b5a021c01283b12492017c0308063087a10fc92581d700720ec402b802521e60ebc91c808707ce065c1f582050902113c23085cd249a342435189331376283c5a7808526f5018e01283b1010e10fc925843d207200e41d7923900ae022451186a3249a0f9c0cb846104090186043805f087e0ec40129039249201bc02b90f307c6347c06c8271239202241138a1680bf0ec40129039249200e41d7923900ae1964425805f03ae01843508ed30006188c1b8802880bf0ec4012805e80c3015c32c8039004a212c4da808701420f1c4d9853507d626ec1d8909f207249248798f951f220ebc91c8427075a001400181d70052018c408881504b2206c3de893700c218942c68325032e113c1218091012626e42d88351028e15ac488890b174a23f439e84ca814300941d88039075e0f9c91c406f80720ec41d780252472122c0c8403987620ebc0129239010e015c0108039086e125424b8e4305a2492481c884b00bf02244d14039810e01bc200805e804b021c02b83ab075e02848749181004a00e406a91e702aa1a4c06f80d311da1edc2ad85970af2490492292430bde170c2e08303022244ec0f78423022e09f444d93070b0e1d8c91e87b11061045e14b812e822300140bc82a70f1903566c880868073009404383ab0bf217c40aa84df01be08aa012c3af0142021c029802101aa017c2fc8437092e054c0128039206903561d780a100b64914029923d2302015c87480870926152416d806f082e037c81a894f24821e14088843d0b46426c06a829a82230ebc02d924500a648f4920878504021e942e48519142605e489d40a1810e045c0508493080201ba050c057010e023408b8b530a36008402d805300be17e424a8e431b3e357c3d282d721ea463c8a181110141045e1d58087032e034e0aa84df01be165c2df822a811b14740cb80e10a3a0f9c1e3826d0975021e02b83ad07620ebc90c921b21b2021c046844f01a644e407083e710b21b2c3669225244e45dc13684bb094a118432a922081a70234245811701a6110a08bc3ad00ae43648bb8179075e4864080863523b602342278117125a488208bc3ad22ee476c1d8921b0756229417f86cd03e1034e1d683af24320404046848b010e015c86c83b1243617dc2ce801b244e45dc31a879906220782046c3ad04ca021e043848b04ad021e1d683b12436037c1d792190a3a44e402984470a16146c02b90d908860aa42d1859d096a280412e922322ee18d40694057875a0ebc043848b00ae023490c811700a600841ef851d088e110c6638252822f021c1d683af011a48642318057022e129406f828d1285045e1d683af011a02ee1f39218811b015c26f812900ae021c1d7808d00a6016c62582db247a491412385a323ce037c50082e0811b021c0af8467011a02ec08b415f8252015c043848b08d217142df815482530234043848b0802017c671408d810e122c0378057011a119c05481170bee250c06f8056822f015c04384c102a902a62ce84d2811b021c245806f00ae0234054846307fe09340aa40a9810e122c0378057011a0f1c23485bf017d02366c880578762015c1d79239075a1c94043848b00be0f9a02bc3b1010e0ebc91c8465249a0eb4392848b084e0ffc2018401061240e4924843b087a169492586b9213e1a8c4fa805703ae022202bc6a307d6060c2f585cf00ae26ea043c3ad010e1c941d883af24721df40468a2f01520ec492483ad0e4a0ebc91c806f092a371c0bd40a9810e0ec41d78197247102361d883ad0e4a0ebc91c877d011a124c0378196811b0eb439283b1075e48e43be83e10cc601ba043c26709be099c6258129075e0a7489d91e7022e099c24980870826105c00d9245011a10fc21d820102aa0ebc2ad85c30b8202a42f29181097a48fc18186cb0362490a046c1170926099c0aa88e71d89006e130801a810f0ebc14e8117010e1a4c9204087853a0ebc91d8267092604a408b86d1010e10fc21d808d082a037c25d84bd04c21b2c188815f248624543998a66811b108c2f789430012) (q (ReplayFast.packedGroup 6 0x9e413f833501f9069e3e38786821f043c6a883a70982065a09bc51b0a2a142c26e8137042208020c8c15f231a0ee40c1819107ce2b1c6a385f70bde153c41089428323060c0af918f231a13cc28e851b2226465c8b382a7032246545c6896112b6258c410928111424df413c804104fe19748058e91072632e20c8c003054e1b1c563900b11461f5c30588c707ea1cc4437827f189a0f0a0c1c15f231a45540c1918f22ce1a4c8ca819102f501de0018076832303841f383eb0322465c599832d07a906468b38701054a070c088900a831707cc8c94183a2aa459c8c6851d02f705e4889405780ae0f920afd16702be0c348aa41798006259a0afc003231a057c0b2c9672225057e001851d081a0e0c14281970d961b1c8cc844f232e057c8aa81eb1d7a38246dd82230c6224c4346919282bf147420686cb232e065c22782852332057c8c983e9020642fa0afc003045224c20a9cf7323310536365885a828f14741f4406f8986156c0374129800620ba051c525145e164405181ee822f2d1c0f783610b1e065a088c51d158e2d1c0f783611a1e0b0206cc00316a9035600184fd1801032627982628177113c3b440b180064aba053c4150299024e3df816d0aa200a2044c1c907de0d4a016c48f0059021624588c080fb1694036817480df147407084ba80c743d492b84512475017e8ff831524bd016e00192f880af142c184405382064532017c5cb0e4100960018f0712e611ca011c0031225001600180048043101c1004005899202d2001c3ad004a476c1d68025075e48640018023000a014c4a0820d052e21f4440893f2546015c8dd81d30042065c77483e7089e00bc91086810f5e016c70e922480b70eb4012800300c61ec489c922701c22be4194402f875a0ebc012921900ae46ec011800500a6250414b81d30042065c227820d11024a8c017800319ea024c86c807d0d960bdc912817700c600c489c4057804600141d6802500a625041d7921900060a94151922522721dec042816480a70eb401284f0805f0eb4012802f243e014c02f80050046082444092a3075a0094017921f00a6016c02b91bb00de489404291390546476a037c0050046082444092a3075a009402d82a523b5015e1f580050046082443e888125460eb4012802f243e014c02d829712420ebc90c819703a6075402b81d70d2a2b1c75e921d1a8e18942aa872d244a1c143838a9c80b70eb4012805a80af000c1d581aa805f00140118209110225e4951887d127e0eb4012802f00ae01bc89c83ad004a0214912800301c20ebc90c8ee9032e022413584bd0976489c8ed86c70ab60c042c392228113113c1d683af004a486400180230a9e0ca49138ae72442136c2a24085800603841d683af004a486422d8b33145e0f54774840b0b7e23fa037c3ad004a018c91280030d960eb41d780252432037c42d4063875a00942c0805b80c6476a02bc0050046082443e895924da42541d683af004a486400184f300b6008428d851d244e489489c858119de085408991bb2442074411f847721b100be0028023041221ec49d887d005e193c350805700bf0eb41d780250175015e4ac926d075a0ebc01292190006008c27980210a361474912913919de46ec2c0870f0e620b545ca921c805f0eb41d780252432015c9138785005e0f9a02bc3ad075e009490c8003034e0f9a017c3ad004a488c0108b6280531c9c442872e804b01bc001c025075a0ec41d792390e4a00bc1e5840307fa000c010848101c60fa492684830109000e1d883ad0e4a0ebc91c802504960f2c201903907d6492401780b10046001400181b90112083c014820925022042017c3b1005e0ebc91c805700a60eb4392805f032d02869a3834080af00bc1d883ad0e4a0ebc91c8023004a0014925824b24920f2c1f584032072015c8e4822d0f1221a4926928107d208240108e1280af00941d68725049602841d883af247217a44b78085249900be1d883ad0e4a0ebc91c802521e600bc168903900ae356c9244057876202240dc85e9041e029c8e4402f80ae0ec41d79239075a1c94010802e80af0ec41d68725075e48e40108dad2072015c1f581d721e64934042848310962604064408587620ebc91c83ad0e4a0084671924900ae0fac0eb8023249602146848933032e2d3c33f40c98046000c40f818a80af0ec41d78057247102866fb83ca8127008424083e68123149409740238192008c420408787962dc4563830d0a9e108a011c0c90046088c0e88090810b0ec492486a32495017e2318084804700840cb802308c6017c042c0250271008e049822303aa00841f381971dd2017c1ff8085004619cc1d880a0810b008c3398083175a12046d88233010e19dc4e180851429021e04389bb010a283a064c06f00bd028638e815521e5021e043809380be00945b884df01230d2c011408784460744011867300be009434583ca80bf008c11183ad00be0084043405f875a008c111805f010f0744043405f875a008c02f8087845246ea02fc3ad0762486c1d7921907ce017c06f885880bf008c339868b075a0ebc90c822303aa1bbc1d8921b0d961b34363922506f2488c40280c90e6607ac90e402384460eb41d5800507620ebc01192192436488402f90d9044e46ec0e881d500420a5c0cb83e708c212048ed80631132) (ReplayFast.packedGroup 6 0x317c66140a98fca006a044cdf310e900fe27785b316e100ae150802799a2383a00dd155003600ac00c917700f200fc8c7808922ce02a48c083ef004e46543ef818f222613cc09e8b4705760ad40f0827f01ee0c4c0de4027804e2d8a054c01900f24df4051817a811300fc8c7801900f20a5c8b382a3222604f45a38cbf09e646041f78cb3031e130c4249194807f005c00c86151c7a07f41ad916704fe0a548c09195099200fc13c8b4d00ee226444f889709ee49b4968891b0392072c25386e10dbe093c2c2856d05b22cd4488403f80320a5c1519113168e331427983eb031d00ae00d917722aa00648cb91670056460401f919509920a8201fd197003245548bb801b0056460427e9167054a01e424f8295011200fc00782c50a5a294a015d19722ce0a9400c8079076a003c04d918f015246540158713222613cc08b40a9876a006403c800f0112465a04dc1fd1bbe0e7c6f7839101361272044c2a500320a5497e8b63090e075c8898ea10a0221b443592d1192a12a201fc03f027a34f201fc4fd0e8232cc47783eb24da1a24662402b8a020aac389402783ae00da00dd1770036465400180192016004c013918107e21a0a013c003076a0064264807911721084003401b8032459c00d91772016004c8aa86c3004e463c0449181007e131c2be8297222607741fa8013003201e409a8cb3117e13cc407802b026204aa044d00b22ee009c8c781dd0d86006403c8037052e0a8c0449112804f000c0098093004e0ce48c04027804e024e26181b08113149465f8d470ab21caa01bc00310f1006e8bb900b002600648cb9167006e4654264801b004e460201bd155006e402a01fc4c3034100de00186d1054a3c3c78988c7254a4bdc18b926d1d4a072c1a281d8804f000c1b48018803713f436c4005863e1c1c0024019803600643db918c8033009c00c8ac722a900660019167007e444c1518037231a006c365801901be1a4c5a284d5027600a42e08f1d0126062a01fc15f230245dc01b918f004e463400d86cb00320edc0708b330276130c0078b4703de00ec14b82bb0b86075c0ce8089002a41aa01bc027231a006c00c815922aa00fc36580e1006e04ea013d18d00361edc013918f22ee006c805918d0d9600645a284c30b69009e80591770026009c1ba80030036009c8b38ebd0ec22e4413f826f10ea326a01ec6cb076e038459982bd02761cbc01e8612804f402c00d918d0f6e009a01ec5c10079009e8aa8027007f444c0bc9166804f009c8bb403d8ee23c72013c003231a006c59984c302be46041f880131511006e0138ac7007a009c8b3919702be460400c918d22aa0a9401f91130a0a1884054918f021a465436384dd1b3e354418384150822006c0a240a99c7a378c07980a8807b009c8b3919702be46048bb80ed222600f48aa8159231e0fbc43b827f16d100f68b380ed2226465c1539177004e057c8c08019231a037c3499195025a463c71e81fd00ee09fc145919910ee350c6db857107d6165426a80f304021d3c2e9803c81db009c563803fa31a0edc01380e1001e00645a381ef06c20b0414584870d51009e8b3919702be46048c6803f004e455407691130a0a0a9c06f84df1b2212a41f588c9018d03b60af8019231a038418683b709be4a6c0aa8d91020e035a013c03f2016459c8cb815f2302463415280ed2226141401388990e1221b446587c7018d03b68c680e10006463401f900b232e00648b388c5232a069c8c781df253623b48cc81f10006109c8ca81bb03720a2c107874f01da18c43329190807f465c8bb803f061a402c0af918107e2000c8c78019231a1a4c8ca85e903ae340a01fd1772016465c8b3801902be46048c69155054a00fc8c78191098e27a48ca84c322261b1c782403fa2ce465c8aa900b02be46048bb83f10386444c43b86e7007d070e8bb900b02be46041f880130386130c33e83c28387000c102918d01c245540af9167232e00641db84bb020e070c0f8c1d7259a3a920e1c1bb05161d3c10641078bee17bc11540a983fa20cc20b808f020e15040548497007906460af918120160fcc0f881c2806f12f426a8595076e4b2c0f7813d0836170c0c88036841b15dc3184205a31a006434941f1854a459a00cc019128e000c102918f02be460427981f0840b0c3400c41f185f2330a0d7ccdf231d060e2cd8578803313cc8c68183231e07c41029177003246540d7810d82be46048c68b8d12c2232c26f8c54803308148bb915522ce057c8c0918d0d8e137416380190592038446488cd021a444a102c183231e057c1a6918083e345548c6820522cd06ae9428cc28307060c8bb815f230213cc8c687c704c5060e8aa9167231a060c28f817a830746348b38205030613cc0af91810356402c71e825d03e1081615282a3232e147c88941f3800607ca0f8c0030f264bdc465926d07b638c40e440b5800602d20f0c003118d06c614a8a488357000c38b4183a31a060c8cb851f2226459c151918d09c2000c45d8a488323106410041838006057c8c084f322ce0a9442a92af25ee4b944af928503921c3c1ed81d70691057e001918d02be463c0c89177030606ac1f3810f07d646542f481d71a0606be3db9196835706448bb815f231e4634279851d0a3604dc8899197232a459c1538b8d12b2208426f929b1132))) (q (ReplayFast.packedGroup 6 0x1efc48082e086170aac01143078c7a1b143cd832285fb0fac10642f9854a0a1e17f815e84d7137c143843704d50bd691f840d228d0bce81a840d20090b9631f87bf06e61d0a170c7bf0d9218fc1e987790b321eb216dc29710b9069e1be81a683e70a8c0f942d9808e0b5216bc011026d0b5600a813685a30db4312402791964b4401342cf91ee2334013c0270e810b26114805a858f013417f82328553013409b42a1848e332a14fc2a500450a0e180828282cf059c090429da23a445c115911a85371b340444091876a0af40484299830e2242141c0771892081213cc0df029900f628f803c84e7469439991ac836306c4054426da2ca252c887426786020812132cbd902e10986100840500ad097614b81e0838f49b494287bf0c7e07240e38297044605f43fc869e84b324840b84257852e1d12127d28502e10936838928d2185092e06e932e8487090c86342478ffe02a2121d28d20ed08ce11482048007000c3a6422d8006201a091c003024508ae0018c00844b000c1bd4215800611120a8c00302a108460018926841b000c681420580064a0a101c00312ed0526001814883e3000c30041ef80062bb20f1c00312b9076600188a68397000c21741c38006298a0e0c0031dd906d60018e448363000c5c441af800611ca0d4c0031261069e00187e8833b000c3f8419180061fd20c5c00312450626001927c82f7000c305417180064bda0b2c00325cd001e001800682bf000c952415780064aea09bc00316710236046929a825b0ecc4524121826e043a068c2cb0a3a11741f38b4715f2109202bc05707cd0306015808a81270a940f940898a3a06d4070884c803713bc04540198006006c0908ac7201602248c080190572024c0f28887025a182a049c00301820066001801901264654044918100360484563900b22ce03440eb81eb03ce463c1f992af1246182c4bc89191196189431185e719861cc4350911309e60314395872d035218343d783672332049c8c8878506021d7a093c2dd0f2103460e9801a812702248c0801b02422b1c80580190d8631ec04982bd0572444c5b181eb0eb2463c14883f3037a055c3f384c301a103068b38297117606ea049c00302421b0c044918100362b1c8058ebd231e0fcc5b181d71246182c48c88cb0c4a0d0c66140898006006c0908ac7201617a40f2885501120ae444380c08113000c00d80930bd207ac8c7812107660754111916701124644313919304b633d48cc90bf00960e92044c0030036024c0908ac720160ecc8b392af254610c40448b39002241ac052c4830c762dda044c12101260ecc2189199011209fc5b3409183aa037451785250122003c05285cd0f2900fe01f81bc8243465c09081272301054e1f985d6824f006408b80928243000c8cb8093003617a40eb81eb231e04848ca81271a05048600d8093158e17a40f38121026b0a5497e8251265600fa090c01b012617a40f5916703ce048409a8297056e1d64149829120d606f43a4820f02a504d6001801b012617a40f581e70242463c0ea822310aa1ffc09a91910c4e464c46f82930a0641aa09ac09301f70a5497e84ef079d024e8bb8003003603ec00c8093232a132495789230c164a8c967929502be46043f991130c8e07a40f5900b026a463a0afc0190992006c0af918f026a402c0f4916703a60d5414b801504f241ac13f826f1971057e00d801902b2228c0b54093800603ec0af91810126463c00d8ac720160fc4451801900f20d1c66f8855222613cc40b8647057a04ac0eb836e8127006c563900b07e2228c00c81eb0126191c2fd911282bf000c00d80fb158e228c361801900f2182c1aa84c326fa2d8c14a92fd01fa034403586e481f7000c00c919701f6465426492af259e057c3a0918082bf000c00c919701f64654491929510aa1ffc957892f099201e400d83b502be463c09a8cb7201609fc7488cb9001e088c10780410411057e0ac8ebd11460b8c49283eb172903ee00c919701f6460427e815f035d03ee001801900f2006c563900b1146057c8c783f512464a541e184c326fa0a5497e80fd01f601ac37286e282bf214400d413187d6078a096d06b10ea141a093c3eb0799045e27e82fc821b076c0fa855f03a9025e4148792806b13f4627402b89860e1a00dc003021a006400d802b22ce0ecc8aa803503ae259c30592f7222620ac465926d2596028c8c081c9052e2d1c2798c5103c5019e14a92fd04a200cc01f40358006043400d81bb04fe06e48b383b322aa259c463911310560a5c09e92cb024e00d404b8066821b000c8aa8117003600ac0869195201600648b3870107663c3c789927d255e215497c8037260e4a8c14f82990262464c12d919902be04b48c8415f800600ac00d83b304b618ec5bb80c1a0d621d406041318006455497b926d022e0622096c0030f0a0c041148225124e09ec3af856105064d1208bc00322ce45540b2800322aa006c0eb81b9041e06ec13f9167076649f446392810382082402092ca821b1b0c14a84ef14920682083c003040502a600188548057006c8aa8019232e02a48b3802b230233f4261810702e2444a083c0a9003600648aa919722ce00ac8c0806990a633f41d98069259502a600c919722aa006c8059167054a00ac8c080a9231e077401b402b859e00aa076c4fd07e6) (q (ReplayFast.packedGroup 6 0x1dc8da82ab07d213cc2328089016202a431d92f112be4b94089871119de05dc3d78223015a1a7406786c081130aac05880a912be4b9437a40778042040c074807700460fa4279849f07a2034418a407780ee03a41518089021101de01080e90112040c01183e909e60a8c0ab807704ca0bfc13940e98112015c074410380ae008404483b50d8e229407481670046127c1e8810301624a8c18a82a51b4e23ec88f41038106040a084c15f00ee0bfc8d7410385460ed4083815f00ee0bfc39b853d002a042412140e98206449a068c2a502ae0bfc14e40899d1a008602b809300420b1408780d1062204848da80892266482c909916f242a48441558733060a00dc6ca81d703ba0bbc4009028811302240e5912e811345c40449216812703a402b809301a204fc8a7838924c504fe1ab814881a323b40104093804203a411488ed0126034488e82ff009a0812074c05701d2078c88640e98042015c07481038062078c8af40e981e209ac0db402180ae00840749121225a44cc2e8910e81d300848fd802101d2040c8ff82290dda33ba087c04d0031040e0e591e281d3015c8da802180ae00840749129229e0be488c40e98042015c074911d058e44aa074c057012603a2010c0570042040c8d491d705fe07ba081c3570206041c0118083093e0ed409f810e829301dc0ab82ff235504fe00a82f90e3e0932087c1e322f5040e143915a8043015c0108103039600c6153835b00ee4582010c1f300621b348af91bf07760bfc79d815f0cba164c06f847b0041040e8e980d1929a15748d740218042216204dc1d707d606ba02bc09b0031008628a850b0046008402b409f88f6098204dc2810686026c1ad91db009a2b1c1cb409b83b247fa04ac27f03c1023605487ff07890226182823280bf00440f8405380a606a491781b52465014e91881b52469012631793288047008c024827921f1012601190cf0092023485982a7070a23b4024c023219e0124859805321920a6c1a890fa80a7008c14d90fb0602038428e830d158e0f9c6a380b1172e2be2024c023219e00c6153832c8047008c0468031225e00c4011808d00921edc8a540498062008c046804900a6449c18685e9079a04848a181d707d608348a440498062008c0468049053e449a024c031004602343f291430d9a0ed42f483cd26ae3a340eb83eb228a06bc8a34031804600c40878049011a017c04a40498046023402480a925ca33c41a191b48093008c01880f1011a0a9c024836d011102561a191d2811301dc8ea4049804602341a1403191da008e068813f0726022404d80230062116c82182270026027c8ff403184f2452a011c13f07260124081912f00460b2c0258227052e113c0548031104e0252024c39300920a7c90040d1827e0e4c02480890136034209fc393009209e4185805e81a344e41cf845b24490126044809b07a21b341428e8d0726012417a82f3227208c4009912f013f089400c40498726022404d8e8d003204fc024902123f6004c0e1404980920a8c674886d0cba253481f4089829203441c9849f013e1b2c044914d0096089c13388030299027e068809f0726497c025822704ce47fa0a4c0d10726027c13c805e81a3027c068801907260ed40a4843105360df40a64149a3fe0bdc8a540d19d1a034209fd1db129a4882068c3930d9a027c1da935701524b946748297054647fc8fd91f7044e47e428d872f0f5e052204fc399042a034404f912e81a30e4c1ce8399042a014c04fc51d120a037c09f80d10236027a1cfd1db0206489a1cece8d042b0e4c14f91fb059232f410a439986160e4a1cbc8a3026d0e4e00c804907260e5c8dd833920310e5e09b88a303c6476a1c9c019158e078c8da4391845a42121c4c2a300ed0e1603b90fa82ff02a43ff817e8707433c14190fa86ff0144007437da27204248a2437b83b2433a140c1d9225d01561fe8054836f1b3406f847b09be262c6db81b70ee6142c1408395265109ae06f826a866f076400c410f8d96146c1da87f7021e190477481970c260cdc0144379913a083c31043778dce07821a9c353202e004483d42f7844e0bfc95b8297006205dc17b844f05950dd686580131fdd0dce3cf905100223fc2074c0e922450dc6815801121150dbe812801121110db631080df09be4a6c5db92a90b5e03e21b4c369206600547f543698022004c84c435d86ba40c400a8fe886bb004400990968687037c1a1435b854e0a1a1a9c013002a228c7f243518602055a1a6c86d1106286a0cfc1bb033e06f21a5c0fd069306ec57981bc85170a2c0dd41ed83ea08dc0f6434381e20e9c1a1434590fe06f21a1d33b09be4a6c994833501f10cee0ea81d1052e075c00143398cba05ea19bc5cb0d1e11ba072c89f11060c0451b409b81ca0ed404d800e81a70edc069413f9dd204fa175c2eb0709028e06e80a282c3168c0b0406780ce2d8a176c2ed0c0d04fe06e813e86630e3445541b781be06da112c04d04490856025821484c3142c130400b801615d2197c2a5065b0a1c00c432988be33e2144c3b705110c961548018828f47d489791e7028e47ea098c2ff0031025e27f8131012d0c8e1da88a48147028c9be43218fca479a130c51504c10c76842877723cd0c5e02792ca862b0fa43bd9141128a4942189cffd04b63fea170c63f0d92) (ReplayFast.packedGroup 6 0x11437840dd81ba00c2069c4df004203ec6c8929b09260392030c4df01be1dcc082932b0326146409780d300c104161ca877302ea0b9c07e40fb8a8211242fb85a5039614ba072d29b1d8a055206ec0510265011601081131b2100de320890f05d100c60188643006e011410a80310c8600dc022808f01b202940bc80b101524a8c3ff8207060209ec13f81bd041e082c023906081b3025c89740cd84b2188a05dc9170c82033202fcdb5003100c6018816080bb08148fa4045814a0ecc02281b5037e017c1478175020a0c4496580410032078c90090850c520c140c48137184e4a0402e818c8173081410840b3a3d2078c8c1408f840a479a02fc1bd01ba0ecc965848701b10116032805f011e071405281b5076602e402292cb008202cc8fa83010cbe42a4825919d002205940b440b3a15649848268507069901160da8065038a017c05c808f01ba02941d980bb2596010407d830101ca059432f811d016640fc02290a0823b41c4008901081f747ec1a690850a0e408205dc3b325960104900925d0cbe0d3417f84e90a0e405205cc0a5076618ec45286b10d9e049c1c581810f921ea422785310cd6088c120820f042e07bc4e6406589de4bf41288b6311e60a5407d8145036d017e91c81b5038a017c06e83b3248a479c18092cb0082019407292d1094e130c5b8833511e248fc93d801880bf023c05283b30c76229435881270d9e0e2c3e487a90a6219ac1118241041e07bc104888300be43a2034c60d04821f3434c403780d21f940b081b5037e001408e80a502ce00dc0fd81bf000a02940e180bb001209fc0de81bb033e086405c838d048a261a01bc1ef000a00dc11882118112433a01bc2110602039401b8165209e00447f64211811242b2101d05900223fe20b3c0a502cd07ee1f483231b8e061c3674167821e00140fd40698fca03740348161036a02940b38203014a070e0df80d904fe02ee05d81c3031205c4940926d04220f148fd4211a00e192c8b741c3a2d60dbc0e1920a840701a4112824a82cf371c299816682c308148fc4031837e190c04481610061016e1118241047207d466981d700b5036606c81ba82c3019c0b0811c81b30bac0cf403181b2085406c8203021e00642b38305042247f4018914884630c04018420381b2081a074c18d0031036607483b3040608c418b80d8846343440f190c0840748240f191a281d30ecc114820301d108a6102920084070c5c1014227821e082a112c04103f508568fa81e302f24452103d20102f2453206cd1f503124a0418081e301b241b2101c203040b078c00c420383124a0400c9085042606320fdc18901624a049519201063641dc16b901481d3433c07490f6823b4bf45b1803f04d2047202fd09b00be40d2051d1e72042028c8fb41f3829e1d4a0b0c4ef04a22d8c47982950c5a058437f4089844e0222069c0d325350496010812480870044021413f804204fa0f8c63d064d07be0258686807f0a5401f41cb81ba2c6a0e2c1fb051506de2aa82ec836b10ec62b41af83461a1410041ab82e214140d541ad8d661a346b240c581c203120ccc19921a106a60ec9178834f0aa48604199812e42b2003c007059d05de0d88687026d02ce42792a30165044e2ab842281674b3c18185671bc2044c13e4043808602ca0b3c5450f7502ce05981a682bf18ec0968699005e1a6a0aed16304da45aa001d22d000648a20abc11723fd03be07781ce829b0e1c8ff41498282486a0a3c4fd090904fe2f885ff0a56240a09dc39b04e2365a042cdb301090486282888a8207004c1f88171250a0f6c74c85d8818b147c062810310e21622089c2db02b9044620e85aa82130fc4386410787e21762081c51f027503c612380d881d31f7400c40d9808e202a068c04705ad033e0c58785094502ee05483010be5028e1f980bb07b1024e1278cc2811b00440b2408980b632f41504077848e0822002c005003101be14a834a80af0ed42184037844e081a011c1db0ac5001607881e307a2008c8ed8079000a433c0e2831c800b078c56391b50046089c026800523b6028c49c912f23fa0c7c0c484f30f7a17840cb400583c647fc0268ac7236a078c1e8802323b601e400290cf05aa0c72002c0a90ffe4b947a48f4d25da089c67482a100b609543b68939000a47f2018c2a306f1008e01081e323e9008600c80570046008403b80310a3a0fa401b806f240247ec04691b480df008c01080e1029a01dc01b83b5251a176c1f5809300460084070814d0a3a0fa401883532376474c8ea80890606080c03785d8812705ec17c922504ee428a03bc02101c205340884061835a0b0201bc30d006d015e011802101c214740cb83a706120a3494d40378042038428e888e80630a6c010c279006247fc018912f004200c402b809301a2008c03b83e908ca1454067802307d213cc6dc8465055602a401b8265107a4b940eb873119de18c41118e1b00c101de068803100ed034601880572369024e8da8e8d00ef072c8fd40318046127c1e8809300ee0c5403b80310042008c04983e904c227543a8810704a60d72067c1990e36179204fc21301b101de197803180ae474c02b91270042015c03b80308113473c3d891d480ef1b3401180df013e2162010c02100ee022424f867300460f440a3408980ee47fc02b80210046)))) (q (q (ReplayFast.packedGroup 6 0x22c451809e813302647f886ab1ff102660be85d68127432c8698fef011616d2019c02b158e0c341d984310066435486981531fdd00ce00a802b158e4cec68690f7076610c402f830d0ce61d5401980d301b100ce02f80331ff2034482c403389fa024c29b81611fd900ae00a8ac7061a19cc87590cd21da00cc1d98d0d01ca43dc29b81652161005631e801521d600ac9a183b3061a2b1c019d0d7011605b2015cac7002a43ac01590d700be414c0688ff280570ee4045802b061a05b2015c15916d2030413f80a721ed0056019802b0132032400a83f107de3ff40ac9106802b022c07481e9016e416c00a85d881d3022c45185d88193022c1c340c18d8a1e6c07481e916d20e3c183811501dd022e26184c901150266880809921fa0fbc0b89285018e42d404c90fd07de062c0c48919250203040eb81e9041a188c45190f70d420e8421381f0818302dc0dc9057041e050c2388f38813305640f588a3016e0262015d0f30056439402f817b012e42e40608ffd03d20322060c05f20b600440f789dc80570c3427e802b21ba030487b8093045606247f88297250207a473a81cf016e083c0a28c428057060c015801b21ed00ae27e802b18960fac87a87930e6602c40b888cb12be24841eb88470cea187a0c1d0ff2216060c08b90e083071aac1869104806718f49a1830d158e0ecc86c83b3083e11b42268a6f00c63fd42da84c30066022e04590f6830300141bd90c882fb0fc41f990dc80c300ec01a405f9be602dc454843f043e01841694047808e004402f417984921adc318416d9fe6435c2da90ec80770c94010803b02da42f426890cc807700ec0bc87b721b105e60b68175958e02a445181c1003100ee0b686cd004243e406f88ed21b2040c0bd81751fea232c87a81e900760fbc06390b282eb037c0ac84e31fea040c86c416d800a43220b4c3cd07fe0ff42f481e7036a047410087c5047a1514284416191be05840aa416782aa229410e879c82cb237c0aa839502c30474669415598e2237c0fa82b102a9055e08e81b882ab237c3ac81d2829f07940dc414d847a3824446411183ce04420a5c3f31011016e0f5805a8287097c15b82dc823b1d6416e8c76822b0cac2b94105a6760b740de405b822a34c402d40fb809643a2074c0e905ba25ac08e40e983f237c2072d0f104b643ba06ed1db00f247d206cc3131ffd030e4aa852904e902e60a785ba816b43748718e6521c9029e26780b4800f434400390d4800b052c1028005014e037c1db928d0421029e10280050042029c84180150721029e10280a901ca4212051c047211d027e22685d8806b050c34980350b7a060a02ec05d13b10266116905680bf06440ce830111e9001602f92fd041e001405487ff01d10016002822881130a3c10d81bc80bf08140a591fd000a47d40bd92d10992017c900405d88f24cc201ac0df09c2030a002c0351d1a001201ac10f02e202a493687ff1436002e10291fa800b0174005814b040a01e4002803526fa1ddc02082d520c900d6002808921750016026800506724082005c205029600d405c809f037e479c04c80a300160412051d1f707de47f40c787df09e613f489791ff02fa0ad407d409f813e02668fd82c90152075c05380b72109016e3d18805022900d605c814b040a00d403c91e723f247dc05481710316337c1a3880d25ca4a14490929509e644bc22783c1210a4a3430780a31a1e04f45a392910db6016c04c40a3a3ee4084051864b23f500d60a58171250a081401891e701b22d8c06e81fd23fe00d481040d982e202a43ff92e523fa13240aa91fb01b205320aac10f1435002e3df825b0d924bf45b182950f36022c29c821d0df213b400586ac8297081401891da828b012c023905082670b7c0dc411d85ba2bdc0fa411196b6044207dc6c901f604440eb82bb05ba06e2088c6c906c904163628b63052a1e6c04586f909ce061429340fb87de1efc07d829702fa1ca4279873116ba332207dc1c917422194279891905a103960238015055900a63df86c905ca1a7c439846b0b8a00a206ecb6303ee07f414a86c5038a29243a380dd09ce05b43a487bf03ea1ca415d82bf1e4e0aba06ec6c514921d1c273874903ea1f0427d872906b2044206cc0d9038e0bc40eb81b9041e089a04fc1c5013e1f0c16e81b9037a07dc43f409f813e14c206cc7bf0d9218fc73982e10379027e0e2824104720b741a24033a1e6132486c4031806223b405c80d9040a06fc0188033013e0ecc8f391fd23ee001481081dd059247ec12d84e505fa47fa06cc205013e0c82069c0d120b5027e10280b90766027c18b80d923e9027e10291f5013e08140ab4027812e05ec0139134814f1ffc97280471435027e1d9803108620ecc018825b040a043c8fd9085013e47e2019c6c50066029a064c4c50371029e27780670341018607a8481010100ce277825116c60a5475b40318062037c1d98033251a02e2022d29b037a2edc95440338062137c625929b0926037c0108033008a018401880698042023a030c03103be1edc01984df18964a6c2498935029603741f580df037e0184064828c80c301840d740339a1e00c494d87b709be312c24980df01ba034c19a80f9006606e416e81bf03960b1418881b5014e0654271866500d2208c1b58223041e043c03b40458846) (q (ReplayFast.packedGroup 6 0xc3400a875303ca075c1e683fd07d62b1c1e8809d0202008c03980b1005202ec0c3875d0e5a0ae40ed807f051e012401681bd0086083c8538025215100a62f48ac7013a04040018047005200dc1f68758806f13ac14780a0805317b42f483cd07fa075c1f581a5005a010c84f40238bd20794563809d0202011c01b84eb01420a3c0118758802b0274080803e800702740808003240e050405a922c80072b1c186809d016e00a400a80c123ba48ac15383770005030618681410bd2480c90281d707ea0832014d023028240ba00acac7016e0274080830d005217dc6d98c7b002a030414a92fd01fe1bec37f833d0dca1b1410f87aa81834cac2a683e6816f027408080b5807e17a40eb83cd07d60c3405a9203240e083490240b5816a0c340f1882c816b02d40f18604816b17a40eb83cd07d608340ec8636816340dc823904b0136412200ec1b303a600740e840ab8942030c39540a780864342024d0fd214a010c823403f958e00fc1288557009102863da8b7080e71904186813b079a0034218819b014e10ec05d820101421f2c03940a7879a066c006843116e20d04334821d0c1a0432050c0bb030e01cc15c872c813f0fb4000409d90ce078c415409b879a026c2f44099841a03b41f583cd2221024e04b9002811b46dc03c91b0811747bc8f8820d23d502161c58361021501ee00291b280c710dc055807a80c317dc2ce884280bf00c402b4059800a015e10291b4808f18bc024932b111100ce0f485d5197100ae11180768053351c7728124802b2d045de83e6800300a4000801500650006000806121ed00a6014800121ee1bdc1c1402980420ed4020800f03de017c17d4015800243dc0ad8029000243dc01583d1002a011c09b806506e5011e00090f702b607ba015c001198243da000cac7005600ec0008029008e3fec7ff8fef060202a40bd80b11142257c02c8fed02423ff413d86cb04fe37cc271805680b300ac01d86d1061a011c7fc80b112be3ffc0148ffb00020f4406280e11ffa1ec439981230e160a5c279812f0256018c0b18609083e3fc42268dfa808f00ac1db804701c2016402f837e80c7017c1db80e106fd0166000830d02fa00ac0bd88cb07b2011c06283d10052018c04980b703ae0212023c001061a00ac023817d02f6232c1ec83db09e642cc015830d02f6232c00080c702e224841e8802900c634fc87c86cb00ae37cc05b827f03ae095c0f0405786e607bc42f40478076017c86790b3008e052c3db90f8808f4424023905880570004563805700be00ac0bd90550a0e3fd202bcac700020f44014801500ae228c86c405782f621bc058895f259e015c86c81a70fe624941f5844d07e22e540f58fed1ffe1cc432381471ff9015e87f8ffb21c2132408340018da2015c014803300b204ec0008ac7011613d42f4808d1be6024e1b9817680b307ac02c408d813a06cc338405980b2074a045c08b089617142f78d4680af015c0194085841a43e2039c5e903ca079c1e6868b03360ff409382dd0c1a0284124843b053214ea02bc001219e017c56381ef02f60a0c7ff808d20b9000603980010057017c0f7400180e60104000863d076a4d0c01486d100ae0084563817b005602140b5809321ca14dc96590ae810b44047fb90db07ea2254106402b804243f401590dc80e704dc01486d10c7a0ed49a1805702762b1c45180b1031224bc940808504464ccc368866b037a1e0c13f80b50dba017c101873300e5021656380290da218f41da934300ae075414b808500be37cc04a8374810b080c19d80739ffa004482d405983a20d7c12482190371015e0f58ebd1c120b8c1af817880672b1c01980fb026d00ce7f988a30022435c02f9052805b440c82b804721a100a602b823d03a207ac016802900662b1c10f823d0ac60d8c284844f021e43a41b987ed089a05f47f8402983d6075c019933b02c200b40148ac70c7606f497e8b6d21ee1a84042805900e60cc2042c171250a24840428f01019a43c422690e4810b43b486e90b7220e1134063407380524bf411e86cf05720752019c02d005200ca02bd33b05ba055a019cac700ca04b499d85e9061a047411e81d502be0ae41b186b30d9e142426f88730846312a016c63b005a0f342f48dc707fe079c0da811d0a8a080411e8381032d00b6186863b199a31c40108029005a00cc0ea80570d9e0ae4443405782b600b61868c710c76333401083b500522b1c02b81d103aa12246b28461005e1a640168073059a02146088d470e4614ac0aa86cf05220efa016cac71aca008410e81b30286032c0ed802d0d9e1bfc6d98425024901ce02b863b00520754666830d158e12246b2846100e60f9c391863b0cde333401083b502ce06f42958df50dd617dc3d4407380520c34563805703aa12246b283eb0c76333401786990d4207440eb80cd21e9015e1868ac70c76015c03981ad0cd901ce045868d00e5022e4ca83e480af08f499d82dc806702dc10f8df30c763334563823d0eb20a4c6fa8b6d08722d7c6b24029807600a486881d9218100a6014816900521bdc87b8057061a2b1c049817b0056439486e853702ca42ba015cac70116228c1aa4029805200ec019802b061a2b1c04c809f02fa03a487240298c760c342b28c71020a381c16e81f503720a440888028813f00ec019802b1fe2) (ReplayFast.packedGroup 6 0xcdc8ed4005802e0012011c85f011d001600288c300ad006611e801880430144032401b89de006c0374015851e005200ec3cd07fa14cc2f483ed122e02ec0488759034605cc0394015869200fa007c0890bd201543ac81a50046003c29182b7257d003e00a85e9079a1204299800d26762b1c005801d001e01cc9ad8080801f03d40368b70801706f4035803e8003001402b800100420acc15c800f00160094019828f03d90096000800f001600f4365802105660ae4021804718e207d2010c001001600f400780350d9615cc01081eb03ce079419881f50086011a010c00b001e073c11e8237110d003e102800f00be476a007c7b700030c340058e8d158e002c0508155001e00041478044801f002c04481548003009400580a102aa334c0eb800109e60084007855304c6022a007c3b7001e01040438136800300ac6a780bf014217a400081cd166203cc0de820f04460edc007804100ed0006306800b18e200040178075007100ae01d800b18e2013c01586d5027a0c62015c04f007600b4029800b03aa07440aa828f076e003c0008051069200ac014811b09623c7402485f10025014e005803b076e014c007404f809e00ec1db800f001614ec029c23f00a1013e005802111be081404680788077002c6388001004a114c188803b158e094c2bc85f10b7e17041f1809b0d3900ee005815504360a3c0b7833e805b00040128453001600842de802d0af20c440ff859b02aa086c147833e805b00840ff83b7001e12ac2de800b0af201442cd8cf5023e00b201cc00b00020534374402f80160754000860d007200bc40c4025806a002a00cc759066607d2005c00500ae0c340054013815a02bc02780e2801700040058021002647b40f1918680270094010800b002600648f581e32309006610286a3126a00848f788ed23e6062c3c280cf123232ec0a840138016004c01091e68027002c0008021247a002c1db8013006e00ec00c8024807700840c49281213a1a448c240198042062c49d83b7006e426c35180210426194421492188027004c0128189250200ec117847d003100960058021247d004e00580210026491c877804b050600148e240138016016c010817f21d1002e00080130016019c02986c70d961b34012805900ce014c366800b00c20194020817b0506232c26f8c4b07d60f6422890fa80c301640338ac700420182029c0670016004c2718068804b06240299307219643dc86f90e7004a4392034c2050002432c8f086f323bd014e117845100a5019e038805900d20054000802100ca2b1c94d804509be0a3c2c5807d189602fc03380d680e323b4034c01323b6004c09883b7006e000484780f1243d004e102801323ed00963c283010049004e009805f85b20814842401380be004c1db809e80bf016414483ef003206043868ac7207d010e021932880030004034405b80424912000c205000a015c00080a3158e228c41a40018002017c01080710d8e1b2c0bd88cb22de45c402d816502b901c60518001158e0edc452807080032b1c81080a311460edc0848001006e0e42051d1db00bf028c1d180a5061a017a052c0a50042137c94d81b5189610d4089806281472b1c02f40a18042081403c409f8252003a04ec08926761d64099409b847a221a046c1e91dba3a42043c28306d102160208065014501fe11a823b03e900d6746803480e301c4814407b85620adc0fa4079a25e40848fb91ff0356479a03ac5f107c5018669f91e7204202f48fb400380060182037c00300dd0176001805c80e7000c42140718006040a033c003069d0196001932e80c7000c3b9404d80060cd2024c0030779011e0018cda8087000c073403f80064cc201bc003251900b600180f88057000c07b4029800603f2007c003001d00963d8875e80470e34042401580062f32006d37d0007001402b83370005002604f81048007000c00491f680070274001830d001a1f9404b807a801b00240018079093e477c002830d01190026001849f01ba000c004800500ae479c1e683fd0bd207940f3809d0202005400686d1004a47fc0118072804b00548fc91ff0136008c8fd400d8bd2079c04e8101001900561e683eb0bd2079c0eb809d02020834006c02923f9002604b809c8007037c0048003000a078c4224009800600148db4003861a492400180b3112a0094004800d013a05c40f19285018e4682006c30d002a4cec04e8101005207cc087800900062b1c006802b052e0ae40f081e3026e09fc8068011061e427a006c10f05060032015c09d020202aa006c6c903c61e2a004c09d0202005499d8029001200940068861009a48141069207158e00b41e58c4b164206f4107807500562b1c811809d020200240ea82b904de261c0539086805b0054563809d02024cec0148003061a4cac0168b710142124c00e828f0172108c0dc814f03b61d642a481d506ce1cb2016c015158e408c04e81010012000c1e380eb010e17c424680630936421c038801102ed00a60338134804b00541f583f3189600a4012902280532da40798118804b0054625800d00122c845b481e32019006e00d8064802b2b1c00a88a30552208200ac1a923b9000e8fa8149004a000c32085e903ce0c3400a875303ca0f341fe8ac7013a040402386c9021a00dc0c386fc804b000c32085e903ce))) (q (ReplayFast.packedGroup 4 0x61d98007006e097c00082bd123e076c56380150006001c0008083052e025400440038766001c01b8001057a2b1c1dc8085000600740474003802204da000c3b3000e00dc00d8001061a000c002808f158e17a40eb800b225e078c800911b222a447404c911680170f340038ac70bd2073448f83b3006e0ca406d8d1707fe0c24231807b051e05cc0d18028800b0c3414b802b052e0cb2001c29700062da404a80048007000c1d98007006e097c08082c307160ee4042829700ba09fc0f0808f012e009c3b240038006001c12f810105860d8476d8ac7079a17a409f83ff002606d418440038766001c01b825f02020b0c1b0838f07163b6c1dc8085052e023411081bd037209fc2d7800b011e04fc012801308c60c2409c804d0005002e080813703c20042003c007061a003c00380510019001e5638001000e002c0478199003e008a015c00123fa47dc8fa80d523fd001e0328041057a007c005808f000206c4003401f8016023c00f82bd056e0274013811706e1007e005808f003e0ae404e8011804e024c008809720bd009e00090230022421a00fc0010016023c14b817b119620ec0139023240e44c4282801f018d002e99d825d04fe2da40328021061e0adc005401780b205d400b402382f6012c01140258bee36cc031401780b2) (q (ReplayFast.packedGroup 1 0xa3c0de87ff2665000e002833701521ffc001808f061a2b1c8fb8d3f017a4082002c30d001e0082001c06500824cec00081d504460064104828f1319) (ReplayFast.packedGroup 0 0x2e00c400b805700060194020933b00020754111807f0152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42991 : (runProg 6 (evenMask 217) (s42991,get4 s42991 0) p42991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h101 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s42991 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,(R Z6764 u77 77),(R u1 Z4 1)⟩,⟨(R u21 Z1044 21),Z4212,(R (R (R Z7711 u37 37) u89 89) u101 101),(R u21 Z1044 21)⟩,⟨Z1847,Z5078,Z1847,Z1847⟩,⟨(R u112 Z2482 112),Z5800,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3522,(R Z6982 u89 89),(R Z299 u66 66)⟩,⟨Z1311,Z4611,Z1311,Z1311⟩,⟨(R u48 Z2044 48),Z5260,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6024,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z512,Z3716,Z7156,Z512⟩,⟨(R u21 Z1484 21),Z4905,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2205,Z5480,Z2205,Z2205⟩,⟨Z2999,Z6288,Z2999,Z2999⟩⟩,⟨⟨Z739,Z3875,(R (R (R Z7453 u37 37) u77 77) u101 101),Z739⟩,⟨(R u32 Z1637 32),Z4992,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2349 48),Z5623,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3157,(R (R Z6570 u37 37) u101 101),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z158,Z3385,(R (R (R Z6831 u37 37) u89 89) u101 101),Z158⟩,⟨(R Z1145 u85 85),Z4295,(R (R Z7744 u37 37) u101 101),(R Z1145 u85 85)⟩,⟨Z1868,Z5140,Z1868,Z1868⟩,⟨(R (R Z2650 u50 50) u51 51),Z5838,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z340,Z3561,(R (R Z7012 u37 37) u101 101),Z340⟩,⟨Z1372,Z4695,Z1372,Z1372⟩,⟨Z2084,Z5284,Z2084,Z2084⟩,⟨Z2840,Z6076,Z2840,Z2840⟩⟩,⟨⟨Z550,Z3764,(R Z7321 u89 89),Z550⟩,⟨(R u32 Z1531 32),Z4928,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,Z5529,Z2232,Z2232⟩,⟨Z3038,(R Z6332 u77 77),Z3038,Z3038⟩⟩,⟨⟨Z777,Z3984,(R Z7472 u77 77),Z777⟩,⟨(R u96 Z1654 96),Z5015,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z5671,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3201,(R (R Z6612 u37 37) u101 101),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z194,Z3433,(R (R Z6860 u37 37) u101 101),Z194⟩,⟨Z1194,Z4436,(R (R Z7773 u37 37) u101 101),Z1194⟩,⟨Z1970,Z5185,Z1970,Z1970⟩,⟨(R (R Z2731 u85 85) u101 101),Z5865,(R (R Z2731 u85 85) u101 101),(R (R Z2731 u85 85) u101 101)⟩⟩,⟨⟨Z372,Z3639,(R Z7075 u77 77),Z372⟩,⟨(R Z1408 u89 89),Z4740,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2135,Z5340,Z2135,Z2135⟩,⟨Z2892,(R (R Z6137 u37 37) u101 101),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z605 74),Z3821,(R (R Z7370 u37 37) u101 101),(R u74 Z605 74)⟩,⟨Z1572,Z4944,Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z5558,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,Z6446,Z3075,Z3075⟩⟩,⟨⟨Z941,Z4044,Z7596,Z941⟩,⟨(R Z1735 u50 50),Z5035,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2430 112),Z5715,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3250,Z6658,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z269,Z3465,(R (R Z6924 u37 37) u101 101),Z269⟩,⟨(R u96 Z1229 96),Z4535,Z7829,(R u96 Z1229 96)⟩,⟨Z2020,Z5212,Z2020,Z2020⟩,⟨Z2774,Z5954,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),Z3677,Z7133,(R u65 Z447 65)⟩,⟨(R u96 Z1445 96),Z4777,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2172 74),Z5376,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6244,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z679,Z3856,(R Z7422 u77 77),Z679⟩,⟨(R u96 Z1604 96),Z4971,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2307,Z5583,Z2307,Z2307⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6532 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1014,Z4119,(R Z7692 u89 89),Z1014⟩,⟨(R Z1812 u115 115),Z5059,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2465 48),Z5751,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6712,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3339,(R Z6784 u77 77),(R u65 Z28 65)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4227,(R Z7717 u89 89),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1852,Z5100,Z1852,Z1852⟩,⟨(R u112 Z2487 112),Z5808,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z310,Z3530,(R Z6986 u89 89),Z310⟩,⟨(R (R Z1333 u10 10) u18 18),Z4620,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨(R u48 Z2050 48),Z5264,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2821,Z6030,Z2821,Z2821⟩⟩,⟨⟨Z531,Z3735,Z7162,Z531⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4911,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2214,Z5505,Z2214,Z2214⟩,⟨Z3018,(R Z6310 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z743,Z3879,(R Z7459 u77 77),Z743⟩,⟨(R u32 Z1642 32),Z4996,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z5642,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3166,Z6584,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3392,(R Z6835 u89 89),(R Z164 u3 3)⟩,⟨(R u21 Z1161 21),Z4359,Z7748,(R u21 Z1161 21)⟩,⟨Z1943,Z5144,Z1943,Z1943⟩,⟨Z2672,Z5846,Z2672,Z2672⟩⟩,⟨⟨(R Z348 u67 67),Z3579,Z7018,(R Z348 u67 67)⟩,⟨Z1379,Z4711,Z1379,Z1379⟩,⟨(R (R Z2109 u9 9) u57 57),Z5303,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2862,Z6092,Z2862,Z2862⟩⟩,⟨⟨(R Z560 u67 67),Z3771,Z7328,(R Z560 u67 67)⟩,⟨(R u32 Z1535 32),Z4932,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2237,Z5537,Z2237,Z2237⟩,⟨(R Z3047 u115 115),(R Z6408 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4011,(R Z7484 u77 77),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5019,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z5689,Z2401,Z2401⟩,⟨Z3207,(R (R Z6620 u37 37) u101 101),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3439,Z6864,(R u1 Z205 1)⟩,⟨(R Z1198 u85 85),Z4467,(R (R Z7797 u37 37) u101 101),(R Z1198 u85 85)⟩,⟨(R Z1974 u101 101),Z5192,(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2750,Z5870,Z2750,Z2750⟩⟩,⟨⟨Z380,Z3647,(R (R Z7099 u37 37) u101 101),Z380⟩,⟨(R Z1412 u89 89),Z4758,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2144,Z5353,Z2144,Z2144⟩,⟨(R u113 Z2930 113),Z6148,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z626,Z3828,(R (R Z7374 u37 37) u101 101),Z626⟩,⟨(R u32 Z1576 32),Z4948,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),Z5565,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3081,(R (R (R Z6501 u37 37) u89 89) u101 101),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4055,(R (R Z7605 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1759 u114 114),Z5041,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2434 112),Z5727,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3255,Z6670,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z277,Z3501,(R Z6937 u77 77),Z277⟩,⟨(R u96 Z1238 96),Z4547,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u101 101),Z5227,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2781 u114 114),Z5980,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u74 Z491 74),Z3684,(R (R Z7137 u37 37) u101 101),(R u74 Z491 74)⟩,⟨(R u96 Z1452 96),Z4816,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,Z5381,Z2179,Z2179⟩,⟨Z2978,(R (R Z6264 u37 37) u101 101),Z2978,Z2978⟩⟩,⟨⟨(R Z694 u10 10),Z3860,(R (R Z7437 u77 77) u89 89),(R Z694 u10 10)⟩,⟨(R u96 Z1608 96),Z4975,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2316 u37 37),Z5588,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3138,(R (R Z6539 u37 37) u101 101),Z3138,Z3138⟩⟩,⟨⟨(R u82 Z1018 82),Z4147,(R Z7698 u89 89),(R u82 Z1018 82)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5063,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2469 48),Z5767,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3317,Z6729,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3353,(R Z6789 u77 77),(R u1 Z36 1)⟩,⟨(R u21 Z1104 21),Z4243,(R Z7727 u89 89),(R u21 Z1104 21)⟩,⟨Z1857,Z5114,Z1857,Z1857⟩,⟨(R u113 Z2518 113),Z5814,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3540,Z6994,(R Z322 u3 3)⟩,⟨(R u82 Z1351 82),Z4647,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2065 112),Z5268,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2828,(R Z6044 u77 77),Z2828,Z2828⟩⟩,⟨⟨(R Z537 u3 3),Z3741,(R Z7298 u77 77),(R Z537 u3 3)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4920,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2223,Z5518,Z2223,Z2223⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6318 u37 37) u77 77) u101 101),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z749,Z3883,(R (R (R Z7463 u37 37) u77 77) u101 101),Z749⟩,⟨(R u96 Z1646 96),Z5001,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z5653,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3179,(R (R Z6601 u37 37) u101 101),Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z186,Z3397,Z6846,Z186⟩,⟨Z1167,Z4384,Z7758,Z1167⟩,⟨(R Z1948 u37 37),Z5152,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R Z2676 u114 114) u115 115),Z5851,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z353,Z3615,Z7059,Z353⟩,⟨Z1394,Z4723,Z1394,Z1394⟩,⟨Z2115,Z5309,Z2115,Z2115⟩,⟨Z2867,(R Z6109 u77 77),Z2867,Z2867⟩⟩,⟨⟨Z565,Z3794,(R Z7346 u89 89),Z565⟩,⟨(R u96 Z1549 96),Z4936,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2241,Z5543,Z2241,Z2241⟩,⟨Z3052,(R (R Z6418 u37 37) u101 101),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4019,(R Z7578 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5027,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2405 48),Z5700,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3222,(R (R Z6628 u37 37) u101 101),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3447,Z6891,(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u32 Z1209 32),Z4483,(R (R Z7801 u37 37) u101 101),(R u32 Z1209 32)⟩,⟨Z1996,Z5196,Z1996,Z1996⟩,⟨(R (R Z2757 u50 50) u53 53),Z5883,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z392,Z3654,(R Z7121 u89 89),Z392⟩,⟨(R u32 Z1420 32),Z4763,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u10 10),Z5360,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2946,Z6158,Z2946,Z2946⟩⟩,⟨⟨Z633,Z3832,(R Z7413 u77 77),Z633⟩,⟨(R u32 Z1580 32),Z4952,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),Z5574,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3103,(R Z6505 u89 89),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4068,(R (R Z7609 u37 37) u101 101),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1765,Z5046,Z1765,Z1765⟩,⟨(R u48 Z2456 48),Z5738,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3260,Z6686,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z287,Z3508,(R Z6942 u77 77),Z287⟩,⟨(R u96 Z1245 96),Z4563,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,Z5237,Z2028,Z2028⟩,⟨(R Z2786 u114 114),(R (R Z6000 u37 37) u101 101),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u74 Z498 74),Z3701,Z7143,(R u74 Z498 74)⟩,⟨Z1466,Z4854,Z1466,Z1466⟩,⟨Z2183,Z5403,Z2183,Z2183⟩,⟨Z2985,Z6272,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z715 74),Z3864,(R (R Z7442 u77 77) u89 89),(R u74 Z715 74)⟩,⟨(R u32 Z1629 32),Z4979,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,Z5610,Z2333,Z2333⟩,⟨Z3145,Z6543,Z3145,Z3145⟩⟩,⟨⟨Z1024,Z4171,(R Z7703 u89 89),Z1024⟩,⟨Z1822,Z5067,Z1822,Z1822⟩,⟨(R u112 Z2474 112),Z5780,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3321,Z6738,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3373,(R (R Z6810 u37 37) u101 101),Z152⟩,⟨(R u82 Z1134 82),Z4275,(R (R Z7733 u37 37) u101 101),(R u82 Z1134 82)⟩,⟨Z1863,Z5133,Z1863,Z1863⟩,⟨Z2646,Z5833,Z2646,Z2646⟩⟩,⟨⟨Z329,Z3555,Z7000,Z329⟩,⟨Z1362,Z4671,Z1362,Z1362⟩,⟨(R u112 Z2073 112),Z5272,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2835 u115 115),Z6064,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z542,Z3760,(R Z7303 u77 77),Z542⟩,⟨(R u32 Z1521 32),Z4924,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2228,Z5524,Z2228,Z2228⟩,⟨Z3031,(R Z6322 u77 77),Z3031,Z3031⟩⟩,⟨⟨(R Z772 u77 77),Z3975,(R (R (R Z7467 u37 37) u77 77) u101 101),(R Z772 u77 77)⟩,⟨(R u96 Z1650 96),Z5007,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),Z5662,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3184,(R (R Z6606 u37 37) u101 101),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3427,(R (R Z6856 u37 37) u101 101),(R (R Z190 u66 66) u67 67)⟩,⟨Z1184,Z4407,(R (R Z7769 u37 37) u101 101),Z1184⟩,⟨Z1966,Z5173,Z1966,Z1966⟩,⟨(R Z2680 u114 114),Z5859,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z359,Z3619,Z7066,Z359⟩,⟨Z1404,Z4733,Z1404,Z1404⟩,⟨Z2130,Z5335,Z2130,Z2130⟩,⟨Z2887,(R Z6125 u89 89),Z2887,Z2887⟩⟩,⟨⟨Z590,Z3800,(R (R Z7354 u37 37) u101 101),Z590⟩,⟨(R u96 Z1559 96),Z4940,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z5547,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3060,Z6432,Z3060,Z3060⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4031,(R Z7583 u89 89),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1712,Z5031,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z5706,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3234,Z6648,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z262,Z3455,Z6895,Z262⟩,⟨(R u32 Z1216 32),Z4511,(R (R Z7805 u37 37) u101 101),(R u32 Z1216 32)⟩,⟨(R Z2001 u37 37),Z5201,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2764,Z5934,Z2764,Z2764⟩⟩,⟨⟨Z404,Z3671,(R (R Z7129 u37 37) u101 101),Z404⟩,⟨(R u32 Z1431 32),Z4771,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,Z5368,Z2168,Z2168⟩,⟨Z2965,Z6166,Z2965,Z2965⟩⟩,⟨⟨(R Z640 u9 9),Z3852,(R Z7418 u77 77),(R Z640 u9 9)⟩,⟨(R u96 Z1600 96),Z4967,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),Z5579,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3109,(R Z6516 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z995,Z4084,(R Z7688 u89 89),Z995⟩,⟨(R (R Z1788 u3 3) u51 51),Z5055,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),Z5746,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6698,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3515,(R Z6960 u89 89),(R Z294 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4584,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5253,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2797,Z6014,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3707,(R (R Z7150 u37 37) u101 101),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u21 Z1477 21),Z4875,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2201,Z5414,Z2201,Z2201⟩,⟨(R Z2994 u114 114),Z6280,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z735,Z3870,(R Z7446 u77 77),Z735⟩,⟨(R u32 Z1633 32),Z4985,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z5616,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3153,Z6564,Z3153,Z3153⟩⟩,⟨⟨(R u82 Z1029 82),Z4188,(R (R (R Z7707 u37 37) u89 89) u101 101),(R u82 Z1029 82)⟩,⟨Z1843,Z5071,Z1843,Z1843⟩,⟨(R u112 Z2478 112),Z5786,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3325,Z6742,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3333,(R Z6768 u89 89),(R u1 Z7 1)⟩,⟨(R u21 Z1056 21),Z4215,(R Z7712 u89 89),(R u21 Z1056 21)⟩,⟨Z1848,Z5083,Z1848,Z1848⟩,⟨(R u112 Z2483 112),Z5801,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z300,Z3524,(R Z6983 u89 89),Z300⟩,⟨Z1314,Z4615,Z1314,Z1314⟩,⟨(R u48 Z2045 48),Z5261,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2815,Z6026,Z2815,Z2815⟩⟩,⟨⟨Z518,Z3719,Z7157,Z518⟩,⟨Z1485,Z4906,Z1485,Z1485⟩,⟨Z2208,Z5484,Z2208,Z2208⟩,⟨Z3005,Z6290,Z3005,Z3005⟩⟩,⟨⟨Z740,Z3876,(R Z7454 u77 77),Z740⟩,⟨(R u32 Z1638 32),Z4993,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),Z5624,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3158,(R (R Z6572 u37 37) u101 101),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z159,Z3386,(R Z6832 u89 89),Z159⟩,⟨Z1148,Z4299,(R (R Z7745 u37 37) u101 101),Z1148⟩,⟨Z1869,Z5141,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),Z5841,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z341,Z3564,(R (R Z7014 u37 37) u101 101),Z341⟩,⟨Z1374,Z4699,Z1374,Z1374⟩,⟨(R Z2105 u9 9),Z5287,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2841,Z6080,Z2841,Z2841⟩⟩,⟨⟨Z554,Z3765,Z7322,Z554⟩,⟨(R u32 Z1532 32),Z4929,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2233,Z5530,Z2233,Z2233⟩,⟨Z3041,(R Z6340 u77 77),Z3041,Z3041⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3987,(R Z7473 u77 77),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5016,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z5678,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3202,(R (R Z6614 u37 37) u101 101),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3434,(R (R Z6861 u37 37) u101 101),(R u1 Z195 1)⟩,⟨(R Z1195 u85 85),Z4455,(R (R Z7774 u37 37) u101 101),(R Z1195 u85 85)⟩,⟨(R Z1971 u101 101),Z5186,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2734,Z5866,Z2734,Z2734⟩⟩,⟨⟨Z377,Z3641,(R Z7078 u77 77),Z377⟩,⟨(R Z1409 u89 89),Z4751,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2136,Z5342,Z2136,Z2136⟩,⟨(R u113 Z2921 113),(R (R Z6138 u37 37) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z616,Z3823,(R (R Z7371 u37 37) u101 101),Z616⟩,⟨(R u32 Z1573 32),Z4945,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z5562,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3077,Z6448,Z3077,Z3077⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4047,(R (R Z7597 u37 37) u101 101),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1736 u50 50),Z5036,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2431 112),Z5716,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3252,Z6660,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z270,Z3467,(R Z6933 u77 77),Z270⟩,⟨(R u96 Z1232 96),Z4536,Z7851,(R u96 Z1232 96)⟩,⟨Z2021,Z5217,Z2021,Z2021⟩,⟨Z2775,Z5956,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z486 74),Z3680,Z7134,(R u74 Z486 74)⟩,⟨(R u96 Z1446 96),Z4779,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z5377,Z2176,Z2176⟩,⟨Z2973,(R Z6250 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z680,Z3857,(R (R Z7434 u77 77) u89 89),Z680⟩,⟨(R u96 Z1605 96),Z4972,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2308,Z5584,Z2308,Z2308⟩,⟨(R (R Z3131 u53 53) u57 57),Z6536,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z1015 u18 18),Z4123,(R Z7695 u89 89),(R Z1015 u18 18)⟩,⟨(R Z1813 u67 67),Z5060,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2466 48),Z5752,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6713,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3341,(R (R (R Z6785 u37 37) u77 77) u101 101),(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4235,(R Z7719 u89 89),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1853,Z5101,Z1853,Z1853⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5809,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z315,Z3531,(R Z6990 u89 89),Z315⟩,⟨(R u82 (R u74 Z1347 74) 82),Z4635,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u112 Z2058 112),Z5265,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2822,Z6040,Z2822,Z2822⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3737,Z7168,(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z4913,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2217,Z5507,Z2217,Z2217⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6312 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z744,Z3880,(R Z7460 u77 77),Z744⟩,⟨(R u96 Z1643 96),Z4997,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z5646,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3167,Z6586,Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3393,(R Z6837 u89 89),(R Z165 u3 3)⟩,⟨(R u21 Z1162 21),Z4363,Z7751,(R u21 Z1162 21)⟩,⟨Z1944,Z5145,Z1944,Z1944⟩,⟨Z2673,Z5848,Z2673,Z2673⟩⟩,⟨⟨(R Z349 u67 67),Z3589,Z7021,(R Z349 u67 67)⟩,⟨Z1380,Z4715,Z1380,Z1380⟩,⟨Z2110,Z5304,Z2110,Z2110⟩,⟨Z2864,Z6105,Z2864,Z2864⟩⟩,⟨⟨(R Z562 u67 67),Z3773,Z7330,(R Z562 u67 67)⟩,⟨(R u96 Z1546 96),Z4933,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2238,Z5538,Z2238,Z2238⟩,⟨(R Z3049 u115 115),Z6412,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4012,(R Z7485 u77 77),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1659,Z5020,Z1659,Z1659⟩,⟨(R u48 Z2402 48),Z5692,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3208,(R (R Z6622 u37 37) u101 101),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3443,Z6865,(R u21 (R u1 Z206 1) 21)⟩,⟨Z1199,Z4468,(R (R Z7798 u37 37) u101 101),Z1199⟩,⟨(R Z1975 u101 101),Z5193,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2754,Z5871,Z2754,Z2754⟩⟩,⟨⟨Z385,Z3649,(R Z7118 u89 89),Z385⟩,⟨Z1413,Z4760,Z1413,Z1413⟩,⟨Z2157,Z5355,Z2157,Z2157⟩,⟨(R u113 Z2933 113),Z6150,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z627,Z3829,(R (R Z7375 u37 37) u101 101),Z627⟩,⟨(R u32 Z1577 32),Z4949,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),Z5569,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3099,(R (R (R Z6502 u37 37) u89 89) u101 101),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4056,(R (R Z7606 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5042,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2435 112),Z5728,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3256,Z6672,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z281,Z3503,(R (R (R Z6938 u37 37) u77 77) u101 101),Z281⟩,⟨(R u96 Z1241 96),Z4551,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2025 u101 101),Z5230,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2782 u114 114),Z5992,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u74 Z492 74),Z3686,Z7138,(R u74 Z492 74)⟩,⟨(R u96 Z1456 96),Z4818,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2180 74),Z5389,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2979,Z6265,Z2979,Z2979⟩⟩,⟨⟨Z695,Z3861,(R (R Z7438 u77 77) u89 89),Z695⟩,⟨Z1624,Z4976,Z1624,Z1624⟩,⟨(R Z2317 u37 37),Z5589,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3139,(R (R Z6540 u37 37) u101 101),Z3139,Z3139⟩⟩,⟨⟨(R u82 Z1019 82),Z4148,(R Z7699 u89 89),(R u82 Z1019 82)⟩,⟨Z1818,Z5064,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z5771,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3318,Z6730,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3355,(R Z6790 u77 77),(R u1 Z39 1)⟩,⟨(R u21 Z1105 21),Z4247,(R Z7728 u89 89),(R u21 Z1105 21)⟩,⟨Z1858,Z5116,Z1858,Z1858⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z5815,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨(R Z323 u3 3),Z3542,Z6995,(R Z323 u3 3)⟩,⟨(R u74 Z1352 74),Z4659,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2067 112),Z5269,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2829,Z6050,Z2829,Z2829⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3756,(R (R (R Z7299 u37 37) u77 77) u101 101),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4921,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2224,Z5519,Z2224,Z2224⟩,⟨Z3026,(R (R (R Z6319 u37 37) u77 77) u101 101),Z3026,Z3026⟩⟩,⟨⟨Z768,Z3884,(R (R (R Z7464 u37 37) u77 77) u101 101),Z768⟩,⟨(R u96 Z1647 96),Z5002,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z5658,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3180,(R (R Z6602 u37 37) u101 101),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z187,Z3399,Z6847,Z187⟩,⟨Z1173,Z4388,Z7761,Z1173⟩,⟨Z1950,Z5160,Z1950,Z1950⟩,⟨(R (R Z2677 u114 114) u115 115),Z5852,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z354,Z3616,(R (R Z7060 u37 37) u101 101),Z354⟩,⟨Z1395,Z4727,Z1395,Z1395⟩,⟨Z2121,Z5312,Z2121,Z2121⟩,⟨Z2869,(R Z6110 u77 77),Z2869,Z2869⟩⟩,⟨⟨Z574,Z3795,(R Z7349 u89 89),Z574⟩,⟨(R u96 Z1556 96),Z4937,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,Z5544,Z2242,Z2242⟩,⟨Z3054,(R (R Z6420 u37 37) u101 101),Z3054,Z3054⟩⟩,⟨⟨(R u82 Z920 82),Z4023,(R Z7579 u89 89),(R u82 Z920 82)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5028,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),Z5701,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3223,Z6632,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z247,Z3451,Z6892,Z247⟩,⟨(R u32 Z1210 32),Z4492,(R (R Z7802 u37 37) u101 101),(R u32 Z1210 32)⟩,⟨Z1997,Z5197,Z1997,Z1997⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z5895 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z400,Z3656,(R Z7122 u89 89),Z400⟩,⟨(R u32 Z1425 32),Z4767,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,Z5362,Z2164,Z2164⟩,⟨Z2958,Z6160,Z2958,Z2958⟩⟩,⟨⟨Z634,Z3842,(R Z7414 u77 77),Z634⟩,⟨(R u32 Z1581 32),Z4956,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),Z5576,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3104,(R Z6508 u89 89),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4072,(R (R Z7610 u37 37) u101 101),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1770,Z5049,Z1770,Z1770⟩,⟨(R u48 Z2457 48),Z5743,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3261,Z6688,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z288,Z3510,(R Z6943 u77 77),Z288⟩,⟨(R u96 Z1247 96),Z4575,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2029 u101 101),Z5242,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2787,Z6004,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z501 74),Z3703,(R (R Z7145 u37 37) u101 101),(R u74 Z501 74)⟩,⟨Z1472,Z4860,Z1472,Z1472⟩,⟨Z2189,Z5405,Z2189,Z2189⟩,⟨Z2988,Z6274,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z716 74),Z3866,(R (R Z7443 u77 77) u89 89),(R u74 Z716 74)⟩,⟨(R u32 Z1630 32),Z4981,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2342 u101 101),Z5611,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3150,Z6548,Z3150,Z3150⟩⟩,⟨⟨Z1025,Z4172,(R Z7704 u89 89),Z1025⟩,⟨Z1828,Z5068,Z1828,Z1828⟩,⟨(R u112 Z2475 112),Z5781,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3322,Z6739,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3375,Z6816,Z153⟩,⟨(R u82 Z1138 82),Z4276,(R (R Z7741 u37 37) u101 101),(R u82 Z1138 82)⟩,⟨Z1865,Z5137,Z1865,Z1865⟩,⟨Z2647,Z5834,Z2647,Z2647⟩⟩,⟨⟨Z330,Z3557,(R (R Z7001 u37 37) u101 101),Z330⟩,⟨Z1363,Z4688,Z1363,Z1363⟩,⟨(R u112 Z2074 112),Z5274,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2836 u115 115),(R (R Z6070 u37 37) u101 101),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z544,Z3761,(R Z7304 u77 77),Z544⟩,⟨(R u32 Z1522 32),Z4925,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,Z5525,Z2229,Z2229⟩,⟨Z3032,(R Z6323 u77 77),Z3032,Z3032⟩⟩,⟨⟨(R Z773 u77 77),Z3976,(R Z7468 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1651 96),Z5012,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),Z5665,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3189,(R (R Z6608 u37 37) u101 101),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3428,(R (R Z6857 u37 37) u101 101),(R (R Z191 u66 66) u67 67)⟩,⟨Z1191,Z4411,(R (R Z7770 u37 37) u101 101),Z1191⟩,⟨Z1967,Z5178,Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z5862,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3620,(R (R Z7071 u77 77) u89 89),Z360⟩,⟨Z1405,Z4734,Z1405,Z1405⟩,⟨Z2131,Z5337,Z2131,Z2131⟩,⟨Z2888,(R Z6126 u89 89),Z2888,Z2888⟩⟩,⟨⟨(R Z591 u10 10),Z3810,(R (R Z7362 u37 37) u101 101),(R Z591 u10 10)⟩,⟨(R u96 Z1560 96),Z4941,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z5548,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3066,Z6436,Z3066,Z3066⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4035,(R (R Z7589 u37 37) u101 101),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1723,Z5032,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z5707,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3235,Z6650,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z263,Z3456,Z6899,Z263⟩,⟨(R u32 Z1218 32),Z4512,(R (R Z7807 u37 37) u101 101),(R u32 Z1218 32)⟩,⟨Z2002,Z5203,Z2002,Z2002⟩,⟨Z2768,Z5942,Z2768,Z2768⟩⟩,⟨⟨Z405,Z3672,Z7130,Z405⟩,⟨(R u32 Z1432 32),Z4773,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2169 74),Z5371,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6168,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z3853,(R Z7419 u77 77),(R Z643 u9 9)⟩,⟨(R u96 Z1601 96),Z4968,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,Z5580,Z2295,Z2295⟩,⟨Z3115,(R Z6520 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z997,Z4088,(R (R (R Z7689 u37 37) u89 89) u101 101),Z997⟩,⟨(R (R Z1789 u3 3) u51 51),Z5056,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2462 48),Z5748,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6706,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3517,Z6961,(R Z295 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4587,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5257,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2807,Z6018,Z2807,Z2807⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3708,(R (R Z7151 u37 37) u101 101),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u21 Z1480 21),Z4900,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2202,Z5417,Z2202,Z2202⟩,⟨(R Z2996 u114 114),Z6282,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z736,Z3872,(R Z7449 u77 77),Z736⟩,⟨(R u32 Z1634 32),Z4986,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R (R Z2346 u77 77) u101 101),Z5618,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3154,Z6566,Z3154,Z3154⟩⟩,⟨⟨(R u82 Z1030 82),Z4199,(R (R (R Z7708 u37 37) u89 89) u101 101),(R u82 Z1030 82)⟩,⟨Z1844,Z5072,Z1844,Z1844⟩,⟨(R u112 Z2479 112),Z5787,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3326,Z6744,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3335,(R (R Z6771 u37 37) u101 101),(R u1 Z14 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4220,(R Z7715 u89 89),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1850,Z5091,Z1850,Z1850⟩,⟨(R u112 Z2484 112),Z5805,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z308,Z3525,(R (R (R Z6984 u37 37) u89 89) u101 101),Z308⟩,⟨(R (R Z1328 u10 10) u18 18),Z4616,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u48 Z2047 48),Z5262,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2816,Z6028,Z2816,Z2816⟩⟩,⟨⟨Z519,Z3724,Z7159,Z519⟩,⟨(R u21 Z1486 21),Z4907,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2209,Z5487,Z2209,Z2209⟩,⟨Z3006,Z6292,Z3006,Z3006⟩⟩,⟨⟨Z741,Z3877,(R Z7455 u77 77),Z741⟩,⟨(R u32 Z1639 32),Z4994,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2351 48),Z5637,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3163,Z6580,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z160,Z3388,(R Z6833 u89 89),Z160⟩,⟨(R u21 Z1149 21),Z4303,(R (R Z7746 u37 37) u101 101),(R u21 Z1149 21)⟩,⟨Z1870,Z5142,Z1870,Z1870⟩,⟨(R (R Z2652 u50 50) u51 51),Z5842,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z342,Z3566,Z7016,Z342⟩,⟨Z1375,Z4703,Z1375,Z1375⟩,⟨(R (R Z2107 u9 9) u57 57),Z5293,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2843,Z6084,Z2843,Z2843⟩⟩,⟨⟨Z557,Z3767,Z7323,Z557⟩,⟨(R u32 Z1533 32),Z4930,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2235,Z5531,Z2235,Z2235⟩,⟨Z3044,(R Z6344 u77 77),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4003,(R Z7478 u77 77),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5017,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z5679,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3205,(R (R Z6616 u37 37) u101 101),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3436,(R (R Z6862 u37 37) u101 101),(R u1 Z199 1)⟩,⟨(R Z1196 u85 85),Z4463,(R (R Z7775 u37 37) u101 101),(R Z1196 u85 85)⟩,⟨(R Z1972 u101 101),Z5189,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2748,Z5867,Z2748,Z2748⟩⟩,⟨⟨Z378,Z3642,(R Z7079 u77 77),Z378⟩,⟨(R Z1410 u89 89),Z4754,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2138,Z5344,Z2138,Z2138⟩,⟨(R u113 Z2924 113),(R (R Z6140 u37 37) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z621,Z3826,(R (R Z7372 u37 37) u101 101),Z621⟩,⟨(R u32 Z1574 32),Z4946,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z5563,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3078,(R Z6496 u89 89),Z3078,Z3078⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4048,Z7601,(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1737 u50 50),Z5037,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2432 112),Z5720,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3253,Z6664,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z275,Z3498,(R (R Z6935 u77 77) u89 89),Z275⟩,⟨(R u96 Z1235 96),Z4539,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2022,Z5224,Z2022,Z2022⟩,⟨Z2776,Z5960,Z2776,Z2776⟩⟩,⟨⟨(R u74 Z488 74),Z3682,Z7135,(R u74 Z488 74)⟩,⟨(R u96 Z1450 96),Z4782,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2177 74),Z5379,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2975,(R Z6252 u89 89),Z2975,Z2975⟩⟩,⟨⟨(R Z692 u10 10),Z3858,(R (R Z7435 u77 77) u89 89),(R Z692 u10 10)⟩,⟨(R u96 Z1606 96),Z4973,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2311,Z5585,Z2311,Z2311⟩,⟨Z3132,(R (R Z6537 u37 37) u101 101),Z3132,Z3132⟩⟩,⟨⟨(R u82 Z1016 82),Z4124,(R Z7696 u89 89),(R u82 Z1016 82)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5061,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2467 48),Z5760,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6718,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R Z6786 u77 77),(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4236,(R Z7723 u89 89),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1854,Z5104,Z1854,Z1854⟩,⟨(R u113 Z2515 113),Z5810,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z3533,(R Z6991 u89 89),Z320⟩,⟨(R u82 Z1348 82),Z4639,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2061 112),Z5266,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,(R Z6042 u77 77),Z2823,Z2823⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3738,(R Z7294 u77 77),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1515 u77 77) u89 89),Z4915,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2218,Z5508,Z2218,Z2218⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6313 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z3881,(R (R (R Z7461 u37 37) u77 77) u101 101),Z747⟩,⟨(R u96 Z1644 96),Z4999,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z5649,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3175,Z6592,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z184,Z3394,(R (R Z6840 u37 37) u101 101),Z184⟩,⟨(R u21 Z1163 21),Z4375,Z7752,(R u21 Z1163 21)⟩,⟨(R Z1945 u37 37),Z5146,(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨Z2674,Z5849,Z2674,Z2674⟩⟩,⟨⟨(R Z351 u67 67),Z3613,(R Z7057 u89 89),(R Z351 u67 67)⟩,⟨Z1383,Z4719,Z1383,Z1383⟩,⟨Z2112,Z5305,Z2112,Z2112⟩,⟨Z2865,Z6106,Z2865,Z2865⟩⟩,⟨⟨(R Z563 u67 67),Z3774,(R Z7343 u89 89),(R Z563 u67 67)⟩,⟨(R u96 Z1547 96),Z4934,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,Z5540,Z2239,Z2239⟩,⟨(R Z3050 u115 115),Z6413,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4015,(R Z7487 u77 77),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5021,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2403 48),Z5697,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3210,(R (R Z6624 u37 37) u101 101),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3445,Z6868,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1203 32),Z4471,(R (R Z7799 u37 37) u101 101),(R u32 Z1203 32)⟩,⟨Z1976,Z5194,Z1976,Z1976⟩,⟨(R (R Z2755 u50 50) u53 53),Z5872,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z386,Z3651,(R Z7119 u89 89),Z386⟩,⟨(R u32 Z1414 32),Z4761,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u10 10),Z5356,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u113 Z2936 113),Z6152,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z628,Z3830,(R (R Z7376 u37 37) u101 101),Z628⟩,⟨(R u32 Z1578 32),Z4950,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),Z5570,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3100,(R (R (R Z6503 u37 37) u89 89) u101 101),Z3100,Z3100⟩⟩,⟨⟨Z967,Z4060,(R (R Z7607 u37 37) u101 101),Z967⟩,⟨(R (R Z1762 u66 66) u114 114),Z5044,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2436 112),Z5731,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3257,Z6680,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z282,Z3505,(R Z6939 u77 77),Z282⟩,⟨(R u96 Z1242 96),Z4556,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2026 u101 101),Z5231,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2783 u114 114),Z5996,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u74 Z495 74),Z3688,Z7139,(R u74 Z495 74)⟩,⟨(R u96 Z1457 96),Z4822,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2181 74),Z5394,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2982,Z6268,Z2982,Z2982⟩⟩,⟨⟨(R Z697 u10 10),Z3862,(R (R Z7439 u77 77) u89 89),(R Z697 u10 10)⟩,⟨(R u32 Z1627 32),Z4977,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2319 u37 37),Z5597,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3141,Z6541,Z3141,Z3141⟩⟩,⟨⟨Z1021,Z4152,(R Z7700 u89 89),Z1021⟩,⟨Z1819,Z5065,Z1819,Z1819⟩,⟨(R u112 Z2472 112),Z5776,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3319,Z6732,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3357,(R Z6792 u77 77),(R u1 Z42 1)⟩,⟨(R Z1121 u18 18),Z4251,(R Z7729 u89 89),(R Z1121 u18 18)⟩,⟨Z1859,Z5122,Z1859,Z1859⟩,⟨Z2628,Z5816,Z2628,Z2628⟩⟩,⟨⟨(R Z326 u3 3),Z3543,Z6998,(R Z326 u3 3)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4663,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u112 Z2070 112),Z5270,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2833,(R Z6058 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z539,Z3758,(R Z7300 u77 77),Z539⟩,⟨Z1519,Z4922,Z1519,Z1519⟩,⟨Z2226,Z5520,Z2226,Z2226⟩,⟨Z3028,(R (R (R Z6320 u37 37) u77 77) u101 101),Z3028,Z3028⟩⟩,⟨⟨Z770,Z3885,(R (R (R Z7465 u37 37) u77 77) u101 101),Z770⟩,⟨(R u96 Z1648 96),Z5004,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),Z5660,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3181,(R (R Z6603 u37 37) u101 101),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3424,(R (R Z6848 u37 37) u101 101),(R (R Z188 u66 66) u67 67)⟩,⟨Z1180,Z4392,Z7762,Z1180⟩,⟨Z1962,Z5164,Z1962,Z1962⟩,⟨(R (R Z2678 u114 114) u115 115),Z5855,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z356,Z3617,Z7061,Z356⟩,⟨Z1396,Z4731,Z1396,Z1396⟩,⟨Z2122,Z5327,Z2122,Z2122⟩,⟨Z2878,Z6118,Z2878,Z2878⟩⟩,⟨⟨(R Z586 u10 10),Z3797,(R Z7351 u89 89),(R Z586 u10 10)⟩,⟨(R u96 Z1557 96),Z4938,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z5545,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3055,Z6424,Z3055,Z3055⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4027,(R (R (R Z7580 u37 37) u89 89) u101 101),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5029,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z5703,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3228,Z6636,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z259,Z3452,(R (R Z6893 u37 37) u101 101),Z259⟩,⟨(R u32 Z1212 32),Z4499,(R (R Z7803 u37 37) u101 101),(R u32 Z1212 32)⟩,⟨(R Z1998 u37 37),Z5198,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2762,(R (R Z5922 u37 37) u101 101),Z2762,Z2762⟩⟩,⟨⟨Z401,Z3658,(R Z7126 u89 89),Z401⟩,⟨(R u32 Z1426 32),Z4769,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2166 74),Z5363,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2959,Z6162,Z2959,Z2959⟩⟩,⟨⟨Z638,Z3847,(R (R (R Z7415 u37 37) u77 77) u101 101),Z638⟩,⟨(R u32 Z1582 32),Z4958,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z5577,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,(R Z6510 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4076,(R (R Z7611 u37 37) u101 101),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1786 u51 51),Z5050,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2458 48),Z5744,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3262,Z6692,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z289,Z3512,(R Z6944 u77 77),Z289⟩,⟨Z1255,Z4579,Z1255,Z1255⟩,⟨Z2030,Z5247,Z2030,Z2030⟩,⟨Z2795,Z6008,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z504 74),Z3704,(R (R Z7146 u37 37) u101 101),(R u74 Z504 74)⟩,⟨(R u21 Z1474 21),Z4861,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2193,Z5410,Z2193,Z2193⟩,⟨Z2991,Z6276,Z2991,Z2991⟩⟩,⟨⟨(R Z721 u77 77),Z3868,(R Z7444 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1631 32),Z4982,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z5612,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3151,Z6552,Z3151,Z3151⟩⟩,⟨⟨(R u82 Z1027 82),Z4175,(R (R (R Z7705 u37 37) u89 89) u101 101),(R u82 Z1027 82)⟩,⟨Z1834,Z5069,Z1834,Z1834⟩,⟨(R u112 Z2476 112),Z5782,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3323,(R (R Z6740 u37 37) u101 101),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3378,(R Z6829 u89 89),Z154⟩,⟨(R u82 Z1139 82),Z4279,(R (R Z7742 u37 37) u101 101),(R u82 Z1139 82)⟩,⟨Z1866,Z5138,Z1866,Z1866⟩,⟨Z2648,Z5836,Z2648,Z2648⟩⟩,⟨⟨Z334,Z3559,Z7003,Z334⟩,⟨Z1370,Z4691,Z1370,Z1370⟩,⟨(R u112 Z2076 112),Z5275,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2838 u115 115),(R (R Z6072 u37 37) u101 101),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z545,Z3762,(R Z7305 u77 77),Z545⟩,⟨(R u32 Z1523 32),Z4926,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,Z5526,Z2230,Z2230⟩,⟨Z3035,(R Z6324 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R Z774 u77 77),Z3980,(R Z7470 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1652 96),Z5013,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),Z5666,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3190,(R (R Z6609 u37 37) u101 101),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3430,(R (R Z6858 u37 37) u101 101),(R Z192 u67 67)⟩,⟨Z1192,Z4415,(R (R Z7771 u37 37) u101 101),Z1192⟩,⟨Z1968,Z5183,Z1968,Z1968⟩,⟨(R u113 Z2712 113),Z5863,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z365,Z3632,(R Z7073 u77 77),Z365⟩,⟨Z1406,Z4736,Z1406,Z1406⟩,⟨Z2133,Z5338,Z2133,Z2133⟩,⟨Z2890,Z6132,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z593 74),Z3813,Z7367,(R u74 Z593 74)⟩,⟨(R u96 Z1561 96),Z4942,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),Z5549,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3067,Z6440,Z3067,Z3067⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4039,Z7590,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1727,Z5033,Z1727,Z1727⟩,⟨(R u112 Z2428 112),Z5711,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3236,Z6652,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z264,Z3460,Z6900,Z264⟩,⟨(R u32 Z1219 32),Z4520,(R (R Z7814 u37 37) u101 101),(R u32 Z1219 32)⟩,⟨Z2009,Z5205,Z2009,Z2009⟩,⟨Z2769,Z5943,Z2769,Z2769⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3674,Z7131,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1440 96),Z4774,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,Z5372,Z2170,Z2170⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6236 u77 77),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z644 u9 9),Z3854,(R Z7420 u77 77),(R Z644 u9 9)⟩,⟨(R u96 Z1602 96),Z4969,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2302,Z5581,Z2302,Z2302⟩,⟨Z3121,(R Z6524 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z999,Z4100,(R Z7690 u89 89),Z999⟩,⟨(R (R Z1791 u3 3) u51 51),Z5057,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2463 48),Z5749,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6708,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3519,Z6966,(R Z296 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4604,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5258,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6020,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3710,Z7152,(R u74 (R Z510 u66 66) 74)⟩,⟨Z1482,Z4903,Z1482,Z1482⟩,⟨Z2203,Z5453,Z2203,Z2203⟩,⟨(R Z2997 u114 114),Z6284,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z737,Z3873,(R Z7451 u77 77),Z737⟩,⟨(R u32 Z1635 32),Z4990,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R (R Z2347 u77 77) u101 101),Z5619,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3155,Z6568,Z3155,Z3155⟩⟩,⟨⟨(R u82 Z1031 82),Z4207,(R (R (R Z7709 u37 37) u89 89) u101 101),(R u82 Z1031 82)⟩,⟨Z1845,Z5074,Z1845,Z1845⟩,⟨(R u112 Z2480 112),Z5788,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3327,Z6746,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3337,(R (R Z6782 u77 77) u89 89),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4223,(R Z7716 u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1851,Z5097,Z1851,Z1851⟩,⟨(R u112 Z2485 112),Z5807,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z309,Z3528,(R Z6985 u89 89),Z309⟩,⟨(R Z1330 u10 10),Z4619,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2048 48),Z5263,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2817,Z6029,Z2817,Z2817⟩⟩,⟨⟨Z522,Z3733,Z7161,Z522⟩,⟨Z1489,Z4910,Z1489,Z1489⟩,⟨Z2212,Z5501,Z2212,Z2212⟩,⟨Z3009,(R (R Z6308 u77 77) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z742,Z3878,(R Z7456 u77 77),Z742⟩,⟨(R u32 Z1640 32),Z4995,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),Z5638,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3165,Z6582,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z161,Z3390,(R Z6834 u89 89),Z161⟩,⟨(R u21 Z1160 21),Z4307,(R (R Z7747 u37 37) u101 101),(R u21 Z1160 21)⟩,⟨Z1924,Z5143,Z1924,Z1924⟩,⟨Z2671,Z5845,Z2671,Z2671⟩⟩,⟨⟨(R Z347 u67 67),Z3572,Z7017,(R Z347 u67 67)⟩,⟨Z1376,Z4707,Z1376,Z1376⟩,⟨(R (R Z2108 u9 9) u57 57),Z5298,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2852,Z6090,Z2852,Z2852⟩⟩,⟨⟨(R Z559 u67 67),Z3769,(R (R Z7324 u37 37) u101 101),(R Z559 u67 67)⟩,⟨(R u32 Z1534 32),Z4931,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,Z5534,Z2236,Z2236⟩,⟨(R Z3046 u115 115),(R Z6348 u77 77),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4008,(R Z7482 u77 77),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5018,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),Z5686,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3206,(R (R Z6617 u37 37) u101 101),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3437,Z6863,(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1197 u85 85),Z4464,Z7793,(R Z1197 u85 85)⟩,⟨(R Z1973 u101 101),Z5191,(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2749,Z5868,Z2749,Z2749⟩⟩,⟨⟨Z379,Z3644,(R Z7081 u77 77),Z379⟩,⟨Z1411,Z4757,Z1411,Z1411⟩,⟨Z2141,Z5346,Z2141,Z2141⟩,⟨(R u113 Z2927 113),Z6144,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z622,Z3827,(R (R Z7373 u37 37) u101 101),Z622⟩,⟨(R u32 Z1575 32),Z4947,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),Z5564,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3080,(R Z6497 u89 89),Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4052,Z7602,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5040,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z5724,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3254,Z6668,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z276,Z3500,(R Z6936 u77 77),Z276⟩,⟨(R u96 Z1236 96),Z4543,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2023,Z5225,Z2023,Z2023⟩,⟨Z2780,Z5966,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z489 74),Z3683,Z7136,(R u74 Z489 74)⟩,⟨(R u96 Z1451 96),Z4812,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2178 74),Z5380,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2976,(R (R Z6262 u37 37) u101 101),Z2976,Z2976⟩⟩,⟨⟨(R Z693 u10 10),Z3859,(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),(R Z693 u10 10)⟩,⟨(R u96 Z1607 96),Z4974,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2314,Z5586,Z2314,Z2314⟩,⟨Z3133,(R (R Z6538 u37 37) u101 101),Z3133,Z3133⟩⟩,⟨⟨(R u82 Z1017 82),Z4140,(R (R (R Z7697 u37 37) u89 89) u101 101),(R u82 Z1017 82)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5062,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2468 48),Z5764,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6723 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3352,(R Z6788 u77 77),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1095,Z4239,(R Z7726 u89 89),Z1095⟩,⟨Z1856,Z5110,Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z5813,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3536,(R (R Z6993 u37 37) u101 101),(R Z321 u3 3)⟩,⟨(R u82 (R u74 Z1350 74) 82),Z4643,(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u112 Z2064 112),Z5267,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2827,(R Z6043 u77 77),Z2827,Z2827⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3739,(R (R Z7296 u77 77) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1516 u77 77) u85 85),Z4916,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2219,Z5514,Z2219,Z2219⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6317 u37 37) u77 77) u101 101),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z748,Z3882,(R (R (R Z7462 u37 37) u77 77) u101 101),Z748⟩,⟨(R u96 Z1645 96),Z5000,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z5652,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3176,Z6596,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z185,Z3395,Z6841,Z185⟩,⟨(R u21 Z1164 21),Z4379,Z7757,(R u21 Z1164 21)⟩,⟨(R Z1946 u37 37),Z5147,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2675 u114 114) u115 115),Z5850,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z3614,Z7058,(R Z352 u67 67)⟩,⟨Z1385,Z4720,Z1385,Z1385⟩,⟨Z2113,Z5306,Z2113,Z2113⟩,⟨Z2866,Z6108,Z2866,Z2866⟩⟩,⟨⟨(R Z564 u67 67),Z3793,(R (R (R Z7345 u37 37) u89 89) u101 101),(R Z564 u67 67)⟩,⟨(R u96 Z1548 96),Z4935,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,Z5541,Z2240,Z2240⟩,⟨(R Z3051 u115 115),(R (R Z6417 u37 37) u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4016,(R Z7488 u77 77),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2404 48),Z5698,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3211,(R (R Z6625 u37 37) u101 101),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3446,Z6885,(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),Z4480,(R (R Z7800 u37 37) u101 101),(R u32 Z1206 32)⟩,⟨Z1977,Z5195,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),Z5879,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z391,Z3653,(R (R (R Z7120 u37 37) u89 89) u101 101),Z391⟩,⟨(R u32 Z1419 32),Z4762,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u10 10),Z5358,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2942 u89 89),Z6156,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z632,Z3831,Z7393,Z632⟩,⟨(R u32 Z1579 32),Z4951,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),Z5571,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3101,(R (R (R Z6504 u37 37) u89 89) u101 101),Z3101,Z3101⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4064,(R (R Z7608 u37 37) u101 101),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5045,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2437 112),Z5733,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3258,Z6684,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z283,Z3506,(R Z6940 u77 77),Z283⟩,⟨(R u96 Z1244 96),Z4560,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2027 u101 101),Z5236,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2785 u114 114),(R (R Z5998 u37 37) u101 101),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u74 Z497 74),Z3699,Z7141,(R u74 Z497 74)⟩,⟨(R u96 Z1458 96),Z4848,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2182 74),Z5397,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2984,Z6270,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z714 74),Z3863,(R (R Z7440 u77 77) u89 89),(R u74 Z714 74)⟩,⟨(R u32 Z1628 32),Z4978,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2327,Z5603,Z2327,Z2327⟩,⟨Z3143,Z6542,Z3143,Z3143⟩⟩,⟨⟨Z1023,Z4168,(R Z7702 u89 89),Z1023⟩,⟨Z1821,Z5066,Z1821,Z1821⟩,⟨(R u112 Z2473 112),Z5778,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3320,(R Z6737 u89 89),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3359,Z6808,Z141⟩,⟨(R u82 Z1133 82),Z4259,(R Z7732 u89 89),(R u82 Z1133 82)⟩,⟨Z1860,Z5127,Z1860,Z1860⟩,⟨Z2645,Z5832,Z2645,Z2645⟩⟩,⟨⟨Z328,Z3553,Z6999,Z328⟩,⟨Z1360,Z4667,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z5271,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2834 u115 115),(R Z6060 u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z541,Z3759,(R Z7301 u77 77),Z541⟩,⟨(R u32 Z1520 32),Z4923,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2227,Z5522,Z2227,Z2227⟩,⟨Z3029,(R Z6321 u77 77),Z3029,Z3029⟩⟩,⟨⟨(R Z771 u77 77),Z3886,(R (R (R Z7466 u37 37) u77 77) u101 101),(R Z771 u77 77)⟩,⟨(R u96 Z1649 96),Z5006,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),Z5661,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3182,(R (R Z6604 u37 37) u101 101),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3425,Z6849,(R (R Z189 u66 66) u67 67)⟩,⟨Z1181,Z4399,Z7768,Z1181⟩,⟨Z1963,Z5167,Z1963,Z1963⟩,⟨(R Z2679 u115 115),Z5857,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z357,Z3618,Z7062,Z357⟩,⟨Z1403,Z4732,Z1403,Z1403⟩,⟨Z2125,Z5332,Z2125,Z2125⟩,⟨Z2879,Z6120,Z2879,Z2879⟩⟩,⟨⟨(R Z588 u10 10),Z3799,(R Z7352 u89 89),(R Z588 u10 10)⟩,⟨(R u96 Z1558 96),Z4939,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z5546,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3056,Z6428,Z3056,Z3056⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4028,(R Z7581 u89 89),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z5704,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3233,Z6644,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z261,Z3454,Z6894,Z261⟩,⟨(R u32 Z1215 32),Z4508,(R (R Z7804 u37 37) u101 101),(R u32 Z1215 32)⟩,⟨(R Z1999 u37 37),Z5199,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2763,Z5930,Z2763,Z2763⟩⟩,⟨⟨Z403,Z3660,Z7128,Z403⟩,⟨(R u32 Z1430 32),Z4770,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z5365,Z2167,Z2167⟩,⟨Z2962,Z6164,Z2962,Z2962⟩⟩,⟨⟨(R Z639 u9 9),Z3850,(R Z7416 u77 77),(R Z639 u9 9)⟩,⟨(R u96 Z1599 96),Z4966,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),Z5578,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3108,(R Z6512 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z989,Z4080,Z7628,Z989⟩,⟨(R Z1787 u3 3),Z5053,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2460 48),Z5745,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3264,Z6696,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z293,Z3514,(R Z6945 u77 77),Z293⟩,⟨(R (R Z1275 u9 9) u17 17),Z4583,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2032 48),Z5248,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2796,Z6012,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3706,(R (R Z7149 u37 37) u101 101),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1476,Z4863,Z1476,Z1476⟩,⟨Z2200,Z5411,Z2200,Z2200⟩,⟨(R Z2993 u114 114),Z6278,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z724,Z3869,(R (R (R Z7445 u37 37) u77 77) u101 101),Z724⟩,⟨(R u32 Z1632 32),Z4983,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2344 u77 77),Z5615,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3152,Z6560,Z3152,Z3152⟩⟩,⟨⟨(R u82 Z1028 82),Z4184,(R (R (R Z7706 u37 37) u89 89) u101 101),(R u82 Z1028 82)⟩,⟨Z1839,Z5070,Z1839,Z1839⟩,⟨(R u112 Z2477 112),Z5785,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3324,Z6741,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3382,(R Z6830 u89 89),Z156⟩,⟨(R u82 Z1140 82),Z4283,(R (R Z7743 u37 37) u101 101),(R u82 Z1140 82)⟩,⟨Z1867,Z5139,Z1867,Z1867⟩,⟨(R (R Z2649 u50 50) u51 51),Z5837,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z336,Z3560,(R (R Z7009 u37 37) u101 101),Z336⟩,⟨Z1371,Z4692,Z1371,Z1371⟩,⟨Z2083,Z5280,Z2083,Z2083⟩,⟨(R Z2839 u115 115),Z6073,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z548,Z3763,(R Z7306 u77 77),Z548⟩,⟨(R u32 Z1530 32),Z4927,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2231,Z5528,Z2231,Z2231⟩,⟨Z3037,(R Z6328 u77 77),Z3037,Z3037⟩⟩,⟨⟨Z775,Z3983,(R Z7471 u77 77),Z775⟩,⟨(R u96 Z1653 96),Z5014,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z5669,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3191,(R (R Z6610 u37 37) u101 101),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3432,(R (R Z6859 u37 37) u101 101),(R Z193 u66 66)⟩,⟨Z1193,Z4419,(R (R Z7772 u37 37) u101 101),Z1193⟩,⟨Z1969,Z5184,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z5864,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z366,Z3633,(R (R (R Z7074 u37 37) u77 77) u101 101),Z366⟩,⟨(R Z1407 u89 89),Z4737,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2134,Z5339,Z2134,Z2134⟩,⟨Z2891,Z6133,Z2891,Z2891⟩⟩,⟨⟨(R u74 Z595 74),Z3820,Z7368,(R u74 Z595 74)⟩,⟨Z1570,Z4943,Z1570,Z1570⟩,⟨(R u48 Z2255 48),Z5550,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3068,Z6444,Z3068,Z3068⟩⟩,⟨⟨Z936,Z4043,Z7595,Z936⟩,⟨(R Z1733 u50 50),Z5034,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2429 112),Z5712,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3248,Z6656,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z267,Z3462,(R Z6921 u89 89),Z267⟩,⟨(R u32 Z1221 32),Z4531,(R (R Z7817 u37 37) u101 101),(R u32 Z1221 32)⟩,⟨Z2010,Z5211,Z2010,Z2010⟩,⟨Z2770,Z5951,Z2770,Z2770⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3675,Z7132,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1444 96),Z4775,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2171 74),Z5375,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6242,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z3855,(R Z7421 u77 77),Z671⟩,⟨(R u96 Z1603 96),Z4970,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2305,Z5582,Z2305,Z2305⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6528 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z1010 u18 18),Z4116,(R Z7691 u89 89),(R Z1010 u18 18)⟩,⟨Z1796,Z5058,Z1796,Z1796⟩,⟨(R u48 Z2464 48),Z5750,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6710,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3521,Z6970,(R Z298 u66 66)⟩,⟨Z1307,Z4607,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z5259,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6022,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3715,Z7154,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1483 21),Z4904,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2204,Z5459,Z2204,Z2204⟩,⟨(R Z2998 u114 114),Z6286,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z738,Z3874,(R Z7452 u77 77),Z738⟩,⟨(R u32 Z1636 32),Z4991,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,Z5620,Z2348,Z2348⟩,⟨Z3156,(R (R Z6569 u37 37) u101 101),Z3156,Z3156⟩⟩,⟨⟨Z1040,Z4211,(R (R (R Z7710 u37 37) u89 89) u101 101),Z1040⟩,⟨Z1846,Z5077,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z5797,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3328,Z6747,Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42991 ok42991)
