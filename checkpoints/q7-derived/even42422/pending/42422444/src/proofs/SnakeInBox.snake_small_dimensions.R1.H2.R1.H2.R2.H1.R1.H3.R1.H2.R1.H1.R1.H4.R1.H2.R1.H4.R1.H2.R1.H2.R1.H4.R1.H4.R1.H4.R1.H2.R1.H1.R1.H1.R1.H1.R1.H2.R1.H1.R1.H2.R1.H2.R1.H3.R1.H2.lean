import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s42898 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3473761) (lf 675618016679084046) (lf 286731)) (node (lf 1044936280432255140) (lf 1117010363385823299) (lf 9224471006431507546150) (lf 1044936280432255140)) (node (lf 12175328511995280900106) (lf 9150666020136072118318) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7181295663) (lf 882796797234806822) (lf 7181295663) (lf 7181295663))) (node (node (lf 25840603750411) (lf 702640711203520528) (lf 747682203089190932) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 7822347307946563190800) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027448465) (lf 9372026965513663807564) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554793) (lf 141304022384748) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759301641) (lf 1144000075715076124) (lf 9224119716864478986262) (lf 31337759301641)) (node (lf 8389107757) (lf 9371702679952213475356) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 725164211797442572) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 1098968476816801800) (lf 3326211) (lf 3326211))) (node (node (lf 29140078370853) (lf 963865983540813870) (lf 9224416956638909235226) (lf 29140078370853)) (node (lf 117111478853765) (lf 8855256902879259574312) (lf 117111478853765) (lf 117111478853765)) (node (lf 876579) (lf 111061479538708) (lf 876579) (lf 876579)) (node (lf 3260711) (lf 693631315676971020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 7305649321597894688782) (lf 22541666230281)) (node (lf 12684992677) (lf 5756068777307456864272) (lf 1107993268392394820) (lf 12684992677)) (node (lf 114912724082829) (lf 9372026952319524274228) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 891820487016497220) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764486) (lf 1080943082922598416) (lf 91266713174036) (lf 927828394321764486)) (node (lf 12819292327) (lf 9371657641756916432920) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400518164) (lf 9372081013107238862932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13946306041455445884986) (lf 1125976880843948040) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1270046982769172490) (lf 963857187447791646) (lf 1044917584170647574) (lf 1270046982769172490)) (node (lf 8523341879) (lf 9150485866255372320796) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 141296640294924) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 1126008766681628680) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682631073957) (lf 1135006070465912884) (lf 7453367401470543560740) (lf 1026919682631073957)) (node (lf 1468220762757849154) (lf 8855364989270316662824) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15503777959) (lf 891801246972297238) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 747674511205515276) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143932939) (lf 3309941) (lf 7453367389375915655182) (lf 42333143932939)) (node (lf 3288719405) (lf 7822122127965194256400) (lf 9003056054142271029322) (lf 3288719405)) (node (lf 43435743043599) (lf 9372026953419035902006) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982748852) (lf 1157536168196784198) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7674638256168252850316) (lf 900803493190197272) (lf 1044946171204288532) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9297969744653746339864) (lf 12416639145) (lf 12416639145)) (node (lf 14564384919) (lf 88520081375240) (lf 14564384919) (lf 14564384919)) (node (lf 1153060609606975708) (lf 91262015406088) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990895282853224602) (lf 963862685005930536) (lf 9002749782979330211866) (lf 990895282853224602)) (node (lf 499769) (lf 7600842271570151194654) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 747675612126429198) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 6051171644292049518604) (lf 3162391) (lf 3162391))) (node (node (lf 127005338427527) (lf 1117002666804314147) (lf 9003056033251550101540) (lf 127005338427527)) (node (lf 1646665) (lf 7600977387255553949740) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 882794047985975322) (lf 128108474212521) (lf 128108474212521)) (node (lf 3211591) (lf 9224263826554996965388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112710479093893) (lf 3162491) (lf 1044913186124136462) (lf 112710479093893)) (node (lf 16174686381) (lf 7379481334988652527632) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378695822) (lf 9150548940839411433544) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905775440055) (lf 1107996569813041226) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1252047977422454807) (lf 810733699330375708) (lf 8559982887014198624278) (lf 1252047977422454807)) (node (lf 16845873339) (lf 8855355973274968883224) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 111061479538696) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 738675003700232200) (lf 1056895) (lf 1056895))) (node (node (lf 8191075032088930599054) (lf 1080958476085649452) (lf 9076680874462378754074) (lf 8191075032088930599054)) (node (lf 2105521) (lf 9298086841542593069086) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 1157559254183215118) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 1044912086343385100) (lf 3440925) (lf 3440925))) (node (node (lf 26940786647049) (lf 1080977167783411779) (lf 7453376409769309945894) (lf 26940786647049)) (node (lf 128107132035271) (lf 8855337970971087274030) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930667) (lf 882795697723179044) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391821) (lf 693632409685622798) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1097860) (lf 3162467) (lf 6051225688587089690638) (lf 1097860)) (node (lf 1425580) (lf 1117024657037197347) (lf 9002902928456405270596) (lf 1425580)) (node (lf 1679437) (lf 9372080992216517935150) (lf 1679437) (lf 1679437)) (node (lf 1648379043382935598) (lf 909818394999078950) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 9961593105863934074890) (lf 774698303698001936) (lf 1044919782924828692) (lf 9961593105863934074890)) (node (lf 16443220149) (lf 9372026932528314974224) (lf 16443220149) (lf 16443220149)) (node (lf 16174948553) (lf 8855401038958056620110) (lf 16174948553) (lf 16174948553)) (node (lf 136905641238745) (lf 639588113840177160) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 101165808427158) (lf 783713199668355102) (lf 882787997585014806) (lf 101165808427158)) (node (lf 12685107357) (lf 7379481341585722294300) (lf 12685107357) (lf 12685107357)) (node (lf 2056415) (lf 747686058225090572) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 909818389160312840) (lf 3482023) (lf 3482023))) (node (node (lf 1315079681179164706) (lf 1135002771930857507) (lf 9076897047244492931098) (lf 1315079681179164706)) (node (lf 125907840311429) (lf 8855274917277769089064) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 10805411860) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 6125057699778824273932) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1188972293469110281) (lf 3260783) (lf 9002749776382260445198) (lf 1188972293469110281)) (node (lf 1433647) (lf 7379382255796850196496) (lf 909835983628353606) (lf 1433647)) (node (lf 114912724033677) (lf 9150485880549023481910) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329169461) (lf 1044942876494856260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 1134986279256612880) (lf 891820483057057812) (lf 1187857)) (node (lf 16577388711) (lf 6862945483724127797272) (lf 16577388711) (lf 16577388711)) (node (lf 16443482325) (lf 9372081014206750490710) (lf 16443482325) (lf 16443482325)) (node (lf 17114816699) (lf 747675606019325960) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550660251) (lf 1134993975837745182) (lf 1098960780235997206) (lf 12550660251)) (node (lf 12819325103) (lf 9150539909450900865052) (lf 12819325103) (lf 12819325103)) (node (lf 1810589) (lf 1157560353560641548) (lf 1810589) (lf 1810589)) (node (lf 3375377) (lf 1107996566926999560) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 1116992771199516707) (lf 7453376408669798318116) (lf 1368103)) (node (lf 127008023060679) (lf 8855392010868080934952) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 1044923634303172630) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 7305793435686459179020) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217805837) (lf 3228023) (lf 9224254820455253835790) (lf 42334217805837)) (node (lf 3288703017) (lf 7379409277394614468624) (lf 1107996566927278154) (lf 3288703017)) (node (lf 5302181903) (lf 9150485882748046737466) (lf 5302181903) (lf 5302181903)) (node (lf 9298276040562678857908) (lf 108862456561734) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46731190542357) (lf 954846689523949592) (lf 1126010965704917012) (lf 46731190542357)) (node (lf 12416622745) (lf 9150404799263056248856) (lf 12416622745) (lf 12416622745)) (node (lf 16577716439) (lf 10804690952) (lf 16577716439) (lf 16577716439)) (node (lf 1153060609204125884) (lf 127550328307720) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 17044242358287) (lf 1134999473396146216) (lf 7305658335394219212826) (lf 17044242358287)) (node (lf 1564857) (lf 7379508364282998194206) (lf 1564857) (lf 1564857)) (node (lf 1826975) (lf 891801246435426318) (lf 1826975) (lf 1826975)) (node (lf 3326231) (lf 7453124193896525578252) (lf 3326231) (lf 3326231))) (node (node (lf 1035923583082487942) (lf 1144024264971190339) (lf 1107975676206350372) (lf 1035923583082487942)) (node (lf 44535120453641) (lf 9150666019036560490540) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579048063176) (lf 1044923634571608090) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342663) (lf 9076707888363561631756) (lf 3342663) (lf 3342663)))) (node (node (node (lf 918820095555379332) (lf 3244411) (lf 1107963581578444814) (lf 918820095555379332)) (node (lf 8855234388183685070992) (lf 7379508356586416799760) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465225) (lf 9372026963314640552008) (lf 5436465225) (lf 5436465225)) (node (lf 135805189939383) (lf 141302814310504) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782161559) (lf 918820090991370268) (lf 7231862349700968775702) (lf 118209782161559)) (node (lf 16845889723) (lf 9298113859841822457880) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 10805411848) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 909811792090447880) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 1135001672419401772) (lf 891797395863027738) (lf 1318945)) (node (lf 581699) (lf 9150666011339979096094) (lf 581699) (lf 581699)) (node (lf 1826977) (lf 1157562552718147598) (lf 1826977) (lf 1826977)) (node (lf 3408159) (lf 1125976880844013580) (lf 3408159) (lf 3408159))) (node (node (lf 89464347826477860678582280) (lf 1144027563506122787) (lf 8560199068592405823526) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 9298077843139431333934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930637) (lf 909817295487451172) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539277) (lf 909805195020632078) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 107763146522757) (lf 3309923) (lf 7453178238191565750286) (lf 107763146522757)) (node (lf 59926672416805) (lf 1144046255204073507) (lf 909834884116725828) (lf 59926672416805)) (node (lf 59928820162629) (lf 7822338320538517733428) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194641) (lf 91270270517286) (lf 7584194641) (lf 7584194641))) (node (node (lf 113809185431687) (lf 819734301515366416) (lf 909817289648668692) (lf 113809185431687)) (node (lf 1499191) (lf 7379400274593406222360) (lf 1499191) (lf 1499191)) (node (lf 1753300) (lf 9150666037728258162766) (lf 1753300) (lf 1753300)) (node (lf 9445854497302812229816) (lf 747674506507681800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118759605141657) (lf 900806791724818462) (lf 7453376400973216923670) (lf 118759605141657)) (node (lf 16980091061) (lf 9297969746852769595420) (lf 16980091061) (lf 16980091061)) (node (lf 2056347) (lf 891801246301208588) (lf 2056347) (lf 2056347)) (node (lf 3178761) (lf 1125991174495322120) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 900818886352863267) (lf 7305658340891777351716) (lf 125905692598437)) (node (lf 1026932878649892996) (lf 7896107275837910876200) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547813) (lf 141303753916436) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 738667311950757900) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1812045835) (lf 3408241) (lf 7305658328797149446158) (lf 1812045835)) (node (lf 11142112670088899641358) (lf 7895891089861657165840) (lf 1044943972449714246) (lf 11142112670088899641358)) (node (lf 936861435992506508) (lf 8855364996966898057270) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1675407238955171892) (lf 1157559257807093828) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82208726765350394861289480) (lf 702645109250031640) (lf 1098986069003108372) (lf 82208726765350394861289480)) (node (lf 1515577) (lf 6641602569237720039448) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 68727732084797) (lf 1044913185854963720) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 33537051025429) (lf 774711499381112872) (lf 9224470997635414523926) (lf 33537051025429)) (node (lf 12819292319) (lf 9372026939125384740892) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 141296773791758) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 1108013059601661960) (lf 3490065) (lf 3490065))) (node (node (lf 1324087979945549858) (lf 1144014369366392867) (lf 9076689887159191650340) (lf 1324087979945549858)) (node (lf 118211393151111) (lf 9150666016837537234984) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098088) (lf 1098966829831716886) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3547567) (lf 9002893890470824935436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797121271134789642) (lf 3342711) (lf 9002902898769591320590) (lf 9887797121271134789642)) (node (lf 7583703081) (lf 6420223621556246741008) (lf 9224480033421971603530) (lf 7583703081)) (node (lf 122609439695047) (lf 9372026955618059157562) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528440148023) (lf 1107994370789785670) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1243039680132481045) (lf 1134990677303123992) (lf 1126027458379579412) (lf 1243039680132481045)) (node (lf 16711622809) (lf 7600959361861928157208) (lf 16711622809) (lf 16711622809)) (node (lf 16577650839) (lf 88521021014024) (lf 16577650839) (lf 16577650839)) (node (lf 8523800639) (lf 137447140917256) (lf 8523800639) (lf 8523800639))) (node (node (lf 52228882882575) (lf 819749694678155308) (lf 9002758790178584969242) (lf 52228882882575)) (node (lf 1548473) (lf 9371765731446508404766) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 909805198712061966) (lf 17114587343) (lf 17114587343)) (node (lf 3522841) (lf 9076437672385918910476) (lf 3522841) (lf 3522841))) (node (node (lf 26940786663461) (lf 1117004865827602499) (lf 9224480012531250675748) (lf 26940786663461)) (node (lf 57729259970569) (lf 9372080991117006307372) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579047833768) (lf 1098966830100152346) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457353) (lf 9076842996352382992396) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7527046286980976582788) (lf 3416479) (lf 9224480000436622770190) (lf 7527046286980976582788)) (node (lf 1491124) (lf 9371765723749927010320) (lf 1491124) (lf 1491124)) (node (lf 7583965261) (lf 9298086866831360507980) (lf 7583965261) (lf 7583965261)) (node (lf 1117028512710705334) (lf 1157560359734657128) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 819742003801809030) (lf 954848888547205148) (lf 738672809508896790) (lf 819742003801809030)) (node (lf 16845856923) (lf 9372080980121890029592) (lf 16845856923) (lf 16845856923)) (node (lf 14564384921) (lf 135250735710216) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 1107970178647539720) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 819750794189783086) (lf 8560199061995336056858) (lf 270353)) (node (lf 11953868503918762827842) (lf 7379481348182792060968) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1810593) (lf 90170758299668) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 675616917167456268) (lf 3195173) (lf 3195173))) (node (node (lf 128104447402149) (lf 1117009263874179139) (lf 9224281855247157641254) (lf 128104447402149)) (node (lf 1044953874766045382) (lf 8855364992568851546158) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13429788193594314408012) (lf 90170758889508) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359063) (lf 1125977980355641358) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 11208417415) (lf 3309929) (lf 9076491716680959082510) (lf 11208417415)) (node (lf 11068532865974057410572) (lf 1144050653250650147) (lf 1044942872938086468) (lf 11068532865974057410572)) (node (lf 100344237589254090412032012) (lf 9150539922645040398388) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753663492304) (lf 1157560355305472038) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 113810124955783) (lf 927820693310562320) (lf 1125990074983677972) (lf 113810124955783)) (node (lf 11437260579666835849238) (lf 6420178589958019465240) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 64327135043605) (lf 9372081009808703979598) (lf 64327135043605) (lf 64327135043605)) (node (lf 69827377979451) (lf 1044912086343319560) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 32437539397643) (lf 927828389891694622) (lf 909809595349286934) (lf 32437539397643)) (node (lf 4228341807) (lf 9371765730346996776988) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 1157552656979132428) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 107759387836424) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 954862082686738484) (lf 9002758795676143108132) (lf 99517413499013)) (node (lf 47834058006599) (lf 8855355982071061905448) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 738678859641421846) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 7231871351402665394188) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033385995) (lf 3178869) (lf 9002758783581515202574) (lf 5033385995)) (node (lf 12819226791) (lf 6420169578360718196752) (lf 1107994367904022598) (lf 12819226791)) (node (lf 1695823) (lf 8855401025763917086774) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 1157562556342026308) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 97316511015053) (lf 774702703288090648) (lf 1044943972181000212) (lf 97316511015053)) (node (lf 3825541145) (lf 7895990173451506008088) (lf 3825541145) (lf 3825541145)) (node (lf 12617996333166656798742) (lf 141300800765985) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 68727329235005) (lf 1125977980355592200) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 918826688061136936) (lf 7305649328194964455450) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 7379454321087469649950) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 738678859104550926) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 137447141638152) (lf 3227925) (lf 3227925))) (node (node (lf 127005875314855) (lf 927851479636181059) (lf 9002920925262728740900) (lf 127005875314855)) (node (lf 963883583378350214) (lf 9372080988917983051816) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136904835915977) (lf 1125988427595989014) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260741) (lf 8560181039900245147660) (lf 3260741) (lf 3260741)))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 909805197302775822) (lf 95118293082253)) (node (lf 11879702673) (lf 7822176171160722800656) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728646) (lf 9150512912042392404040) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1684412239320891446) (lf 1044946175029739594) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 47830836387863) (lf 711654507528044572) (lf 1126034055449444372) (lf 47830836387863)) (node (lf 1548475) (lf 9150485864056349065240) (lf 1548475) (lf 1548475)) (node (lf 1777753) (lf 107762944606216) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 909809593067159560) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572614550798350) (lf 927836086473162787) (lf 7453367395972985421850) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 9371864810638310735902) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 78072573599758) (lf 778329) (lf 778329)) (node (lf 3277083) (lf 747674506507747340) (lf 3277083) (lf 3277083))) (node (node (lf 26940786663433) (lf 1144026463994478659) (lf 882796793678037030) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 7896026214343152943150) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315742795) (lf 1125988427864424474) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 9076897039547911536652) (lf 3195211) (lf 3195211)))) (node (node (node (lf 43431850270731) (lf 3383707) (lf 909809593067159572) (lf 43431850270731)) (node (lf 64325255864357) (lf 7896107262643771342864) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965201) (lf 8855401037858544992332) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077785) (lf 141303619682412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 963870386419851398) (lf 1116978477548199964) (lf 7453232285785140805654) (lf 963870386419851398)) (node (lf 4094074925) (lf 9371657643955939688476) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 725157614727577612) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 891802890870751240) (lf 3252619) (lf 3252619))) (node (node (lf 1319057) (lf 927837185984806947) (lf 9224281848650087874586) (lf 1319057)) (node (lf 117111747322053) (lf 9371729708147047514152) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105553) (lf 107762944606228) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 6051225687487578062860) (lf 3326245) (lf 3326245))) (node (node (lf 8560118009301034123428) (lf 1144030862041055299) (lf 1098969576329019430) (lf 8560118009301034123428)) (node (lf 43435877294091) (lf 8855392014166615818286) (lf 43435877294091) (lf 43435877294091)) (node (lf 8523751531) (lf 1107975679092113444) (lf 8523751531) (lf 8523751531)) (node (lf 3318163) (lf 7231799294908138962958) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548875) (lf 3490145) (lf 9002686725987477143566) (lf 548875)) (node (lf 12550791341) (lf 1135024762163740739) (lf 7453376426261984362564) (lf 12550791341)) (node (lf 12175328513094792527882) (lf 9298239972726016966702) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523472943) (lf 1157532867514368038) (lf 8523472943) (lf 8523472943))) (node (node (lf 43433863667727) (lf 711647908310794256) (lf 882790193923571732) (lf 43433863667727)) (node (lf 12416622757) (lf 7896134284241535614992) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 9298276018015710412876) (lf 14027432137) (lf 14027432137)) (node (lf 136905775456473) (lf 1157560360539963508) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84628054252200188107210772) (lf 1144000075715338268) (lf 7305793441184017317910) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 6641602571436743295004) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 738678858970333196) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 1107975676205760520) (lf 3350935) (lf 3350935))) (node (node (lf 10773132750418941878306) (lf 1080959575597105187) (lf 1098962979259252762) (lf 10773132750418941878306)) (node (lf 125907571875973) (lf 9150404808059149271080) (lf 125907571875973) (lf 125907571875973)) (node (lf 194620672196642) (lf 141300800765972) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309863) (lf 9002704739286475030540) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 7453223274187839537166) (lf 40133852274697)) (node (lf 11611185293) (lf 5829855753602429288464) (lf 1126007667170312260) (lf 11611185293)) (node (lf 121509793849541) (lf 9372080995515052818484) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867093) (lf 1157533969039278148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837190414786694) (lf 1080943082922860560) (lf 1098969576328445972) (lf 927837190414786694)) (node (lf 12819292311) (lf 6420223625954293252120) (lf 12819292311) (lf 12819292311)) (node (lf 14564368581) (lf 9150666042126304673878) (lf 14564368581) (lf 14564368581)) (node (lf 1702428837122228282) (lf 78066667864072) (lf 1702428837122228282) (lf 1702428837122228282))) (node (node (lf 102815008792731) (lf 1080950779503992862) (lf 9003056025554968707094) (lf 102815008792731)) (node (lf 4228243487) (lf 7822338307344378200092) (lf 4228243487) (lf 4228243487)) (node (lf 1810645) (lf 1098966829160628236) (lf 1810645) (lf 1810645)) (node (lf 3211535) (lf 1044946171204288520) (lf 3211535) (lf 3211535))) (node (node (lf 1026915284316102788) (lf 1144013269854748707) (lf 8560172045895129923620) (lf 1026915284316102788)) (node (lf 118211393167559) (lf 9150512894450206359592) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108013067185733798) (lf 1157533965952270358) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3350935) (lf 9002758782482003574796) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740957921293) (lf 3342709) (lf 8560172033800502018062) (lf 24740957921293)) (node (lf 3288719401) (lf 8855139796094808195088) (lf 9076843030437243453514) (lf 3288719401)) (node (lf 6375989323) (lf 9372062982216054931510) (lf 6375989323) (lf 6375989323)) (node (lf 1135043461982617780) (lf 1044943976006484038) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 936845490254913678) (lf 918817891968114712) (lf 111057922768916) (lf 936845490254913678)) (node (lf 12416639129) (lf 7379517368183718068248) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 141296639508488) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975676) (lf 107756703088648) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8117414157133615939724) (lf 1080956277062393896) (lf 9076536759274302636058) (lf 8117414157133615939724)) (node (lf 499761) (lf 7895990176750040891422) (lf 499761) (lf 499761)) (node (lf 1827031) (lf 1157516373229092878) (lf 1827031) (lf 1827031)) (node (lf 3211543) (lf 6124958620587021942796) (lf 3211543) (lf 3211543))) (node (node (lf 127005875298439) (lf 1117002666804314179) (lf 9076843009546522525732) (lf 127005875298439)) (node (lf 44535120453701) (lf 9371864818334892130348) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803273) (lf 1157532866709061658) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227975) (lf 8560199054298754662412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112711552835717) (lf 3187075) (lf 9076842997451894620174) (lf 112711552835717)) (node (lf 11879653521) (lf 7600842263873569800208) (lf 11879653521) (lf 11879653521)) (node (lf 999912930287337614) (lf 9371909869724328706120) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905775308983) (lf 1157560357721391178) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1252047979033067543) (lf 900805692213190684) (lf 9076491721079005593622) (lf 1252047979033067543)) (node (lf 1564859) (lf 9371864807339775852568) (lf 1564859) (lf 1564859)) (node (lf 5973385241) (lf 141300800765960) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 747682203089190920) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104918) (lf 1116987273641295907) (lf 9224254827052323602458) (lf 8191210140627843104918)) (node (lf 2105505) (lf 9371873817837565493278) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 1107974028549603342) (lf 1827033) (lf 1827033)) (node (lf 3473693) (lf 76973061865484) (lf 3473693) (lf 3473693))) (node (node (lf 57727649128485) (lf 1117005965339246659) (lf 891803992932794406) (lf 57727649128485)) (node (lf 128107668906183) (lf 9150485876150976970798) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478797) (lf 1157532867380150308) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440973) (lf 738668406630416398) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 11074117765) (lf 3195235) (lf 6125012664882062114830) (lf 11074117765)) (node (lf 1523884) (lf 1117024657037197379) (lf 9076689904751377694788) (lf 1523884)) (node (lf 59928551710789) (lf 9371765743541136310324) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648386739964330030) (lf 1157536166049300518) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 9961593105864873598986) (lf 783705503086960656) (lf 1107970178647539732) (lf 9961593105864873598986)) (node (lf 16443154597) (lf 9372080975723843518480) (lf 16443154597) (lf 16443154597)) (node (lf 14027399313) (lf 9150548944137946316878) (lf 14027399313) (lf 14027399313)) (node (lf 136905641238713) (lf 76967156219912) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 118757994471574) (lf 783713201077731358) (lf 9002893895968383074326) (lf 118757994471574)) (node (lf 16980091067) (lf 7600842270470639566876) (lf 16980091067) (lf 16980091067)) (node (lf 1826971) (lf 747674512614801420) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 91266713174024) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681447600162) (lf 1135002771931029550) (lf 9224470999834437779482) (lf 1315079681447600162)) (node (lf 125908377182341) (lf 9150422822457658785832) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 17247862804) (lf 15638241477) (lf 15638241477)) (node (lf 3457321) (lf 7305649320498383061004) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188989886728896521) (lf 3285391) (lf 9076536752677232869390) (lf 1188989886728896521)) (node (lf 4228243495) (lf 7526956208386795044880) (lf 9002920943954426413126) (lf 4228243495)) (node (lf 121509793800333) (lf 9371846809433940754486) (lf 121509793800333) (lf 121509793800333)) (node (lf 1675407239156768852) (lf 1157552660737228868) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 9346855575561) (lf 1143993478645309456) (lf 909834881834975252) (lf 9346855575561)) (node (lf 16577388695) (lf 7379454317788934766616) (lf 16577388695) (lf 16577388695)) (node (lf 16443416773) (lf 9298276037806919712880) (lf 16443416773) (lf 16443416773)) (node (lf 139654890217658) (lf 882783596853706760) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 102265185861787) (lf 1134993975838007326) (lf 1107967979624955926) (lf 102265185861787)) (node (lf 12819325087) (lf 9298113862040845713436) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1125988426924900364) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 1126010965704917000) (lf 3408145) (lf 3408145))) (node (node (lf 30239724216359) (lf 1116992771199623222) (lf 8560181053094384680996) (lf 30239724216359)) (node (lf 118210990497927) (lf 9150539916047970631720) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 1157552657650221078) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473729) (lf 7453367388276404027404) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9887652997286160605194) (lf 3252619) (lf 7453376396575170412558) (lf 9887652997286160605194)) (node (lf 3288702993) (lf 7526983229984559317008) (lf 1126010965705195594) (lf 3288702993)) (node (lf 114912858300615) (lf 7896134307331279798330) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 141300532609094) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 1080947480969371672) (lf 127550597431316) (lf 46732801155093)) (node (lf 16711622837) (lf 9371765728147973521432) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 17247141896) (lf 14967038103) (lf 14967038103)) (node (lf 2089087) (lf 7247921160) (lf 2089087) (lf 2089087))) (node (node (lf 34636696870935) (lf 1144006672785104936) (lf 7453232287984164061210) (lf 34636696870935)) (node (lf 1564849) (lf 7822230222052832739358) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 1157533965415399438) (lf 14967038159) (lf 14967038159)) (node (lf 3408153) (lf 8559928838321111941132) (lf 3408153) (lf 3408153))) (node (node (lf 1035927981128999046) (lf 1080976068271767587) (lf 1125990074984267812) (lf 1035927981128999046)) (node (lf 57730333745223) (lf 9298239971626505338924) (lf 57730333745223) (lf 57730333745223)) (node (lf 9150666052579048063144) (lf 1157552657918656538) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375433) (lf 9224281840953506480140) (lf 3375433) (lf 3375433)))) (node (node (node (lf 918828891648401540) (lf 3277179) (lf 1125977980356362254) (lf 918828891648401540)) (node (lf 12550856885) (lf 7822230214356251344912) (lf 12550856885) (lf 12550856885)) (node (lf 7583965263) (lf 9372062992111659581512) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371723990) (lf 1099005863232700520) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 100615985488007) (lf 927827290380066844) (lf 7305649325995941199894) (lf 100615985488007)) (node (lf 1532059) (lf 8855401009271242670104) (lf 1532059) (lf 1532059)) (node (lf 14564384981) (lf 17247862792) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 1044919782924828680) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 1144008871808172067) (lf 9002902905366661087258) (lf 270367)) (node (lf 614467) (lf 9298239963929923944478) (lf 614467) (lf 614467)) (node (lf 1810649) (lf 88520752545812) (lf 1810649) (lf 1810649)) (node (lf 3440927) (lf 6051207673089068548108) (lf 3440927) (lf 3440927))) (node (node (lf 89464347826477860678565896) (lf 1144027563506122819) (lf 909818391442309158) (lf 89464347826477860678565896)) (node (lf 972891882211819716) (lf 9371864819434403758126) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 68727060930605) (lf 1157536165915082788) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391829) (lf 78072573493262) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 10134610055) (lf 3342691) (lf 8559982882616152113166) (lf 10134610055)) (node (lf 59927477723173) (lf 1144046255204073539) (lf 9002920942854914785348) (lf 59927477723173)) (node (lf 59929625468997) (lf 8855355988668131672116) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194609) (lf 141298385125414) (lf 7584194609) (lf 7584194609))) (node (node (lf 96217938927759) (lf 900799095143686160) (lf 1044925280483049492) (lf 96217938927759)) (node (lf 31339772698647) (lf 7526974227183351070744) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 9298239990318203011150) (lf 1744981) (lf 1744981)) (node (lf 9445854497302006923448) (lf 882782497342062600) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269787) (lf 900806791725080606) (lf 9076689879462610255894) (lf 1269787)) (node (lf 12684992669) (lf 7379517370382741323804) (lf 12684992669) (lf 12684992669)) (node (lf 16845987995) (lf 909815644810723340) (lf 16845987995) (lf 16845987995)) (node (lf 3211529) (lf 891820483057057800) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 918833285130780707) (lf 7453232293481722200100) (lf 99517145063557)) (node (lf 1026937276696404100) (lf 8855337967672552390696) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15369543845) (lf 137449758998548) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 9002749775282748817420) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033271307) (lf 3441009) (lf 7453232281387094294542) (lf 5033271307)) (node (lf 11879702695) (lf 9371630615761105649680) (lf 9003056051943247773766) (lf 11879702695)) (node (lf 990906280989769868) (lf 9150512902146787754038) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905641205973) (lf 1107993271278157892) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 82209907429036952849072140) (lf 711652306357305368) (lf 1107993268392067092) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 7379472332187444281368) (lf 8120639543) (lf 8120639543)) (node (lf 48934106488855) (lf 17247248392) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727732019293) (lf 78072573444104) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237069845) (lf 783718698635870248) (lf 9224480004834669281302) (lf 51129237069845)) (node (lf 17114325175) (lf 9298275991627431346204) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 725162012908371982) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 1126027458379579400) (lf 3522833) (lf 3522833))) (node (node (lf 1324087980348203042) (lf 1144014369366499382) (lf 9224263839749136498724) (lf 1324087980348203042)) (node (lf 127007486173319) (lf 9298239969427482083368) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621357445551554600) (lf 1157559254720086038) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178821) (lf 9076680866765797359628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 86321394720901) (lf 3375481) (lf 9076689875064563744782) (lf 86321394720901)) (node (lf 7583703057) (lf 6862945479326081286160) (lf 1099005860212736104) (lf 7583703057)) (node (lf 113813078204559) (lf 8855355999663247949896) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826975031351) (lf 1157560357452955718) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1243039680132513813) (lf 1143997876691820568) (lf 134148204101652) (lf 1243039680132513813)) (node (lf 1531963) (lf 7822320290746845429784) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 90170758299656) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634616894) (lf 693636807732150280) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52231030431767) (lf 900814488306475052) (lf 9076545766473557393434) (lf 52231030431767)) (node (lf 1548465) (lf 7600959365160463040542) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 1157536164438687758) (lf 14966972575) (lf 14966972575)) (node (lf 3162395) (lf 9224011624975863758860) (lf 3162395) (lf 3162395))) (node (node (lf 31338833174565) (lf 1135019264605519907) (lf 7305793449980110340134) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 7379508373079091216430) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052578913616040) (lf 1157559254988521498) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490121) (lf 1098955282677858316) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1171471) (lf 3473789) (lf 738672804676943892) (lf 1171471)) (node (lf 1523892) (lf 7527172381168909221904) (lf 1523892) (lf 1523892)) (node (lf 5436448785) (lf 9371873843126332932172) (lf 5436448785) (lf 5436448785)) (node (lf 1144050110474928310) (lf 1126027460996972648) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 963857191877664902) (lf 963856087936163868) (lf 9002749780780306956310) (lf 963857191877664902)) (node (lf 1548349) (lf 6420178592157042720796) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 141303753916424) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 1125984577425457160) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 900815587818102830) (lf 909811794372542490) (lf 1319071)) (node (lf 1459208065542299714) (lf 7600842277067709333544) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1777873) (lf 141298250317844) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 9002686724887965515788) (lf 3227941) (lf 3227941))) (node (node (lf 128104984289447) (lf 1135023662652096547) (lf 1044926380263669798) (lf 128104984289447)) (node (lf 1044953874766045380) (lf 9150512897748741242926) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 13429788193594314407980) (lf 141298250907684) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3424599) (lf 5682272792713718054926) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 13355901063) (lf 3342697) (lf 9224065669270903930894) (lf 13355901063)) (node (lf 90673421238059478307602444) (lf 1144050653250650179) (lf 9076843027138708570180) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 9298113875234985246772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140753663492272) (lf 1157562554328760358) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 113811198697607) (lf 954842291477176336) (lf 882796790993436692) (lf 113811198697607)) (node (lf 12416639143) (lf 7379409281792660979736) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230532) (lf 9298239993616737894484) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727732002875) (lf 76973061799944) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 32437673615371) (lf 927828389891956766) (lf 9002920917566147346454) (lf 32437673615371)) (node (lf 4228341791) (lf 7379535384781250838556) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 76973061971980) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 1107993268392067080) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 1080962874132160564) (lf 9076545771971115532324) (lf 125906229502117)) (node (lf 12027664488512367419458) (lf 9298077839840896450600) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 15638257831) (lf 747686058896179222) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 7305658327697637818380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155085) (lf 3195253) (lf 9076545759876487626766) (lf 1155085)) (node (lf 11745419407) (lf 7379400270195359711248) (lf 1126008766681940038) (lf 11745419407)) (node (lf 5436465227) (lf 9150548930943806783542) (lf 5436465227) (lf 5436465227)) (node (lf 139104664330421) (lf 909835981346619425) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059469) (lf 783709902542848024) (lf 108858899480596) (lf 114908697059469)) (node (lf 8120639529) (lf 7379508360984463310872) (lf 8120639529) (lf 8120639529)) (node (lf 12618104422856315822102) (lf 17247862817) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 114852675792889672658288700) (lf 82464848642056) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 927833887449874467) (lf 7453223280784909303834) (lf 85837127663781805736230924)) (node (lf 516157) (lf 8855193846986918133790) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1157515273717448718) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 1126035154961088520) (lf 3277077) (lf 3277077))) (node (node (lf 127004935774343) (lf 954873077803057219) (lf 9076707901557701165092) (lf 127004935774343)) (node (lf 1035941177416278150) (lf 9371756731943835041836) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108608430249) (lf 1157562553255018518) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293509) (lf 891789699281633292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112710479126669) (lf 3473785) (lf 9002920913168100835342) (lf 112710479126669)) (node (lf 16174686383) (lf 9371702673355143708688) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 9298086864632337252424) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1684415537855774774) (lf 1157552661139882058) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47832447000599) (lf 756690503801831452) (lf 6051225692985136201750) (lf 47832447000599)) (node (lf 12685107355) (lf 9298059816646293913624) (lf 12685107355) (lf 12685107355)) (node (lf 5973401673) (lf 141300398063624) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118423230) (lf 82470620020744) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 86441664369572614550765582) (lf 927836086473351212) (lf 8560172040397571784730) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 7896134291938117009438) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 88520216379406) (lf 778321) (lf 778321)) (node (lf 3293467) (lf 882782497342128140) (lf 3293467) (lf 3293467))) (node (node (lf 57727649128487) (lf 963883575726948387) (lf 9002893904764476096550) (lf 57727649128487)) (node (lf 114912455614661) (lf 9150404811357684154414) (lf 114912455614661) (lf 114912455614661)) (node (lf 1007723) (lf 1157562553523453978) (lf 1007723) (lf 1007723)) (node (lf 3244363) (lf 9224470992137856385036) (lf 3244363) (lf 3244363)))) (node (node (node (lf 25840603766799) (lf 684626310546522128) (lf 1044917583901540372) (lf 25840603766799)) (node (lf 64324987297813) (lf 9298059812248247402512) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448525) (lf 9298122895628379537484) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950812216) (lf 135250735710316) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 1116978477548462108) (lf 747680008763654166) (lf 1253401)) (node (lf 4094074909) (lf 6641584557038233780252) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 88520081440780) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 909817289648668680) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 927837185984978990) (lf 1044919783193903130) (lf 303139)) (node (lf 125907840344261) (lf 7379508369780556333096) (lf 125907840344261) (lf 125907840344261)) (node (lf 1712289) (lf 141300398063636) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 6125012663782550487052) (lf 3162407) (lf 3162407))) (node (node (lf 1044931881915957412) (lf 1080981565829988387) (lf 1107976775717978150) (lf 1044931881915957412)) (node (lf 12175328513094859710530) (lf 9371900848231422787630) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 8523751503) (lf 1157560355171254308) (lf 8523751503) (lf 8523751503)) (node (lf 3375457) (lf 7305586271203111387150) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 141841429446666) (lf 3514795) (lf 9076473702282449567758) (lf 141841429446666)) (node (lf 12483674284) (lf 1144031961552699427) (lf 8560181070686570725444) (lf 12483674284)) (node (lf 13893214411) (lf 9372026949020989390894) (lf 13893214411) (lf 13893214411)) (node (lf 1648386740367212622) (lf 891803996489564198) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 9961448981879765196810) (lf 711647910458277904) (lf 891797393312530452) (lf 9961448981879765196810)) (node (lf 16443187381) (lf 9150512881256066826256) (lf 16443187381) (lf 16443187381)) (node (lf 16174948557) (lf 9372062994310682837068) (lf 16174948557) (lf 16174948557)) (node (lf 136905775456441) (lf 1157562559563251828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252200188107210760) (lf 774706000279396382) (lf 7453367393773962166294) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 7379472334386467536924) (lf 12685107381) (lf 12685107381)) (node (lf 1810587) (lf 1157515273583230988) (lf 1810587) (lf 1810587)) (node (lf 3416479) (lf 1125990074983677960) (lf 3416479) (lf 3416479))) (node (node (lf 10773132750418941878306) (lf 1080959575597277230) (lf 1107970178648211482) (lf 10773132750418941878306)) (node (lf 125908377247941) (lf 9371765736944066543656) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 127554154201108) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 9076491715581447454732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 8560027918612425900046) (lf 40134926016521)) (node (lf 12684992653) (lf 6198790635077291409424) (lf 9224480030123436720196) (lf 12684992653)) (node (lf 112713566560397) (lf 7896107283534492270646) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 909834887673495620) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354318991) (lf 1116971880478695440) (lf 1107976775717404692) (lf 927837191354318991)) (node (lf 16577454263) (lf 6641584554839210524696) (lf 16577454263) (lf 16577454263)) (node (lf 16443449557) (lf 9298239994716249522262) (lf 16443449557) (lf 16443449557)) (node (lf 1702429936633856058) (lf 693632409685573640) (lf 1702429936633856058) (lf 1702429936633856058))) (node (node (lf 10671595675) (lf 1080950779504255006) (lf 9076843001849941131286) (lf 10671595675)) (node (lf 8523341855) (lf 7896125283639350624284) (lf 8523341855) (lf 8523341855)) (node (lf 1810637) (lf 1157559254048997388) (lf 1810637) (lf 1810637)) (node (lf 3244303) (lf 111057922768904) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682362613892) (lf 1144013269854871604) (lf 9076680879959936892964) (lf 1026919682362613892)) (node (lf 127007486189767) (lf 9298086847040151207976) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 909815645481811990) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 9076545758776975998988) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42333143965709) (lf 3162487) (lf 882783599538503694) (lf 42333143965709)) (node (lf 3288719377) (lf 9371648630159615164432) (lf 9224416983027188301898) (lf 3288719377)) (node (lf 5302214671) (lf 9372080996614564446262) (lf 5302214671) (lf 5302214671)) (node (lf 1117027413064843444) (lf 1157552660871446598) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 936845490254913676) (lf 927825091356811288) (lf 1098989367538040852) (lf 936845490254913676)) (node (lf 16711622839) (lf 7896026202248525037592) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 88520215609352) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345000124) (lf 108856348934152) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224588) (lf 1116985074618007587) (lf 9224110711864247484442) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 8855220868584682405918) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827023) (lf 882794047180668942) (lf 1827023) (lf 1827023)) (node (lf 3277079) (lf 7231763265011608305676) (lf 3277079) (lf 3277079))) (node (node (lf 819750800968704134) (lf 1135017065582231587) (lf 9224416962136467374116) (lf 819750800968704134)) (node (lf 57729259987013) (lf 8855392013067104190508) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 891801247240732698) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260743) (lf 909804097791148044) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112711552966797) (lf 3195259) (lf 9224416950041839468558) (lf 112711552966797)) (node (lf 16174686377) (lf 8855220860888101011472) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 9150666034429723279432) (lf 1712209) (lf 1712209)) (node (lf 140204310323383) (lf 1157562556744679498) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1252047979033116695) (lf 900805692213452828) (lf 9224065673668950442006) (lf 1252047979033116695)) (node (lf 16845889723) (lf 7896134288639582126104) (lf 16845889723) (lf 16845889723)) (node (lf 8120901705) (lf 127554154201096) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 882790193923571720) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104910) (lf 1116987273641484332) (lf 7453376403172240179226) (lf 8191210140627843104910)) (node (lf 9445588753034933305504) (lf 8855401012569777553438) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 1157560353694859278) (lf 1827025) (lf 1827025)) (node (lf 3490077) (lf 1098955282677137420) (lf 3490077) (lf 3490077))) (node (node (lf 57727112224777) (lf 1135020364117164067) (lf 9002902911963730853926) (lf 57727112224777)) (node (lf 128107132035269) (lf 8855355985369596788782) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478765) (lf 891802896977936420) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457357) (lf 747675606019375118) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 13221601413) (lf 3228003) (lf 7231817309306648477710) (lf 13221601413)) (node (lf 1523886) (lf 1135039055815114787) (lf 9224263857341322543172) (lf 1523886)) (node (lf 42336231399437) (lf 7822320306140008218676) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 1044926383820439590) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365063) (lf 783705504496336912) (lf 1125984577425457172) (lf 87420906365063)) (node (lf 134702859460773) (lf 5829873772398985314328) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948497) (lf 9298122896727891165262) (lf 16174948497) (lf 16174948497)) (node (lf 136904835801273) (lf 675616911396012040) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320454294) (lf 819741998096760862) (lf 9076680872263355498518) (lf 972878685320454294)) (node (lf 12685058221) (lf 7379508363183486566428) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 882794047046451212) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 1098969576328445960) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 1144009971319816227) (lf 9224480007033692536858) (lf 99517413531813)) (node (lf 1026937276964864197) (lf 7600959370658021179432) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638241445) (lf 141303619682324) (lf 15638241445) (lf 15638241445)) (node (lf 3522857) (lf 7453223273088327909388) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1188989886728962057) (lf 3309935) (lf 9224110705267177717774) (lf 1188989886728962057)) (node (lf 3154436111) (lf 7600743184681767469072) (lf 9076707920249398837318) (lf 3154436111)) (node (lf 990906280989769924) (lf 9371864823832450269238) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1675407239156768820) (lf 107762944933956) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 44531361898505) (lf 1143993478645571600) (lf 1044942872669356052) (lf 44531361898505)) (node (lf 135801968320663) (lf 7527028270378879615000) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 9372063014101892137072) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 891790796242665480) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1144001175226703902) (lf 1125982378402873366) (lf 1286173)) (node (lf 17114325179) (lf 9298122869240100470812) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 1157562552583929868) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 127550597431304) (lf 3440913) (lf 3440913))) (node (node (lf 10846928735012546469922) (lf 1135007169977434147) (lf 891802893421166628) (lf 10846928735012546469922)) (node (lf 127007083520135) (lf 8855401018067335692328) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500509225) (lf 88520753250326) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506497) (lf 8560172032700990390284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9887797112474236461066) (lf 3277175) (lf 8560181040999756775438) (lf 9887797112474236461066)) (node (lf 7583703085) (lf 7895918111459421437968) (lf 9076897073632771997770) (lf 7583703085)) (node (lf 114912858300559) (lf 8855364999165921312826) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827109511255) (lf 1098987171535028294) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46732801187861) (lf 1116976278525206552) (lf 1099005860212703252) (lf 46732801187861)) (node (lf 12416524441) (lf 7379535382582227583000) (lf 12416524441) (lf 12416524441)) (node (lf 16577650887) (lf 88520752545800) (lf 16577650887) (lf 16577650887)) (node (lf 8523833463) (lf 134148203380744) (lf 8523833463) (lf 8523833463))) (node (node (lf 52228882915343) (lf 783720897659125804) (lf 8560036932408750424090) (lf 52228882915343)) (node (lf 1564833) (lf 7379517371482252951582) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 909805195020738574) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 639588120148426764) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981531652230) (lf 1080976068271767619) (lf 9076897052742051069988) (lf 1035927981531652230)) (node (lf 48933166964745) (lf 9372026947921477763116) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855486620552901755048) (lf 88521021685786) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408201) (lf 1044912086612508684) (lf 3408201) (lf 3408201)))) (node (node (node (lf 918828892453732493) (lf 3309947) (lf 9076897040647423164430) (lf 918828892453732493)) (node (lf 12483739828) (lf 7379517363785671557136) (lf 12483739828) (lf 12483739828)) (node (lf 5436465169) (lf 9372081006510169096264) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371723958) (lf 1157559260223012968) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 118209782210711) (lf 927827290380328988) (lf 7453223278585886048278) (lf 118209782210711)) (node (lf 2056379) (lf 9371909843336049639448) (lf 2056379) (lf 2056379)) (node (lf 14564384969) (lf 134151224066056) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 84669643309064) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 1144008871808360492) (lf 9076689881661633511450) (lf 270365)) (node (lf 1613893) (lf 9372026940224896368670) (lf 1613893) (lf 1613893)) (node (lf 1810641) (lf 88521021014036) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 7305586270103599759372) (lf 3522847) (lf 3522847))) (node (node (lf 97318121824421) (lf 1080980466318344259) (lf 9002920926362240368678) (lf 97318121824421)) (node (lf 1044949476249747652) (lf 7822347324439237607470) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129722466349) (lf 1044925284308811812) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424597) (lf 1098956382188765198) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 11208351879) (lf 3178857) (lf 693632415188598798) (lf 11208351879)) (node (lf 59926403915789) (lf 1135043453861691427) (lf 9076707919149887209540) (lf 59926403915789)) (node (lf 59928551661581) (lf 9371864822732938641460) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279994892218925104) (lf 1098969579348983846) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113811198713999) (lf 918813493921341456) (lf 90167201529876) (lf 113811198713999)) (node (lf 34638307581975) (lf 9150287705672744402968) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327403610181) (lf 9372026966613175435342) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445854496202495295672) (lf 891789696731021320) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 17044376608779) (lf 918821190502735902) (lf 9224263832052555104278) (lf 17044376608779)) (node (lf 16980091053) (lf 7527091322972686172188) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967398912154) (lf 1157536164304470028) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 3260681) (lf 909834881834975240) (lf 3260681) (lf 3260681))) (node (node (lf 125906229469349) (lf 918833285130903604) (lf 8560036937906308562980) (lf 125906229469349)) (node (lf 1026937276964839556) (lf 9298059825442386935848) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1099005867796758692) (lf 141304022384660) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506477) (lf 9076536751577721241612) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1812062219) (lf 3457393) (lf 8560036925811680657422) (lf 1812062219)) (node (lf 11879702671) (lf 5829873768000938803216) (lf 9224416980828165046342) (lf 11879702671)) (node (lf 990904631520952460) (lf 9371873831031705026614) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136905641205941) (lf 1157560357318737988) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 82209907429036952849072136) (lf 711652308504789016) (lf 1126007667169984532) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 7379481339386699038744) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 10805583880) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366109) (lf 1098956382188716040) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 900812289283219496) (lf 6125057707475405668378) (lf 51129237069837)) (node (lf 12819226783) (lf 9372062967922403770396) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 1157507577135939598) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 134148204101640) (lf 3178773) (lf 3178773))) (node (node (lf 100617059377319) (lf 927843783054745658) (lf 8560199067492894195748) (lf 100617059377319)) (node (lf 127008023044231) (lf 9372026945722454507560) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361843598065704) (lf 1107974029086474262) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195205) (lf 9224254819355742208012) (lf 3195205) (lf 3195205)))) (node (node (node (lf 95117487743109) (lf 3408249) (lf 9224263827654508593166) (lf 95117487743109)) (node (lf 11879702701) (lf 7379454313390888255504) (lf 9224480049914646020200) (lf 11879702701)) (node (lf 122609439694991) (lf 9371864833728054919240) (lf 122609439694991) (lf 122609439694991)) (node (lf 1684415537923154006) (lf 1126008769299300422) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1237015) (lf 1143997876692082712) (lf 135247849947156) (lf 1237015)) (node (lf 67624193450011) (lf 7896107267041817853976) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116066455) (lf 91270269943816) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619870) (lf 738672804676943880) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 86441664234464075638292494) (lf 918828887084204067) (lf 9224119719063502241818) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 7896107270340352737310) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 1044923633766301710) (lf 17114587295) (lf 17114587295)) (node (lf 3195163) (lf 675616911396077580) (lf 3195163) (lf 3195163))) (node (node (lf 22542605918217) (lf 1135019264605519939) (lf 7453367402570055188518) (lf 22542605918217)) (node (lf 99135754491495030974873608) (lf 7600869301964008489006) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 893035) (lf 1107974029354909722) (lf 893035) (lf 893035)) (node (lf 3539273) (lf 1107962482066817036) (lf 3539273) (lf 3539273)))) (node (node (node (lf 17043571204107) (lf 3506557) (lf 747680004065902612) (lf 17043571204107)) (node (lf 1523894) (lf 7600959357463881646096) (lf 1523894) (lf 1523894)) (node (lf 7583965257) (lf 8855392030659290234956) (lf 7583965257) (lf 7583965257)) (node (lf 2039929) (lf 1157562558757945448) (lf 2039929) (lf 2039929))) (node (node (lf 963870386419859607) (lf 1080949679992365084) (lf 9076536757075279380502) (lf 963870386419859607)) (node (lf 4094124061) (lf 7379409283991684235292) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 137449758998536) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 747687700647411720) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 918829986595848227) (lf 9002920919765170602010) (lf 1319069)) (node (lf 1459212463588810818) (lf 8855220874082240544808) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2105561) (lf 91270269943828) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 9076473701182937939980) (lf 3260709) (lf 3260709))) (node (node (lf 128105521160359) (lf 1135023662652096579) (lf 9076843010646034153510) (lf 128105521160359)) (node (lf 1663051) (lf 9298086850338686091310) (lf 1663051) (lf 1663051)) (node (lf 13429734148749316948012) (lf 1098968479837356068) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3473751) (lf 6051207674188580175886) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 13356032135) (lf 3178861) (lf 6125057700878335901710) (lf 13356032135)) (node (lf 11879686309) (lf 1144052852273938467) (lf 9224416979728653418564) (lf 11879686309)) (node (lf 100344827939109294114897932) (lf 9371900851529957670964) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753663295664) (lf 891820483057057825) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 113811198828687) (lf 954842291477438480) (lf 909818389160312852) (lf 113811198828687)) (node (lf 12416639127) (lf 7895918115857467949080) (lf 12416639127) (lf 12416639127)) (node (lf 12544200349672429617172) (lf 9372026969911710318676) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 69827243630651) (lf 1098955282677071880) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1270031589472165898) (lf 954849988058570782) (lf 9076707893861119770646) (lf 1270031589472165898)) (node (lf 4228309039) (lf 7527172387765978988572) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 88520082161676) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 1126007667169984520) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565637) (lf 1116991671687872547) (lf 9224119724561060380708) (lf 125905692565637)) (node (lf 1468216364308684866) (lf 9371864816135868874792) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16577781959) (lf 1157516373765963798) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 7453232280287582666764) (lf 3424565) (lf 3424565)))) (node (node (node (lf 15944059559947) (lf 3228021) (lf 9224119712466432475150) (lf 15944059559947)) (node (lf 12819226767) (lf 7526974222785304559632) (lf 9076897071433748742214) (lf 12819226767)) (node (lf 5436465223) (lf 9371909859828724056118) (lf 5436465223) (lf 5436465223)) (node (lf 134705544077493) (lf 909835987185123398) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114910844559503) (lf 810731500307120152) (lf 1098987168514752532) (lf 114910844559503)) (node (lf 8120639513) (lf 7822230218754297856024) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 141303619682337) (lf 14564384967) (lf 14564384967)) (node (lf 114852675792886373586534460) (lf 84664140333064) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 846764701413228684) (lf 927833887450095656) (lf 8560027925209495666714) (lf 846764701413228684)) (node (lf 516153) (lf 6715398556030482104350) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 747675606019481614) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 5534662810227242549260) (lf 3293461) (lf 3293461))) (node (node (lf 100617059360903) (lf 963880277192015939) (lf 9224281854147646013476) (lf 100617059360903)) (node (lf 1035945575462789254) (lf 9371765739143089799212) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835899593) (lf 738678859909857306) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342661) (lf 9002902897670079692812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552868493) (lf 3506553) (lf 9076707889463073259534) (lf 112711552868493)) (node (lf 11879686313) (lf 7379472327789397770256) (lf 11879686313) (lf 11879686313)) (node (lf 936862535504150670) (lf 9371873840927309676616) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140204444672183) (lf 141300801044554) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 774704902311346204) (lf 7231817313704694988822) (lf 47832447049751)) (node (lf 16845873339) (lf 9371846792941266337816) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 108862456250376) (lf 8120901719) (lf 8120901719)) (node (lf 1153061708849987774) (lf 1107967979624251400) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 87421577519247) (lf 954857684640227372) (lf 882790196608270362) (lf 87421577519247)) (node (lf 2105529) (lf 8855364983772758523934) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 141296774512654) (lf 729169) (lf 729169)) (node (lf 3375389) (lf 891789696731086860) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174537) (lf 963883575726948419) (lf 9076680881059448520742) (lf 31338833174537)) (node (lf 119310502125765) (lf 7600896323561772761134) (lf 119310502125765) (lf 119310502125765)) (node (lf 876619) (lf 747687708901818404) (lf 876619) (lf 876619)) (node (lf 3293515) (lf 9224479999337111142412) (lf 3293515) (lf 3293515)))) (node (node (node (lf 43432789811215) (lf 684626312694005776) (lf 1125982378402168852) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 9371846788543219826704) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448521) (lf 9150666036628746534988) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445145505848) (lf 141303753916524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13745439023113) (lf 1134992876326117404) (lf 9002758787979561713686) (lf 13745439023113)) (node (lf 8389107765) (lf 7379454319987958022172) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 141296639574028) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 1044925280483049480) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 954858784151855150) (lf 9003056027753991962650) (lf 319523)) (node (lf 112713432342661) (lf 7822230227550390878248) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445732885817342951584) (lf 108862456250388) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 7231817308207136849932) (lf 3211559) (lf 3211559))) (node (node (lf 1044936279962468516) (lf 1080981565829988419) (lf 1125991174495895590) (lf 1044936279962468516)) (node (lf 12175202411205714526218) (lf 9150548926545760272430) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523751471) (lf 1125990077601628196) (lf 8523751471) (lf 8523751471)) (node (lf 3408225) (lf 7453160223793056235534) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 9224047654872394416142) (lf 1106053)) (node (lf 12483674284) (lf 1144031961552699459) (lf 891820485607211076) (lf 12483674284)) (node (lf 13826097355) (lf 9372062977818008420398) (lf 13826097355) (lf 13826097355)) (node (lf 1648386740367212590) (lf 1157533967026012198) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 9961593097067841052682) (lf 756683906732064784) (lf 909811792090447892) (lf 9961593097067841052682)) (node (lf 12685058213) (lf 9371873810140984098832) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 9372081008709192351820) (lf 14027432081) (lf 14027432081)) (node (lf 136905775325369) (lf 1157562559697469558) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107194376) (lf 774706001822973982) (lf 8560172038198548529174) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 9371720694350722990108) (lf 12685107373) (lf 12685107373)) (node (lf 1827019) (lf 747674506507853836) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 882796790993436680) (lf 3449251) (lf 3449251))) (node (node (lf 1315075283132653602) (lf 1116988373153112110) (lf 1125984577426128922) (lf 1315075283132653602)) (node (lf 117111747289221) (lf 7379535391378320605224) (lf 117111747289221) (lf 117111747289221)) (node (lf 1884388) (lf 141302814277652) (lf 1884388) (lf 1884388)) (node (lf 3408169) (lf 9224065668171392303116) (lf 3408169) (lf 3408169)))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 738668411462385678) (lf 40134926082057)) (node (lf 846773498580074636) (lf 6862873421732043227152) (lf 8560199086184591867974) (lf 846773498580074636)) (node (lf 121509793849485) (lf 8855337975369133785142) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 1157536168062566468) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354310790) (lf 1134986279256350736) (lf 1125991174495322132) (lf 927837191354310790)) (node (lf 12282290327) (lf 6715371531134182948888) (lf 12282290327) (lf 12282290327)) (node (lf 14832804037) (lf 9372026971011221946454) (lf 14832804037) (lf 14832804037)) (node (lf 16980598971) (lf 738668406630367240) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 1116979577060089886) (lf 9224416954439885979670) (lf 12550643867)) (node (lf 12819325111) (lf 9371864809538799108124) (lf 12819325111) (lf 12819325111)) (node (lf 2072797) (lf 1107974028415385612) (lf 2072797) (lf 2072797)) (node (lf 3293455) (lf 1098989367538040840) (lf 3293455) (lf 3293455))) (node (node (lf 1026919682631049348) (lf 927841584031490102) (lf 9224254832549881741348) (lf 1026919682631049348)) (node (lf 113812943986823) (lf 9371873823335123632168) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 1157536164975558678) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408193) (lf 9224119711366920847372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217707533) (lf 3211639) (lf 9076680867865308987406) (lf 42334217707533)) (node (lf 7583703087) (lf 6198817656675055681552) (lf 1098989367538319434) (lf 7583703087)) (node (lf 6375989319) (lf 8855337977568157040698) (lf 6375989319) (lf 6375989319)) (node (lf 1135041811574325428) (lf 108858899480609) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29139004497941) (lf 927825091357073432) (lf 1107996566926999572) (lf 29139004497941)) (node (lf 12416622761) (lf 8855256894083166552088) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 141296773742600) (lf 14967038151) (lf 14967038151)) (node (lf 1153060609606779068) (lf 111055640625160) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1302559) (lf 1116985074618228776) (lf 7231871359099246788634) (lf 1302559)) (node (lf 1564861) (lf 9371729702649489375262) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 1157532865903755278) (lf 2089183) (lf 2089183)) (node (lf 3293463) (lf 7305550241306580729868) (lf 3293463) (lf 3293463))) (node (node (lf 1035927981531660455) (lf 1135017065582231619) (lf 1098968476817391652) (lf 1035927981531660455)) (node (lf 40136939708425) (lf 9371900847131911159852) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 909815645750247450) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293511) (lf 9002920912068589207564) (lf 3293511) (lf 3293511)))) (node (node (node (lf 774704907479523460) (lf 3219847) (lf 1098956382189486094) (lf 774704907479523460)) (node (lf 16174686353) (lf 9371729694952907980816) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 9298239987019668127816) (lf 5436465229) (lf 5436465229)) (node (lf 140204310192311) (lf 127554154233960) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615582834823) (lf 918820090991108124) (lf 6125057705276382412822) (lf 100615582834823)) (node (lf 12819325083) (lf 9150539907251877609496) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 141302814277640) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 891797393312530440) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843072142) (lf 1135001672419213347) (lf 8560181047596826542106) (lf 8191210140627843072142)) (node (lf 565315) (lf 9371909846634584522782) (lf 565315) (lf 565315)) (node (lf 2105567) (lf 1125988427059118094) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 1107962482066096140) (lf 3359007) (lf 3359007))) (node (node (lf 89462576903014139050622984) (lf 1135020364117164099) (lf 9224263840848648126502) (lf 89462576903014139050622984)) (node (lf 128107668906181) (lf 9150503890549486485550) (lf 128107668906181) (lf 128107668906181)) (node (lf 59930564993069) (lf 1157533966891794468) (lf 59930564993069) (lf 59930564993069)) (node (lf 3490125) (lf 891790796242714638) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 13221798021) (lf 3260771) (lf 7305604285601620901902) (lf 13221798021)) (node (lf 1417261) (lf 1135039055815114819) (lf 8560199085085080240196) (lf 1417261)) (node (lf 59928551710733) (lf 8855337974269622157364) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194665) (lf 1157552658723962918) (lf 7584194665) (lf 7584194665))) (node (node (lf 96216999387271) (lf 810727102260609040) (lf 747687700647411732) (lf 96216999387271)) (node (lf 1098981675520925860) (lf 6198808653873847435288) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761493) (lf 9371909873022863589454) (lf 1761493) (lf 1761493)) (node (lf 9445854497302812360920) (lf 738667307118723080) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972878685320454294) (lf 837756396606275614) (lf 9224254824853300346902) (lf 972878685320454294)) (node (lf 12685058205) (lf 9150395794262824747036) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 1157532865769537548) (lf 1663131) (lf 1663131)) (node (lf 3383707) (lf 1107976775717404680) (lf 3383707) (lf 3383707))) (node (node (lf 95119098552453) (lf 1144009971319988270) (lf 7231871364596804927524) (lf 95119098552453)) (node (lf 954875284611965060) (lf 7822320299542938452008) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443547845) (lf 135250735710228) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 8560027917512914272268) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1006739467) (lf 3342703) (lf 7231871352502177021966) (lf 1006739467)) (node (lf 4228243471) (lf 7822104113566684741648) (lf 9224281872839343685702) (lf 4228243471)) (node (lf 8117504253868195217548) (lf 7896134305132256542774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1675405039931916340) (lf 141300398391364) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175837705) (lf 702645107102547992) (lf 107759387836436) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 8855193843688383250456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854716100) (lf 9372081028500401651824) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084845) (lf 909805195020582920) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15944730714125) (lf 1144001175226966046) (lf 9076897045045469675542) (lf 15944730714125)) (node (lf 12819292335) (lf 9371909845535072895004) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 88520215658510) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 1099005860212703240) (lf 3457297) (lf 3457297))) (node (node (lf 1324083581899038754) (lf 1135007169977540662) (lf 9002902910864219226148) (lf 1324083581899038754)) (node (lf 127008023109831) (lf 9150548923247225389096) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361844068098120) (lf 141297311383574) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522881) (lf 882782500026875916) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9887797121270329483274) (lf 3309943) (lf 891790798793261070) (lf 9887797121270329483274)) (node (lf 3288670225) (lf 8855148803294062952464) (lf 9224471026222716846154) (lf 3288670225)) (node (lf 114912858267791) (lf 9150666026733141884986) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511223) (lf 1157559257941311558) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1243039678521868309) (lf 1134990677302861848) (lf 1108013059601661972) (lf 1243039678521868309)) (node (lf 16711622825) (lf 7527172385566955733016) (lf 16711622825) (lf 16711622825)) (node (lf 14430036119) (lf 141297310679048) (lf 14430036119) (lf 14430036119)) (node (lf 8523833439) (lf 135247849226248) (lf 8523833439) (lf 8523833439))) (node (node (lf 34636696838159) (lf 810742494416699427) (lf 747682207786909722) (lf 34636696838159)) (node (lf 2105535) (lf 8855256897381701435422) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 909815644944941070) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 9002650696090946486284) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 1117004865827602467) (lf 9224471005331995918372) (lf 1384489)) (node (lf 57729259986953) (lf 9372062976718496792620) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150634525732254580904) (lf 141297579819034) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424585) (lf 9003056020057410568204) (lf 3424585) (lf 3424585)))) (node (node (node (lf 918828892453707908) (lf 3391869) (lf 9224470993237368012814) (lf 918828892453707908)) (node (lf 12483739828) (lf 7896026197850478526480) (lf 12483739828) (lf 12483739828)) (node (lf 5436448841) (lf 8855365009061525962828) (lf 5436448841) (lf 5436448841)) (node (lf 1144050661371592886) (lf 1108013062487457896) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118209782145159) (lf 954848888546943004) (lf 8560027923010472411158) (lf 118209782145159)) (node (lf 16845856923) (lf 9372026936926361485336) (lf 16845856923) (lf 16845856923)) (node (lf 16711885015) (lf 141303619682312) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 1098962979258581000) (lf 3162371) (lf 3162371))) (node (node (lf 270361) (lf 810743594935025710) (lf 9224263834251578359834) (lf 270361)) (node (lf 46734412161093) (lf 9372080983420424912926) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105565) (lf 141297579147284) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 8559964867118130970636) (lf 3178789) (lf 3178789))) (node (node (lf 101716168335525) (lf 1117009263874179107) (lf 9076707902657212792870) (lf 101716168335525)) (node (lf 1044953874296258756) (lf 7896134300734210031662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792233005) (lf 1157552658589745188) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473749) (lf 1107963581577723918) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 13355835527) (lf 3211625) (lf 9002704740385986658318) (lf 13355835527)) (node (lf 11068316686594672459788) (lf 1135043453861691459) (lf 9224281871739832057924) (lf 11068316686594672459788)) (node (lf 100344827939109294114947140) (lf 8855392017465150701620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789224625) (lf 1157559255793827878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96217938911367) (lf 927820693310300176) (lf 1107975676205760532) (lf 96217938911367)) (node (lf 65424633159703) (lf 6198817661073102192664) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327672045637) (lf 9372062995410194464846) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 909804095508938760) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 918821190502998046) (lf 8560199059796312801302) (lf 32437673631771)) (node (lf 16980091037) (lf 7896026204447548293148) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 1044923633632083980) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 1044942872669356040) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 927840484519862324) (lf 747687705345048612) (lf 125905424130181)) (node (lf 1630279) (lf 9371846801737359360040) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 725164212468531222) (lf 16577798375) (lf 16577798375)) (node (lf 3522861) (lf 9224110704167666089996) (lf 3522861) (lf 3522861)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 747675610717143054) (lf 5033287691)) (node (lf 97318524477583) (lf 6198808649475800924176) (lf 1098987168515063878) (lf 97318524477583)) (node (lf 990906280989720716) (lf 9371900852629469298742) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136905641074869) (lf 1126007669787672644) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849055752) (lf 756688304778575896) (lf 909835981346619412) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 7600842268271616311320) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856315822150) (lf 10805583892) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727329366077) (lf 1107963581577674760) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127537679366701088780) (lf 918826688060915747) (lf 7231862351899992031258) (lf 85837127537679366701088780)) (node (lf 17114325167) (lf 9372080982320913285148) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 725164211931660302) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 135247849947144) (lf 3195157) (lf 3195157))) (node (node (lf 96218610196615) (lf 1080966172667043898) (lf 909817291930681380) (lf 96218610196615)) (node (lf 1035945575865450695) (lf 9372062974519473537064) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132506789404873) (lf 1157560354231730198) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227973) (lf 7453376395475658784780) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112709673787525) (lf 3424633) (lf 8560199055398266290190) (lf 112709673787525)) (node (lf 11879702697) (lf 7527028265980833103888) (lf 1126035154961088620) (lf 11879702697)) (node (lf 122609439662223) (lf 8855365006862502707272) (lf 122609439662223) (lf 122609439662223)) (node (lf 1684415537923153974) (lf 1157562556476244038) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 30238650343447) (lf 711654505380560924) (lf 137447141638164) (lf 30238650343447)) (node (lf 11585104751533025091610) (lf 8855337958876459368472) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061472918) (lf 141298384551944) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153061709118619838) (lf 882787994900283400) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 86441664369572614550798358) (lf 918828887084392492) (lf 7305793443383040573466) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 9298077834343338311710) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 1157552657113350158) (lf 778333) (lf 778333)) (node (lf 3244315) (lf 738667307118788620) (lf 3244315) (lf 3244315))) (node (node (lf 57727112241189) (lf 1144026463994478627) (lf 8560172046994641551398) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 7600878309163263246382) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8255283307) (lf 1157560354500165658) (lf 8255283307) (lf 8255283307)) (node (lf 3162443) (lf 1125976880844734476) (lf 3162443) (lf 3162443)))) (node (node (node (lf 25839664226315) (lf 3359103) (lf 882787994900283412) (lf 25839664226315)) (node (lf 1482805) (lf 7822320286348798918672) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 9371900864724097204300) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393833) (lf 134151224066156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386017198214) (lf 1080949679992627228) (lf 9224110709665224228886) (lf 963870386017198214)) (node (lf 8389107771) (lf 7526983236581629083676) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 141304022384648) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 882795691481792520) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 918829986596020270) (lf 9076707896060143026202) (lf 1319065)) (node (lf 1459212463857246274) (lf 9150368779262130241576) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1777825) (lf 141298384551956) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 9224047653772882788364) (lf 3309861) (lf 3309861))) (node (node (lf 828759099802173604) (lf 1144030862041055267) (lf 9224416963235979001894) (lf 828759099802173604)) (node (lf 58829174317131) (lf 9371873826633658515502) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788191944845393964) (lf 1157559255659610148) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3539287) (lf 6124994650483552600078) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 891803995751956615) (lf 3195245) (lf 7231862345302922264590) (lf 891803995751956615)) (node (lf 11879686285) (lf 1144052852273938499) (lf 1098986069003436100) (lf 11879686285)) (node (lf 114912724082885) (lf 9298239976024551850036) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153054011328954544) (lf 891820489163980868) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 783713206245908614) (lf 963849490866397200) (lf 1044926379994693652) (lf 783713206245908614)) (node (lf 16577405111) (lf 8855148807692109463576) (lf 16577405111) (lf 16577405111)) (node (lf 12544308438262711230484) (lf 9372062998708729348180) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1702429936701104234) (lf 1107962482066030600) (lf 1702429936701104234) (lf 1702429936701104234))) (node (node (lf 1270046982634954762) (lf 954849988058832926) (lf 9224281846451064619030) (lf 1270046982634954762)) (node (lf 4228309023) (lf 7896107269240841109532) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 76974471872524) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 909835981346619400) (lf 3293453) (lf 3293453))) (node (node (lf 810742502202318980) (lf 1135006070465789987) (lf 7305793448880598712356) (lf 810742502202318980)) (node (lf 1468220762355195970) (lf 7896134297435675148328) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16577781927) (lf 882794047717539862) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 8560036924712169029644) (lf 3359031) (lf 3359031)))) (node (node (node (lf 42332338626571) (lf 3277173) (lf 7305793436785970806798) (lf 42332338626571)) (node (lf 855780697969049742) (lf 7600761199080276983824) (lf 1044946171472969802) (lf 855780697969049742)) (node (lf 5302214727) (lf 9150666024534118629430) (lf 5302214727) (lf 5302214727)) (node (lf 1135043461982748884) (lf 909835985037639750) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 792721505079378060) (lf 819738699561877528) (lf 1126008766681628692) (lf 792721505079378060)) (node (lf 12416639157) (lf 9150395792063801491480) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 141304022384673) (lf 16577667287) (lf 16577667287)) (node (lf 139105067245757) (lf 90162369560584) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 990879889489084556) (lf 954855485616971816) (lf 738675008532152346) (lf 990879889489084556)) (node (lf 516145) (lf 7379481342685233922078) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 747686058359308302) (lf 6375989279) (lf 6375989279)) (node (lf 3326229) (lf 5682236762817187397644) (lf 3326229) (lf 3326229))) (node (node (lf 127005875364007) (lf 1080973869248479299) (lf 1044925280752042020) (lf 127005875364007)) (node (lf 1035945575865442438) (lf 7527172396562072010796) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136904835899561) (lf 747686059164614682) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162439) (lf 9076689873965052117004) (lf 3162439) (lf 3162439)))) (node (node (node (lf 95118293049477) (lf 3539321) (lf 9224281842053018107918) (lf 95118293049477)) (node (lf 11879686289) (lf 9371720687753653223440) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 8855401035659521736776) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 136905775440087) (lf 1157559258209747018) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1252030385236410391) (lf 783712100156727324) (lf 7453178242589612261398) (lf 1252030385236410391)) (node (lf 12685107355) (lf 7822338305145354944536) (lf 12685107355) (lf 12685107355)) (node (lf 5973385289) (lf 141300532297736) (lf 5973385289) (lf 5973385289)) (node (lf 2105473) (lf 1125982378402168840) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 1080958476085461027) (lf 9002893898167406329882) (lf 122606218043535)) (node (lf 1450145) (lf 9150512888952648220702) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 1098966829294845966) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 909804095509004300) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 1080977167783411747) (lf 9224254833649393369126) (lf 57727112241161)) (node (lf 128106595147973) (lf 7600959373956556062766) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255266891) (lf 1157516374705487908) (lf 8255266891) (lf 8255266891)) (node (lf 3342667) (lf 675618010907705358) (lf 3342667) (lf 3342667)))) (node (node (node (lf 43433863553039) (lf 702640709056036880) (lf 738675003700232212) (lf 43433863553039)) (node (lf 11363716799950966136852) (lf 9371864802941729341456) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16174948559) (lf 9298239989218691383372) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955257345633878072) (lf 137449758998636) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945346069) (lf 1134992876326379548) (lf 9076545764274534137878) (lf 48929945346069)) (node (lf 4094009373) (lf 9297915703657241051164) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 725162012774154252) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3318163) (lf 90167201529864) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 963865983540641827) (lf 9076843004048964386842) (lf 1351717)) (node (lf 125908377215173) (lf 7379517376979811090472) (lf 125908377215173) (lf 125908377215173)) (node (lf 876611) (lf 141300532297748) (lf 876611) (lf 876611)) (node (lf 3227943) (lf 7453178237092054122508) (lf 3227943) (lf 3227943))) (node (node (lf 1044936280432255142) (lf 1117010363385823267) (lf 9076897053841562697766) (lf 1044936280432255142)) (node (lf 99740291179273090748661770) (lf 9371909855430677545006) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7583948847) (lf 1157562554194542628) (lf 7583948847) (lf 7583948847)) (node (lf 3440993) (lf 8559964868217642598414) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p42898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fac2508111159603249cb46498dd21b9c6228379186e1bac621862306f61bb462085eb177a0d841ae8201031a19243078e6ca7371b9c3758c430dda31043748c450af215d41b0835d273616942d48b8519d60fcc10085eb0bd2164c5de8c2d031a0de460586490c4a33ba9cec6e70dda31043748c450bd2348402293751631054e06a86e90dce311436f856706c60d3c29083030abe04e41a281530226058c5a8539b8dce1bac62186ed18821ba462285790ade33ac2f585e9177a30b49d593a9273a10dc01d805d00ca29c458c817104a6148418193990e561c143af813902764e6c9d7c4e9275b4ddc56553ab8dce1bac621938f8aea0d8c1ae82bd271d4ea637386eb188630dc3748c450c46339c67793a78b1218fa9ccc03b00ba29c40b89398a74b0dd49d1d2870f7d4e8631084aea73f12d461e539d8dce1bb462086e9188a0de461685e919d54e6e08986e70dd6310c3768c410dd2311436f85790aea15bc1b18357095e05043108b190cfe4e5409788570bd617a43838bbd185a1cb421b805d14e2094c9ccc479016d4e5e58c806502894e5618185210cfe1af442a939390e221ba9c8d38d14e200849c7c11115954e362bc836306c20174062538b8c46138428c867f093e1f9c42a53898eee1eee3fc87baa70f302c0c6828ea70b1c343a85383831a07e29c0c521060604e261acc350a7e2d429bfc37326fb160c3d9937b90c62022692c6e706ae15bc1b18145163234946c6812f1ba64de61758274a6ef15d41b1835d02214dd62b7836306ae0512136c2eb04d94dce1778274a6e30dac01b83fea6df10fc72b536d8b224a6a9b5c5790aea00341f953698ef61c464318710a6cf4b040d9536580a605129b1ce4b1c260d841ae8357069e004c0478daf19d64c7c2ba856706ba0d3c32584b5052e135c1578ac5036629bc01192dd8f0a4b741cf5361899e0efa9afc27b03154d7612e818d26854d6e12e818d03ed4d6626e86e505660c7432883450cfa4ce43d4535189064d429abc56708c14d561a7856702c94d4e0ba81409007157c40184a0a6a30de41f5534d88fa15149a6933f0afa101427983948c3f1bb4244861e9a1f34346878364a69f1bb430f534d8a4614941ca4d739ae635c41b2534b880a116a9a4c7a706894d1e3078608a67f11f499f857ca68b4d1403f807d167d4d165a9807b17bd4d0e0fb82010b3607329a0c18d04014c36986866ca67f0f7422d533d874e002299dc70d100d4ce63838856a66f1a9c28a533582ea14cc032814290071ff43f3c8710fd51c2e38588030abd1e5628e85ef043610743ca88050fcd4cce43c8876a6631d543a1c8670e854cbe0ff801d07e14cb627c86928eaf212c3ab532b9bc637841b253298b160e4a172c2e5264f0a8413a53258b8e1a52991c25d061a0634682cd051a060d92990cdfd1bfe0d9298fc177261e15d41b2531d8b8e18fa3cec13b05021d8442c879ca637166c2c35319861a09741b253178b2610b2084c17702114c56279848306f20fca989cd751aee0d92988c17302ee2a5a933c74924ce160a987c177021d1c8e39188670fb14c362cf859d003e0022985c75b26131fe44365307a4c61f6297fc30325fd4c163bf930390961c923d0c8790f414c06176820ca5ff1b8c290834502761e9c97ec8710ebd4bee1a28835106e1eaa97cc84b10d14bde1ef83b6a5eb088c033429385260a541a252f38b22161a3f8c8790fe12076431881ca5e34b040d752ef9016160a976c7810e8b20ac3a252eb8dda1ba43738c09180a17a45f552e986c20d5c007800d044d2e2e2bc836306c201740604b898dda1bac5c58b870b4e2e22973d2d307394b963fc87c6a5c74aa43bd52e1800a1bdc3ab4ca38dda1bac65147038e061e1296fc78507424b7638187c8a5b70524090808b0eaa4b664338722a5af133c00d80f8a5ab077c67952d38f8e1fe43c146fb8df6001261fc6ed0dd616ac2d68c3e994716ac2d68ca28fb7212c3ed52d186ee4b3e3d986f10ddf1bbc00252cd8baa160a3bcc7030ef149f6002927d03154b2e018812f023e034c3a9873590c61cd2964c1cf03454b1e018812f023d30c630185fd18614afe0be92bea58b08fc10652c387be1722960c5830efa219c40552bf845a06ca95ec6e90dce4aee17686aaa56f177495b52b983ae06c295bc5d51cb94ad60068008a567032c6c652b18b0a1bb437585790aea16641f585d2a55f15d42b7800f095d4ab609780d2a55712ac31f480f901e160a954c8630edd4a9e3a9871b90c61c6a952c36b0bb21be2951d2650fb51bde42586f6a543194c603529f8ca64a763288c96a5371bac374828b0c814a669468402a52f1fe43ee5295802e0022949cdf703ae39b2948c6ed0dd61b9c5db8bb10bfa2dda37cc4010fb61be4947c6f700094a3693687daa51749bc3ec52898fae4a1e43187b2a50b1bac37384cd0cd54a0e1b58582a4e749cc3be46ff8b06204437ec6ff0dfa0012940c013001149fe002927d8ede218c377527b80720854207812f00a149e60be8582a4ef0e8493ac7c124e71bd4379c6f3000949c6405926f90ce1f02936c6f924d720342c152698dd61ba45ea8bf30c4a2fd2933c70310254996425880ca4c7219c3be526182fa06ca92fc6eb0dd21b9c337866b04d61614320525d8552496e2cf866ca4b315e42ba83a307d1) (q (ReplayFast.packedGroup 6 0x1ba464386ed190215e41b18361031a064c5e180c50f9e29fa378c58d0dda1bac2cd81f10b95178637586e7190a1ba464386250bc24db473c45e1a6da1b9c3768c810dd2321c2f086eb190a0adc17e862504ee31cc2c6817f13ae276436f827d0f361c1442a867f09c2139463b8c55255e160c0d285bb10161bd43e0877d10121bc43d986eb0dce32143748c870c4a32f417e8c730b1a275c4ec86ed190215e41b183610b9617240e781f10782031470b8a7f035e06c4129837326b238c41cf83df1c9d31ce37386e9190e39a49b68c439cda1abc620d2bd1ce930de9be8376985b20242c14c2b8b064a8c1ff4c0b94fe2ef601087fc970b1bac3738c850dd2321c1ae83570c42189458cc28f182929c63af88710e9520c65f5807f18e51ff60888ae28fcb005406147d186ba0d5c14747cf825a083c2f5804300e234822e9c5d30b0a17423c6c5a11cfa0a5c709478b99be336c1e28ce68c9320dc3e8441d801600220a9c36101270d740ff40658dda1bac37486e70dbe15d42b78c451882310c0498c2b08ea13942d3841d0c9201945de824d0bd6185441987070f9e1e2c0a983d88f171e2c01d86e726ee2b2c0498c2b0af20d8c1b08023018a29c23c5c6e70dda31040498c2b08ea1bac62185a70dd231140328bbd0bd61b7c126861510621c143c886491cf21894605830106ba0d5c10d817f051d019637386490dda31043758c43012630ac2d386e9188a0d741ab878b0c4a302c0328c2d0bd239a4147872b8dda1bac0cd818d0ba5054e1b684ae80cb1b9c3758c4326ee2b2c15e816f012630ac27286ed188211d43f2878d0076019402e8b1914e2094c9cc872b0e5a1cbc38287070e121d7c3a687ab1002054c082478d8fca1b9c3758c430dd231143c5862518164ddc56582bd0dda31040498c2b0b4e139423a85790ade0d841ab8437044e0db40bf818d07b22e143ea825103d61c343c6478b8dce1bac621937715960af432486ed1882024c61585a709ca11d43748c450dbe15e42b78e790cfe17a442d8c2d0e121f443f283d90f160db421b47e58dce4ddc56580931856008c9c68a708c931b9c3768c410dd6310c0498c2b0b4e139423a86e9188a1b7c3108649177a09342f5861510661c1c42b938f0cfd192632485890dd61ba437680930b9219042cd85d306ba4d6a3c5c03b0dce1bb462086eb1886024c61585a709ca11d436f82bd0cfe215c383878b02de1cb458c805914e2094c05b478b80761b9c3768c410dd6310c0498c2b0b4e13943748c450dbe4e549cb85e914e2017461646498dce1bb462086e9188a1bac62180931856169c73485e9185a17ac5de862109ca192401d805d00ca29c458c938f272d192637386ed18821bac62180931856169c6c386e9188a39a42f58bbd0ade0d8c1b08357044e051458c93ad02fe1b9c3768c410dd6310c0498c2b0b4e139436f82bd018e19fc605885b031a1c245c2878b04a2009c0f5441d8dce1bb462086eb1886024c61585a70dd2311461b8623083a192400692e91a4a2ef49d885eb1cd119261c993290b1e39b220ec6e90dce31143758c43186e188c3768c41012630ac2d385790ade0d741ab841d185a10dc01d8649276239e42f58bbd00ba01945388b1927520aec15b9387170919262b785790dce1ba462286ed1882024c615841d185a10dc01d86eb1886169c1b0835d1cd217ac5de805d00ca29c458c93a905760adc5c29341181510762f4836f1c5d024e37386eb18861bb462086e9188a15e42ba8649185a17a40498c370c4639e420e93a707e5107637586e90b1e18fa049c5790aea024c1f885a527360db437386ed1882192461684710dd231142f4851d0dd6310c36f835d06ae4e7401d841d0fc21f943828709106221cc30a8343049a094435e8bbd170a1884312938681274e6c1c0836d0dce1bb462086e9188a192461685e9197611c428e86eb18861b7c1b0835d07be4e4473485a9170a08040ff85a1039a4e7401d841d275e1f8438287fd0abe024c61ac22300d5024e373857906c60d840618095012630d29cec6e70c9230b42bc836306c203149ce8a70a7374e6c2ba857907d64e4437386ed18821ba46228649185a17a41b1835d1b16044456580fd1b5e4ece26780f6a7231b9c3768c410dd231143248c2d0bd2159c1b1836106ba0d5c1a7801700360eac0b3931f1b5e30f45a880d91595192637686eb0af215d42b7864927220de41f992b10b96162425753918dce1bb46208649170a4e6c3748c450aea0d8c1ae93b30bd64e445de53b38dd21b9c62286eb188630dc31186ed188219245c285a91cd239e49d8c589276119262bc857506c20d7432485a507e60fc40ff837d003a00229d8c6eb0dd218fa324c6491cd24eae2e085bb0b0d4e861bc84ae8c931b9c3768c410dd231142bc85750ade17ac9d58bbd271a29c4324843707e600ec03285a516324ea461b93af27424e5a9d7c6e70dd64ebc62153978dd21b9c62283030a421bb4620847904a605c43758c430dbe0d8c9cb53a98dd21b9c62283030a421bb4620847904a605c43758c430dbe0d8c31184e1272f19fc42a88570e0a1c1c3af872d0ffe04e4059855f02260534039935516a1192637386ed18821ba462285eb177a4eac3758c430dbe15d42b7836306ba0d5c1b68379186e188c27085190c92169433f88550e0a) (ReplayFast.packedGroup 6 0x36c03243b18dda1b9c2bc836306c20ec41d58c95018631a4544802300fa331a639c6e70dda15e41b0836301862a242ba856708da11dc2398c9518d2014c22d842507d51d3e42e88050e9d315667783c71c6121c62d58870986b391421f8e5a982b00540044c0b81d24c3a5f5c30302751e2e15b867e84ff09fc3c58e23079e38aa593ce171b660d741a782af1d060a5c03248738dda1b9c43985a7164d21ce37686e710e631a23c7c5a90f1d2f0e384872e977b1d9c0ac4b9d90f21d9a37ac6f50f820e725c2c6ed0dd21b9c5b785e916d9211e433884690631644320427f8f160f4413f40e78dda1ba437380e7106232ba5acc0c515112c9e2d68bb4963316440d241519772169c0a84ae387a22e5a53fce350816398a439c5a9172d21c60128ce690df1ba437386eb19621bb465785790aea0fcc63685a70046339a41ac6eb0dd21b9c6588651195120ce2af867f26721ffa418c5ed17a11ff637486e70dda32bc2bc836306c2030c0478091181217fc64c479b855e09c2073c6ed0dce039a35cc36106ba0d5c1a78019263d09fe1e38e4483d71bb437585d30dce32b45778bb518d216b40a8c02719cd039e2f485ef1799016637686eb0af215d41b0835d03ee0fac2cd85c880a7014c13f86210f9e00ec0f585a500b21bac3738c850dda320436f85790ace0d841ae86b926ee2b8c0b784e90cfe215c383872d01ce1e6c53f825308f202cc03981f7003a06dc230883081cf1ae40f5827f0b121bb437483610dd60d741a785cb0b36165c32080e7055e09ac00992c481cf0d5c13f86eb03d61ba437686e719022e741288c850b4a188402986df26ee2b8c274867f10ae1c1c3d4816f190e05442f58bc30ade0d8c032827504060bac5f58141063a2c9c181834480a7014c07380088fcb1894959427f80b21b9c3748c8706ae07ac2d286eb190a1b7c2b7836306ba4ddc1478ae3182a09cc27482bd05d609fc0a080c7164d1e6e2bc836306c20d743f281f684ff189417e827f056719fc3cd887110a9039e37586e7190a15d41ae82bd05662b8c03280e7261d1e7600c800882a3054435cc0530011054635c8019002a054235ccceb00b237cc373836106ba1e720a8c1eb0b4a1bb43738c810af20d841b180c314fe094c36f84790c2a20d438488010f5620cc38388571aba32ec3758c850dd2321c2b3835d06ae0d3c6d7931f02ce2b8c5ac84e9057a05440a7867f0abe1ae41a247cf80a6016437686e719021ba4643835706c2089c5e18c7714fe1f3c9ba8b268f3b07dc70981d51739014e02c86e70dd2321c3768c8106c20d5c029879d044e2f0c2f58cea8f3b014c0f585a500b21bac3738c850dd2321c3768c810dbe15d41b1835d00762e146758cb3022217ac5718bc309d20af402a867f14fe217c1298479016e155e386873280a707ac2d280590dd61b9c64286e9190e1bb464086df0aea0d8c1ae83570f3a044457184e9057a155c53f805500a62f0c59385eb1b164e5406386211631155e373836306ba15d40888ae303d60d8402c8557173a07dc2cd802318aa17042c3479d86ba0d8402c86e70aae2e740fb80070dd2321c3768c810af215bc1b18357044e03145e18a7f0bd6348402180ab164e35740a1823b040a048c04f45578dce15e42ba836306c20d742ab80c51815155e37586e7190a0aec0e781eb0b4a01643748c870dda320436f857506c60d741ab800d02224ac457185cb09d200842c48a7f051e01540298c1517862c9c31285eb272907ae02c86eb0dce32143768c8106c20d5c0f582270aae2e742d4879d26d6015462a8ce7004a29fa3cec6eb0dce32143768c810aae2e742d48d8700b237bc004937715c61e746d580fd19cd1e7600c8e0f03aa339a3c7c02119cd155e02c827d86c20d7410041eb80b21b9c3758c850dd2321c3768c8106c20d745e185eb1cd216a41008b9c80b31b9c3758c850dd2321c3768c8103d6002c02c8b9d0b5209f45e181a30bd61634734427d844607aa117d2710b05086e382879b04f9055637586e90c8101660f5800b0dce1bac64286e9190e1bb464085790aea0d8c1b0835d00b2189460a818d178617ac67581111b162b8c07e806b001236bc00980c280b307ac005803b02fe1bac3738c850dd2321c2ba836306ba08bc53f8059164e01bc2908303031a305415b8155018e1ff20aac16d0f3901662bc836106c6030c03981eb007605fc37386e9190e1bb464086df0aea15bc1ae835700b22f0c12685eb060232ec675821b0f1e1e4c38787090ece21cc0888d8b02821af457180fd0226155c6d7815502ba2d62117c0a903d6002c61a41eb8dd61b9c64286ed190215d42b7836306ba0d5c0f585a9173a08bc0c68c15028a2c9c0888ae3018e183c6c547878af215d41b0835d265d178600e81fe845f1b9c3768c8118ee29fc3748c870ade0d8c1ab8bc30bd63484021822e83d71b9c2b7836306ae07ac2f0822f828a2c9a0f5c6e70dd2321c2bc857506c60d841ae8b9d03d603140888a7f15c6008467592bd0d5e33da0f5cc730dd61b9c6428b9d05761bc40bf86e70dd2321c1ab856f06c6051459383030a4205b42ba835d18ee29fc5de86ed0dce320423c82510dd2321c36f8361069e07ac3c387890e0a1c1c437872d0f521af405a834500e608bc11f92ea98ef15e41b183610189178637385e1182a))) (q (ReplayFast.packedGroup 6 0x1640628a8918d207ac14c818d00862f32159c6e70dda15e41b0836300b2031454486e9195e14840b6856f17d601143e7843706f231a437386ed0af20d841b18059018a2a242ba835d0222332c0118aee848b1b9c376857906c20d8c02c80c515121fac3af86e9195e14840b686eb195a15bc31184e105022fac250804506da0912140c6ed0dce15d41b1835d01920a0214cc6e70dda15e41b0836300b20314544857506ba330c011828182222bba0aac6e70dda15e41b0836300b20314544808d0e0a1f843af86e9195e0c0c290816d0ade159c0aa836d06f2014c02284730272106408992bd07ea1452122c4370f9d05562ba856f26da12ba046c6e90dce1bb4657830302da01643758cad0dbe15e42ba856f06c60d843a58855011a30849bb8aef09d20af408281030192031464e8a890042008c5da8c69048a05fc0c68bcd00860a041f98155095d0a06125836d06f2014c2398794848b1b7c1b0835d06ae0a3c10081558c42169433f408d8dce1bac3768cad0e9602349bb8aee811b0adc0b684e9018e040a02cc059011a0022091c6eb0dce497204cc6eb0dd24aaa04bc8590e99016637386eb0dda32b49bb8aef0016003404b8621057a13a436f836106ba0acc10085a50cfe215c38387a910a61c3c3cf858902aa01645b680990352091403280d7063e0a6204bc6e90dce1bb465786eb195a15d42b7835d06ae025a02cc08d0dce1bb4004800d00164ddc57786e9195e1bac65685750ade0d741ab809705024db4310808d0dce1bac3768cad26ee2bbc15e84e90dbe159c1b1836106ba0d3c00682b3040216942c4867f00b2215442b87050e0e1d7c3d4824504ea048c9d9816282471b9c376937715de05bc01d86e9195e044c09193811661091604c86e70dd61bb4656937715de0af40b786e9195e1b7c13581b518a2301417b8319068a09141208a8900aa2f32159c00d26ee1bb437585790aea07ac9b583eb0b3216242e54281a6da02349bb86eb0dd20d841ae86410b1200249b5820103d5085e62a8e4e82831ea41a24099811a002437386ed26ee2bbc3748caf0dd632b42bc85750ade0d841ae8357001600340fb81eb26d60fac2cc85cb0b12025e257828f193a1f94610408f8b161722046c6e70dda025c04c80170026023c0488c95011a368c21f8da704120174203408d8dce1bb404b937715de02640468b6d0122325429f808f180a0c8c00b8015190a169400980730dd632b415e84e902de00ec3748caf0dbe15bc1b183571902035c32580650cfa214c42a870f0e0a1d9c3af8159022605045988521022e2fac62880c704d6308204cc57906c60d84061409785021b9c3768a8926ee2bbc159809718d2008c04c8cc719be1bb437385790ace11842248c9481331bb4375836106ba004c00a8153199e07dc640858d0b2e172204bc281042e1b9c3768a890dd632b49bb8aef057a13a40b786e9195e1b7c2b7836306ba0d5c3c385a50f2201cc0098015013232542368801180a025c5b6853f0e120cfc1258bcd26b6308431280c70cfe2cc442981410e1e044c5de47098dce1bac3768cad26ee2bbc15e84e902de00ec36f835d069e02cc39687090e0e0c7c39748018dce1bac3768cad26ee2bbc15e84e902de00ec36f835d069e0914059872d0e121c1c18e872f90ae019433e864b055d02663c8801500e60a043c385a50dce1bb49bb8aef15120acc10b86eb195a0af4274816f00761ba465786df0aea026404d8b6d180a0c8c1228709016602c42ad847301fa014c0ad93510ece3274387862310a619fa384c6e70dd61bb465682bd09d205bc3748caf0dbe0d74396872f0e0e1c2442b87ab0cfe0d14312830118424d6c5e647918dce1bb49bb8aef15120a0415985750af20fac639935705021b9c3768a890dd632b49bb8aef09d205bc01d86e9195e1b7c64a8791180a01fc1228d4b0166111c21f872f1aa61c24212880100a614742af479186c20d3c1d8c1b7047d0ace00386ed0dce1bac2b3836306c20d741a7801b002e00740b381ff03ee2db42cc858d07621724653933d01b2325403e8d3485031b9c3768a89000e4ddc577816f00762ed4010824f03d60a04383872d016e02c42368073192a4cf46394281849e008437386eb0dda32b415e84e902de1b7c2bc85750e9a1e2442b810501aa0a041f885a503d219f40d4864b19010a0600386ed0dce159c1b1834f267a005c64a8cc702ce01f45b642178dce1bb45448281042e11cc236847700a632546348007267a15e42ba856707d6109422c42818dce1bb49bb8aef04962f341408cca842f1b9c3768a89000e1bac656937715de0af4274803b0dd232bc2ba856f06c20d746598023004231a45da87870b4a34940fb8281179a01ac10b86210c464e8464e42178dd21b9c3768caf060205fc3758cad26ee2bbc15e84e900761b7c33f88550e0a1e4410b428186ba0d8437386ed00422ed469281f702fe008c63487870b4a1bac65682bd09d21ba465786df19764d6c610862505660a02692c6ed0dce159c1b1834f002a00640db8d3102ce301403d8b6c99771ba437386ed195e15bc1b1835d06ae0c0c17e82f716623084628814126b6048c00a81b716da34c403d8c04996705bc08380b70e9a21643964c858af215d41b0835d03fe0fc40f54c818dda1b9c2ba856706ba0d3c26b82af194e) (q (ReplayFast.packedGroup 6 0x1b9c1ae83570f9d11d602c86e90dce31b423a86eb1962139402f83970b4e0f5c3e9880510ba039c0a886ed0dbe0d741ab85990b92162c147876d0f16308a29fc6e90dce31b41b1857906c2030c54580ab04890f6601d86e90dce15e42b79375086e2cdc0228c8681cf1ba437383630af20d8407380c31515085e2ce928481cf039c20e8216848b1b9c374836306ba15d40888af102a21bac658805900460f6467783b11995085e37386e906c60d742ba811115e205fc02f815100b215bc1ab8145042e2cdc06480c71942308c25785930a7e010c0228bd1190e06341bc8bb9048a1cba29fc36d0dd21b9c3758cb100b20d741a78cc307b200846368bb906f24c8c0a5405f81ce002402f86e70dd215e41b0836301862a2c2ba856f06ba0d5c088814515e22cdc400800f0fd6085e67e8ccb015634c2038c42500d1017e37486e700be2cdc01d857906c20d8c0618a8b0dd632c402c857506ba0444578821710020db41ec8c6d0a7e00845dc80710ff914fe663853f19bd0f66274847904a605c42d38023016e0f6439988358f621f52400c6e70dd20d8c1ae857502222bc40a885790ade0fac2578c6d1942008c0648cca842f054437486e70af215d4006800b07d61db410b8c6c80bf039c37486e700120034030805f0fca2f423fecd310a7e35fa038c1510dd21b9c1ae8357166e03240638ca118460de4147818d00e11fae0a886e90dce0d8c2b7835d06ae05141478b37018e308a3f2c6e70dd2321c0a880590bda39e471783b11b151f862ba856f095d1f3e6c3828f04f6308a29fc6e90dce15e42b384490a7d0ec60a886e90dce15d42b7836d09320ec23b6c1510dd21b9c3758cb10aea15bc1ae8357051e12bc398cc230c4e328229fc46119310ec62578ca081cf1ba437380e718da0d8c2bc85750ace0d841ae834f01862a2c1d8801d0036043c0b38af116de008c663807b047e30221d8c0590dd21b9c3758cb101ce31b42d385790ace0ec46ab8e450e62396c22d844119310ec62bc836101ce1bb43758567069e174c23083b10dd21b9c64c853f00b11cc637386e90af20d841b180c3151601643758cb101ce31b42d380071aae339c3b6827f0156164c1c884251a31039e3e786e70dd2039c64c46b9900a1cc2073c0070dd21b9c02c86eb0aea159c1b0834f0bfe302411f86b9037a006400e8af1188a4c3407347cf8af2159c1d384608f3f094c23c80b28a7f17fc60441518a7e1e7c2cc81510b0d1e7e3cf85750af202641f547a78dd61b9c2cb866a8f3f1bac1ae853f02a21bb41b085d30b92166c94d81f681cf135c0734795a6d600223c8c09907d114fe37386e90a7e4ddc57880990d7b1ba437383630af215d41b083f310de31b4545827f002e030a29fc6e70dd214fc61186eb196201641b185790aea0d841ae809902220fcc5788c6d0b4e339c0138bb90402064c004453f82a21bac37482770c8105462c885890a7e054435e80088ebf083c037453f8b1e1ba437383630ade0d5c29f875f028a2f44643814b00922cda0a8c6e90dce1bac658805906c20d749b5937718da2bc410081508d7b16242c886e90dce1e4435e87fd15151e4637486e70b12163c2bc857507d209fc636478f8cde039a3c3c58902a91db602c86e90dce15e42ba836106ba08041f88bb90e5f21c463646bd8dd21b9c3758cb100b20d8c2ba836106ba007400d81f9021e2ee43c78af08a4314845f5872f0d791d9626780f28297052c029475f8af215bc21b40e78dd21b9c41a80e719511d3e0b782bd09d2040c3a7867e8e5f21d4387c8050ec91c1e1b3937e8c2b15e42ba8281877e0ee42cc83f2848b1bb437585990b95039e06d8db6811b1bac374836106ba4db404685850b42166431f81f9001209142bc856f0502039c3e78419870e10da140c56f06ae0d8c0a180590dd61b9c20c82811cd102362b7835706c6050c37386150e0e014c07384191a42023463b8a448e1b16842cc8e0f0e13183c70947078af215bc21b87058b1e161a30ac5870a7f0d841ab8591044d12862d0823e88db1c343b644199b9e34840978d8a863316a415d92fb0c290a0659a85a9160109161b08357044d02be0468a450092297a046c045008e2c1a02cc6ed0dce15bc1b1835700b202340a28b30811b016437386ed0af20d8c1b0835d06ae0d3c04680d5018a4c7c5448aef015e014c0228cc301fa33f20a5c0e71a4102be2bc8059015e15bc21940af8a1e023406a86e70dda15d41b1835d048a1b9c37680af029632740648d6e848b0434577414b8dce1bb41a78567011a03541b18163048a2db2057c6e70dda0d3c2b3808d01aa0d8c0b18b6d02960a040578c9c85031b9c376834f0ace03541b1816316da15d41ae810d15de091606c848f194d02be37386eb0dda32b41b1835d011a03542ba810d15de0af42bc836100b2031454486e9195e0c0c0b686df048a0a043828cfd19961e9c0578344853316340aac5970b0d02662c78098811b0c64046870500b21bb437385790ade10dc0aa8245053232741bc8c6882ab1b9c376805906ae0d840aa8227179a15e41b1804316b10c660aa80590dda1b9c1b0835700a6089c5e680e70092348217bc59307250ace073805283d71344155866e82ab1bb4373808d0e0a091464e875f0566055437386ed06c60d742ba811115de031c610857906c2) (ReplayFast.packedGroup 6 0xd7495a800b03ee4ac25efc17d06d212c437686eb0ade159c28a8bfd17c608a474092cd1016219c3e0877d073e2f7c0d74be397c608225fec36908720e843e08beb9d02219c40592cc97c7101c9c680a2830705f41b486ed0dd60d841ae8357069e082c106827504e6083c114829104ee06640d993210f061df43fc88670f8e1dc41cf818317bf0f040e785d297b715e42b38361069e35a46a18d4b17b6165c11f84611aae08345ef82d30bb6165c6ab836902fa1bb437586e70cde0a442c1880b101a219c42587c10efa21a40d981b10d4a1f942fe839d17c316b46484bdf8962083416985db06d205f437686eb0b06202c406886710961f043be886907420e7c35287e50bf630042d681ae97b735a46b28d4b06d2350c0be8361069e08fc1068bd18bb61b341698bcd8d4a49b44344bc18baa3a025a0c6ed0dd62d025dec70916d92ee61b4817d26cd2e263758153100a2e245b685ab0b5231225dbc60f1b5d2cde0098b36975f4b347404bad992e2fcc5d1c5fd192121c637686e710e22fba5c1c22926cd2dd6617864f19152a263768a8896df0a9c07c4b6d90e61bb437588350d322e2462785ad188d20d637686eb0dd220d2544cbad1946317a439c6eb0dce01644398a890b5631aa5aec36903661e0c3c287f90f461f1c417839d0c12169c2d5929096b316a42d58be2968b03f45554b4198022dd42d68be0966f057407c4b358c1e3a0234ec36924ed1a6e34d869d00bd2cc637686eb166230fc61385a918512cc637686eb17022e0c2d38b7e96034b040d84af186c615d41ae8aef822203c2545cba11746169c5c64a898dd61b9c4398bb694cb1b34305472b8dd61b9c3954a5f8dda1bac5f98bf10b4e2f7a522c4b51b5521d62b3857509ae1bb43738e871cae4dbc6dd84b510e3323c2fe8c888e571cac438864f0c9a2f62438c6e70dd61cac032865117fd2096433882490df169c5d7485586c615bc1ae8357069e09d4157801302ba002442a80a090af204c2c14855a6ca04aa41accab176616b463348058af215d41f84801887e392a3fec585001a0e423f5c5fb14ca01f45a247e58c0617fc02c47d3901a4a0a3d3c17d25e11d9e20787668f3f1bb43738b6316ba17f45a0478f8b0649c41ce476780a61bb43748c6f0bf62f042f58c708ea32f7c62e85fd18ad1c969a28a748def052404580050dee1c921ebc10707ae20d43a8474d8046092c0218cb28e67097c06047318bba18241ff929710591cbe2a386dc8e572f6c9508bfc87df123413380c287db0fb42b983ee862f0c5c363472988f64d2a1a1c1590ece21e4394875d01660d0c09c467f890614942be463b8c7614b4362414582ea051229fc0f5059204421ecc0e90586039a1d8c5610aca10ca122c4ed0a9611f42be415186b20d24250410d8026027a073c4f10219017e39781510dd21b9c3758cb106c615e42ba856f06c20d5c12280c5151605c402f80d526ee2bc415e84e907b221643a68103095e0514073405f8dce1ba42bc836106c609140628a8b02e21cbc3758cb10dbe15d41ae810f15e20af4274886f0b4a0f6442c88570e9a19fc02f8c6d0046336c1d8810680bf1b9c374836306ba15d40878af107b221643a6857906c209140628a8b0e5e21bc3758cb109d20af40b886ed07d6166402f8bb90b9600842c687eb020d017e37386e90af20d841b18245018a2a2c397835d0aea043c578886f07d6017c00b86eb19621b7c27482bd0b4a0f6442c88570cfe1cac29f80088e57005c2bc836106c603142b3835d06ae0d3c0fb823b013e058c17586bd844e081229fc1510dd21b9c3758cb103264abc39843d98dce1ba42bc836106c609140628a8b0e5e01640b8805f00e61cb41ec879e848b1ba437381510aea1cbc2b784af19421ccc02f83630af20d740888af1048a2cdc06480091af6332c00b83eb1afe0f1c636424582a20d7437386e90aea1cbc2b784af19421bac658878f0c4e308c1b1811115e214fc399805f007615e400480170d7a0fac636872b048a2f44545805b0fc91e3e37386e906c60d742ba811115e20544399805f19de363407e92811b651cce397800b0a7d1cbe39781510dd21b9c3758cb106c615e42ba856f06c20d741ab800d001e0514062828f02222cdc5458c2315e2031c6c68ccb0c4e008c650838118d91cbe00486e70dd20d8c1ae805f002615d40878af1002a1cbc3e7858b143a287c37686eb069e1ccc14882af0b2e172c2e487a7039e0f04258878f0fa61e2c6ce80fd19ad1f4e6d180fd19bd1e3e6bb8d7f0f174b740d847338dce1ba41b1835d00be004c2ba810f15e21cbc3e786eb188a1e3c37586e70aea159c26b85970cd91cbe02f86e90dce1ccc3978d87001e0024009937719ce36ac07e8af08e671ccc37486e70dd632c402c85790aea169c1f88c6c8edb10cc1c7473380be005c004800f0f1511d611d820c81cf32840648b3680bf1ba437386eb196201641b0835d00be039c23a876d0f9e1ccc6ab47cf8dda1bac2cc808f87be023a3b6c15108ea3584073876c88eb039c02f84750f9e0f7c29fc1510dd21b9c1b185750ade0d741ab828f02221db42578c2315e214fc6c647cf81ce1e2e37486e70dd632c402c836106ba1cbc399c5a904022ee229fc0cb194111d607386e90dce1bac658805918da169c29f84750e5f05447368def0dd2)))) (q (q (ReplayFast.packedGroup 6 0xd3c22381631b76028414b805716620df421b46b78ade159c04c843d0a2a16742cc835d069e359470c801702a6114c00484070d6e106615784cf09220ee49b584188d6f005c2ce85991ce21bb41b18567069e4b5473e84470c1e058c6db8b811676035c9bb8aae811b15bc2b38099087a14542cc86cd00b2023435acd570457183c6ae408d887a16742cc85750ade0d741a7801708a60024203822b055e133c24883b9070e4dac04684ae845701642cc80650e1a111c14b822b0c1e36aa21ec361069e0bac21e92c4888f0d8c2ba835d099e044407b443d802e16741ae834f05d6083413a8855055e0ebc04e937701e50f2e366806510e6383c14b8daa8527203473e422b8b3a1e346d740998dd21b9c95d809883b71754407409997b602642cb81db05d608ac1e58e5684572f6c04c81db05d609d4148820d0452165c402820b06d208ac70d8e7502fa06cc3c187f90fba143c732936f0bba0fec3b38409078a301471c422b86d22f6c04c81db05d609d4148820d0452165c402822b1c1e05f40d987830ff21f7428785db041630d472d83fb08123014734840b1c5508ae17582750cd2165c4028153041a1ba42bc856710e62e245b686990bf608ac22c809d0de908ae5d285ab18b5076e5ed80990b2e161437686eb0dd2076c72b8e071c8a05f41e582d30526123c31f822a879720140a98e4517be2db2149c5971c8a1bb437482d324be08ae7278e4b101a1abc3078a0e83b72f6c04c8597100a054c32585850dda1bac37486df16ba32fc70d8e7510e608ac258866909a22cc46dd8321166a20d4247863f1d023a142ea86b70d6a208c1148b27087a111c369887710f21fec3d2855f05260f2c0ed8b92964f0da41d08609031e1f0a411c8350dda2d040d592910967188c5d4422b82fa165c73a88050dd61b9c1b1856f0ace0d3c3378291055614540b18e810c1e1754115820b041a083c11481b30f0a1e8c411882f0bea182413fc4090872101a115c5971cea3a0430788350baa2c9c37386eb0cde0aac6dd84b310e614e4148817d06d2192c92f8e850d6a2e0c73a8e810c1e21cc65f86ed0dbe08245a087e5045609fc369840510ee301443c8e390ff60f142af841118a52d761b48bdb0132165c2c286eb0dd20d8c2b78567069e14545ae84b10cd21344247827502c618fc1698bbd1cd2383c736817d10192ef637585850dd218fc4028153177a1bac2c286e90c7e0b4c2ed836902fa2f8c114820317fa20342c1880b10ce1f043be839f035e0f149498e31181f003c0d14bfd82fa16141b485831016219c3e0877d073e06bc1e281d71c5e37cc007839297c70da45fe880b10ce1f045f14b5d86d2165c37586e706c6159c1a7866f05220aac0b186f51c1e05f45ae822903661e143d18813259a39a25aec597041a0b4c92f8e6d1cd220362ed86af259a1a8c97c880c8deb165c40281530dea2d7492f8bbd9c2e384c30786af10692d76402815317791bd62cb880502a61b9c375866f0522176c1b4817d170605f443986e70dd619bc14885db0b2e0834135925f0dea2d042fd8b5c8deb082443985db0fca17f441a86f5080a09fe13f87508deb05f41b48c05181e1abc2c18e3110160f1437a4c0f8dda1bac73c8e2f078a303c3128c64980b1614974839097c70e841cf843904fd2f7e3078e4a964f21cc37586e70cde2a2414885fd0bf61eca434c055044d1ece1b492df24c11d4637686e70ea109fe2c28209014e0294003938d072209fa3b3c36925ce49820c7c84b104d060e14782708297218c3b7818681331b9c2b785670306124404c818f05a60bac10185150296395c7298e071c96176c366817d00be016435285eb10d225b4936414b8b0a1bb42d186eb0aea15bc1b0835d06d2052c009809b080e4d442e981f7253612bc212876717be004c11486cd00be2c9c3578e1302fa4d8a0a5c36906c615bc1ab800917c6050c9bb87b30ece10640a586cd17bf38640be8bde883315e42b7841882971b9c2038095029602bc0294bdf9bae34a45ef803125c11d9e6ed8d2d00621d9a3d9cbe300123014079809d080d1d9e70d817d1d0e1bb41ae834f055e36ec25a82970d3a01942fd8c38831f168c1ae834f041609d41578013031d1d4e3d988630ea50ace93187b48133168c1ae834f0ece004c04c82af1b46395c7298e07052e1b34032418f80122f8c0c7409986d2060c2b78567041a0bac28a82d30412168c24886ed0dd615d41ae8357069e004c157827126b6174c95883c126a20264203828f0872088c1ce87c110ce1d5443282b30bb62f7c604c6cd0d492f7e6eb8d29258e3642159cddb1b2a4b1c69641838aea159c26b80130012168c5f181831cae394c366805f00b2302472541838ace15d426b80130b462f8c00484b103062f7c1598e190d9a017c02c8e13181330145ffc5e900a51d9e5f18bfe85670da40098be300122ffc1148203180a302420385db056610fc1d087c31096209c30586cd1a521d9c73e42b39cc6397436682b2981308a40be8369002610e404e83a10f8e1fe43c181b305222bc2602c6ed0dd615e42b7836106ba10dc1be800f03ee174a5ffc009031e08225fec5db24f1063e1b0835725d2089c0c792b097bf004c5f1800906c20d5c10582730332089a0c1c5670aea135c00985a3001212c470d818305d62f7a5f1c00906c2) (q (ReplayFast.packedGroup 6 0x1f041d0839f0fca0f143b78e34873b15e42ba83e901260e0c3954293835220140a986ed092206ec43986f50d9a0a4c1cc85fb25aa2e4a149c49306d215e42b383b308c2004c004838b1c6a0f149d2839c838320140d4817d0aea159c1ae834f09ae0abc24882710376070431e8293079639c2149c369074a0a4c74148798d2e1f1a437c7e526cd21a602c86ed0dd2313434c8c92900b02342c347c79ca6391472b8bdf0d9a01623d2c28f04e51e3693a839c8e4f1fe439345d1811a1bb437585790aea0d841ae81f707d617423b7c17d0b2637ec73e81d70f191d460bd84188e5715e42ba83f1071d111e25a83a083830d841ae819503f106ee2bc857506fe0fa2049c5790aea0dec1f4408d86ba070404681bb001206e4138819306c2166c100408d83820d841ae808d0b3207fa046c5670af202340398461069e0d8411f8363041208341759355088e024c3b3840717160234039834f06c208fc37686e70e5601f43f58a668e571bb437387eb168d024e223808d00e60d3c1b0823f0ace15e423081c1039e1bb4373897b17ee2fc44bc872b0126165c70c85f925e1024e1b0809303811cae22392bd011a01cc1a78361047e192c39585a50b45111e3f2808d06c207041ae84470ea2165c0ff4751845a3862223c363011a01cc1a78361047e0834175935504124af42b3857908c21bac373856f06ba192c28a840717161d44157876f0f3e193443780ef00124ba4223479f96c601ec543476f96be01ec5424751811a01cc1a78361047e08240e0835d26b609c237bc0350ded1d3e37586e70e9e4a74032474f8c9a194c619472b8ace15e4046807308c21bac5f986df06ba0d3c3258b6d16ba2a24157872b17de035413580e924d22f5455b848f0e9e032c5f6472b8dd21b9c5fb8bf517ba2a2434c8e1b0f66395a0f5c4b5176d07060f585a10ace15e4046807308c2167c2cd8751038239c472984490765070695e81eb0b42159c2bc808d00e611842cd81c11c8a21a473a85db0d9a1dbc11481bf0c16019441692e50e551dbe04685a10b3621a42b3857900e611843738363041a0bac9aa8dcb16c605246d58019054e2bc20e0c1eb0ea216842b38579011a01cc230859f06c615d41ae887307661d9c28793550ede06fc0e08b310ca61bd457784d68edf0d8c046807303d616842b3857908c20ecc3b3850f26aa101c37682090e1a2e2c03f8083149e29242d58a468ea316842cd880483d702340398361069e08fc0f5472b86d21bac373929f0741185633b865887671bb43d283b30b5a16a462b43b38dda1bac64885ab18b10e9643985750ace0d741a784d7055e2abc37a41eb811a01cc37686eb0dce0d8c10483b303d616642ce8e191ce208b438683a51516111473184070a1e2e2c9aa87eb150507ae1d9808d00e615e42b3861503d638642cb84610ede2a2c70741eba57a02340be86150766083437686eb05d607ac2cb85d31ca63a1c1e083690892176c3c741eb8ace15e4046807308c20d8c9aa86eb0dce168c402870d10d2372c3cf814903d636aa30ac3b3011a15e42ba8b3b1c32165c1f88750876721e43e383b3257a1caa1d9c64b06ba0d3c15784cf0036083410483b30c291cae2cc872b0752133c38683cb1ce90ece2c286eb0dd215d42b783af07661244395800904d64ba45ad47c790f2023403986e70af2159c3e384610ede2fdc3668b35a57a386a3e3d2bd011a05f443c864b0412083c10680730b0a1bb437586e90af215bc2b3835d069e0bac59a85d308c20f045b88291055e09ac0d986410f061df43fc88670a2a1f1c3b8840716e612c4077800906fa10f45ac839f1bce393c9af8d7e96e715d42b793a109212dc62b38579011a01cc23092bd0b0a1bac37486e70e562db42248e57091e1b3431f805f180e2fec3118e4e96db2f5c5aec6eb0dce2fdc3278bf290f321e42cc85670af202340398461041a1b9c1b18361257a0bac9aa8b3b0ede386c3cf86cd00f6030c5434b5b8c8212ba5acc5790ade2d06111843690f32cd4325808d257a2cec7078e1b10f21b341d28872967708b4046461580120ee424883810c292cd632585a2964f19643e2884d905621320c5c17b031521ae415886a955f194c5984a8b8dda1bac5b98bf30b522fc2544c6eb0dce2fdc3268bf29507016460385a916f121e637586e70fca08b47078e191c361b3402c8c970b522e9a43bca6700fa2d1a437cb5b00f62a0a434c4491c89215637686eb0dd21b9c6258c89191e322c6468b9f0b521a6473a482396ea323a386c6eb0e191d46039834f06c208fc2b3857908c21bb43758e0f0ede1d4443987a50bfa2f823d2c6ed0dd62a2a3c6c1af0bae4b023b7c4491c0d1c365a08b5916ee169c5b846f58dd61c3437a4767888a1124720470d8dd62a24651886e811b1ba437392bb01191ade43387c104570da41ce408d811a167c2cd86b71ad2355c6b286cd0456016235bc08d0b3e16842c286eb0dd20d8c2ba856706c20d5c1a7823b002a0824106800905d61adc153826b09ae058c3208491013e4abc43446f5951231842d48b908d6f0d74138935d0389111e0318436887b0da41b38e228833062c04cc58326f61dba046c6e90dce4aec04c859d0b3215bc2b3835d069e10f428a86b7011a35a470d801702a6114c00484070832005c00485991cea0d8c2bc856f0ace) (ReplayFast.packedGroup 6 0x38c3a286fa85bb0b741394871890e030a0f6c1ed039121be215839490d30cc40b3486788821a72431c3c1073d216613b864490ab0f1c1cf4815902a0eea425c1e5030d20fe00e81c9039e061a41cc3bb07820dca41bc3c108720eea027c0ab251e1c74027482ba5120dca413c8470cb1208e2c983949043164c0078394902f102c1bb481588720ffa177c2ef04e5204e20783fe9023102c1b943d784ee062a1a1c16d06850c6627383d684a3094418c474d88ee1d32398c36b0e611fae30187ea8a4305b4290480b8dc64e2a3fcc16d25fd043e166810e8f630b1c98c47a38dd64c921bbc36706ed19f6372867c827305b409c413782da04da09dc16d02751b4e37086d2816305c4058437186ce0dc21bac36706e90dce1b383728cf71b9433d418782f6061a1cdc36907350e7e1b4839e831305ec0c4418582f6061205bc171016d02ce0b880b2820f05bc083410382de040a082c16f02091aee37186ba87ff0dac1ff440186d610021fec36b07f90fee1b583fa88070dac20147978f621e5a002c7a300091d263d187488e7f1e8c39f47218f461c8238cc7a30e311d6e3fc875a8e8f1fe43a3473d8ff21cf238fc7f90e3d1c5e3fc87168f3320dc3cc4793906e1e4a3f9c8590fe51fb642c87ec901320ac41f475990561d6239dc82b0e75201e42588208e3b212c38e47ff90ce205a389c8670e251fee43188388fbb218c40a45839022160a2afc8070abd1eb63ff855e8f571fec2af43458f5a0d12380c7ab06890016380800482af05ac0ab415982d6056205ac171016906c60be81b0835b05f40d641af82fa06ba1d0c3690741056e0b5815a8e531514394472f8dce1cba31dc6e90c751f1e375932c862f1ba418b473382f21cca038c00d00e1039e0bb80e685ef003c17b47c182f64d7a3d7c01b26c11ea627993508f23002c97a40c582f2031205fc179017d030e0bc80c2818305e4060413f82ea04fa09ec1750279050e0ba814282cf05cc0b3416382e6058a30ec6ed0c39186e376861a8c331bb430c411182ee0442085c17702151b2637486c88d2b1bac34a46dd8dce1b72349c6eb0d251a4637586908d1f1bac347416182e605820b2c17302c91b6e37386da8db31b9c36c46d78dce1b5a36ac6e70da91b1e37486c68d8b1ba436246c38dd21b0a360c6e90d810fbe0bc83ee87b305dc1ec478b86264cd20f4c1e90f130d143d488590f111e161a2855f26761eba0a5c583029620223bec3450f621eba3b7c017077d17460be92b888c7160c932882688bb118c2b2845c8127024c09185d08ecf08b43a7c4490ded1cae20592a48de3176c53240938ace1744049808d0aea15bc2c3858b0b121bc415384d70deb12bc24846f1812602342c385890ba21bc41ae835703051ad62c682268ba3024c04685870b1a162c2e841eb86d207aa34dc6cd1cc90f2e2128226874b49bc3b841eb82fa1e2a0a9c2d3041e082a049c09302a6381c95e81230f8d024e95e8092832f08ec00a80a68127024c0a981231c1e386c0cb81ea86c70bac10641eb81261bac373808d0cd6054c2ed8e0f09620da42c1880b10ce1f041cf83cf19ad065e37686e902f6377c9b68e171c261abc3078a0c81270e940f58153011a15e42ba8567257a3a1c73a8e1b0b0e1a6c2308d69080e1124049836309ae0a9c00c808d06c20d740cb436386c61bb437583b30dea06d44388a5f0c9a2e8a1d2c15303d62cd42bc856708b215d495e8e871cca4dbc1e58275054e135c6dd8875096a2fbc0da885486c71d3c37586e7104507ae0f586b5011a15e42ba856706c20d742c3869b08c2101c287836309ae006415381978012072c0cb820086c7159c1a7836302ca024c2488385074a1c2600c8b6e874b1b9c1d28709089235946a387670d9a0f1463143a59ce236ac36684b507491c262b3834f06c6059437a86cd1aca375c6db8e3502920f145a946f58dd61b9c02c8c970b4e317234dc08d0476005434d81c88d6b054c7078e190d9a1c2402c443da6121f720f5c1530af2159c22c86b50d2e15d41e58275054e135c21e872b10d21bd40f58a451ce107ae30781eb1cf91d9e6b284b51a691cae3b3843f1aa51bd637486e7191a312c34c8c8e8d6b1bac37385790aea383c70c8e0b0d9a10fc02c8c970cee169c70b879118b91a6e1b0835d047608240c88200887b0d8c2bc83610476005405182050012015406243cb8ade159c1758514874b1b9c02c8c8f08921ad20e0c2270377018c00441b3847600540e641538382054c95e8e5682a7054c046817d03820da495e86eb0dce19b4148866b09622fac0d9415386d2070495e8e7502a612c40dd839f0f82219c405836902fa2eba0ddc3cf19ed054e0d4880503824af474381531cea0da40be849103761bd443986531782160c40588670efa06c40ef8cf683831bac402808d0dce070443c866d052239140d483a50f0a1e8c40981530bb639140be86ed0b0610f42c98de717be075c4a143a582fa06c40ef8cde83670da40be87c10efa0e843f281b283831bac04686e7038219b433584b105220da40be85db074a21bc1d043a58bb60da40be822e83830da40be81c105a61a6c13a820d0b060a44114880b0527498c93041c186d205f40e082931ce20e762ed86cd17990a4e0d4880502a60da40be82930962123c1ce88730bb61b342c1880b10ce))) (q (ReplayFast.packedGroup 6 0xf5a3f0c149006a048499880e48f9f05f496092be8f3f4af474041c1a552062a032c06508721f8428686ed0dd6159c1a78093042e114c0b3879f0a1e07047408dbb1d0e376c2ea803502921fac3e78923124a2da4327864d24ce03923e7ce810baa17f4307808b1cea1c9c3e7858d1c720d9c67e47eb8a1a024c10b806508a61e7c3f081c11b76143c6ed81491d02159c1a78167170a1faa0e0c0650126114c287850d042e1e7c3f08567069e059c37385db038239f46d78dcf0d9a00d40a4892d125e1bfa0e0c06503821b3402c805f0bd21fae20280528383019404984530a1e143410b879f0fc2159c1a7816708721bb43748db71bae00d40a481c11d061abc02f892916d624ac2fe85f90e4e022a0e0c50d0126085c03284530f3e1f846db850f1bae05242b3834f02ce1bb43748589038239c43078b6a8383024c10b85890b22163c2ed850d00ca114c3cf8439011a070471a8dfb1ce20d9c0bd8c2d24d64aa40c79347045208b41048e19041e20fa0e0c6cd00b217a40e080528f3f35746b48d650d9a016402f860f0d5e355c2c48d60856f00d496d41c1880a01963f0850d0a1e07041698093042e101c15b820300ca164c5ac4065975a159c1a781630dda0d841ae8357044e109402e8063014a002400e82af00ca1e7c32786cd186235a43f58b6c8f3f159c1a781630dda38d46fd8d651c320d9c0bd87eb045a339a032c35d069e0abc3cf8064856f102404982170ace0d3c0b1808d0af215bc1ae8357041233bc1df8009077612c42478389078210dc9b58057001601842d2858901420a3c1388291160e176c405805900be1a9415b886d0bd61eec1b98e2e9017335c366880a960f35a471c8ddb1bfe00d41b3817b1745202e6eb8e351b6e37ec6b28cf306ce05ec01a8874856f1bac373805f17762c1c5e78bc7056e033440541c186c20d5c0e085931bce089c10541c18126082c106840716b233bc1b08357041607042034de7884a101a3f0c7e1099e024a3f0c4911bce00241c5808d1bce15e42ba87e10b12024c703c3f307791f863f084909bcf006c04947d38bb21f4a6efc4b10735372e2498bf69b671ffc9774dab89260dd26d3c01d0779368e111800b034536762bc85670476117a2f0c08d06c20d742f04d959cca102c71c45e18bc20eea6c8c0170775363610b8e7c8cab1b3432a4bb7976e17da6c3c17b06d6052a6bfc1d7035d35ee13d8188813302643e08d869aef12c41488d6f88721eca6a9c1d7030e352e97181ae9a8f06bc6a1c70310351be61b586f89a6b0a44698c27704e134b667780089a5305ec5fb4d25a50e0dd267ec82d0b0605ec67e4d218292022a673cce71ac933f66fd86f11bfd33de972822a99df0d841a78017003a08fa673cdd70dee36da66fc86b0d49300e2ed86fe980308b40d74bf7a6fa0dd243bc19904e51e7e3cf8d431aca0a5c69a479f8dce1e7c43b8bf68f3f1b9c3f2879e975b300437686eb0dce2eb25fdc5fb18052fe6426880e969f05f49354ac7958e03645a74bed8dda1b9c5fd8bf90bf62fb2027c02f009d335e6ca86cd1b21333e73a86cd1ce117e62fc8582999700740fb4cc388720fea65fc18719771dc493181b099674bbc3ff85b4996349cc0d846b787fe1adc3ec4c078e321f22600c7e50dda1bac3738c010bf6301a386c70d0fca0eca657d3a3045532b66568ce703ae335a656c1d503ca383a654c2c50d25329e27b84f10921328e29185149943003c1c84c9d84b6187264cc01d0399325e19a8164992b0b340884c9189e613ac1db4c8f8c1e2edc2fa4c8d9a8a351c2be45b18cee16c2645c259018920e62cc88389913154422c4c879b5636a41b24c8589e2044235dc6bb27264d22640c40b080131de14b81b098e712c4636c493092131ae0b180a698cb0c3412a836498c71ab462e4bfd86d62ff262fc6ab0a4e2f8a62ec6770c59316e0d181cf035d30be0078593185e09941c88485269d31661b587a698af0a1c16e4c55a50e205a628c2610c39313e4268780988b166c6224c4da01a0f1c7524c4b852206c2624c3c71dd5311e23f83ba988b07c40e44c3f87a2204261ac7db080130ce1458270985f003c2c9861f04ca09840d14c2b890e1cca614c499102d309e2cc83ba984712c45ae4c2184f63d62602c4cf0f5e0ef423e83bd07c62ef25fed28f17461f6c40a4bf384521bda5f8c491097a2ef25f7c6ab17d70ccc3974be386221b225f0c2c50d212f7e1b99389030d2f761e2837297b708a49304bd783be06c25eac58b07be0e425e6c58f09560e5240ac3c110292f061678690977b140c284857c976f20746164bafa5522dba5d2c4ab09212e8e9678372973f4b941d047d387fe1f6c3e94b8b890a18725c4c47f0c392e0e972839e9703183c2d94b798d22174a5bbc5890b0d2dd600e8b348e431c843de4b7387b60eea5b8c59907be0eea5b7c1d5030d2d7e23d8390966b166459a4b5d887e0e825adc43f07352d1e14b926096774a2c2014b3587be0ef2117c22f073d2cc61b5840b18552bc62c5800d26520e44275852b0af92bbe2778690955f162c2c34a8ba5120ffa544c2d3150f0a4413a4a85878a0e7a541c3cf073d29960078593041e4b245324a678522073c0e54a65881217b41c883c10b65297e1e88ee6949f09dc522c6770c5d21e622083ff25160e8243ac0fd10e7) (q (ReplayFast.packedGroup 6 0x15bc21d842d03c6024c3cf83b3256e1bb43758217199e110c33dc36b00ca4adc3668dfb14fe05ec20844439c72365463e8b99088616b41b944e18126085c3cf80651cc613842c48e5b0c1e016495e869a89c301941d98deb0876389c1b3817b0f3e4adc37686eb0b2a397c2c185d30f760f044f785ef06e510ee04983b300ca1bb4375858b0b1e10ec2708deb1cb6397c10b8e630cee2e145d844e1887601642c781e301260ecc2708df702f614642d8ce850dce1ba4355836b00ca4adc93587db08060bc401c8dd28a331b3410b8e8289c30ecc3cf809303c6162c2c7843b18860dac03292b70dda15e42b386af257a37fc0bd926b185a063c3ee934709c2007400b8cad08be2e82270c229011a072470d81d70b62085c74344b38072100a21dc58b03c61e7c1d98065256e183c2f48def1cb605ec1b58411a51a0fea0f1c0930f3e023421c81e3088a10442c5843b0966183c5b58d5706f63642259c4110872024c04684b3002e0eec1c18008896710ec208858f0b16078c222843901260ecc37686eb1a76355c6b0870d06fe12cc663443b88221f9421c8093011a20fc67783bb070634b220cc6e90dd61bb46558e6d0c4e1f4460f441180ca1bb437485790ade10b420c8053082217ec63f4419883215e42b781e3088a10e4049879f0aea159c1b0835d06ae0d3c205840f191a38ac68780170f2a1c32208c79f0af201942b7842d16d60ecc20c81e3088a0dac3f2843901264adc04686ed06c20d741ab834f17322f944e58cef07760f0421d841126fe4caa208c57900ca15bc21686ed0aea159c0eb844306e61044646444393964df221dc57900ca15bc21686ed13964dfc71544198af201942b7842d03c6024c3cf83b30dda1bac2d285890ba60f043688b6b0af201942b7842d088a10ec22187e508724adc376836106ba0d5c1a784192656102c4e58706883315e4032856f085a0dac95b86ed0a3213845cc8ba90816106228cc17b0a32102c3834519811a15e42ba856f0ace323400b848f077d138637685790aea15bc2b384e118ea2fb4205867a89c30dac37686eb0dbe146420c840b18fa2db415d84e1197a20ca20cc17b1c622db431485ef08311b4622287e508721bb437485790aea15bc2b3805f107e17ec5d98c7f0816378c33dcc8d19b60754208c23b1c05078e3f2843901261e7c1d98065011a1bb43748cb91bd6200402f883f0bf614f46778a0f17660eec1e08b851c4e078c72d85891cbe104464d84991b05104603283b31bd6389c0bd92b71b95078e37686e90af201942b7842d18fe104420986eb19560aec95b85a503c6165433d84930c7a0dd460f87b70302201c2f9467b8c421ba437586ed1956283c02f86df1936190c27082770e16157c42e867b0da21d44109877c970b01942c58e5b03ca338a400c065076637ac21c80930f3e1bb437588010b16163c72d8e5f0c1e1c341bf8ce3096707942598bb08e1b02341dd8cef0e1920063cf80650af215bc216880116d717ec5ff480180ca0ecc6f58e2702f61e7c95b86ed0dd6200472f85950ba60f0438385ef13df0d9c0bd8857185a1de4943818b0c520dd2400c065076637ac71383670af215bc216817b0f3e4adc37686eb0b12396c40085ef173231f42d6937e9003019471383b31bd64adc03285891cb60d9c0bd88570ef2212c671479f8f3e024a231c4630de11e7e3cf83b3100237cc10b8e7d00ca39741b5817b073a0b4c1ae8357092209cc31e828e928b36740e44801876637cc0bd82171cfa019495b8e5d06d6203c42686cd0962196c148839d05a609d235dc01d039517e65fc86548767164c2c886bb1c5e39e41d984991b150ece2c985910aea15bc25783b28b5f251465943b38b26164435d858d1cd201941d985af100239741b58e2f0dd61b9c64f89ef175617e42d58a098f760dd2400c8011cf116be35d85911cf201942c9858d076639a42d788018cee36322d7c6bb0b2638bc0328e5d256e1634734836b0dda1bac5048c2d0fba16bc1f4c3d119d50ece7348e5d0af215d42b3845907d220041d946bb80ca16342c885930d76396c3078b6b1cb6397c37686eb0dd215e42ba8cab106a19dc1f482171cc52dae03285931c4e4adc2bc856f262e164472f858d1cb6183c5b584151a2a1bb437585ef170a01942c68e5b0b22397c04686ed0dd61b9c33b86250c46398c335848f182e066c5e24b6b86ce1bb43758b6b18fa2e644e586230b5a2eb235dc57900ca15bc98b858d0b261aec5e4ce2b08162f1e0298093042e39c43668c408d7716442c980650dda1bac374860f0d76102c7188093177632ac33b821714fd2eee1ae8361069e102c2c98357081e343c2c88e3100ca1bb437585ef042e29fc33b8b8584462f2235dc60f00b20dac2bc80650ade4c5c2c685910b264adc04686ed0dd61b9c36f857516d631f45cc89cb057616b462983e9170a32f45dd8c7509c2146435d8e830cf619ac42e925918de14f421d870a8d770aec36686d1191e0c0412486ba977738c42498bada6fa0dc25c2c6ed13961bac63e86770c4630b410b928706e238d25b6c6ed0dd631f43118c7496d71bb437586e918fe2e6c2d48c8296d30d841ae8cca96b3179c1bb4b07841624a616986a2907f017c37686e917f62fd2405c22904111fae2ea8c2d191e207473885f70b121abc74143d7841e) (ReplayFast.packedGroup 6 0x1dea4c8c17302ee49bc93183a10362036c06e8a96928b05e40b9817715ca28c403e8a9c90bf096c9a7485b878a16cc1158853a5ca206241fc5a1077520d624486189067153c0b0482b8e921f22402c00724de1c4c931839f005a06c425880fb052203da400c32b0a9204a40b147eb8bbe100a3f2c36b25311f46931926f073e19440d847b186264d4a3d1c0c504b208223cfc66317c11e5627786928e1b13442484707859e1e8a376c54d0666199c36c46eb841a0824183825f044d1ba618a86c68dcf13f416881108dbf1b7c022804914b91b7e582804714751b4e13380c48da3077c2da8d4303611a6e27684fb01ed19fe00d84d5077d19ee53881028c2713f434a45e1954a2df40648afa8b8316340d045b184120ca4105457d80de01a412f80c280a7014c632457980a630122bac05315e115be0298bf08acf014c5de453980a619fa122c05304891466029934c89c3014c3d844dd80a64cfa221c0530af90d96029836488774b3c1ba441985a60832208c5f307d3083c58343b398362b040648b1086f700bc37e43618f7621020e0c27703810d761ba938903110d5e1078208869f10cc006842c8297052c1bb427da5de1ffc5c04217a56a10b20cacbc30ec506463ff88470b6a299c32c414b82f64df2091c17d160102760ef81ae8133102c415840081270f04115408da4fe2dba029c0531009017e01a8d2080b30bac105405380a6017c02c85750b8215e42c983f280cb0a9c078405980be014c2e0827c80a7017c0e7806500a639742ea8059041e06446f5817b011a389c1b3814a811b017c02c819106ae0d840498b690245016602f80650af215bc1b0835d00b210b498b858b013a07e202cc09300ca014c72e85d500be073c04680591a2a06546f58215030e4aa410b8b6901320eea10bc06506c20d74705817d03f2162c7138367185906560328e5d0b2616442c681951c4e397c72d84150c1e0dea02cc09300be019404685790ace0d841ae820919de0eec22f8d9d012a01ac00581f680a701642c6806500be02342bc856706c20d740498b690776117c0298209047607da029c06500b2163402f809316d202341dd8217256e0d841ae820f03ee16340328589039e36740298d871bed014e2c6858b00a60d741ab8361069e361c99540538af201942b7858b085a102c02983e90bfa0eca1f4c57900ca15bc2c5842d0b1a16241ae8357051e0dea1d9c40b06d61bac374897517d22f9c616862318a9085e02c858d00ca4adc1b5805f039e37cc0bd8217041e052a10bc05f00b216342bc8065256e073c046856701262da41dd845f041208a411d8c591c25078e954818880b301642c881e280b301942bc856f03c6164c98b8059179239a202cc05900be078c0ca80650b264adc0e783b31c5e0fa41b5808d0dd61ba437384110cee39f433584b10832160c9728b5b042d10664c88625138910462da89c11b65085e10b8e4a8767016402f81e3032a15e4032856f262e164c37686eb0dd215d4307809306f62eec60f8cab0c4e12bc64d437b8dda1bac3748c7f18fa189460940598af201942b781e3262e164c02f86ed1cf238c4307840b00b2272c04985e10a3210e42d841e384fa017a091d2b5044d027602f80650126178404ccd9d0411017e3cf8419013a17b421d805f0c1e078c1d98065256e0dec1b5840b024637bc715817b0b1e026473641238816162c6f18cdb02f6102c1b58065256e215c36887791c722dbc3668e03024638d21bdc79f083202742f6860f0766019495b8deb1cb605ec2c585891c4e397c1b388570ef21f046c1409d887610643cf860f0766019495b86ed0dd61ba42bc856f013a37ac72d817b0b16174c2168e27078227549bf409d8876017c20c85fd0f3e183c30981e301260ecc032808d0dd61ba437386df0af2159c1b5841106f631c45f48b9b1906274c22f83a3013a0aec3358c7b16ae193426e853902d60c946fd867d10a6217c999877d0da6084c3f5437b80ca15e42b7837b0859104637686eb0ba61e7c20c860f076637bc0bd836b03c6019495b8410883310ec0f18093072e1e7c1d98065011a1bb437586e90dce15e42b78cab19262ecc15d84190c9619ac1d185d318ce20d42728e5b0cfa216c32484e118fe10b42c7844289c311bc20583d2883315e403285670dd21bb421d81e31926117c02f80930f3e0ecc2b784190b1e10b463f8a7f0d9a4af46ca441980ca1bb4374836106ae110c63f84e1083200ec20782271bd608545e544e18dd21bac3768cab00be01942ca8a7f0ba619341d18ca488331ba43768bb30dd632ac02f858b09c20dfc1d18c9b194a10643268dfb03ca33ca270c58b002e20d495a8d188887019437686e90af215bc216837b070a162c41a8419193510ee0f180930f3e0ecc032808d0dda1bac2bc856f087610b427084430b2a174c33d8059042e1a6c63e8b9918de0e8c1d38c790c9a37ec67981d5128a386234dc065256e102c53f8de30d9a05ec3688d948cf70f0410b85eb0bd215e4032856f085a014c95b867b257a3a1471c89ef1bfd110e2bc80650ade10ec216879f0b12110c30785e9178d110e22184e10af201942b7843b085a078c3cf83b3256e1a6c2058de302f61b4620586e70dd21aac1b5926b0fb60bc420180391b851a6e1b586ed13961042221c0590b1213841b5857900ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c1474d65839e001c0bc817302ee35945148a9b1ad235c6114807b013e33e26b4ccc1005a4da40d64d65839e001c0b98177198203f467f80f30962357626781eb1a2128266588d0d06b605e40ba835f02ee28ec548802115fa35741148d65052206d40fb8d09032606b467d8b0d0f06032c5044d6582ee05d4548817315ea001c0788b1301ae33fa6aec17502e62bd40bc8a3b000e027c6b48b0899630034660834d06be0d6c1aa800f1a0a32c40e781d51aba3422658c00d198233ec6b280fd196135a603d8cf89963001c0bb8173001a33fc0788291001e0db4457835b06be01945808b8f03ee24d46584d65801a33040078007115e0d6c0bc817306be05dc4608a2915562a6c0fb802d0e261bcc03a89c519f13576006834d06be0d6c1aa800f1a0a06a40038d5d03ca345c6b0c59b155d355e0038d569abb33ec0bb8aab1aaf03f45804b8f800e0d6c0b9817506aa0d7c1a68177171e003c0068d0503ee33ec6608d0903aa2bf459c8aab022a03f40638d0119fe2dec095826b01e12e3e003835b02e605d41aa835f069a05dc6878e0119b2002c6f081f71af2075457e8aab01fa03246cf8b8f091e03ca6a1c17902ea00fc0208a3a9a770f441e28cdc942312045084d2d858e0afc0e54d218932331a68cc3670df9331e1e8867706ea331c2da42db85b60d9268ac15d19fb04ac679c529028929367f1814920fd28c652680d7146133be1608257036a07fa675c36706d6480a671cce304ea339e1958cda99c70cc466dc54902c9335e27984eb0779333e2d0801d0a2a151426383be898719cc33684c30d29332e2b0856d08bd18ee188863a998f1eec40c4cbd88a6101a637c3a318de328429582f6988f187c623934e9973168400e883f077e13b41f94cb389de1a3a656c73f0f7932ae2408ca58a8a118264fc4851939326e2cd81ca8f1312d43c44c998b26069264ac3390aaa0592632c5270d8d260e19986da92f3260c03d89229117222c48c8c651105222e4bc888b0106225a4bcc07b18ca25e2649c6c70c8d311610e8c4497eb166c0f8858d05960b145fa81a4988b08842cd81f10b1a080c62281c7000e0c9c0d282bf06c916c611185b098fb11fc30c4c1b98fa1b6a2d8c209041616c460d4be98a622fa2508c259012a03024efca111926260c30189de992717f42fd897899071abc33b8a1498ff151c35486d898fb0cdc196820c942327a450885ff131931ee4f4892d00fa22aa63cc4f909ea0bda572c32f15c92fa63748be90d8d31d6411840698e3150c22184ed09d60bda637c2450a960bdc27584429047003c2c98823194213cc2a2852308fa110a633c40707760efc5d4c5431751319603f807d1211314e2d8823e9837002c1118da31836314c0d34c598d5e18c2629c30518a52a2e0008581081a2a2c1bb4c55841608241948c5384ae0d92621c533028931063da8374986314bc0a24c1f87a20dca60dc2230016368c16381a69113222445385eb114120fe00e883e982f02ac0154c138d5e30164b388fd0086229a5ffc52b08852fee26a80f697f307c42cd81a317eb001c0e54bf1803a0efa5f6c22104152fa6185820a93cb0c1410549cb88f6117a21ac95913be17ac4f24431886a15b4218495f92be272c4aa85eb13a5257e4af85ed0bd2259a4afc95f0bde28325f3c30904152f962778694979f1c643de4a19899a19ca4ffc3c706e526a64d489ff0ca628625e5c07b11552f262d08c98978f03f40164bc589f63252578c1b904122eec578825f06c92ef62cd8b769777083418382088aa3154436d4bb385be04ac189c31304151e261d0882b01c5079e0bd817d00420ae43c481e697631aa43764baf891a099c30e4bad8cce1cba5d5c6cd0cb52ea627685389743111420142e185c2082a093c309024e4d4a5c2c5a1003a2e125cdc209064e2e661608b68970b0724160820d064e2dae5b5820c96fb0cc40768b6d8a9e059a391c0010b021114045c4030e46022a5b5c20916d30974183836496af12641ba4b1183e22c1e2cd85ce960b16140e44af1838a2b96193820c94ff087410449ef802a2712457c17902ea05f45388a7f0f222b944f788af16022bc466a806519992c06684806519fd2bc60bc817502fa02ac43f88e300ca35ac0978d9691c736fc0978d74915f29c453f817502f21e4457289ef0aee05cc2bd817702fa2c046df8d751a12366c69f8af1025e03cc05088af10fe008c00488e3001e0e8c1f54b0194ba2bee0328d3293df05d40bc879102ee05f44f78dbf1aea342409788af01fa2bc24f7c17502f21e4452e89ee95e305f466a4ae582f205d40bb817d15ca36fc6ba8d09025e22bc43f8af11b3603f466a4af1802634fc0558cd495cb05e40ba8015003227bc6998d6b1b2e33fc666812f015621fa4f7c17902ee27bc6b68cd11a6e340407e80ab10f527be0ba817713de33e46628d2f158304bc07e88ae93df05cc0ba814911ae27bc6608a9d825e33224f7c17302ee052445989ef01fa33ea53fca7102e605dc0bd817d1bba35c46de8a9d002a006453f8d38953b00240bd8a711b7a35c40be8ddd02e605dc0038a5d1a72019453fcd99029222cc07e8cd280cb05cc0bb806494e305cc0ba8a6785d604aa52ec17902e627124f7c17902e605240558882938b08ec04f467f8b3a19fa44ac043112927060ea81af175e) (q (ReplayFast.packedGroup 6 0x2c46b6851100160d6c1aa857102ee02cc310828f0d8a2aec3148ada816702c40bb8175152204dc3b18bc30ec21fb43ae8b9d1ada05cc54d8cb11af20d9c24f85590aba04e40ac833f016504e60b985111b26143c6c085df02ee2a6c457807500fa4a6207fc203080a01b2058c1931962001c2bb856902f205cc2bd857102ee02c454d80ff00ea04e45c789c5191904e60bb817301622a6c0ba8a911962064c07f8115001604e45338dbc827305dc0b980b1153605d45488cb1032603fc08a8139032b29c4668413982ee05cc0588a9b02ea2a44658819301fe045403a82d70256065428d80cd157609ac561831f052a0bfc12581390eba1d8c5ce8bc302b2156c059429582ee05cc0588a9b1576064c005826b15860c7c0038cb1052a05d454880ff022a01d41a68ab30316018c3b88acf0e2611cc0168343039e07940ea853b0a822b5456e8b1f18fe1cb4706419586ea1ed43de87130e7e00b4068824f05f606045598063159e147c2398139032a02ca16bc17702e602c454d8175152232c40c980ff022a01d400381791a6e0b5c17a83750f6a1c4c01681d5138a36fa17ac00702f205cc0bb80b1153605d45488cb1032603fc08a80751a6e027c050851b019a2aec1358ac3063e0bd409c82ff04062aca17ac17702e62a6c1a6875d173a05642a08add0d52154216bc17702e62a6c0ba8a91159a0c6c17a8a090926146c09c875d09222e743d0827502b20b5c2a086970dda2b72504c3750f7a1cfc068843b84ee09ca07fc17702e62a6c0ba8a911182002c00380ff141204ac566811708752826003800b141110ee6de88af08762c6a504c0ff02ee05d454888c1115e0a54504843b819a10ea504c35b06aa0d7c0bb8abb051e09ac5048d99199a2c840fb8bbd04012c861ad835506be0d340bb8aab03ca07546438c9b1b3528260bb8ac302e62a6c46088af01ba2b543778711255228240e78b1b19a62c7c6ee81df052e37b43968df8963f1ae40e54b1b915e1bbc954817902ea2e8c0c5840915f7083c0364a09805a062466946b98aee15a42cf85a109ad03fe0bb88c1115e33646f080ff052a367c3778711005a073c0ea81e51c0238a42cd81cb052221d425883bd1c3e12d41548e32852b05dc0ba8a9102e603cc078848f15a603341358aba81ff05dc0b98a9b02ea2a440958acd022e3702058ccb1000e05cc0bb80b119b203f40108d9f01e603c414880650962336407e8d9f1c0207ac2678e1e8163001c0c9800b141205cc0bb8afb004203fc06483750f6a498c0588ccd01e20a445bd8b1b052a498466a40b18326001c0058a0915f600840588cd516f60a560bc8173170e05cc0ba8294816303fc00381930016282406380c906ea1ef43bc818b05fe1ed49318afb049e008415c817302ea2dec58d80b1052b00d45338cd0816332d40b480b10d720d1414a9260963705e40b9822900ee2c3604f8cc48e5b0d6c1aa859704e20a3c2c486810b9d03fe003819300162bec1278021057228241ad817302ea0d3457a8b49161a33345e980d901fe33541578b7b163e075c325866300ea2c84058867d26721cb2586cb4902e605d40bb80f309622c6c1358b0d01960dd43da84cf24de0e7c66e4b1b82e605d457a812b1636334408d8b7a97a705d40b98af502f22dec03a8b87938a33125bdc367115e05e40ba80050dde2e8c3de92a908120dd403680cb041e062a5a4c17502e62bd40bb80f11626035c6664afb86ce2824457835b02e605d41af81771ae2310457a8afd03ee08042cd8afb036a03c458980d70dde01d40d98d3295f705d40b98af502f2027c584807b198a03f457d4a0986b605e40b9817506be05dc66980fd004236640788a0915ea2bf40fb81b5013e2dfc5844a0982ee05cc66980fd1b3203c4010835b02f20d7c0638a0916f62d240fb81b5013e2f4c5bfc07b1a7128260bb817301e20d6c0ba835f00ca09ac0fb812b170e2ce408b8dbc8327064c5bf8a091981064e66081a919f6355c0c94c41a50e4aa41ba80cb03112c0669287be832705dc0ba8a9116fe064c0bb8ac302f228a40b98a9b1aba2ad40df81a9000e2c041548d271a0a123c6204d0582ee2b541de84b51a2131060bb8cb11a1a2b4c67d8499019a361c008419396fe001c2bb856902f205cc0bb829101e233fc0c981cf039633042cf85a11a4e135c68884b51462008456a4193800e05dc0b9829101e233fc6b28cb11a1a34140c98cc119f603f40168abb0e2603346204d05800e05dc0b9829101e233fc5bf8cb11a1a0d9c457835b02f20d541af834d1a0a33ec6b88a291536037456a848f15a603340c487770dfa01d46b48cf89ae30324063835c9ad3001c52e4d6582e605dc59c80d715552dfe5bf8cfa9abb001c0bc81731ae12dfe0bb8d65198234246588d0d0aee0d6c2b8834d0022360c5bf8d5d1556077c68b858d1b160abc2cb85cf0d0235a26c5cd5d02ee32c40088d0d000e05cc079848f15a612640668d879a460a2c55d4d5d82ee33046848cb10022360c00381730192031c07e8cff01e612c46c380211ab9361e2bb81790ae229dc534828b095d2dfe0bc817716fe2b0c0108a6c9b0732c468680070aee05cc2b88177052203c467f80fd04e20a2c6b4c4af1a4612645694d659a12001c1ad817306aa0d7c0bb8cfb1aca0a440788cff052e349c138819303f2) (ReplayFast.packedGroup 6 0xd7c0fb8cd11b7a101c2048dbf03aa34dc0bc835f069a05dc11f8209045a083c5518a510046056216bc1370a1e37342868dd90bae0a540bc817519a2040469b821700e215ec00080030b420bc420282d71972082c2c3858905a620346e842f1803a04ec6cb85a11bb205e40ba80710aee15a42b8834d080e10e46b686db01fa0bc46ea84cd0b0e12443358633095d0bc60bc817302ee000400186cd08c62a8403d8a3285af00740dd4295820204dc0bc817500e215dc2b4857b0ae2323401a850f1b81085e08082170aee04dc0bc817500e215ec1f587910076143414a80351a72356c6628d67078e175c03b806900ce1024107837302b22f7c3db8d3f039e07944038d550bea17dc2cd860d0d5e17342c48d5e852b143c286857702f205d4038857b07d600ec6de8dcd1bb2053c66885d700ee01a40338409041e0dcc0ac8bdf0f6e36fc0e781e5100e37242fa85f70b36183435785cd0b12374210bc1371a9200d409cc50f1b89040609b817902ea1e440388173016204e4114823b041e143410b8409080a028400b801305720404702829519b904062bb857b07d60d6c1af81f70c3a083c000800305ae33a467a8ccd0bae040467682f11a7633942e987870cea33c425a85f885e30004001937e85af000400183c705ae38442ea937e85af0f1c000800302b237c46fe85d726fd085e0bc817500e200ec2bb857b00d2101c65e843907d601dc10b82b999b237844e08e00842f34ec10b83c71c0a0a564e08de4842f0d542b886c70aee0d6c0ba81770002000c6748cf519a6332467285d708c633c43c3828f095e33b4357827b076505660ea8bde82af143c680414f8a1e05066e283c719a104e60bc817302ea019c0368007080a028209bc1370272353c01a8140827304dc01c803714e234da09bc1370ad205e40b981750af604e422c80a1000e01a40ac814e827304dc0bc8173002e027c52e8139006600e40ab835b02f205cc0ba835f02ee1e440368069041e080c006812b19a207dc6e08dbf1b7a37340ea840b14ae2ab40118bde83c30f1c03b413782f205cc09b809f14ba04e40ac857b0ae2085a0c9cccd03aa36620acc0390066055e5388d00827304e40a7cd13006205065388dc6827315a42b8813914e2145209dc17302ee1d9209cc17902ea1e446f48e09045233840ea81af0ef64aa4176817902ea1e44105820f016504de204817902ea001c00a8017002629c409b820b041a083c11481391b8e382467080311a261e444e08de882730d6c0bc817506be00cc01c8d971a0236fc6688dc50f2210fc2ee81f71b7a0fec0ea89910fb104de1ad817902e605d41af8137006600e46cb8d011b7e33446e280670f22080c0fb8dbd1b9a02940ea85d9087226443ec83fa826f05e40b981751b8e00c468980670f22083c10180a508720d6c1af81f71c12338471e8da51bd202cc0ea89910ee10406000800301ff1abc5db40b39c1233845b78de8816305e40b98175013e0294003840500d102061ad835f040101de2bb817902ea15c40bb80071962064c0058077147628a404080c9018e29dc53484af0c6e18f4247817902e629240bb8a2902ea28ec1ad835506be0d340798a7901b236646668d9f1ae2073c0f281d5190e2c1c6cd408182f205cc03b8a4902ee28a40ba8a3b0326002c658800706b60d541af834d199232dc6bc8d730162123c0408a771ad6146c27180f10166040409b81571ada150409580ff14f904de0bc889302e629240bb8a2902ea28ec0b48115052a2c6c15c81e105f6040c04b814082031da43b592fd012e04ec1a0810281ff199c63f40b386760cf433d813a8103001c1ad819306aa0d341af800b1ae6332403b8cb11af202040ea931303c205e40b98a4902ee28a408080b1196e224c0ba8a3b02d2123c53b851b01662c6c17d813b0e1e0d140a782f4816705d40bc80771476001c058848f14ee146c1a68173149205dc51480d714da045409b875d173a02cc5d68a7d0a820c940ac40b382ea05cc0c9817900ee292451d81151ada04ac664835506b6002c1af834d1ae6001c6588d79010207840bb8a29020215c40a787f905e21b1c53d408182f205cc52481771452035c536835506b60d7c1a68d7314aa0a540fb81b5013e29840408d2e816305e40b98a4902ee28a40798a7901b235aa03bc0070326002c05880b300ee3324010835b02e605d41af817715ea2bf40fb80ff036a03c458980d71ad503fe0ba817315ea05e404f8139161101de0c980b1199202cc010835506b6002c1af834d1ae632c46bc800702e60b5c59c81f7052a05e40b9807701fe0bd64e28d2e81ff05e40b98175006a00dc03c8d6d1b022d4c07f812a80ef05e40b9809f167e01dc69742d79af20d541ad835f069a35cc0bc817302ea15ec2b8829500ea04546978d6d0142027c09582d717be083c036840508590b5e0bc81750812080c036429586ce22bc0bc81750dde2e8c954840915f6061a059c193016232c46bc817702ea2a440b98a9b0166045408b8acd000e0a541b388af02f2080c036840917450a560bb8173153605e404f8ab5027301ec69740b382ee05d4548835503260d6c005835f069a02c46b98cc91962001c09c851b016504e60bb8173153635e41b388af06b60d541af834d06ea1ed494387130dde00b403a81d51a5e297498940b38326))) (q (ReplayFast.packedGroup 6 0x20243ba4c3786ce17642058c3698e331bc2ef85d720b131be82f85d920d530f682a85d7209d2f4e82a904f0d5e2f4a61ccff117f3175c7f54bf189323f8a5efc4991fc92f4e3188841107a210c3dd880725f21de41bb84110bda062a5d1c3c703aa0d72170c22505c1109e21384428ebf126413d8367101e215c0a5873b0ef2102406987c1025a1d7a2d7c9470b5d156e2ea855a95e305e457845f98bb617e259fc36717452cc600c8b3e963f0b0458f408b8bba022a16dc32705b5130e2ce84c290cf00dc43341e782e2079a13ec5d504f915e62ec8b30863316642bc416f82de0c62128c6e504a1085e00682168ec316443b04bd18b2631ba5e1c367251d2ede0bd86fc90f300dc43c474d89ce1d32290c3030a412eb61b48a688f4729bc3d14b85970a2f2253bc23314fd111e1b484469047005453b41fd8b22208a0fdc1fd06b207ea396c3e70e592e762c68bf88fd700e43f54b118b1a2c42087c177021d2c6600c8b18960f0cb4583454f8662153a31bc4f50c6d04ee00d813a973316845f84b8f8b42369a383c36919d5184e27c870685a30b44309479f89de1e7a369c48d0da51ba61968c7e8a6314c43744b878b26328218bc535062d1f463e885b496f70d9c5e8827296cf0f441ba40c1890203025b2c3150a5a1b1a5a9c5a10b0d0a362c8828d03412cfe1538b3f169334b41384b3f854e09c413a8305051d1ece224822d0f652c8616c87f8963f0cbc12b836505b209cc270820a963712d41cf4b198b3e0ab40e64b17855609c2589c585083e0e44584c47d080d2c1e354874b8a8e1b6a2ddc35b06be16ec0dc81fe8abf183c6d644778fce1d2a05bc02308ee02dc2af4af3835205cc0ba835f069a01cc116823f15e52c0e3fd8630960305cc0bb800701e5064633b819095f7167c2c34af98452029257ac34d06be4b12576cd010156334256ecdc10aee15ec0a087f387d601da3d6c8250c0d03fe2eb80fe8cbb371c6e6817902ea102456e840b00da1e445758dc0816f4e142ab80b6820f15a41a6865d0db902de083812f016d12ee3d687f309752bae0bc817506aa0d7c113800d00d12b766e38d01081e373256dc6330d292b3e15f82ae959b29a43e4822a9577335c2214ab584aa089a559c52926a5293652690728f6314a43d84ab1a27e05248134aad85b2082a555ca671c0d04763ab811c845f0da41e2822e95470b2453ec4f7022129de11d81c8824b049409e454f81da153c0b14637859618dc34a4a6f84be0312536c035000929a60be80049383177401b89c081171114116808a94cf0ef423e83be94af1794318439b96020e6a514c6c506162fb2504c525086527163ff877093830dac222929890df149417b848318e1208e14586468ff308f411a83648f430034437478f84e61da615f82748503158c2b282808ecb0b4c1054763880a208a3b0c327034e2e6458c475d807210fc5ae928b0fd50fde1b983f704551cb625193288e1f1754616467b8e761dd20a5c367029515762cb8aae8ab749ac0c793468ab316641ef858b0b99024e04983908a3708540c3447383164b8c930441982f205d40058068868b05d40bb8ab101922c0a1a1c17902e627ba1a0ca711b7d0cfe19f802f006a340219fccf9006234da19dc5db0f4d0c6e1458b1885eb08a420c42178ae215ec2b48577191a00ec1f98cc507a201da0abc5d5191d053e0b9817718722d9406b8aea827305cc0bb8c3d16ce035c5764137896203ca080c013014100f609b8101042e04e42cb803d080e15ec2b88aaf086d00f609b815705ae085c09c8597020200040018439007a3444660850d1a562abc2ed8d0d078e1e3a01ec137080a00c409b815705ae085c09c85970aee15ec2878aaf07d637040a7803c82af04dc0ab8031005e05620abc101026e33e401a8156827304dc18d810102ae00bc0ac82d7027205e40b989ef0aee15ec1f8833b007a101417a433d9556036459c42f586be0d6c0ff857b269e15a41a6850d0a1e1b6c6e48dbf19a2077c17a433b8a1e37241e78cd0807b05e40ba8d4314e600f458e431fa5a608aa18dc101026e05e40b98035006233e416b89ef006234246888d170aee0d6c0b981750af60d7c66081ff07e2077c1e78afd022a2ce217acb97171a17ec5c94217820204dc2b4817902e60d3410b8035006233e416b89ef0a1a34ac36c8d091a22349c2bb856906b60d3436682f5002633fc15784d7052e4e7a17ac17902e605dc001809f014208a421c86f1105a20bc9728703088e498467f82f1852203c210bc101026e05e40b9817702ae00bc0ac82d713de143c6e28dbf042e004c08680f1014208a46bb80f2842f36fc6e28dd50aee15a41ad817902ea0d3415784d71b2e0a5c10b42d782f205cc14ac01708a6028210bc4b514de00f458b41598a1e34da08dc6af093209ec3184101852a085c080813702f205d4038850d02b200d46ad80351ace15dc2b4857b069a1b6c16b8d3f0b42046c6b184cd0b0e369c33585bd07e5046e0b981750002000c366839d0236046457c42d78ad20d3436d8d6706be000400181a9047e0834169839d101a358c6af859d099a161c24886330cd5056609b850f052a085c080817902ea1e441ad835f069a05dc69b8dbd19a20b5c0fb8dbf03aa05642028069047e001c116813b1ada2a8c07e8d9682b30d6c0bc81750f22) (q (ReplayFast.packedGroup 6 0x12640be8493092212c413b836718e230b440788570b064aa4435870325ca062c0c4839f041e07440e983c3074231c410842d58d5e1a8a124c18b0bee201c3b941e984ee0d9c286867d03d2414482a817b209e30f43578c2d101e4aa443583e9031507a633e817b0a1a09dc1b683670b2a07a481c906720de175c61692a90312084e0ea8eb483d3124c24c8495092e07a45fc8d6483d309dc248850f0a1a16940f4817b09620d9c616880f10ae160c954886b0e064b940c5818907420e7c107824903a60f0c108c20b04120b4c11492611fe21a9435186af0dc214f419086b11ab21e120f4c17b09620d9c69e8d41206e402c81e85d70d5e30b4407858325521fec43592e50316062431686a3073e084c10882bb05aa0f1c0f44bd384f2326c810905117a6104a729c189255217746164413882640825e9c2770a1a30f45e94c9b84f2326c61b82771a0a394c6fb4e5b85c21da272bc32f04e91da614782ed0ed12fde1e2836717ed326e13c82771bb605ec1b38c9b1cae052e833850d20de175c0a58c2d101e4aa440e886b031617b42f784109caf09e413b8e539746178c7594c9ba07240dc2868c9b2079376e813901d02fa40a41b38e531bb630b2729c7fb0c621abc286902c9c9f0cbc0294e4b8f920e7a722c3c7167d3906037848700cd38e61938364884f10842134e3588a2131c1404e319d46126475a4e2b864e38aa717c5851c5d38ae1948bc89bf70c249a94b318d4e38aa13ccb3104f209cc138829b1bf60a844578d4c9c5f12f466b84909c570c2c3624e2783ca331a711c4b520552cc659882789c3715842b184ae9c3315b42b984ae9c2f15240b04e13a02210fc8074e0fa0a619dc8264c9b8bae326a598cb3106da09cc138829b1c060c9c2bb8d4c96632cc42bb827304e20a6c1938d4c9b3b0cd40b34b318b0a2cc45ef8d9c9c1709640614dfd9712174a6fdc36d0b2a1614598836d1bfa37ec701c4910a4612ba6fdc271052209cc193829b1a9a15c42bd8dfa9bfb12f41f18b8e9bf70d9c25884c7097a110c6998cc51a5e00f443a4db7866e1b6a6c6c5270d81353616c8d4d04660d926a8c3c71d61353616c8209043e0d9261cc5dd0b052fc695492870ff606241ba85ad0c5d2f7e154827094af0aa433846f5859e1a52177c2a704e109e61b3827909261bd433e817b05de40e482d85dd101e160c42b884d25ca4a5c52b9051092212c426684cf20da400c14b8dcb1756405c288906e94af177421f822b06de0fea177c49914ae0bba5bdc259047d0bbe5ef8b7b093205ec2498367101e215c42684910962133426782ef1b191c2e1b3817b0e150bbe0bd8fe91fbe0a5c6e58bab1fc20bbc7f84b7b8932295c24c817b09260d9c2c192e5092212c47f38b5d1fd1217694b84b28e1700e437f46f58cfa350c37a870b10ba12642ea906690bb17547f5470b82f6124c1b3870b101e213424884b1099a133c8369003052e2eac286906e8e1705ec24983670932203c4268491096213342678fef1fbe0a5c5d58d648deb143437a8c390932176c83746f582f6124c1b386f50b064b9424890510962380c1cf46f5892612441b3817b0b064b9428686f5096210e41d08dfd209d1bd624c8db7080e14042838421088612fc7f88b7b1b1913960bd88570ef2139233ecbf1205109e637a8def0dea30dc6fb836d0b2a34142d2836702f6215c3bc82791d6613960ea8b6f1aae1e9a13cc36702f6160c3dd8375101e20245a792f91b1637ec13c86af09ca18aa209d04b1942413a13cc14b06ce05ec2c187bb06ea11bc40788091942326c20986af1aa2353413c862b04e62dec169867d0d422174367870a9bf7417c650906a9bef370c81949838d9a195a37acdfb1c161bd40bd83670b0a203c2c1814b0e761eec2048375080e0f0428085070896260c6af8443097a0ef4003801b0afa3ad4801812d1fda03f406749838dea052c204850d02f60db42ca8df71ab641ac4c18b7b20d137de1b3817b193609ec6fb8ff08deb1bd4705c50d1c0f17542ed906a8deb05ec1b3858302961eec2048375080e141c23085730dea4144701c3c71d691bd61b3817b0b061eec1ba86f5209e37fe1e38eb28deb052c204836702f6160c28692e50dea37f66fb90548deb101c21c83a1096214041b686f4930713342c284070a1a1404283844b08861a0c33589830ce137ee1b3901d205205f4813850d205a37de40682d304e537ce1e383749bdf17742ea9058898b006c1f184c5077937ae3bb81889bc707540d84ddb8baa409a6ebc25b047d374e20583fa9b9f075c6dd4dcb807200126e1cca1206d32366468a449b770a5c0d88c4f0c2936de6af84991a5d36ce25e84909b5f414424c8fe69b4f17648334a5794ae3fa26cec54309ad365638c881a9b231efc1cf4d8da0da12647f74caf995e0dd26c5c2ed04e5361e9318d83841235de11481ae9ae30dd46b4d3a3073d35962868ff09abb07545b781af1aaf083c4054d4397be40e2692c5230885312e62582709a0b416c650906699d71f7c2004cb985d609ca65bc4d500360ef265ac1890c4e16d2658c2b306e932862ec840b0295295e2ec8fea8bc7326c2f183770f7a1ee43bc880914ae062a2f1c5e70bc6062c6468630993705ec1b3880f10ae052c40487790c6217bc0c54c8f975a215a61bd01d2046409c0be8c36991b) (ReplayFast.packedGroup 6 0x4d7e2c685868edf114c3b74c67802e319a9aec27724f929762ea91b685d3297411d84751046082417481f516d1125613b8494a6b7168c2c35359882a3e8a9abc48526994d562a68db6a6a3173c9a6c2650c39492e2ea924aa69709dc06950cb86ce432a9a3c6810c7d0b562eb82d4a67f176c2ea90d6a67b176c2ea923aa677213c32d4d57a4c64aa46ab53398d9a1a7a99ac17d02f6465a999c17d02f644d2998c26301854cbe2a686d4a65b122c1f94fed86ce3fb2995c3390db94c962ed8c08a5d3176c9745273a4e64afa991c0fd01c54c7e2ed91fca633176c8de531782920482925c5dd0bb6492a986c5dd0bb645e2984d175006e405a97fc2771cf2191297ec757023d4bee2ed85dd223d4bd63bc8d56a5e3153436d52eb806a052497586fa8d130f8c34485c8a51300d40a492890df5216633a8858a5d71d1407252e9901e4b9e4268baaa5c71a0432252e185ae2ea465e52df81fa09dc0684bcf87a2077c5b38bcf178d4b7611181a6a5b71a043354b658c8a2d94320422585be089410252d582924b4e366892ca59f34b402952cd865a1b722d8c5b104461ee2964ca5d04762e12962c6470c7e4b0616587949cfb05f473e52bd841e081295dc61b043a096c10451afa35e16442c69232a53b05ec0eb929ca24344842c690f0a573161426a867095c303f457052b787a22cfa6d5c3c11b554ace2ea9346995b1034656467b81fa19ea358c49904f605ec1b386b0902b102c2ec8814a56303f406852af87a22f1a952d0610b12419a951c9c517014a8626683bea53f48c42c49236a53b49cc600529b88ae113c22148158f764a5c40a83728f6f1edc1bb4d5783ae355a231c5db08c54a660188f48a527369c980820f0452354a948c21500621c8620a812f0e420dda946c17d02f64642945c36725a14a263ac812098cf114c16b8c66a35f46ac2c491aea50b19d4365866aa507101441f8ba9173149e61e780fd03be00b293bc449204549d61628694a4a70cac0b14e699cd2163c2c592528fdf19243f75123a4ea16342c89122a4eb43bc2c490f2a4db49d42c6926ca4eb44f42c49140a4db16448be51c7a4da471a934d269224149c68f9858923f149b62c6859124a5471e8e38589237d49a62c491289cbb39748695247a47e16249234cad995a4ab2933cf910b263eba932d07f00623d5a61acc35014523be097849911dd3fae0a48fea8e431c84028525f8b1e3eba92ec55302c545ee8bd85892305496620a821500a1487e0179008a4331cd495650cb80620012189c2150f810c2609e8309062541462c88f90a09f09849a74fed80621bf23b3c3690ecd3fae25a80e49d0f1e0c9304d478c1e077c6a385b29d0b175437f4e83893209ec2f14e8183aa32ee65d81889cfb00d437f4e798cea16d273ac5d70dfd39c60eb81889cdb075c3bb87831aaf061c6ab8d7e9cd348642c4921e9ccb0da45364e638f6a49bc72fc44904552e6e52e8585047606cc4118b9b08e939762c490ca9cb70f1477e4e538392073416082009c8317542ed91ca9c63075c6bd4cb583ca32d20f1c1e30f7d37ae5db8dea8cf7034433d8d7a9bff0f1c5ab4dfd8ef235ea6fbc4f10215376e9378b5c9b5f0f1c1154da785da082a6b2c5610ada11626acc27b09320344656ccad06ed35460f28c9b13cb27946bd4d4d878e32ba6a1c6710cd60a942a84d41855206ca69ec0fd07a22d9c5e7802c99370f3c0f28bc6986b028419a81628f6f30d43db4279878a4aa494387dd030e2f742f685b284270894556406780ce01ac2999352829709e40a58c9b042534162a28ca29937161400e8d2d06420a3a109c14b042609e261bc4cf0779084e1098493186e124425884cd099e326c6a183671c620c843b48c7109c9326e1b3901d204e408c8158ff502fa17642058297185a203c42b92870e8a1c0c1b981b101c6009c7534c37892212f4263850117a62fe61aa835b051d2f4e21384430896101a109c27706ce084c61b817b1bee2f4c2f190591d660754729421384ee376c64d827702f60db42ca8367042630b419087691c0d084e95492870426062c0c483750cea083c0e783c10ba6082412d8bf8993740e42f19036987b17649be4213a5521fec0c4862f04252fe61bb837508120f046fe840697e30b8c13a832f0419074e033887100dd052e13c814b03a519f6165869484230b24073414b829636bc0a58493092212c41b3867d042205ec703858325ca0e7c1e38e3086bb0f440f2835c8f7305d40bc806688270f146a8414b8296104c0a587b917a7341481447b982961ee413b85e320b210fc6ff8cae8f7309dc811902708160ddc3dc8809042218c4357902c907b0c1413a475f861e0c347208bd285c32024318414b907a05ec13b8367029609dc2f18feb04ee178c6ad850d02f616141708d2d000e381c3af4bd386a60c3c18680c300cd20f61b6859504ee40a469c90270a1a40b435785d70c62210441e87bb100e4be41ba82e1078210440fa82cb0c1a174a4f2c7170eed0b86170820b04ea083415080528d632fc461644978552071a24ac1cf03110fa6105830d051d0c8618689e485c30b8c6a6421185c20a3c17681e9853609d20e9c27917a636bc0f4827706ce350c0be81d32052416c6d38c2d0b06419c95492971902062c01c820f00b2405a0e9cd4303d219f472d8497092a)))) (q (q (ReplayFast.packedGroup 6 0x21b416c88af04e204943fc828523320b5499a412582fa05ec0f482ed016e467416982eb266600040a381210eb621b417182d9115e08240928365050a466416a9196824b05f40bd81e905da02dc8ce82d30b020bac9998001028e04843ad886d0d4a0b64130821f024a3e24847812f11be17f447a40b78a7e07a417182eb115e02dc4008165054e08ec9c8820909c20bba05bc53d03d20b8c16c88af016e08ec4f787230536070c1b2826310451c8e29e80b713de08ec0f482e305b222bc9c8826306ca193e16382708a7b2c1c0f440b783d20b8c16c88af0e4608cc1b2829b016e054400e8b48816f07a417182d9115e1c8c119836503ce0a6c101853f05da0bac4bf80b70a2a09c4165828524b61b0c3278871080d079e14d8019274a09c205bc1e905c60b64457872304660d9414d82b1040608a429f82ed05d60b4c0bd897f0a2a09c416482c705960a14361935324b6079c248864f080e21ec22184d909e626a463d80b721ee45148d98449056d02de370817b275e21fc48c89051106244445988d70a7a092c05b81330e9921fe0a486cd21e921ee20f8e188c9f05ec230872908fe257c55891ca83cf14fc24784d70ae611840f482ed05d622bc2038ba9135231ec370887f0c9e0c9443d8959112e24ec462830103cd21fe48e89051106244445988d701921d3243dc17b149a01f443d887f0192226a4d4c17b205a3fd48158ea71fc61b3407e88d292ff0a6c2b58523092209c426b82cb24b51c8e457897f170a1c8a4bfc1e905c60b6445782a7003203c49c382cd27411c8e4bf87230a7e07a417182d9115e135c1548bdf0b3e19b40e382cb09c231524bfc53f0ae611849d982088e4714fc0f482ed05d60b4c457817b0e124e7c3918439135211fc240847d171e25fc4d8902b21ea450c15b8149125a248e2fe892292ff28144bf85fd13f526c60bd89b11fea2f2c87b49b182f612d489c91b325aa40824d4cb8508c11c8e9cf870902f62e644d4453f83d20bb417182d905d622bc0bd85610a8a151c2a485430a0e4edc39182710a7e065c6678709273e0a6c1b282331353276c4ef8baf111640847118ff48a7f26a40f485450a8e15242a193b70ac60bb417182eb05a622bc999820913622c8429f49b183d215142a385490a864edc391827105da05ec0be829d053e0b0c8739385275926a60f485450a8e4ed2391c1e90a8a151c2a18507276e158c2b282ed05c60b64457826b0e46080c27089a9038e166c30c939a935322bc0bd817d2326277c130836505960a1433791991352380a391c723041126a68cd89a90cee46545578599270a4a3421f89e88e47158c2a181e904d64ee41428e0305b2158417593530a920b2407a8547059619bc1ac849105da18ec2a28507276e159411489b1032e1c8c30e8ab112be28241c381d2936309ac165866f06b20bb4171823f270a26c29dcc1e90a8a151c2a48543276e158c17682e305b20bac16988af06ca082459082330a7e4cca9dbc56305c60b6445793b705060a2c1b28e03043a003c2c993b903454ede2b182e305b222bc13893b5276e0b041b293b984ae09944ef53b7834216442c98e02a76b159410193b398a2277a9d0cb6918a94e5617182d9115e29dc1b2829b115e0b64171827105064e529cfc2a90b3e19ca4edc9db140a180c4bf4acf880e029456789de8a7f05ec0be901d115e08a411f825b04b24e7487392d3273e27a49c28b17055614fa9cfc17b02fa112403e9191115619fc9c252d3925a4b4c48c539d82920adc49692d38bf6248a567c20900ba1b4a4d6c275159e09ca467c7d9104a1bc20f4c20d1cae08349d0939d041a22bc11c8233273e07a41b2464f82f628744d688cf142a035c32790f48e4705ec816914521ee46f40a48722955b0c545564ab182f643c48e48ab125a54ec689f86af22814ebe3669142933b18a4311899ca7434e8410653ad925a234c06c8a04a75308f43a589b1925a08ec457817b02fa0c843fc82bf059226c446980d721ce004c9d2c29d059203c29c2c17b02fa4e129d0c8af273e1e3c3fc539f864209ca9cec23f04aa082a5e5c6cd131a2f2c496539b8a8a151c4ef5399866209d29cbd1df0d5e47629caca7706c9497604f925d01454e4e029820aa72300540e2538f891a4d3a9a4c28304e10bf616c8bec843705ec17e862504364d229c6cf89025e423a9c5c2e31cad14be2979352828714cc0a1538780320a9c0e25385a3361b348ce538185d608129bfc007051609c43b0c76104e5310638881d5188200b29bec491000e163c61e537b865e096c1b2537789f21a3a2bec069090202442be4bf782f62fda3c6c3cf0f194dd629184eb0a86110a61ecc3d07254dbe019840d08014db615f82c50c8130f65d4839497ff0e4c1c884eb17fd204661e8810a4e705f4017927295e31e0c95f406180c2310a0e1c1c315e130e61b58c388ecf05f43b34dcb86d21bf2566c36b1b95093e1b48acc811700dc04541e7849e079a18cc01b06314d1e1fa930c8d13166434442178b4a085a437c86f104114863718520996f16249a344c58b3213120b8c59d196d019600c8064816f05c405b4c818bb232029b5c335047d311e1328c46a6cf2f5c1598b669a83167c6a0536583ae32fa2d8c00b0b614d8e2448c50973700545cd536184fe0dca964c01d25910ba600a859b05d1) (q (ReplayFast.packedGroup 6 0xbac176853f016e067404888af02fa103c20a91f118ea477a123c8fd13a601244b340c1800202bc04881e905d60bb429f80b7033a0b6431086c302f604f417188af043a0d9414180c1194620841388247058a267c4f986271429030604881e905b222bc00080af05d60bb429f80b7033a1884361817b027a31d412380c1090229ba123c17d0d5e4e5c20a88e722aa08c609790a6818323f44e98045114d000604881e905d60bb405b82d90c421b0c0bd813d05c60b4c457800102fa16046838d0b1ef63e9c7d082d50d5e21b443088fd0eb620740908753041e080c10e85f313120d94191824705620a0c4cf82fb0e021e64118807300f60304453475383d20bac176853f016e06744af82090e6711fc64e417b83d20bac176853f016e067404882d90446002c559806e815f02440f482d905c622bc0bd8365043a082404881e905c60b644578365043a0bac01d813d02fa0bb429f80b7033a453c8fe82d3045228443fc825b0e42059481b8b07015e4e7436690fb0e4647ea0bdc17b01220a0c21ac2c504e105ee0f482eb05b200ec09e817d01220bb429f80b7033a1884361914f08720b4c457817b086a31d48ec90a1093204bc965862511f91c864aa889511cd10d60be8ca323d620848ec8a8b081a188c4e9419d8a4a101428a417b83d20bac16c803b027a23e40be914f025e428205bc09103d20b8c16c82eb115e05f40bd80b706ca0a0c138829b053a0b0c16082c5033a080c092819f0b82002c09e843523f643ec8fc91f31f42453c78590a10cee03f40978a94886b02440f482e305b222bc05b836505da0a0c13882c1033a080c0cf800b024a1b0c2e082c5053605ec0be84351f4a3e9c7cf8c831f4510d60f482eb05b2024417188af016e0d94141827105820674101819f001604f409282c3053a0a6c0be843521fa45448518ac11e1910d60f482eb05b2024417188af016e0d94176828304e20b040ce8203033e002c09e81a10b26049436182c505360b4c21a872111fa301402487a3090e274a390c17d0d5e4e5c4ce85ef22aa429c1bb8753258d10d64a789630c4a259a0cec1e905c60b6445780b706ca02441418271058205ec374819d034a163495d89de833b07a416c82ed01220b8c45780b706ca0a0c175827104123194111820f053a2004162829b000205f4003800f033a029c32080bf1116402c81c9037205e3d0c7f284990e4102de41481e905c60bac29f875d02ca024453b821d02f61ba417682d904ae096c12c812525a602dc0058066816f1b0c0be813d10e21ccc05b8959112e10d447580431f4121c60be903d207240dc6098f42905329fc048475d8122087411a820882f707a404882e305b222bc3aa8365043a05ec590820882f702440f482e305b222bc3aa8365043a05ea3aac283053e09c20bdc1e905d60b8c29f81650e4605ec104474d8a4a14520bdc1e9160e0b8c175853f02ca0bb404882d902fa080c9ca823f04ae096c12c92d3024a1b0c0bd874d086a222403e903d20721abc50e85fb14191d3681b814921f505ee0be900b229e1ccc05b8434824b0a2c2c881a0816f01f42fd88a0812314fc0f482ed05c60bac0bd817d016e4ccc048901d02ca04945838733270a1c8c873814912324b4c3018dd712111cce49689e918f6020c5bd898c83870aac3394125816e05ec0be81c321ce07a4175853f01220b8c0b281250e471c3426882ab162e14f655180f4838707a416982eb05da14fc05b809108720b8c0b2817b02fa40748ce9333000216040a482b702421d6c43686a5038611fc49141c383d20b4c17582ed0a7e02dc04882e302ca05ec0be901d266605248ce8581000204843ad886d08720adc352875525b2021c11482090bfa31444bc4125816e05f40bd919b03d21ba421c82e305d614fc0488165203a0bb48ce933305a616049c2892d0d4a052443290e7104a1bc4114807b1156120410484610e66006c02a8008812305f40bd81e905da02dc8ce82d30b02024411481250872070c8cd93850de21486352843d90d620a20e1c1e905b222bc04887f9053e0494583853f038609c4280844d0596110c25f866e824b07a40488b0705b222bc3fc82eb016e4ccc29f817b02fa070c2038501024a0a7c13882cb050a19bc8cc908f26a612fc247842708863e2420f88ef231d04960bd817d016e02440f48b0705b222bc3fc812505da4674169858123364e1449693a90d4a09c44328291053a0b0c42390e711a603645d541c382f605f405b809103d22c1c101812505da467417593330a7e328c28a9193092214a4293852509621d748c884cd270a4ea44eb8901143a27dc4b589a30bde012431480cd0a410246092817d02f607a417680b7233a0bac999853f05a600042c080911946464c24884b10eba464400b84cd014e4e1421c86a5087a100a048c17b02fa02dc0f48b07024a0bac999853f05a622bc0008acf08a6101421c844d251a140422181c3000e024477a853d0f861d5c08f812d00d24e3229ec17b02fa0e8411584b1078e1244251918e83870824107812503d20bac05b933305a605ec000817d013e002405480551f12423c09792c7254e012a092c17d02f607a417680b7233a0bac99982d3000216040a3880102421d6c43686a5024a0aac9c2412582fa05ec0f482ed016e467416982eb266600040a381210eb6) (ReplayFast.packedGroup 6 0x28e6702856902f205d42bd835f069a3524230823f045a2bcc51c807d16152a5637e8af095170f7c9944a7f801e0022536cb0f01922afa530c0051c9529361b3836b1c49268e0028cea87ff0dac20789a307fd29260bc817302ea28e40418a3494770d6c1aa835f069a330468883c71a1d28760b98177143a2b0c54d80dd15a9287650e8c2501b22d3250ec0db01ae2d5250ac9a30805276e4ed88af1c3d27de69989f71989283625a869c940b07c42cd81c693f72b24562864d159527de43a8d2e93e7073c0c68c4a93d319dc36849df8aee0d6c0bc81750af60d7c0bb81ff07e2337451d8a9100422bf24edc8af1c520f3c66c49d78c2a274e426880e939f0d344d649c1845235ba4d8c0db01ba2a624d4c22b000a1f224d1c7db1231267e1b4836b1c79267637e877687970d541af83ca93270d9c24c894e86f734bc6af87c109324e241bb400180020dea118c00104611e36000878c8e5700043954811800220424c6c0012195262600092e892ff00047f649798002323a4bac001256d25ae00092ea92cf00047424963800230e24afc00114d92566000927c92ab0004732494f80024b4249dc0011b9524de0008acc845f000411740ff800203fa37fc0010dfd219e0008866925b00044e0470f80021c3a2adc0010ab51f9600087e483b700040ed47d380021f4a13ec00104f9118e00084628bf300042fc46f980021be20abc00102ad0e76000839c924700045fe4579800215e2439c00110e524760008bc290eb000443a46f380021bca377c0010ddd2466000928e8df7000437d48578002215a407c001101d24560008c2c9213000493545838002160a482c00125dd001600080048def000437b469d80021a72406c001101923e622483a08a270a5c25a87b2811b0db42bd857116820d541af808d044d0d060008c02820305e40b98100832b000468c408d91f200f41b6857b0ae22d04107840900c60024046801d002e006c28981950002002400e8367120a49fc5b78340920b29c46de451380020d7c1ad81f7007a0d9c28989011a723664488814905a62cfc947820d260608a40428023004a4c42480c00106ce05e40b98177167e1bbc9548b6f030e34fc6cd8025004e05245114513800200f41b38cd3198a333448882d312090236000803d06ce083c0bc81730a2627bc0588203011a2414669408d8002023448045138a26000400481a9003e00f41078909011b24540008367011924567228de49213000401e8367041e334c9ae800104e62c5c16982ed19e20e7467a4513800200241b38513198a337466a8019199a29c4668891105a611245f9820c8a27000401e89090a262cfc000803d06ce0f1c7248e751ca924264848dc51a6e050473189fe92130004004803d06ce240400c8909041a0b4c7228d491b42244600092889213000400c803d06ce083c11482030e9e241621d927c8e9f00046f28d390e9e3662480ce0511fb0f1c46948f986da23d62bd8571085923be2bd846091d707940ef8ddc809f000402748e78ad215ec2cc84608e4b05e40b9872491bf26b446bc59d0b0d234e0008b3e918b15dc2b4863f0922197c26b46fd80021bf2459c001251522be69d8ce5078e390a392d3450e4a29840418a488e4b05e40b987249157006c5fd436196ce0d84522467d98f2184c1ef867d015d229e366860481cf0b3407348a189ee042a05bcc85016d226e2b683f0837306e41384853879e16d4429839e912f167c338473988021f6c39c489585161644322488b878a35c2444c32b2731220e00780af16d2069a3c4c0fd0f1120f6154883d17bd125e2cf84968d874e1c0e381c90552007426b45038d86140c364487f89ae380a43dc79517be18dc1458be509211e56349879509ea1242438c1cb04ae0732430d2f9109120a627b84908fd3496c9cf87a389de19f23ccc26301891e5e819843f206114b6275852d0885058619880f702c11e4e0b181650ec7004c07b4761864e0aba0a1c5930345016e02d81428a67121c02d853308651d7617584748ea70bac1b1939304e51c8611182048dd30a2c3b04145861e0512126c2c31815086612687930431106e20d87e90f2e08622c0c2bf1c7108de0038c5a83db08dc0f6453f857e369c72793008a431bc4366852085f72f5c0ef9369255d0ac62cc8586848f12645e7424384e209cc0d281a7053a0a8c5b4423190ea1bec148873b25be09c210dc5230a8e110a0f4c1d51a9606220cec035262d05f615082a702c505ee5cd858682db2aec23040c185c64c9a05bc01901e102be0078c98812347ac8ea84151f390006457817d03d20bac16c82e305da14fc04880b7033a05ec09e80af000205b40608365043a08c410d8fa323f2476c20a895f04ce1c8210dc09103d20b8c16c88af01820d9410e821a846302440f482e305b222bc0608365043a0bb4361821b98aa0492060c1e905da0b646328091050622bc0f482eb05da14fc05b816d015e000416c817b027a06740be80c104e2080c16081250ea647e20b6c19d0ec6328c41040c185060ac40be875504e21ba416082c5053a2004060883123f24d648ed40c193a6239c4c9897513ae24dc4e789150dc605b41928243043502be048939503d100060f482ed05b2188436182eb02f604f429f80b7033a05f400080af0182091c357915505f608c447342fb83d2))) (q (ReplayFast.packedGroup 6 0x1bf43c192610452082410682d3026e29cc660413782f205d40348071011a3362077c10114e205e40ba8137000e004c0778cc519a209c413a803504ee0b4c664816919821e443dc8cd3041e25620b4ccc5006a29ca09bc4b1020204dc678413ba55235ea09bc17302ee03c41488101026e1e044268bab19e904de0b9817701e20a4408b810102f24afc9308229161904c601886fc822f04040328cd4820304040328a710ad205e40b981750ae205dc0988dbf026e00940138a21144604ec08b8e0511c6289c1e38d0905da38040388514826f04041af806506b604dc0fb816914e204c46ee81791aea238c68481d90046031c443803d1bd50766080816900ca29c46df856902f205cc0ba857102ee2a5c08b8aa905da145409d80711c0a0f1c700413780ca29c40988dbf02020f040bc81750f2234246ba88e3006204ec7028369078e1bbc700871b0e6a2e1c17b84090926013401180ce826304c4080806514e215a40bc857b06be0d340bb813b1b8a04dc69b8461047e11241168ab70046298a098c13b026105a60bc817502ee28dc0118a8e826304042b4817902e605d40bb86df0e4a00940ee802703b228845118117144e0bb439192cd1466150419281311bca1e4457841318dc204040b483cd079204c40b987231b261b346c74131826604c43c2472580ca0d6c0bc817506be1c940fb879111b604043e1802306be01941ad872503ee05e40ba8791078229c40bb88b111ca0f1c09b833f02ee05d40b98a8d11622c74377807b0e6a34bc6a280cf09260bda472c7c306be01941ad872503ee05e40ba879102e6344401880ab0dfa35243c180131aee027a3e1c35f00ca0d6c39281f702f205d43c881010782239444087c31afa344401886fd0dde1e0c38d8735009a10240d88b870522387c138836f26951f0e1ad806506be1c943e181f691cb0d7c032835b0e4a07dc0bc81750f22236e3e18af08fe70bb457a47c382f205d43c88a71026e0cfc1b48acf13e6360a392c6df0ad20d6c0bc817302ea0d541af834d0e4a221c51b8a47007a045c37e8a530f060bb439192cd14b61f0c6fc86cd26411f0e0bc817302ea28dc0bb8a2502020f043c88af1078e06c414880f5091e296417b80c91af11c96080817902e605d40bb8023151e2a5c08a87250f222bc408a8b1d026e01ec67c812f1a5d1c966f28b1d026e2dfa36fc03d020207541af806506b605fc0fb81790e4a008c44386de8e4b05dc45b86df8dfa1b7a09bc17302ee04da36fc7770f0606160d881af052208a4104820f1a6206121b8c17902ea0da41b3899f00e2387a080c13b0dbe04046888d7d00ca0dc40808a711b8a04bc4ef8e05006205e40b9817502ee1c946a48013021a03c4114829124c21e0c37e88e5116222049d5802111b51c96032810100e628e236fc10114e204ec6e287b30012004c6a480350e4a1b7a3d9c03b0aee15ec00687f28e4b05e40ba87911bca002403487b901de083c04682711c3e09dc038899f12b11b7e039837102f205d43c881011bca019470281d506be0d6c0fb8b01092201a439487a914aa1b7a1b8c10105e304ec66e41ab91c63422080c1ab05e205cc0bb8101052203d4258839f12aa1f22178c17302ee040414880f10026001c66280651a7e03d4258839f0f7e4aa4138827702f205d43d987910f722b3469c410180ca0bc40d581011a7e25541b8410182e605dc009810101e610e4258803d0d390bc6392836902e605dc17884b1160203d407980130f8600f4379926317ae49840d88d550452073c0ea8d390b1a0694135820c8f872dec0d543718f92397a178c72503d607541cf87c905e20da4538817902ea0dc469c8791067e29a2392c72500ca05cc0bb8cc519aa04de009813705e11ece53882f1067e2982392c37109622c042488cc900ca33540d58035072e0da43928cc10dfa04bc3c1824f24c201fc1148a488e4b0194039817902ea0d7c1a680690e521ea43924371873e1f244aa81ab94e23344538839702f205cc0ba835502ee06ac25880f501e612441488013092634dc3d9878325ca1eec11584390882371c203850d08121ea46ec83711b8201c42558d011b9a31946e880ab0d5e29ea3d9c06514e24afc6df41ab835629c40328dbf05e21ecc69b41ab94e201946df82f11a6e0e7c4e087c326061efc954871102e605dc148827101e209dc0038b4d1a0202ac01581ab171b112404442f182e605dc17849c180ca29c46df817302ee2e3469b82f180260bc44e04b8d8f921c0c3df92a900ca29c46df817902ea01cc19f87911aba36f25bdc0350892093a5aac1d503112d36538817902ea1e443dc8dbd159b083c5664b41800e0e4a59fc4391bbd2c761b48b0f959e06ba0d6cacf03592c2e6e28af19afa04bc68848eb95e223ac7064af38f8a213430a4ac19c0a2b0466a4af183aa077c6f64ad1a55a1cd43774acf8dfa1e0a566c1d503092b2e37e8e869383004c0bc8173021a27040504a75a4de24120f0c5770af60e5c0f04a73a58e1d5c48c41e187d6078252ac17902e6295403e8b388dbf05e40bb8a7515a200845c6407780ee05e40ba86df163a29cc0218bbe958b1b245f74a6186d22982561c4490d392b061e78e0c957f05e40ba857b0ae22e1c3c884329577022498281ae95630b4c16a4a9983aa37aa392c23f0e491ade2ee843f0d6d) (q (ReplayFast.packedGroup 6 0x17840bc8175148201946b584991b3e12441d182f68b771784039806502f205d430e85bb148235ac24c8d9f0e5220822ddc57b00e615a422d80651ad604bc2dd461d8bc201940bc817502ee28fc5168a81019235aa2f0c0650c39157e6d0836914e2025e03285e11ad5012e032804b1b3e1b1404b86ab19fd025e02586c50812019404b8d330c72367c310857702f205cc0ba857100da35ac25784e9041e157c6cc827b0f822d2c3bb807503291b7e2058dac8d8b18e4032804b1b3e18842bb857102ee35ac257855f06ee1ef43bc86c519fe13a46cc8ccd04f635ec0108abc8d8b01940258d9f012e34cc1b3802f0009025e31c8065009618842bb857b0ae2025c01d8d6b095e1b14392842f0a1e1b7a392c17502ee304459180c715bd1b7e032804b1b3e025c3628d6b1b2e00c44c946c580ca012c6cf80970d5710546d6463980ca012c6cf84991ad5025e0328cff1ad613a46cc827b012d18a6034808d0f710ece0328d9f03c2333204bc0ef00ca012c3108d6b0aee15c4257817506aa05dc6dc86c507661abc6d6404b80ca05e40ba8d6b009634cc04b8cff00e200342748da500d21ee46cc8409041e09ec6d680ef0bb236e43578248812f019404b8625806600c46d285bb8a1e365a04bca7100ca16ec6b5804b1a660f2404b84930bc32b446cb45bb80ca012c6998d6b04f6366413880af00ca0d6c0bc817306be0d344f782af0aba07fa1e4c06506d20dac6d082d71b49012e0328d6b02f205d403983c90b7609ec6cc8593001e069c274820f19fe29c46cb812f00961874440404b825e0194377871b0c3a012a2ddc0730792025c24980651ad605d42dd8cff14e2365c956812f0e76238437d45bb80ca13a46cc806502ea05e40388da506d6003403983c912b2083c3dc44e982ea05e43c8409780ca35ac274809687930194699817902ea00bc1e4807119fd13a6310817504e609c4248879f09d216ec31380cd0c522cca2ddc17502ee0ecc3118a6c89d30d542b886a70d89041606488bc812f01946b581750c4a05dc55e81731696266431c855f0c4209cc138849117621e7c01e8c1d1832150419282bd09d2056c3b58097020a008401186ef0bc2303495485bb1af63664333c5930b0d18960328d6b0c4205d42b8817704f63664139827109221e7c33386ab018e2b9c3128ae88d572ca43128b2a8ccf1a9c514463980ca18e44968da48c7301940bc817500e233fc0328d6b0abe18760558ccc8c1712c4248455f82f205d40bb8a6b1482031c51744c39592036461d44a182f205d41aa835f00e2089a1e4c0651a6600dc6d242f181de0d7c1a6930109424c04077835f069a08fc17683550ae20bc413a82a915890bc617883c90aee15ec38283f28967244437e8dbf19a236f43bb8b6e88e701946e08d451222367a1e4c0ef0ad215ec1e4883f079b143422f43c981de1fca19ec06506b60d541af834d199a321c1e88d9e83070d6c1af81fe82030d6c1aa818281df040407782f18b322ddc2c3858d03350776931890483370d543b48d8a820f102c49140ef82f205cc08082d713de03bc70485dd06d600f437f40ef82f205cc4f780ef0202005c16b809f014210e4083819b002e05e40b989ef00ca15dc17689cf0b3a133495a8aaa833723ac11481dd1cb2066c68b41dd83ba4a4c68141dd83ba4a4c6f441dd8452066e0d7878306d600cc37e41078af608a40bc81750ae21e44083843305e2066c1e08b8703ba399c1e88e2c83bb0f045c38a4d02f205dc0ee8e591a2e00cc2078b0f004a009c51541dd87a23894686803303b90bc67068d091c1200cc70881dd8c1e103c398419b82f205d43c8822906b6066c72c8d1706d6177401986fd0f0620b49308b470c160a4473786cb1866130a0cdc1df035e1e0c3bf8717031e2f1c9598d8882d300cc2ec8812820f01941ad835506be0d346cd8da5190e33fc1b581df00662c3a080c0ef02f205cc4f7806506b60d542bd835f069a04040b481d90336366c08381ff190e0f3c0ef934f0abe2e4a0cdc19b020f041c09b419b81de04040cd816906d205e40b989ef06b60d7c0ff8ac103ba0bc401e86f285e305e40b99263132206bc21c8af883bb276c0ec817902ea15ec2b888eb0f222e1c2868432833705a40ec80ef02f205cc4f7835b06aa15c41af81dd03fe0bc450e82ed1b4e0f2419e88eb10ee0c6c36486ab0cca161c0cd8272867b05cc0bb833c879305e40bb8a7915aa00845c842f186aa15c409b86690cce0bb46c585870d5618e436441dd82d207640838a1d096204041b4839f0f9200f4002410782d207640bc817313de0d6c1aa857b0ae20d7c17682990f0e07dc364861d0d56041c2e941d98aee15ec1f8855d07d505a60bc817313de0d6c1a68065055e04de1768274822f01946cb84b51ba904060bc817313de381417693010452143401e899f04ea0a4456540ef82f205cc4f78cd50a2233441769301150e143467080ef19ba05e40b989ef19aa08a493087830bba10fc42e40ef82f205cc00b80a1013e10e411485dd24c24c1c259406582e61c8c09b80ef02020194980835f069a0024009823e8203045c080813701de0bb413a829104e609dc6d39301041e0664114847319a504de1b4810105e103be080817302ee03bc58080f501e60a440098cc5199204045388cd1006a045c2b485710a2a) (ReplayFast.packedGroup 6 0x5240248af7009e2a72024c17902e605d40248af70086292a024c17902e605d40248047146902ce0a0804b06ce026c0bc817501de02cc3c882168167026c077814100960d9c0598217922233e2059c09b01de05040bc817500da0f2410780b30572353c69c8d5b042e102c6aa8bbd06f50ae60258367122102ce0bc817500da083c07780b300ca353c69c8d5b198a00e4205890082830d9c04d817902ea00f437792a901de05040598cf91a7e01b43c8820f0c3902ce1b3803d0dde4aa400287df02f205d41d982b900da083c20c8c81016510666748df116de384215cc04b02920ae21d9c04b029205e40ba87910573344c0458d0882b31a54335414181de05e40ba81410f22344c4968cf882830b4c077803d06ce01940bc817504e609d413b829105520504036820f05e2083411489590e9d05061b3804b007a1bcc3a180050f7a33e4693896b1fd612c468884911b562e3a04dc5690ae20564089851507660ae40a081590096101c21c803d06ce026c0bc8173122233e416b89ef1a22342451d824e87670ae40a081590096101c1b3809b02f205d40368791079224441d98007041e00f44ac86ef04ee4aa413981870406073c0588cc5042e2dbc6aa8d3f11ce07220acca710282106415c83670136012c2b4817902ea0d346808dd900da1e441e4820f15ba00f416b81590db618a4259441982820ae401e8a711a02371c6ec83c90bbe19740038cd115ba25d449185991b9105060a08a710bc10d0e33482ae86830d9c002414194e210641a1841901360ae40a0803106ce24643ab811f11c6101c21c82b906ce00c448c875712fe1e0c4c687c9083200ec04d834117b6012c16b835506be047c578844704560f1c4ed820919e21ad40aa434185720d9c018804b12321d5c20c82d70136048406e869d068239520a0cdbf080e00f421c82d71b8a0504127441985720d9c04d8569069a106469b8dd90c4a1b6c3148dbf24e6012c14882971baa167450c46298e620e746ea46258ad223bc2034419809600ec19f82b906ce026c48884188c3b34e45b78cc48573012c0bc817302ea38dc5388dc1057234342f0860906360b5c6a28149122e236402288848c1329c46e08031068117862b485710a290ae6538809b0ad215c428a804b02f205d46bc8cd901fa01b410787911b8205cc1b8847313de02c411482b886e3012c0b9817706e222d416b81491a8910665398d2e876734e466982d703c2379218dc36906ce387a0c9d2611bb9026e2b4857105a605cc0ba812b0a2a09d4148803d009605e41a6809b1b8238dc203820d032627bc154831b1a8a1b64719833d82921b3449741938452380419e8e1f06d22b2a04dc5690ae20b4c0b9817502561454139806506b60d541af834d06ce101c105820d063626b419e823f0136002443b828f0f0e064c008433d86be0d3416b823e8637082c107820d02e605d4095806504ea0a441398277007a012c2bb856902f215ec4f781bd0012118443b831b096227dc4b589591b790c6e2488e030c7a2d4a08ec149023a24620c9c8af0f65025e21c8a14809b124c3db404b8096019404b8da5009a1b7c6cf4097812e012e032804b1b62163c02684090aee15a42558ba5071a161c1d485e0812f019404b8cff009a1aac6cf4097807a01342048065009636c40bc8175007601a420c806d00e23664666820f1b3e0ecc1b38da1176e1ddc425855f1b510136032833d19fe1894032804d0c3a34ca026c17902e627bc032804d1b4a0b5c6d0809700ca366c0258db102f205cc6668609087202941148b1d039e0c6c0c9460980ca012c6d8824f0d3a0f1c2588ba51b3d025e032804d1b4a012c6d8817902e6001c3148d3301de27bc04f82d7014236e46cd82291b4210e45d68b1d049e176c41786f10c1236d42d580968c53019430ecccd00ca0cf467f80ab00e60d6c0bc835506be0d3430e86291b4216842cc8d9b190e07fc11f822d03be2942314c065067a33fc0558369009e1bcc10792d9041208a45c6461d80ca35ac032833d19fe02ac032833d19fe01346d2804b1b6205e40ba857b0ae2143c6cb8587025e163c21b8a3c867b01940268da5009636c40bc8175007601c46cf83c90766368401e88d3067a157e2c482b0879305e40ba8628812f1e1c6d4404d8bba0dac01e89a2809701941ad817902ea0d54310804b009a33fc3c8828e809b01940268d330792012c13b862106b60d541478d6b0abe187428780651b2e00c404b461d85ae01942bb8569092612646cf849105ee17860ec84d68abf01946b5804b04ee36942af8d9f093232b431c455f80ca36945388d97006635ac310835b00960d54147803b04ee15ec2b88dad0866103c2ec88210802124c90c87d6809b1784017804b0c4201941ad817902ea0d541478d6b0d8a124c24c8d9f0abe20846cb8409025e220430e804c8d8b012c2f0827714e200bc362455f8abe019428784451b491b160328d6b02f205d46cb80970b7704bc440455f809609dc2f085bb09261b1431085710aee12bc2c9872500ca00bc5a9855e8e6313349cf472580ca00bc039817906be0d346cd823f045a2234044930312311b16025862117f116ee025862106b60d542dd828e8c3b1c7448c45bb8bc201940bc817502ee35ac2dd8a3f145a032454045bb80ca16ec6b5861d025e18e65388d968c3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd342b486dd02e6053c59e85fd16a1053e2bb835b0d26012c0bb80d9098627ec55385a91cdd0506025817302ee0504563814e8163012c0b981770162085a06ec04b02e605dc09c80dd01b62a820a0c04b02e605dc0a780dd01b62a7a058c04b02e605dc4d8408981620124027857706b60d5403b869301120a3c2c784ab0203319431f4089809201dc0588179009e01941ad817306be0d34139827105a60a4415789ef0b4200745a98e53030608a4004838b0706124441f84b1087202242bf804f009604043f08d630a42359a080c04f1bb214846ea4089867e0194025891913ee4c0c4b58aed011102c6024804f06b60d540588705051e362a058c57706b6012403b869300ca0d541a685850b42237c15786a704e24aac14740778b322aba027c0490aee0d6c1aa8077009e16742668ba501620a3c13986a90aba0562058c0490b3a199a027c0490aba15dc1ad835501622e9434a804f0b0e19ac2c98b070f49013e0248077016215742bb835b174a1a54027866505da317c6c540b180ee01241ad83550162040414785930b0e19a409b4101891e0124032858f0e0a231433486a704e902c66c58076811b03bc69b408781de0cfa040c43f0fd501de0408afb009202042b485710a2a05d40bc8071007a15dc1ad817306be0d340aa858703fe16740ec8087045208fc04680770812101405080070726124c255848f0d2a013c14880b1041e080c1398277020249843c1871f0e7a01440698cfa8203012c1ad817506aa0d7c1a681772626335456080fd152102c6024817502f201c41ad835506be0d3410581a305a602c43bb878324c2064c68493131c2a0c4c70840b1807a02c203bc0810ad215c428a85870b3a07640248087011a08a40aa803d06b60d541c8838d170e12ac147810104e60a4457582d300ee2b04930878301631d6c37e811f06d23712046c35f069a012411f82290b0e16740ba817900e200f41ad817306aa2c2c1b486fd0f0606ac930829104e209d4101808d001202840078405051e12ac1c6408d80920d6c1aa8007046e0e4c255828e810f161c2ce804900ca15a42bd8209010e007c2308009080e003c1e5408180920d6c0bc817506aa163c2c9858b0102178403884a1051e09cc1388bdf05a60a44024859306b6163c1aa828f06be0d340588141011a36fc7088ddd1c2a4c4c10a827b068a4b2a0c1c049001a1ee40dd80b2811b0d542b880490b1e1b242c9835b02ea0d7c1a6808d1be236f49908df51ae6175c01886af025e23fc37f41418092162c1ad859306be07e41aa85710b1e1b240ba8e6b1cce39cc6e48ce51b0a1abc475812f15fd0236024859306b6163c1aa828f009605dc9b281d7042a02346c48e7701fa09ec55240b18092162c1ad859306be07e42c78355051e012c0bb8cfb1a2e34246818d23198209ec0eb80fd15490236660821519d1021e024817902e6029404f8405000e07641c8404f8ad20d3413a866f0d521b6a024ca71028200f4024804f0812021c6b68cd1132625d46e8855f1b91021e02780b10ae215ec0248437011a050416b803d0812234c1e083670de61d0c48c93030f72001c02581e112ea0d0c6c28d2f0b3205241dd81830872008c04343438782012c07e818302920d0a0c1c3c1009605e40b9817701c2288c2588025077a2e3c988859903050d0e05882d7009235542cc8405077507860248409007a02c4027836702820b5c4a784930de61d0c0258cc9198a052408e80c90c1603820a0c03d0092013c0468367081201942bb85690af615c421b803b0f7213a43d988af028207844a78cc9092612641a18cec8283013c1b38049081201942bb85691afa33746f28141129e124c1a1c7870637135c24842f58d9a04e20a0c04f0092102402580fd03c2356472640b191ea0122031c5d50b05013e02488f500c6351416b831b009e3434024817902e605d401e840501621bcc050822924c6005466c8e01035e1e440ea8de080c7013c686814100c61ee4025850f1b820524024856902f205cc0ba83550ae20d343c88de105ea2214202850d123638dc363807f1256242c101890f0d321b6c49742f5809e34340a080630f72083c2878dc1006a01cc239895905730b4c21d40638282143c6e0804b009e3434024807300c635e466c80fd06e21d942394141925a3892027c2b91c3e012c2b8857b009200ec217850f1b820b5c6a2814902e605d4027814111b1013e2b8857b009200ec217850f1b820b5c0278d4485730da415c86091c6d0ae62b8857b009200ec286842e842f2d0c06b8ab88137175c2c1404f806a085a024c0490a1a026a024c0490136013c0778d44842f050408e404f809601245388dc11c4a293404d82f1009e110470f4141825e35e208ec11d009502ce0bc817500d1012604d80490ad215ec20380ef0799013e48882f50ded012604d8049009e02cc68083c905e22b72059c5110135013e024803d0136013c20685111b8d013e04d804906ce00143ef85111b8e1774200404986ce026c025806506b605cc0ba834d02ee02cc01880ef009e103402481411a5e04bc4c98af71526357c06c80d725e62c9458a86b906850506206804b131a1f7c018817302ea052457b812f19023622027c031009636046a7812f023901261b380310dde1c6c0248d391a5e353c93d8d5a8093012c1b3817302ea) (q (ReplayFast.packedGroup 6 0x4b6a3e9c2ed0b0309cc2c082748f9f12443e3c501097e05d23e1c2c50cc216e43e346f9882a27fa04ac0951c15160615f820d0b02082a1e6c26b17dd06fe2ef86f8837b06f40df83cc8f73098c05f42f1907e2e3c23d82f08cbb301c016410d821a197405347b7878e3bb23d9c7b3078a31223d9ca5f22cd1eb61e881e503121d4e4e285b485cf12c46368374809b013424842df8416082417382df0ea51e9621f8cf712c51e1697287bb26c208aa0a0c4d102821c323b5c6af18b91c76267871c8ecb11043e94753846605ca3a7c62f0e631fec48a47258e464474267922c8e47133426891108e3f177c117427987a2079413c8d908e3b006c0ac445b8a8a001c394838f08fa116c38dc4910a02064a2b4c56919c61c8a37bc2a717911ba6139878f00a50dee9b9837b1971030e24580c281d703ac434466589da0e8c33246df8a8a117a36ec3370db11b1601c85df0fc90b3e2c58a8b2586156400382cf15de2cd235dc4ed02e910ee21d8c328c3f09942e2861e87d70f9c994428187d6115c14046b9822205d4161854b01f11ad62958479890605d2077c48701dd02d623c80b48d57163c1c646a9860a0ca40b94143801e00742d081c90d7602bc0a183cd865e0f3234ecb130cd3128c0ba43a7874e199623e83f08307060c203438389560e0a32ec4810f3118f6018921e8c73337c40744d389a60efa319c48f0c8d18a684781df212518960eb8ec08c3b3be472d8ef68c1329d411545e587c205d22f0c36b0dfd05860b081648b7b12647b142538fda1f8a05ac2530169160619780528af7151414045778b422e64533854502e915d62a2852309460d540ba818316bd15c607980f9011b13dc046456f8026057407945698e4604a408b4567803630da0f0c59900361ebc26781e1098a15142618a670a0a05d229fd26125da039229cc5db0f9d14b610f8233040914662ed8445119e100a274c60f0f5a2412270c47b09bb0f941c844c39a0a1242259c4ab094107662c5839108520762250c419092111ce13a82711c560c140b9444383be331a01ec03d0ea5090e01e8242887700f43744427807a4dfa20cc03d18790f3601e92ce879700f45ff43c9807a14b21d9c03d26f50e0e01e937c86f700f429f421b807a086a1b8c03d26e90d9601e858086bf00f4441416d807a05b21adc03d25050d5601e929a869b00f42134345807a2f4a1a1c03d163d0cfe01e8b2085b700f416d431b807a1fe218cc03d17510bd601e886e85e300f45e842d7807a3112156c03d16d5091601e8c54846f00f45b44217807a2e120fcc03d18e9014e01e805283c300f418c41d9807a15d20d5c03d0add068e01e8566833700f429c4193807a09120c1c03d0a3105e601e84e082ef00f426e4175807a110a0b9c03d06c9014601e85230b0a110c10d85450ce601441db82c50b7a2b6a0acc03d0b0a0efc2a28a67092238bc692414f8b0a175c357880f101221ac31592850d3d05062c28019055a072c33885bf059e18cc27a869482730a442588614823b107c2034117855609d2077c05d14dd03761b3837701674a1c48a409781e602361618110811311049b840878b1e2bea032c59925ed01462ce866a809f164c607404b8702124201eca71007901261b58096807b15a42b880870a2a013c024817502f201c401e8d271baa363c0978031011239441b4811d12321d5c032835b02e60d344f782af04ea0b4c08f403d809205d40bc8071007a0144027857700ca15a404484d7009605cc0ba8177161622c446c80d911e501460468089009205d40bc8071007a344401886fd0112021c01e8e550136392201ec04b011a12d401e869d08720da437e804902ea05e40388087080e102405980870ae20d5436389190e3a1bf4027857700ca15a404484d702ea03746c98e7f025e014459685e50b050376043857106aa1b1c37e80dd0136362206ec569069a013c04386d90aee019404484d702ea04bc5398b2f0d322cb2059cd2b01363472046c04902ea05e40388569069a013c04386d90aee019404484d700960d6c0b98dd91b8a045c046833f13de0abc17a408d811237141b480871bb21bf404d8dcc810f14340448049133e021c00680b3081203bc04680dd1a9e356c01c85d90dfd03760468089133e013c4af87df01ba39847288e7b088217649b840dd8112267c04680350de61d0c4af87df0f9215a42bd845b009e15dc03284d701ba38f472485d908010376025817902e605dc7f584b5163628c4433894500463382046c089009e012c6ea8dc51b8e373469b84b50bb221e2043c089009e012c04380dd1baa37146e384b50d3a110404640dd8092021c044899f009e012c06e86f324de03bc09c811d9a4e358c6c7812f023904e658d83c1157e012409c84ab033503760438089133e03bc06e41398112013c2bb80650ad20c6a06ec0891b8a2c2c08e8d488163083455a820a8113012404485930b0e0124044800f02f205d42bd857101621e442198009075a2e1a058c0490112003c1ad85a106be16640ff857b269e0d340278065055e02c416b823f00120ed409c814081630124044800f0b2602c42c383b5001102c602480890b262d4c1af8291029e013c2b4857b0ae20d3436e934f01ba05042fe80b1047e0bc416b8514829f01dc0244139869a15a436e804b029e04e42fe8bd8829f) (ReplayFast.packedGroup 6 0xd9c37786f32552498c6ae4b158eee1e0c6ae4b0f96021ef43e48e690b0a143c8bd8035254a319c94f8b0b078e0dcc13f8dae8ab74a7c72e801d1cd20d9c287871d02b245ec93484b10ab52c068e387790e062c049388d5d16152c065808b9b25492c36381877903092c2e79a85891e592c067348367000a00d457fca2f22f52be67e985891f992bb600c82a715d92bde3818779238e2e6c6ae927095eb12441388643058a198c3ca4af1801a10a41c74aef84ee318c1e64aed8b0a264a09cc585003a21c409c815895d706dc1db80170b3205440ff4ae989e2297a573c48714bd204e00980a680bb017461542c9859204421ccc5370732136c409464f8582193a4bac2c112e92b261a58ac895bf0f4460b46258c4a09c256ed1ad0b1a48c256dc58513a70aa443846578cee274c32b4871803a11ce4388b4908e52b56224844695a30a6c0b94acf887e111a566c3c51351115622a8174912f0f7425e83bc8ab7052401a80fd112d073601c8abc8397072c0e681cf0452156a565c73d25612b26131925c958f402c01c9032958b177c37f483786d6259a274c5d509d1156e2ad883704f928ce0f28a32885710ac1c74ac18d52082a55fc5d90bc300e42f04abd86d62ae637e8962956f1bec39d92b095530dac01c86fc900300dc37e45c98b9e4d5c2e44197832e200423a474ba6a21722338c50102e90cce34087d70ce20ccc3a54aa78c82191c27a8ca88fa30f3c0ef87ff0fa12a7e279821a876314941d88514953b14a40934a978d6a12424bac257036a07da12cc25504b2019a140c6b506f21ea400b82808aef148c66b85768d3709cc0d2827089ab00cc206897482e3006c2c88585055605c413884d50ce21a6c1418694952707940c446358c6a1e8a086c01302190a062b282808d3b129c34e49a986d226a2408c36b102114f629e82709497177452540998bb2026252bc36914ad23be1b488ee8207138c08141bf807206fa29fc0370a7d146601b85188fd30aa43f44a8f86d2203a3f1c25d2705138627087e2951b176c99c4a8b80721002543c5d91ba515de00e857695030da4031487b91b621ea1afc59306bd056e192815a8c4b0b1c31244e18b1613820f6c01503d928562c492e286170c2c50a47f38a4a1fca35ac4f30d6929ee2938b308aab1554995497986d225e2245c48b266119761e781df0cba2a0a29ec0130922338c29e4a7980320a9c07b48e58b322392538d26f14e20e7a53ac4ef02e929ce345817294e3498c3a180e3004e06c2537c25918a515062438433085a015c1c9415b8a82056a536c47f08bd099e133938e94d741ec0ef907486571524195812902c9298e19480528c533b4c746812f1d75189612e934088ef189423b862894bf149452dc54302e929665118f1703ae3c1a52bc4490bb629d41d04a558b3a13341db4a5397062642528c50b02e9045e155811709a229365838a4892b32f7c154859f12b1292e21f8b3b16b929261388491134619cc2cb8636948f150c26b856b0a29290617583630dd2082a51fc01b14cd28f6142828902e528ee00b859d254114862ed852094731674266850d1a86140451bc451089605d427a87ce946b12146284a338c1e0f0441a894304f928c61e78cf7132128be1758580945b13d41f54a2b8f7a1de43da92630309289e69a81888d130f145c04683803a16840e442cf8b320f7c2c585c90d121a0c27a82ce8f1b0da43c648e587be2392512c3690dfd12ce2c784b2893f0cd45b6447783aa079484f410381960ad424f84770205288e77b91a303be463a510c36906ce467a50ecb1b25ca2642312cec90c4a3afa50cd18f232a0f148c84a158d4e3192030c30f00c10f2e18c8543001a10a41e549fb80320a9c4c949f797ba4e8c54249f384f629140eb8dfd1085076600681d893bf113c00b83db0771276e1e28b56939f4ddc34784a3072527161328e529383075c65d49b189ea18dc6548270934709d4583866e933f001c2a28549014d19fe116855a82db19fc26a859d11061c3438e857502d9264e138895992b209d24c8c3690b050476225811c931b4b944b1466d986632a444a432d8ce219b419692f092b321c40e68d2d0d51253e267801b128b15c42484917898e243e25381748e631cc452247b1806229ca034c0690f6201aa480c82105ee120c21946338d4e18ca47ac5850c89134e2ce84d291df018c2248b9e91d70f141738a8491cf113420348e58b160ef41dd84e10fc7162c3f1416d8036335c5558a670f5e07843b78e350a0205b2471c4850795100e1e383f70805237e00992b4812b120404a48978de61d0c07047418e221d023b2cee908163bb2397c74910a11b5e2a185148c130f14304453f88161d9219bc2a9112d0a1e14b853e84df0a1c19b826f0b3e31fa137c26f066e236c39786db25e21b5c2b182a914ae2e7461986948e5f0bb4143c33711b609cc1438a7702e509be19b88db0406014c13782a90e5d236e14d934891b30a0c02948cf806e24ea462c0370bba2e82457c03106d229ca441c00710f31674266886f892221761df8a670a8a148c66b8174905f176c2c1482d899a380a1b2c30506c9204e3d587f98fe212e23f9c54508f605d23f6c4f90d211f8e2a583ca8fc30f7c2cc858b099a0ef41db80070aea2a2a0d3c58d2635069619381a7034a0b0411b47d78b2e))) (q (ReplayFast.packedGroup 6 0xdac55c84931eb209ec560c7310bb23e8255cc49109620dac7d085d913ae0a4409b4a5984ee09ec13882731f12003c0d24a2389322c0c48a47698ed204dc18883cc809b13340264a159502112467b45778b4215dc24843e38b32299c1f183bc93a7167c4e947ed94b2288c3f681e523ad26767cc8e9303be3eb248ec5c5188d23ae13a830504e1234e1598c1e8ce3141c3384895852e22545a348ab852e31dc44acc4f0cb5222e84d90771d8642b485990b103be36ea3f6c1d5144516ce0ef85b287c70f8c0ba471b8f3e0b143f683bc8d170a2c44a8c3304e6285434587608d7b151422c871b09d3148c2798174847b08d411e805315810ff62a4925287ef00e401b8f3e856b0d1c1a582e30d7906760eb818482e300d4512413984660b640b941098d9a13a2000c19d24ce0ff474d83d1000205c47d0810915b63f547b18b570f6a211c09c4109833a499c1fe81711f422bb47b88f9111b600041b6905107ee16147dd83c510f63a6c1f68f630212126469e80fd056a2b4c56c8f4d1c3216a40f6934f15ad15de00e857690cf2bcc54248538962222a380c7b50f7a498c97a43a58fba4aa41e881e5196a331a0c2c367122a215c954870303090be62ef8856842709cc13a89ad057e0d1c147419d85f21694109817f0b0a00043108595145e3e040ce836b161e3f1408e8c671e9a338c0a483a51faa19dc493868f136236ca1d2c4cd0433141c2808669092106763e98fd70bb628bc7c087d31fae160416983a51e9a0be42d280010c42084c2c1875b073a06747ea8f71055608621d2c2130b0a319c7e285dd0426005c17c85a502fe0004310859506da084c1cb886702b2156c2588fd51b9e2c2c7d042f98426161417c8fc518ce3d3446983a51ee2084c2c282f91f8a319c7a68b1f06ce1c047d0801d10e20a4428781591f0212c44b5470184262c7c17c8fc51d360e947b8858518ce3d341b381d50a1e3e0448e8deb0eae09dc13982d303390be658f82f915710e9658f80d515da1c047d042d19526092e1d28a8284270b447ea885306ce092c0d48fbb15da3dc425a8e9b10aa1f240028b0d1f8a084c287895f1f01214e168824b133a2bb47b88fbb1f5e3f542c584b51f9a19dc74d85bd83ca214a168cfbb04960b445ef827702823dc47d78e9b0b163f3454987710e26326c7b142d184960aa413a82d10883123c1cdcb07273d0b4612582a904ea0b4c4ac801505a20d9c0a0849109623eec7b88e9b1e9a0f1c488839b1f0211042878fc485a316f4000424b9f423eec168824b0ba21e0c97287bb11d60b4412585d10ef64aa40eb899d1af63d8a17cc0391155092e12582d19f423eec7e6858b1f5e0b442588e9b10aa075417c42d18b163ebc248849305a23a6a580c2cb051d092e7d0829103ae2ca4595824b0ee22c02595c36704ea09c417682771f82062495485db1229092e93181af0ffe49bc1e2824b04552ca64ce829104e209d40eb83050c4205fc147817f06b2089c7b18d7b1b0e1dc2592c5db1fad2c8e365865690030dac40049a9806e11044d44b1f9f9a162c7d74b0f86d2219a000c99d00023f4a586c03704252c2e2c2899d1f5e162c7e689d7052221c255cc3671571234e01a88ab945e3e02380c8671d3605c41fe81d505a20c7624984910962215417ccb0d0f910b461e3817107fa075458f42b5995e0dd422087bd1f8a25542878f8082e33a6c0008fd303be0f440b887830ef64b943dd87dd16ce16d42498677092223ac7ea84cd1f7505c61e881df00020db42d285951fa602747b184991a422d5c69e8fd50f6a3dc40b8926f0ffe3eec6d7824b8bfe16ca10cc8ab05a24ae2000c5850c4241440008d1b1a3e3a6c0f288d3161e3e8458582190bba3f146338f4d18020f443bd8c411ec508661e881e506ce1e9c42b89050e321de438187ff005600b45b78bd70b66092c15a82f904320c743804b0b9f762c3c5858fa0961f2c3c31080011d3641440f28b23092634f47b14b239d36234c13b8b218b1209cc1858af4963f28ac1ba4b0f95da3dc2585d0510c42000457fc1d7161a28ac57cc7c911d52bde0eb8ad1852e32ea469d0510c42234c7b1499da4be3f4a469c00115261dc4389926f03ca0d749578493092212c454188679ee21c747dd42dd8a060c4416e455b899a05621fecfcd07ef16347c842139f422e6c7a640019cd22bdc9528001253e0d9c2ad9247006e00141fb8b0a8003000400e92711616156c9238af7254a00dc7348367133900060008af90b0a0ff49388217047208cc1098ad110e10ff657f8b0a835b161449140018ab6491c734840d161e0ff42ad924715ee4a9401b8e6906ce0074585927100021ddc0d643fd8ab6491c734840d15ee4a9401b83670b0a219c94f88d3000a0f043ef83bb08720ff2433c55b248e39a42068866961f4a7c433c55b248e2bdc9528e69006e219c63988b295ef2bdc5cd927095ef2c2c57b929f002e2bfa4cec99d035b471c0ea8e6906ce2dbc0c4820f04ee08241148271052206b257fce5d0ab6491c0ac871d096249a4587803915fd2c3e8e381d51cd20d9c37788752552289a580cd3103112bde57b83f79cd20f1c2ad924706ce1f243de83f710ad23f616985808ab72c2c58f927117364a945878b010f7a1f24734855b078e23f41ba84090926101c59f8490963f2c2c8e38b0f1cd2) (q (ReplayFast.packedGroup 6 0x123c023801303b215b495a836b06d2133c91487d3245e039c086922b0d821abc46889f5216e032406588ff028a2682086c0470026132c07387d30c26003c28a815d01e225d408641d986d20dac2678f1f0fa648bc06a872509a2132c023842b02ea4a0400790b703b248ac2c788bf0a4a149c98e838c83b30dac1b49229039e3edc8d4851b0eea20243b988070ee21c4c10a857f0d5e09ec2fb8c5d0812489c2c5838d078200ac0ec825d044e0c5432c41d991d214d44b440e7859a3212023c04706ce0dac38384cd03b23eac8208f150f7202ac1b3836b242a1f4c90b932f08cd0186383836b06ce20fc58491d4808f018425e8047122e0f6c26780e70fa612ac25386c1093e07641b587b9062e138c46089c3138a199407e807719661ab4466867724a21abc92449c591a2008c4e349c380ee26ee1b587d31e563c943578f291966296c79148c186d622a443e866501fa3cac3578f248ccb4464357911e862f0dac82d8f271f8e2274055887c808f0c5c18c804689c70dac86190c91ebe3b1c7f486af0cc9011e24f8061062e0f7c26384bd07b605d445f937703b20f0426781cf0fa60dac41080e7265e011c86490c1218e138c86248bf8b1e149c9624317893e01840ec87b9062e22fc1c68007098e23044e58b709183127c03081d90f720c5c45f838d05ee131c0fd89cb107d22fe26780e7000e0bdc3e985850b1e162c1c483bb196607ec6c6876d08fe2bca3b6c36b0b8e1ab43b688cd1182169c465476d86d622743b689c3114a274450580230bd23c923b6c6230ed9227688d8f2701fa43123b6c9ed0b4e26ea356d245247e1abc92045c786d6234450b88a9138e283c01185a71e450c5e17b9329071e07ec292883f08f61db2066c36b06d248a43e9922f0d5a1abc915858f2589018645f836b06d207647db904b24521f4c917849f1e3e1ee4055889d019a22a4357922b0b1e191c31f90b725821b9c2e3887d07260e3406480611101033644e87d306d60da418b8881216e0334064888f10fa0b1c64248bf86d60da40ec8fb7209648a43e9922f0956129c91586c10d5e3c7c3dc8665815622a2124c27b0491196618689a08c27163c250449f86d60da40ec84cd1f6e412c39184d11e3e1ee40558ad7216d122e1b58369245248bc91586af1b1a22a20ecc7d306d60d9c1b481d9099a132426884bf0e4648bc901922920960eac91586af08f210ac2b686c1091510ae0ba87a10856162c1f8448b93ea2bc41f286650916184c4f388a915b601fc24f898a88f30da41b58f1f245248bc91586af06ce480c25388a10d822ca485b43ab801a163c2558bcd0f4211e41c941d983b20dac1b383691e3e3c5425e84c7167610ac1d5817508522e1a1d5c4c7161622fa0ecc1d9166212f426383ab0cb210ac0ba8429170e22fe0fd801d256910ae00684a7085519661d581d91662133c1b5836709624854882920f167a001c00581fb2156039c2d080fd08e6230432c88bf0b4e06d44e288ca967b0dac0ec8367241e2cc42679105242a073c2588009003a0ed40fd91d51b764bcc90943ab83b22cc426781cf06d60d9c25883c107560ea459d92151646441259dc3ab25692cc61b5836706d2480c0068b2f86d20dac1b3920309662c361b4836b244e48b491487d3245e32cc91586af0cee363450b4a5b8cee285a0ecc7d306d60d9c1b48b0d245e480c914800d0b161e8452d81d92652132c85b80e70956444407e86c124562cb635788d094b70d9c1b4836b24061cb41f28a5a96571b0491590b70d5e2ca607e88d08f43129c3d04b0d839e0dac1b384b1099e131c2cc8b0b242a441458683c107562c8e2398b1fa1561d069918741178d2c362638b0b16192c3e427874726452c361b583670fa6485c2679105242a131c25e81cf09624cbc36689c91156475441f81f508be4c3c24088d5004622b2585c3df03b1229e2bf860f114d2c2636688aa95af039c56b4af3a69e217c132868295db2bb450589c30b56251a576caed126a169c4a14aed8b5a16a44df4adb95a601f4452862311512b4e493862312552b061ed8393071a001c23d8b72955b16641ef858b0e951b2655686c893e3003425040b1861602c24f2c6031309232661a80c519160d2c63548c3880e112c33848bda65e2b02271c6cd0b4a19dc3478a1a88e70d9c1b58291052e11cc8ea44678d9a22b220bc84f1755094e28b8df7071a0dac1b393770a52431486390c10cee278c4e889f1119a119c271841704a61272294c38d26ee37dc1ca800d078220841b58047030e230c1b581e52482445c13d80fd1192233445e862315a623420c3c36b1e523c9c791867713e22334064852911f5011e1b580471df63ca479381871e45011e1b58047118746e48da90ed23761cbe33b80fd1199011e1b589e5008e446c88b81878e5e35ea023c36b01fa2f1c46188b70e261e643b8887d030e35ec0238fc693cb0dac1b48725249a27945e34ad781fa21f2474c8e9008601144ab48e991d2011c46e475396120e32397c6770ea51966071872f0cb12b4e1888821051e0afc53d827495831b3446a4ab98a4a32f2176c2ed04ea09cc62f8291164529667d1836b1572164c00784a11eb2124c52c8ac095730dac7c48ab91f4e177c17c880f0ef221345698493092212c430a829104e209dc5498e9095a730843984ab99f12) (ReplayFast.packedGroup 6 0xe241e487d3081215fc23d8483090a121c41f828d0a6206d41f591df099a489418285f513c2207c3019263168d0c161b385fb113224f44dc80251e3906d6242847b016a1b2c02181b5051a0a1c2fd85fd0d3226d4101897a836b121423d80b50086283c4b089e10d3226dc10189e4821b02d437086cb01de010c1c487d306ce0da470e920d0d9a1b3c90584c9097e0d347d4810d036a119423d8483051a14c414386af0d664824247850f196e455c3c592050c1e26fc4f688f709be04bc401428d92c211cc4ad4287893e283a0dac52502e904362428a5e820b2bb42e99204816b02d43e9854d183502d6021896d016a28d450940b58fa6010c4b68531143e03bc1c4836706d202d490686b30d5e0f244a584050632123c4f589c913f211ac2d584df07a61fbc24d40b5808625b41e4894b071212c41b3840506320d6c4f589c90b5602d400b8c67184e167490d91d7099e17fc44a9106816b16ac235836706d20174456802507aa1f542ab80b500fa06d4497825526d503be021836707120da490387d3099a4cbc91192210d9a25b41e4894b098e12f41a68faf1e3203bc45680ab004a411497089c880870e243e984b106ce083c0218209045204149118419099a4884366889506b64762082c3670086083c1048c9f0712150c3e98be9041612f4267850f24a6043408283eb22c641240a489250bd624aa082c043097a133c107820b0712150c2879253021a13343e98be906ce08246db8c9f020a1b348868405050d041650f85eb1425010e1c4836706d2143c2a18525091e481c3e9920d041e0f24258820b17d2082419480430ae6130427784f1097e10dc881816324160b641468a21060a0c5c32190a9024e0414904431786ce0da4906826b050a482435783170727234406b89ae860b0ca4114836706d204e48e986cd11290a36005819f0506096435440438fa62fa4107820b0632150c1c4836706d2143c2479207241a0f2452f8ae7069a12147d48215233e0a3409e81fd24121abc454804311fd0a361b3836906a20c1414685c1240a1a545764389883e0bde18c816e84930dac49f8949128e22dc311889c82df0dc40b7824926520034504424984920aee25e8a5e849305bc504800d0726163c58684bf14bd05be27082f708120f243e984250846122c28d850f0ce22ba427782bb072604fc2c7824902dd0aee270867109de150c3e78ae90a1e1094211851b09160bdc20483c90fa60e2409f816f0a624b14124416f86d205bc104885f15da46ac7dc8215246105be1b4895b126225744a989651172237423482bb0b5a009c064816e8a3719c41e484ef0ba63274275cc510411138629284e089cf0dac8de90ed1df646e484880fd11a21abc8db410584f62384082899889c3152c0ba84bd097e10141a784e10726163c586424986d215fc107904f15da48d491890b9246646ac357824889c713ac48742b5856a0ab224fca1f0bf6279a0dac5fb036912762f48960891712f423cc11d0ce111ce3e985fb0bfe25b49aa894c88cf03f445c441986ce133c88443eb8fa60d9c267910e8793039c2c0429582ea148c3e7428786ce458406a90471066052448d892f0bf62492122c07d050d08de5c48b8b080d06d62ff898e821b2b9c14a40e78c9e0b641718237048903860608172808f0384383836706d6133490a84cf220a011c00b80e7075211cc48e83a30fa6485c0e784b1265e1b3445589eb1366284c8ea85ff036a263a073c0e701c20d9c1b58707099a48542679105008e131c25e87d3242e48440e784b100c24cbc22783550d9a0f249a6852b1426287c2f489d881cf03841b3836b0e0e133490a84cf220a1f4c90b921101ce011c0e78369021a145c2b683eb265e4d3436688d5139227e450984e70c1e18441e98f150f9a03f43f3849c87d7011c070836706d61c1c26684cf09620f041d48f150e0e0d9c1b59215220a005c23981cf163d0df6293863e821b0d9c1b58707099a48542679105002e12f43e9921709620d5403083c107522c8c78a40e181ce1f4c1b5836901c215ac2b984ed09d6130425e8f1f222204341a786ab093d043607084bd097e13ac1f58b2e81c30384253847908ce011c20c810d06fa4a5218bcad3123d06461b58316821b03842538419099a0f7c45f83a307520f0423c87a1008e005c2b6810d039e0dac25888210a52094c0fd90c12122431c7af90c50a3606443b84479808e10642c58593259207ea20cc0e1094e15b42b0810d01ce073c3e9836b06d248bc9148f1f222210ac3cc8fb7083246a428d87710e2611e42c7858b2456122c1f88d8d0d5e271223cc4a706d60da485b8bc70782119e292838c8833003c2c984a081c30384023836b021a0da4233847922223c7c91487d3245e039c595800d0b1e1062070c36b021a0da4023846708f2444478f922901ce073c3e984b11f6e24048d4851b0ee21c4c3a1854302ea127c1c1858f216e03f45e3802901c20f040548147071a11ec050449f86d60da49148b2b245d11e6263801706aa05d45b88b7307b6168417b81fa88cf04340738047039e1f4c1b584b109561b040ec84cd122e0d541ed883f002e2dc40fd86f5170e30bc24385c70d5a0b3418a8317913a0dac92687d3117a493a18ac3150d5e49446dd91f0862b49246dd91ea859b199488d41d986d60da423c9110821b)))) (q (q (ReplayFast.packedGroup 6 0xdac0a682bb9e5203f4863414d829a248449382bb0c9a2fac497414d86d6052406c8ee9229645c44de80271b75020e02d88c7116a0cf4041887d029a22ea179c05b00860dac7f48eaf20ae41747fe872f20b50af612080ea8577036c06c890c85031abc1434151899e006c0a883b904830de4248415188f61b7a075c04301d611ec02d8ccb085903ae021824106d60d9c021815106d2480c5cc91d500b641042b284830772295400d9215220a0a5c116828101d636744b8428186ce010c1b583692406054424183b70b32483c243848500b6410423982458c1e48420a8c04306d60d9c1b49203099e441426692150962016c82090ab02a211ec2418487107e47541228b7d07b23c5407e833d10f9091614b89a7112201fc122415180860dac1b383690576480a02dc04302a2016c23d82418a4a10b20fbc4910a5619a20a8c05b02a2128c3f9415180b611ec17b8490820b036449340ad81421a4c1a882cb1925028647a83eb0c7d01ee576815080c303f445b405b80860dac1b3836900b6480c030849100f60236279828080c30dac1b3804300b60da49018a3b242a005c29284b10fa6133c2168431242e4414241841d00c220fc61387ec80b702b402d81f7090602344ef883f1476005c26780a301420cd409489ac811b016c021810509222e94288808d0ade0762082c36b00b607dc214804306d23edc9148f1f090615cc0568525020a12ac1c182f5216e028c05091a9066a057409482152222042c3748466820b0da41b587d3245e0f24914922b0d821abc08241f78a4a0bdc05a405b80b6058e3e985650a4a010c28a41518d5a171a09fd22b24521f4c1e4922f0d821abc78f81059152271c012c025129102b62438525020a016e05680092502005c1c182f70922128c02d4105890e010c1b5836706d210bc9018057252902d6248850b0cd102b62928043069d016e021849103460762021c043080a143c05684910a0e016c05284870ce213d41b383690086101428384910d6a016c03d83d50a1e02b405284870ce242a42528ca70a4a143408280b501ce098c327813f182a4a0478981f7220628a407e9207117223442f588ca827f098c2438057018902d620280430a1e02b4283805b014a0f541b3836909221ad403d91570a4a14342428671194e12948548151014e0024444805702c61e4c7d4813f055604bc90586d9016905461b38369241248340098f13220603f490386c11659029605180a5002604d64448162820b0f5420280430a0e124435a805b00f60f2451a80e786ce0da4082407b802e0ee202dc0430a0e124435a80ad07aa10141b3836900b640fc1db8a550b3226c410680e70412410c51a8aec80b7054402184050a1e338c28384910d6a0da409a89dd123626e429d816b064601ec26d8899090e0174338895b194e13d412088c713c6036437282bd09721fdc3be82f305fe016c476413582a2143c6718135010617fc1f7892482a3010c202850f19c6141c24886b5015a14341ea836706d225ec4c0890b12e614ec26d846902a201f444684870ce2329c27a88bb130e036425c87f50c920f4c2d383ef130905461b38369207e412452a86d5208e1b344c74135810601fc442410d8c0617fc50940ad815a0f541b4836702a2010c286920d0a0e04342c082d3052208a41b383690afe08ec19f91d3053e4984905877f0d9a4be4352410d86ce0da4906827504e20cfc6db82cb14920434905408d89222a8c0468270815b010c0a880ad0f521242056c507029a143c64b80ad069a04d2056c0ad080a143c64b814d07aa0d9c0a88369207e3c4c27e849f067a008c4dc807d12250cf645a807d118d05362438e0a815b143c64b83d506ce05441b4903f067a382c021840507aa0d9c0a88369207e143c64b833d0ce21364789915708d6127c056814d1226008c41488b4829b0d9c1b4814d00fa052425c89b913c61fd432483d30b4a169c42f89e0893f05441b383d506d210149038043207e11ac286920d0a1e455c7108e1d11262264442846902920e643598be9115104d6021840507aa0d9c0a88369207e11ac789850f22ae388470e8fa90156224c44c888508d205241cc8135110204f43c58be6867b0f541b4836702a23c4c02184050a1e455c2328485090e10842358fa90156224c44c8885062e136c1e9853702921fe43e54151880a010c28683d506ce141c6db833d0ae6120c242848708420edc1dc8a550b32005c26f81510d262bb478b90431f5a02ac24f433d8086101419e876f002e16641dc931509210cf6021840506ce19c428685071b6e143c1ea8c9709e20edc1dc8a550b32054400d84df0c32329c3ca8aed22b63c5c90e9043220e486c19e81490d9a2a82278c0430a0e2a5a270c3690a6e12da26fc25715d5127e44c88a30bf622b224dc4a30ce111ce4f0892500fa228a235c89f13ba01f44904423876e0ee42c28b4081970da447f88f111c222c40658419a17642fc35790bc87d70c4436343d58086107c10c4389919623542fe88ba86b7167451b8d42867b03f419e410d8d9a0434503865113650cf61b39083067a42ca18bc8a31126169c4524305966a2ab40038a2c851b001c59a41b58156075455d410d9436280432989aa81df4124114822d042e477a05ac8f31206193447d404380860aec086404386ce043405a80ef0086) (q (ReplayFast.packedGroup 6 0x28c04f847f02b7154c22c40f981f22e2407540f981ca009407c858b071a185c24d40f9804a03e209fc0e5004a04fc1c8858b0c360566130880a829b0f7c41a413f827e16dc41a413f804a039409f80ef86fe161a073c4cb0026057c2b8407f81ca009407380ef00fe12241b8813e80ff03bc11483c90d060394012838f0722053403f40ef8452039c1e4868301ca009400381c90b0a166c2cf883518fa0e3420384ab1619039e114802501ce03bc0ac80070392166c07c415981de08a407380e5004a05340ac81c90b3620d20acc0e5004a03bc0a6813f06fe00540c1414d8722162c07ccc7d080d03be11480e70d060394012836b06d22e9491580ef170e03e48d4814d071e0e4403fc07f16090536114868306d60da400381c9038a3c7c2cd859f244e32a491681e50cee251a077c0e701de124209fc3950b1620d2077c48904521a0c03f81c90b36186203fc36b06d242dc00a80192096117478f83ef2222228407e88c700fe21f2073c0e5004a187c5c382650452186c2c581f50722003415a40e581ca08a4012836700060da42bf8407041a08241698b0701de192c09f8e1d1c421434287920d22ae0534473867109b212fc0ac8c5101ce281c4ec86a5125e284c436853b08e21d6c25b811f0fe2147c3d540e7827e0d9c1b480e50a1a483436785fd004a101c114820d01de143c0a6815911ce19c425f84d900e6192c58389fd124a12dc3fb846d02b60f2406c838909f613f407341598a8a045c929414d827e0d9c1b480e5004a143c8ab80ef0452083458384070a8a0cac81f8461045a11fc8e98b192206052449785fd124904fe077802501ca28e420340ef81ca08a40128367027e085c65e814d02b21b3428680ee82b300940728407089632f41148217041a2c1c104836713b20c2c6288a1f142617a48ec822d20890536823822d23b904fe0728229004a083458382d3080e10e41b383690afe482c286920d0d9a1a9443288250c0a00944ec836706d20c2c90385e9143d0396114836b06ce0da42bf9203027e12c43e983c9098e13342679211242e1b543419215220a1b348ea8297045a26cc32d9041109e212400b8747031e03940a380a708720e8c1d788a70c0a483c30685d30b9a162438d413f86ce0dac1b49203045204fc34191d5045a410400b815911ae0d9c1b5822906d2480c09f868323aa08b4820801702c6155405384570299058e1b58367242a08a41b49203027e1a0c8ea822d2082005c24887d30012148c90b899f0a2a1b341f1938105d6252c907887703ae468209fc36706d608a409f91d5045a41041b5836706d2480c00b84910c9e1f4c0048523133e0f8c28a93810fc632e20a6d2cd041904fe1b3836b06d215dc901413389e613b4248410f804a14045d281058326101a07cc4a3004a0e342c7858b092212fc58640eb804a101a05acba507b6016c9bb86950b3a220c1628395043619ca04bc01b0a9215c2041c10b09ce092423b81e5030d01f6012805b08f20dac2bf83c9098e133426784e30d0605d441088bf0a5232cc86090c7218a11dc33b85ae80b7128c1ee838d071e001c7174047812e03e2021c5930b610096075807d0266058c012813301d6016c021836b008e1f4c1e484cd097a04fc2148485090e156405a905b1f8e32cc04140b58ada163c25580ad1581011e012813300fa03ac02d804306d62e94292849120b60e1c1c284a3008e02d42ba8429090a121c0328fc71362020e9208f2701560c5a023ca5508f62942012c621026601f4075805b00860dac01280470a2214940b18b8f0922128c0a6856508f6121424380650772295436086f50036043c2e382f30cca193c0ff834b02ce041404141638a4a120c1ee8a50804b03ac0b1807d004a149431080b5026603ac021836b0ae611ec241848500ca29543478aed247d0096310813301d6010c1b587d3099a04fc0128483090a15646598aed0d59058e310813301d6010c1b5816303ee1f4c266813f090612142ac8cb302dd07de099807d01d6010c1b585110a4a12441c3838506f202d42ba848500ca29544e7816f95da49120b1c621026603ac02186970d5e009429286c109220e1c1c28379029a11ec242848700ca0ee452a89cf0b8e006c450414d81d601f429280b4804b188409980eb0086133409f856d0906121424386c1138e15644548025137504fe17b80ea8267010c1b5805b06d2412c03e80eb0a4a14449178133245604fc05a8429090e48a46c68fb70d5e22a40558f1e827f0dac021836902661494075831902de121c09f413380860dac1b4852500b6412c03e80eb0b1e2e9425583cb07920c647db84330a8215cc78f80ab1126221c013887d049a4de203ec2f501d6090407582f5174a058c0a681f70a921424021836906d648bc02d8729245645948258e3f1c7642dc9148d8d0d5e271c50189e7125611a403e8149073222a4099853311fd0bd602180eb0fa60c640b7856d0aca14520a6c0eb029a0bd424182f685eb010c075814d098e1f4c0b782bb8ada1452082c36b057a041433b82ba820b041450042bd9e4603f48604151a23a445c33b911a829b053423d804300b61b7a0a6c04300b603ac0a8836b1732019415e83b9174a29541db8423000e161425189cf0216385c1798083113a053488e911721f23b640ef8677045a261c26f8946829b) (ReplayFast.packedGroup 6 0xb3450b40c7851a2f5203ec5a9143501c60128071197a143406380eb01f201c401288c300fa129453d820a81d703e40128071118608342528a7a818f01140878071004a143c07c898b01d6112c228848f130225dc28e86e319c61404338890b06b613a426c84f509ee05ac29d86d512e6261c45d80c7131d043e0758733021e01f4082410f80e210e4012813f06ce01149118a392442043647e852081f300942038071089636cc33840d98a0e1f3a063c64d01b211bc25d4071804a1404203836706d201c406380e5240e03e4105830b020903e6012850f06ce0da4203850100e203948ab850d241a10e4022820f021a16242c888fd240a28846a991d3173640fc15b9103028203e2086c36706d20094203850100e20394903850d241a031c2838439008a306c086848f11fa148490587d7240a183c4c28203136d043603885870a0214340508491004a0d9c1b484070a020394286920d0872011432f88fd01f3148490540e58b1e12ac5d281930719031e23f873309d501c6012840700e211fc33887330412413c063858b07ce03e2038c50d1b1a0094280850f080e0da40388209041603946fd806f142204148b48fbb217623a42dd4105804a020c06585eb0bde2732065c02501950396012836706d2483490392090d5e020c065c9d50bda283a037c00d00dd01c62868d8d004a143c1b4820f018e07e403891ad1c8e48dc91d9169217609ec3e087770ee61d6c97c8025008a000c2bf83c90b020b4c10183070242047c35186a512ee2614499896f064a0c0c2388251051e0b2c4c34071804a01142c0820300e1031e2868d8d008a0d9c1b4920d240e4824357898b00fb080c2c0407192ee262c2f48984808b00941b4822901ca01f40a6810d00e2031c006810f235a48dc85d8fbb04f60824375850f0612061c44788e1008a2652063c10d01ca0094063807f00fa01c40a68369004a03940868bcd018e46b491b90bb04f6124c1148fbb041a143c16992cb22d1031e08680e5004a14041c78105092101fe287849b00d21204203407181ca00940638bcd021a053403e807f0452101c5dd82090a1e1404093849b0a5e032c2408071030e059a093c38f08fa1af2065c10d004a101c2a2850f045208245dd80e5018e2f340a684a30d3a126c2978aaf08fa12041e480710306032a063c14d00fe0394114800d021e058c06384a709460e2c1c08167177608241e4822706b2032c0aa8b788197053403e807f06d21a545769233217209ec8d540c7821e058c03e810d0a1a01fc11483690a021b040b3827304e212441e486ed07b21e7c09380cb071205bc2e98aed018e42e20b7c491021a00942808104821f043407280250b1e12ac087838c82c70394006814d0452061c104410d829a01f403f80e506d60da48d4816302de129c25590b7245609ec0b38be3021a00347db82150106061e186828f03070d641134167804a059a086c36b00fa0da4072816f095648ac25184a702c601fc0128be303060e440c3810d02ea1f4c0c9854d050248ba0c3c3c100fa05341b58369235203940b790b7095648ac13d816307ca3c7c91381e525462a4a0c1c0e502de129c0b184ab17c6053403e807f004a0dac1b4858b06fe489c31b860f15da273450782c70bde0a3c186808282df058c03e814d06d60da48d480e5004a3c7c3e983c9245e05bc0c18bcd072a48ac6c6858b0d5e489c0f2894882df01f41b58369216e05348d480e504e605bc185827b2456163c323418380fa05341b583692352058c072800d1f6e08543e9922f00fe15fc13b818b0ee64be40c1922b1b1a1abc50785fd0d3d060e03e814d06d60da48d4816301ca00347db821504ee062c3b8884709221f4c91790b7096208a478f807f004a163c144838d18ca04cc31f8083059219d4113865506961c9497880fd071105be0b1807d00fe0394012836b06d2266c2ff85fd0c1e265c4d292271912162c1f2838c82cf26544cd85e90d9226820b1c07d06d60da4914410d81ca01fc0b18491094e128c0ba821b0a8a04344f0416381ca17fc2fe816313d61244251821a82c701f42a28458829b01f41b58369029a48a43e9836b00fa0da40728025001e2f340a6922b1042129c5c3807f245e1b043578a0f0bfe17f44f38a1f08fa32220adc44d08a90536072802503f1020e0128969093a255a03ec0e500fe0f242ac82290d0600941b5814d00b6020c03e8b8707220e3444184a709561a3c57691e9247e3c8c8da81d50d92250c49c85e9129101f6072808300fe0f242ac822907820f6c03e84910702020c01280e500b601fc2ba821b021a27ac2fe89e08107009407283c9029a016c03f855904521a0c2c9858f0e3a042c0ac815b07b60dfc24881ab099a131c6c69377010605d20adc3c904521a0c072807f0ab2053401285930e3a016c08581590b1e1614576868f0d2a13341628673160e08320acc36b23d243048da8f23222e01860ea8060829b0394012813f80b611e207cc49b071901fe03f80e5027e001c00686d301f212240a681590a0e01fc09f800701ca0034369814d01f212240ac850102ea0f9c41a415984520dac1b491e1045a412c051815b013d0536072814d01f303e4072813f000e00940ac83bb07721614247838c82b305645c440f981ca04fc00686d3000e01fc114836b06d203e48f0822d2096))) (q (ReplayFast.packedGroup 6 0x849018023099a133c90a82972209008e148836b06ce01c41b480212406008c90a8297220a4b5c248813726f21524651402385220dac1b3807106d20084901859d0ce6124409b93790a8e328a010c36b00a20da4038922900460dac028836900e200843e9922e80470dac028836900e2008c255922b216e09dc13d91a904e209cc00785930349008601184a709561a5c360804506d601441b4807124561abc4c590b70926009431889a11082210c39e877901a2034c09680532352003c5c38f1f03b2013c4b4818d04aa252400480210026030c454404f804a0144038836b06d2008c24984ab24561abc31888430ef242dc420873d01a604b402991a9170e20ec3ff84a70d2e1b044ea820f14ca032c02785c5244d014e1b5805106d201c401184ab245642dc012818b0626083c0378fb680471f4c02d802306223192011c05b00a201c41b58369092248a43e9922f0046018413a82bf065e014c082825b076628f4187922b216e0f6435788d113ea032447f402380a201c41b58369092248a40118045004a25dc4c580cd0bde17a42c5894d130a4d8c1c6406180a201c41b58369092248a42a187d305d6080c28a81050ada327202dc05b092201441b4807106d61f4c9178023245a09c437686cd1349016e028807106d60da424892290a861f4c9178023008a09dc1388273061632e402d8a470a2a25f44c580d501d2145c35781031175016e248827704e60c2c138805b00a201c41b58369004a20848d4818124521f4c0118cb905b2080c5238083053a0eca02dc05100e20dac1b484910a860f243e9922f004648b402289330dba1b344a5402380e20dac028836900b6478401184bf0e4613441e48025012a12ac41090b7021646a40308f1e812b01c41b5805106d2016c8f087d3245e48a41e4802524561abc6c68949012a20848d481d51e3d025601184d10fa6014403881d880b701441b4807106d6008c3e9922f245212fc39184c909a20f242cf895917be20f436182a907060054281922b0422367435783931255008e01184910946086c524807106d601441b48ba50922128c011821b00b601ec2cf91e10b0a489c25381750a16459424990b724560a44152829f012a09dc13d827306be46a204ac04524c21e0c39e807106d60da44e092ad235216c47db407b8cd649d4339405b86d601c402883690046124425184a702ea151410d90b70b2e19ac373805b0b86070c1b5807106d23c7c88880fd1196231c2fd88d480b7124401184a30436165c339829100a20dac0388369004a3c7c2c590b7174a48ac5c383912352001c13d8e8112b24782011c4910046124c028836b06d201c401290b7174a48ac022858b07ca165c1c88b87001a46a47db827b00b6073c6bd87710eea498c40481af0c5e478433a833680b709ec038836b06d2173c33a862f2452210c3bc83128047124c2b98465174a0144038836b06d2489c011847d1e3e016c04a805106d60da40388025216e2e94915864b1c7e38ec022833723c2077c04e8939128e250449e87830ef619e429b84e10e7a4aa43f88d7b0f5646a428f934b015d016e1e0807106d60da491385730aca42dc02281cf0dea2f1419b91e1013a1e0c38b8bc722220aac33780f701ea004c19c8c950a221b6a011c05100e20dac1b49227092615cc01290b7174a48ac0228b87235209ec04a8023039e35ec3b892631afe0cdc8f0402380a201c41b58369004a2e1c8d48aed091a008c07d80d10e761dd45498f1e804701c41b583691e3e07944438935004622da028c02500b601ec3f084cd110605b45d2805107b629541c78167012b1a5431b843480a301ec266802500b602540288490812b01ec44184cd0fc200941ca8391016a03e203dc02500e20f2402d836b02c601ec04a84c7018e245c0ba882101d60e341ef88bf04a614a4763909114664302075c02500b6025406389171042131c0ba87d3265e01ec03883c902c6042c1b5858f0b16064434786190a4e26ec12484e703ca1ab414340c7812a1f4c258807b004a016c03883c902c6042c1b5856d07b62e1c41f80eb0b1e162c06340eb80f60f6c41f8025170e15b404a87d30962016c03883c902c6042c1b58391071a001c2558b71018f0644360868f02b226ec27380eb03ca0c544a4409580f6009404a83db07720edc003858507210256012805b174a031c34783c902c6042c30c8095029a013c05782031cae23620a6c025079201c40b1805b0216031c5d2868f00f62e6430c815915da12441c0837f0b0e0eb4004409580e201141b58933130e261445d81510b520af203ec07d0bf6278c2d4893c80fb01f44a5407b812a053403d409580f60094293856d00b6068c253882100e20f240b1810b07460e342c7858b0d1e18643b68aed012a1a0c0ac407b804a016c03883c902c6042c1b580e502d61f4c26383a30d8205d4240847f0ab21a3c03d416b804a039402d835500e2058c063868f0dbe059e01280c700b601c41e4810b07b611fc5c38b8f15da05620b1c02500e20f2402d804506d6000c267801b027e031c5d2868f028210e42a9816302ea0d540bb847f14ce2e1c5c78aed0ffa3c8c82b91e91f8606d48da4163899e053625384908283006c26783b907b615244878490827f133c00d8046821f044408582c325ad03e62ce8a9f0cd503ae038836b02a2) (q (ReplayFast.packedGroup 6 0x77c0f5418d819245940eb81eb079e3ba20c1cee902df03f432e416782b245c48a58291030603248b284b104e2059c8ac859302dd060e258914b02b245c4148913b03ae09c413b80c922ca06241258ee882cf09dc54287bf25524a1c738913b186645d44ed908682b3452c0ac915902ce162c07484b1155e165c0b78182830f4ac453887368307000c8bb898922f21da46c541678522162c0b3816f801e123c2504167a2763ba4001827104ee07540c492a9122a04dc9864161a2ee134486f415981d245d406491650962421c24c8d71078e3ba2081c0030e9d03a65bb8597019b45dc2588003019a0a444c487d322f10336001827505a60e7409b9178819303a42bb80e90b4203248ac80cd22e212c426680df22ea000c8bb85a1003a264c148815881d303248ac80cd22e2452c08180e90b0a16748bb908702c245d40b3913b02d7000c00784910d36124c13b816f0e61059e63689f282c303248ac80cd2296040c5d240e98192456433380cd229644ec0fd80c922b203340818ba522ea45c477481df0922041424984a310ba437c843810b000e03f413d80e91549040e8b884b1097a131c26784cd21be45dc0818585076a0ea41d7816122ea36ec0ef8ee882c3000c8bb90df052e12ac45f83ab071a05d47bf848724e630d48084103899e437c8b880df22ea040c333913a81bf133426384bd0b1e12ac45f8ac102e90326066836d0192168400e80df171e2aac279849081bf032406f80cd000613348bb84b1003a16848b88993052205842d092f28193037c0669171229603240b3859d22ee05ac8ba84910926110c774416b82ce16742c2816a82df17548b9416d80062a520b5c00322ee124414589b104e6190416986a7073a45e20b3d17109220414249816721bd032606680df097a133c266914b21be03248b8866d0926059e7748bcf210d0326064917482c72d9c159809c825b016c1dd40dfa27603348b880df0b42452c0eb81850fa64c3206fd13b019a04b406f4161a2ea05664eb8615108a1fec0a6d177261a2bbc6c5412da2e200744c98577020a437c89d8ee9052212c4096871500eb1d1403a412d83ca4abc84340df820a437c066917122961c0406f9175020612442498b671dd1040e25884cd1b9e45da06fc0cd22e2452c08290df06da040c8bb84cd01bd0416267801b10dd040e0eb8af7052e31dc13b818526ca1e0c3dd8587164245cc2498b58819b033403b9158819b0334065913a81f7386c65140df80523ba2066c0cd0b322ddc8ba4075a646421a014c003210e03f48a5915903aa03ec39d874502060bec06f8de322e21e0c3bd87170dfa310401483c700ea459480884910b32005c42e410385221244138849325bd03ee8a581d50f021dd438a8c771af64abc8bb91750f0e45c2075c58f09562e9432385430c66149c28a40e9a10e09dc07490df25621cec3ba8b5481d303a48ba84ab22b20d745d1917103c24592074d087001207546bd877124c6004c600901081a3000c2499175210e09dc89d879d21be4ac455b873b0eea00243e08015041e40440178f7f0ebe0a3c297835903a50336843849904f6178c8b940c9a296437c84380c922e2032e2cc935e819312645e78ee8818f000c56240c3806e11142bc40b5803a00dc0d640ab8006156c4e980171dc244d480480ab03be24b489d850d228a08b419d40ab8ab6005c804913d0b1644dc89f80ab2276176401b80af88160132055c003227e49b42668491092614340a791448153000c2ec880e812b453c1bd91fc810b06c41e28cb0810705cc0f982ae80fb3e7c7ce8a591f4901c61e783d11f5101be2a18a7480d7150c35d406180061e9a02dc4bd06a901461e0804f800634a2022c16101e500961e7831f0139008e2df863480431bfc001c36b06ce01c41b48021240601142bf80030b42475401192610efe063c012860706ce0084038836b06d2480c2ce8367004201c41b592150d9a1f4c90b402586ce01c41b5802106d2480c2cc8245241d000e028820f06d60d9c03883690042480c0228003009e005c00d801d208244148ea802324c21e0c3938025010a052402c9158804b0d9c1b5807100420da49018f15002e41040038051041e009405480ab00d63eaa027c36b06ce01c41b480212406016c8ea804f10dd016e028836b06ce01c41b48021240600942bb895910e21f4c1e492150dda0a6c1509211242e1a0c09c823304e605cc366831113b217bc50f405186d60d9c03883690042480c02891d5003a16842bb895910e21f4c1e492150dda0a6c15092170d0604e413986cd037a25b2028c05b06d60d9c038802100a24414027836b06ce01c41b480212406124415187d3012e2904651405b8046011402d4051808a008c028805b92e22544101827480a7329c08540518fa6013c2488493008a0d9c038802106d6008c930877b0ff64aa490b8051197209dc0c591a10516484462c921280a30d9c010807106d6485c0278491008a008c930877f031e0da4901857f22b2130c65185490a8e01441df83b909a616643e19215241e1b344c78607068601f2028c04506ce01c4010836b004649843bd92a903520da4901801720823c540a48b6f1216241c8d0832f043a08fa027c04506ce01c4010836b004649843c0884d06d2480c25887d3099a485c5d5921480470dac1b3807106d2) (ReplayFast.packedGroup 6 0x453c2ec8705036a4542120c02922aa177c10883c114a612c45d241bd8fa606f48c691430052177c10dc0751de106f60de80270fa62abc10d800300524d1c42b80750ef2089a119d0851af645aa113ceeb1dde38c475e421b8e0a009a108c4ab174a0e342a1874c811f156404782cf178106f63e980270406000c89e91450052177c10391410cee203c40493b118ba18ac13b849304e2124414881bc840f12ac5d288bf0dad080e557802683ff12d409141f980ea3baa0f5c003153106d600182ec81bf037c5d24027804e45848a387d3005244dc0da81eb22ad07de0598779144d07ae8b0916322ba000c2ef8583252e203c4358905104a177c366843f151a18142f483fa836b041486e829722c600a42ef816b1dc9038e01b9018804f1f4c0148027231a450c071916d230a000c20585df122a4a1c4ff8ef081c700a48c685df22a6038c0ce917e81c7463401485df230a000c20589150b064a1c94b8c81006e06d480c4027804e1f4c0f5913505224554014914f1942124c07141eb804e1f4c0f540e38006038c24841eba2aa074e13a81c985a60226001839c804f07243e98029004e02241489347000624140b5926303d502263e98029268e00a43e9802703a602220faca47092102260018583252e2454943890524c60a440b580291dce3bb43b29261011232841b98229189a124c248854f148e0fec21c881283a70a440b580030052160c94b8915250e3bb43b28c81006e3a940daccc30369009e00191450bbe245494381ad0006177c48a928705f21d24148913f1dc202cc082802721b5038e2588988804f204440b80270926182c07141c98fa6074c01481c9268e000c42b877904e209dc7388b551dd507ae2e88eea83a71f4c014934703a607220ecc3c71021074e00188570ef209c413b8b5503a5069600181a51de5074e5bb8eed1dde3a0c75e41c9800600a48a285df122a4a1c0d680030052451489f85df0b064a5c17c8703020a09d486d83fd168e08a40e49009006e32020e4c017014e10e454341c380061bf20dec4b113ad06d600b8838835f07540c241ada27244fc20589ff1dc106ae25883c114a5069621f846283272f6c103412d802e04b41de41918bba000c6ed8904830f075c0594183881a22ca0b5c1d5016505661788b86829b4b9c3e24123961e2eaa077c2a9132503460018857122a013c3bc87dd09264bfc0c440c98006075442b80b30ef20a446988a928167000c091407580061392014c075092203248b28ee90166045c066814d21be0a448a5802922e22f5c3c1871724f2421a014c0b3053200a2059cee900ea124401480c922ca45dc059917113620f3c07491750cee03448a588db01de16140b5908714fa0fb453c8ad901fa437a077c0c922ca3ba48b883cf00ea12444fd90df096a318407783ec81a303248b28ee9079e03444f440e98b220a2c619827306162a9a059c029034e00a42c69087019245948bb8ee900ea1244249914b01a203a48ba80b322b2003c0ac8003005203248b280750922124c774858d210e0344074917501664564007824304ee45cc2ea81db10ae2024381863124c21abc114930122f102ce1e38dff016632bc3da86010525056634d90df04ee12d40c340b3800602cc6ff40e981a23ba403a80c922ca2e948439159078e03a486f84b5163620ac99140e980520a2c2138075092215c42a48d8b194503365268274805303a403a8491029a44ec77480cd0052437a0a6c2a9088209d2014c0750922124c8a581d5005245d4843827b0cf500a603a8ba5005103362488b17055614f406640e981d245dc89d8ee9029a45d403a8491092605648ac908704f635848b88c8d152505660649165029a45d403a849109260f1c7138d7122e212d42cd89fb21bd053603a8491174a12948ac80750922124c06491651dd20f1c6b884b521be29e416482ee81d344ec8bb80e9229503de6538e0281d33ba40ea80d103621e0c3bd87bb255201d406491650922124c6f9915909560642068c07505220a5c86f853d092209c4066caa301ed01d677480d122e203248b280cd09a2437c0d584b100e903460ac81a701a101d654180750f8903460ac84b10192459489d80e922e203440c1827717bd03460749171032645d400184b1035645dc30a88450ff6275c0a680d08327064c8ac80e922e244ec25880c922ca12ac2c78ee90b7a21641684193896244ec07491711dd203240d2916481d3056406882a9227605648bb8ee901d245d40c98d6122b1064e0649165035612c41e3819310aa35c43138b2683570a4406841a584f245ca0b0c4930bc503460ac84b101924594138827504ee034446d8c3322ea421c0c69171034a45642c9800f0942124c7748a830f7e1cd43fd92b1148a05820d2c0c922ca12c41e28d6913b506365028a6317390346138827702b212c40649165227606948ac8167031a09c42cd858b1dd2264c00380d10941059e13a83830b1e12ac4ac8d6102cd069689d827104ee12c47748193800603248b283c710aa1efc93792a9250e24140c583730bce45ca0c6d17103070b447744167a58a150c293933682b3059c0ac9171019245948a584b1031a45dc26890df0306421a0c8d1751af6421a0c6c0c922ca063489d8191087645d4433861522b221142c987fb09421a6c2498a4e8323003c774915907a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1774077421b887e177412092e51b5e3baa0f9c59f0b3a4522068c0d122d5057e068915081cf0f141208bf725ca124c24884b116b501ae01385990b2e166c01487d302be039c8a9914922aa10fc00182f1021a1de4972822903e6451c035908122a20d5c3e041f39b5e3b8a073c15f004e1f4c01493470b2e086c014859903e64d1c03a8029268e09049728acf16ba233c258849119463b4c0738ea483e74d1c03a8ee683b308b4378415f8fa6009c2cc85970b3600a489a9145228644e421f82f1021a4b94114822d159e2d7480490db0962004c2618491014e057c651416780663df2035c585095608445d283e50b720df403540ef887e1f92071c2a904e209d4026c1b505960b8c09c82ad092d009e013804d0fa6038c19e82a917be03340b387a30369038e19e87d30052038c01380ef03b24d1c120802906720ba48098ea51c2628c20eccee1227240240ec913c81df00540d982630a9205f2071c33d004e01343e983430052081c2bb887109620a449a3832501de0d2c07181f286970afc17a918086870074411823b1ca61bdc564433d955e013219dc69117c20b2c1384339a2de403c194c80105e10c968a2913f201200dc0e1809a85a3208c0d9844f0f32153c4f741d9879e26a2077d30903b102ae00e80aa80330064077420189260c1a0fac015256907ce00e89fb0aee264c871908b09620a441328ef083b30a04120411b8bb2041a026c04d004e046c0f9913703b2456c1548bdf061a033413b915709620b4477241f3823601340ec802700520aa45ef830d12b2033413a8277002a12c43d981f3036a19d41658139092e073c0fa81890ee249bc3ff839f0b6a459a0fad13f227214fc80441f386920d2c1948201092d076608d804d004e04de154883d04ea06d4171868502e604e40f98496825b1a04147411b804e0134027c2a9026d013602680270052013c8b0917f023645b48c2840b0a7e2f7480c87b510461ffc0e786888237009c01492c9125a4062027c7d3004e00a49a3811b04824b94096804f22ad04b60968026823700a43e9804d004e07641928029268e27ec0fa8493023632845fb9168864b01343e98027003a264c2bb82910a9e12c413182bf0052461c061901a84c727bc11d882304c6394a0ecd347227e44f412087bb187e3b8208dd0e122ce12d43d98d70817702ec61a404d823607640138029009a45848ab91630bbe080c937804f959e27ec86e404d82360764026804f004d0ba601b8280809f00a49a389fb03ea124c1748ca10f6e013a174cca122d1046e01381d9009a0c948b091850052463400e82e9102a21042af91890236422a174c87105420a6c2bb854f13f6007401b8033001240641748f84864b009c0ec8325025b458c00e8577025a264a192c02703b201342af88710aee0a4425882bf2316461c741908c85d308ec41189ef0106081602a82d904090b76413820283b32ddc0d6c2dd1b160f3409b404d96ee01348a2913f2762450c0ed886b151904b625880b585220afa028c17507c204b2026d137004e00a489f85d9035a0ba48048587226e44fc20585d90169009e026802900a21f4c8aa85df226a009c2ae914d03b24544192914904060904125824d048a49bc4048779100e453c357908104f635ec31685ad0b5208ac2f883f912750c96013804d0fa615740d141d98e0a013602891470fa6009c8a7804d229200a40ec8ee2809b00a420591550bbe1334261804d147600dc805431fa4de080a113c56b0ac614520d1c0df099a12442518325194502ae266889714ce068a028c31f00a2009c0558705044d0cd61168060865f0a4405943258a8e01ea113c0290fa64d1c18f80c983f2032412492a9044d02ae89e80ab227200a4191c7a5079e3b82055c0ab0b0d0c7e013855d00a106d6196827480a301443e9913722c600a42ef80751dc901463e98027036a01440149347063e090403a8ca125ca124c7738c2309210c7e03a8eec80a31334014934700a10c669438248836b00a49a3913f036a00a40d6c249250e06b20dac029036a133401b84c31476402218bd2a91ce10c560e18782861b133418640518922130c249805114a90c462668332861b12442618ca314aa32442b283f285f3080c6ab82488007000c17c43098006288a183c0030e610c0e00186088213000c08442ff8006195a17bc0030cfd072e00181ca83bb000c0ee42f58006275a179c0030f610bc6001882e80c7000c03142ed80062032167c0030c710b260018538829f000c0a7409b8006026a098c003026108c60018230858b000c48842c3800649ca15fc00313110af6001929c856f000c4b542b3800639f2155c00312cd0a96001895e81ff000c07f42a380061c3a0edc00303b509f6001827c8527000c5a7428d800617e20abc00302ad0a1e00188728503000c5db4279800629a2132c00310e9098600186f284b7000c377425380062462128c0030df5093600188568497000c407424980062452122c0031211090600185828407000c4824005800600120dec0030ea106d620585d90099009e0de8203226a009c01481b5049245241209151000645348a9802922aa177c4078809048909062c782408493000c8a69153005245542ef880f1012037c8a88245a10209ec3b5914e8487000c014914d22aa0be43bc81e51af642020dad153229a) (q (ReplayFast.packedGroup 6 0x12406f89d3003a264c1488577096204141bb83b3074a4434061912a874b00e41d282bf0e56443a1d2c2bf22590dde01c81590b42274c00e8993052215dc25883d5074a0afc1d44281803a16844c982a105360252024c7d302b2168400e899305420a6c024809594ee0bf40b9404987ea492c0ac801d0b42264c1488577096204144e98333009228bc01383df050202541bb43e585ea0afc8984281809200e40ac801d0b42264c14885770962274c1ea83e520e240ac140809a87cb0bd415f906e87bf00742d08993052215dc258810513a60f7c1ea912b05ea44a21efd06905ea419a1edcbed02e50f662ce836a840309dc100430d89220edc291850b192205d41ed8e0285ff12446d583b6812f133c24880971945068e0d1830c82b328bc55e83f507b10506175937915ca26b2023c575094605040234143828605640e783c104f903e636682fe800b00143ef84cd0fca100421c840914aa208433e83db01f10de6288837887bb16342cc83df001e2e1c1ee83830e5a0cec2e4433381960cca1eec00f11c90f6601b8ac687ab00742bb899309620a4415b43338b4a1f4c02441cb803a072a194c59706650b062458328826f166c09b42118b1e0842041c2c1010501fe006807e8143161405043058ae60c1204bc4cf012d0f4e25588be84af095c564425986a60962055c5a10155023e2cc808e879b107c3a94139847204e21e5c5a110e10efe2a1857a877b001c2be43bb80660fda1dac5df151500662cf8018875f1ae408543ab811243fa1cfc08923fd014625e805086531f842cc837f011e131c194437f8b1616641c1839e86530ca40038a6d16e10ca61ef858b11c62f52188c599011e2ab45c483590d2107e63f080e4813300e41ce404987ea012404c9035145e02540fc40998b4200744c982910aee274c4fd83f5096228bc0fc83ab01320adc15f906281330afc89240498b322abc04c8049203a46748c7919708160eec1bf404987ea1664024831106d502d6434812a809302641fa804903f200e405a80950e5640da04ac8c5054a1f7a024c09509220ebc024892d2079012624980b5009200dc6e140498bbe012205ac92d205d02562588095207a02d481d4095822600dc19491df0e56025205ac0b526f102661fa89d301ca0fd41da81f9007202641de90490e5641aa1dec599003a264c14885770962274c1de82bf0e5641a21dec2bf208d02661fa8099107e332c66743bba52e0bc204cc5770962166400e899305220adc01c89d307ea07841e08099221e1cac896409980720eec04c82bf22550eee15f910c876b166400e8993054229021d9d007057e40121d7c59909220edc279850b0a0a17921d6d02d056e43da1d5d127056e41921d4ceb904ca3fc21d2ceb704ca3fba0bbc177057e449c799826521a105de89290cf04ca3cc209fc01b112e04fc2a9817681cb00742d080e482ef14140bb439f966a2dc425584c71582117a1cec1c305e103965ba8b71098e332c4e5845f08fe0394047439982ba2ecc68a439380ea3b5a1c7d32d098e30d21c5c033157901462cc84c700a10e2601980050fbe4dba1c3c02f1f6d0e1601b802f1f550e0649d878283bb077495f437f888a17749b8437d878e001453087bd096231b46f943798036133c2848491008a15c453e834919b50dde7ff900505ea400a18ac31518ed0dce79b872b1e350dae266882d092215cc36f8c90866b075c19a4369a52e26421b3c29105190d7e01c803525310d761b983770782124c27f4355a27e077c13e434f8a26450a161c29705850d2e1e785b28687077c56f4339806200d47a0432f85564252192c3c70f0909a62cc8c66817302e410f826882cb0d240b2432385a622ba17bc44905ed0c5e1e3878516290bbe5378208846700d411941a585a60692174c29117ad0a3601a816c84870754119c3151801086e6bf83170ef507de01a80c883e700cc3f241a583ae0cbc13a415f845a1462068c1f322da16848a940c9838639b2035c0331f09009e03587d30052009c9a3859d0b3e07e406482f922920ab477140c980d600a4013859d051a07e2035c0290fa64d1c0fc815f00d645b41568ef080d7057c06481f904361f4c03580270052092410192a924de03440fb8207034a08cc156824925523af46bd8eee834b1f4c035821b03f2009c01481e5039e168c7738acf034a3b4c114938683ef458c8a39157087e2b3c08690dd0452039e1778495270d0346124858501ce3b9c1e881e5074a03420afc0c9043607e43e9806b004e00a42d09153268e057c8a3820722a2090c771415f849216842c28ee307a207941d2815e8193086c3e9806b00524d1c0fb8207019107de3e98029268e07e410d81d705d2458c0fb800285d31f4c0fc821b03ae00a49a38184843700a40fc821b051b0c8c89c421b80521f4c8a285df228607e403580270b4244d49d7821b226e081c8a0867705fe0a341488297096209c447590db0922130c147801b274a128c0a0421b805207e477083d1102244fa0fcc06b004e086c2cf81f92299086e035802705d2453401485a122ce10fc8bf821b22b642243e991810bbe44f4103917d00062644086877925ca08a46bd8acf039e4e1c87042e980d607e601487d32302177c0fc913c843701ac89e87d32302009c01485df03f245342d0821b22cd0ab61e787a481df) (ReplayFast.packedGroup 6 0x39400e8045000a01948dd80490fc214448da80271df6077c1194065808a04fc1bf864b00c904fe00e80e5000a46d43e991bd00c2077c77d40e5808a04140228077000a011400e87d300920394517809681cb1f4c072911725f60cd2072c7d3015a28bc0d4802704260b4c16240ad8b1e037c2558ba507a612f4056401d808a04140028397003a1f4c02491ef0b4215dc39283d506650076002801d0fa628bc8f8813f004d0076325804502d603940228a2f0b42037c00e8993052227ec2bb84b10c96009c01a83d502ee4bec1f2416b8b42192c03b80df035902ae055804882c708540ab41058916047410c404582d604140228163033640aa0b1c04502d604143e981630b02066c1699071208e07742cc8b7720d20bb483641dd833641c42ed819d20c5058e022810502d6066c10b903a808b05ac08280450a1a068c816404583461f4c0b58105008a143c80d4045820a1f4c82481630b020114171900703ba41942cc82b116ee381c010814b00623d4a0eec2970352192c1578af682c704143e98163034707242c04163842e40f2082c16b0a1e05ac08281dd04860a341168163008a43d20b1c1dd020a05ac26685690346124487490ef0926058c76a428d8b02066c16982c52285090e0ee828d0485074e14881d2848705ac287810502d6077428691450486011487b41f78a1e338a0eec16b020a07740fb850f226907de082816b0a1a077409f919c83bb05ac082850d0b4200742bb899313f6143c258829103ba0afc2d089fb003a256487a83d5228507761d69144820b05ac0fb85990a1a04140d1850f0b02085c5bb82d3057a077416482c5226644ac176912e859346348c282c185da46220eec1dd0112443c89691311d0641f20eec2c5052e05648c385d503b90af616480890579068e2868599099a1244280835b14aa32440d141f782d6085c0fb8581145e066c02282d305c60b2417f8035058a0b0217fca2f22fe08b46bf8d530ef6083c95482091ce208fc13b83590f350b268a982c521fd07de10b87d30b02011416980890b020b8c1698a2f057a0b2489381f721c90b2651782bd0c960b1414b918113820abe9b28277041e09c410482af06b208fa15ed101058a455215bc5470da901160b58a2f003601140044217803a16844c9829b0b0204e410b41e1832a1e0a0d2d24505ea493a0b5c00502d6133c2b48577034a408c8dd919303c246f4146c08915120b220f0c005099e15dc8c9902306f6338c013836725ad06960b584cf0aee07842b48005051a41743e9903320be415c04485db03490a36517816b19c64b5c14884cf0922124c2bb801b000a0a343e984c307720f041ba87b50f76498c17892bf23e10a368ea87d30592485a0b5ca2f02d505b615f921682d70014013816b204643b40b69193051a46ec266836701990a36876816d2326090e14b828c82db16841ea416b804e001415b816b02da410482e87d30b3a133482f82ff0bb60c620b6c027006a05b4121859d0b3247bc15e92428487009c01a82a50f7a1f4c17f84cd23de090c794416d806a47541218f1482d70adc002816d1ffa1f4c819905f052e176c0b58eae82db0adc00287d3027e00d488f816d23e10ade00283970b4200744ac8577056e41741ea8724856f15dc00e85a113260a442588005056e0afc3e9905e856f15dc00e85a113260a442588005056e0afc3e9911e80c308b42ed8060808b141c2808007099e0114653834500210a6615591fc840317548c341a387c219c20cdc59d099a28e42488507080e0edc648819a82b30a5c164413f8bb603ee152824c8117052404540af81f6124203dcf1b04ca42ca024c59d0fc2068c2ce84cd174a1f8403d8490800b1f4c0028039053224b409f8569145e3fca002c92d053201242ce81050bba02bc024859d0bba0dac1fa81590009012609f8379027e0a64496836b200a17741d9900300923fe403b8593001e12847ff82010d350ece1458d8a809324b414c85dd00920a4c3ed8c81200104fe1b583f5027e011c1d7828b076609ca09fc92d027e01241b58299200a3f7c1ec8ff90b26003c250843b0d36124c801807704ee0c1c7ff43d98352401c80083e320060bc43dd8c2885331f4c06a836b009206a41fa829907c624b41fa836b05320f6401c813f07be164c00783dd09421a6c2498277145e4c24809830720310f7e01c83f504821eec5178fe1202a0f7c98443e398660a2c2c88273064e0abc1a88c6526d90f7e614900c87b324b409f802087af1674333888308760f62186cca7095d0a66441843b05320c321d9c32b129d0ebe267801b0922380c70c84f30dbe0ee2023c71d0036133c00780470941043e00d84cf147e1ebc08788971996154c1d780f287530c641ba43a5992220b21b5c7d307490c36266859d034612441b5807b861a128c6a1807b0d2a0d242a843a5925a04fc1fa8377849a24dc199433d87ea080c12692630ef224dc5a3833d045232e41eb938086231e3c1474305a21a1cac89542ff89860bfa160c2bd224904fe1fa813e82db0a5c0b6416580663d020acc37f01bd04fe2ef8c6e821f1ebc2b3801b099e225c09f8045021e059408840afa00202bc7fc408f845a0432032c2c1011e0c14032847f0621030e2b58563097a0f8a024c1590b42012497987d307ea030c199ca2f004d030e0ac85a10666))) (q (ReplayFast.packedGroup 6 0x492c258829701220afc0d24091808e0a5c00287d300ae031c00b801b083a06a40a083e3249612c4048803900660afc7c340918006001400b801b083a011c14b838904260994048411d871202ee7b78f551ee602ec24c8d35060d02467b082f51ec9011e0018005002e006c20e8057018e12f4263809f0282011c024c5990b1a01442b6811d00922322023c7d302b2050415d88c9087209043dd804723d23c240488c1e808f09140c78241252e011c36687eb0c0a4534307914e813f131c0028017083a168411d83cb013e0b440be80a6823b12a4345404787123e9a001c005002e006c20e80470352000c2cc80c30b1a21bc26380510ada1f4c079c14111920f8c024c3a306761d2a001c04700061f4c02b80c7220a3c5490b90ab096209a2001c0470352050400d8005002e10743e983f5008e06a402484b107c6222c08d80f3221e09e400140f3852e0994079411b8072059a079cf1d1d263b940988416809303a405740478036046c024804701e64752023c005002e16842bb8047132612c490b910521563c54148812280930014286804923a9046e00d8281000a005c00d841d07163e6204fc0170b42236c4c981ed05b60a841ed404998ae236c17281730b4207b200dc0050fa6015c06384b1009201449258505004e027c00d811b043201d476c82970465046e3e980390236047439590f10d9a065414b933a823b047487b411b800a1f4c2cc8057249600e400b833d023601d476d411d80720a5c39582871e7203f486b401b813e015c0638049000a014428287d3249615b426384b10036020c8f8811d055d03ee16982ce8037015c01387d30b3200e404180fb0072001400b811b00360bc207dc72b23f9027e02b80c7009200140288505004e1f4c92584b1013e03ec0b682b1234d05b61c98039052e24dc18a885103aa2eac78e409f80ae031c2638049000a01442b685050106475402b80c7000a0124028856d098e009c0418abf23b1020e2cc8005002e002411d83cb104605f404f82a1010608143cc40fba20a0a5c0b640c7800a005c3e982628093015c07d87d3096207745178027018e08643e9805702d60122063c0570fa6031c0bb81f925f601d476c4177a48a3cac88f81d707a2090c86440c78072031c0bb92fb00ea3b7a0bbc039052e0c540eb8176843346f40fc90ec842f0a1413841e1a48a447c7e581d703c1077602b87d304ba28bc01381dd232602648ce41dd80ae03ec3e9825d145e085c0fd82b703ba47a408e8f0903ca2b8a10bc3a30431077602b87d301f60974517802702b21c2a02bc005002e002422984070b0228bc28383fd186a029c02b8487191503ee07d8005002e1f4c13181a90fda12c45178027042e46840ee90e8856343a449b829710a22eaa10bc217221e4bec36682af857e2a241674217852e05b401c8937062a000c0eb921c81f71f4c2c08217029e0b4c8ef80fb059d098e24883bf145e328a12ec005002e168411d83cb1046098c729854f04ba4e02146c131004d09a614b812284870a5c3a04233857e3caa05dcf6f05ea3dca02dc005002e12f4263805b017605d210cc005002e12f41c742139d3a0bd474c41f9852e0afa0fbc27b06110786018831483bb00e418a41cb91a62f5a035c03900d503ce002801701e5066e00592dc81e7319c2298cbd1572141c2c2850f186a16c40798487086d05ae2ee93188197143c06541598bba176c8f8414f8baa4c7a00dc01b229d04fe1348004823b1b348f840fb8d9a477a079c005002e114c08e92b50a0e232206fc1e117ad032e0028c67000a005c2298ab9080e14342838c35090e19c425e84a5077213e405040498bc2009a023c5a118ce001200ec431242a48847d990b31e36183c2078ae0803700e40ca4005803a001408281f7027e006c065813f0fa6160402482d301be011c80c80892035037e872808921c5011e00e82170fa604fc2c08a9d01f6032c02480df0bb6011c0ac80951f09037e8c6915505863e1a065c13f000a07dc082801d0196006e267801b01be03cc24880e90a020c32065c0cb027f1f4c0028105003a16742668883092210ec280835b0749032e10b87d3003a032c2c082d3153a03ec08f85db011200840188f50823f3fc41798f52819700743e982170b020b4c54e80fb058a043c06582c507560b1401a811304a608cc3ab811f0c52077c53582f31edd043e83e82f31eed03ee11182ef0f2103960988f7481bf00142678599098a28fc33840ab80620082032c97f1ea501262878004808f02547bd4005803a00140558049001e011c2c980df094212cc34d8ffd1fd2417403b849320b609dc82b8a4510822b2c7574049803a032c3e980ab003a0014072804900ca3ff2024c00501561f4c072905d00923fa4819905720820a5c17d8eae81cb0014055905f003a167426688830b0e124421d849320b6053c82c40df87ae0072055c0050fa628bc014924b01f50256017802080cb03a41d7404985020072022c8db012900760228105003a01140029023009216643f0837f021e4174757905b1ffa3fa413d8065206607545684065808a07e4024c005003a01243e9905f204640cc2ed80751d5d012600e8045000a0124055905c8093007400280450b42037c82d90570cee1684002801d20463fa482c827b03961754183829118e60b7200ec045020a) (q (ReplayFast.packedGroup 6 0x46ec25a8855045e1f148da884d017502ae21c80aa8023004478240bb9756166c1488992817328f413840b7887e26346d740ada242161a055c007133e04d405340a3896a09a204fd1cd141a43ca04bc95917be20f42cf82a907062c040da4091854e057459b808d83ce02da041c44903b101fe044807da13245141798f9680ef167c071405fa12e450c1798f94800b017c52e800480bf00b4002405180620942016c50d1c81005e02c836304aa4e2c11f4005945e0012008c3c7075100160028011235246d400b902305ee46da00bd1a9236a005c8d083c503f60fb477d81df0fa646f401690ed022e46ec15b80ac805b3bec0ef83c501aa3bec04f9090802f00a48da8efb002e3e3446f90ed1df6080c02890908023001400891392356017c8cf80612362045c8758ef903f60fb40ef83d10b020b641fe8501167202341e881df04c2037c38980d70059018628681a32365017e01280ab1f150096212800d00fe049c6f340138956163c1e680d8802300140098025256a004489e8f8f0096424a008c013001200940fd92b50022017c77090db079e077c051405f80be045c03b8e8f00fa3e5202fced51ed6005e018801680230044770907f040601463899278802300441e78e8f1d7e012e018812f0b02094c16992fc8023008406a803124ca3a3c008816f012212c4025402580a2143402f850d03f60fb4030902d004a3c12030c50d00c2020c2b480970171020e15b80831d4e11241818ef681733fd40128ed4812f035404b83c501710186770900903be018205ccce30ece3a9c00b81df0b022ce416c811515662bf2051c8050405027e0298b4480a301448d18057078e3bf202bca5318e60ea2028c50d00a2015c87b8117056e469c1e281fb07da3c148e581df1a8e183c04f405180ae0142035c3c500d50146009850d03f60fb40288117056e028c1e7861c8147028c77f91c903be02b63668b968147183c05686cd021231a4114826718fa028a056c60f1e0646940ef8d47013f2e5c301885a80a3014476a407782622642035c031008d015e06a805100d5004e009850d00ae017e89e91c5204a46fc224822d0136043439391c300be15a487740578a1a07ec00f856900ae3a9c17b8efe80af0adc1e781df00ee2e5c09983a7106a2e9c5da84490c1e409a009c05703f60e0c2868013238a47048df81db0d5e21ac494858080270e0c28680131e0a3c0477f860f151e0a8c357886b103a1042009c3cf06aa077c1e78013002e024409983f1083e239a048c58105b20ff42808b39011b04549a98afc80af015c046850d0121025e89b90e90ece407a048c01f1d4e3c142b48449045a0434781408d8a1a07ec1f6801f0ad20adc04191c5204a470c224808e81070f3c0ef8077172d01f63e8820280ef01dc012c449045a009203bd02d0d9a40aa02bc0571dfa468c024c3c70091015e02b806b9dee1874024405b853e085a02bc01300a1005e0ef83cf175a093c58e881b002d01460ef83cf04060904059926f0e261e14541802d01b643a200bc5ff0b6500168c9850f232244d400280170026439c8ca8ef50a1a467402883832332080c120926f0e7a2a0c25884910926465c84782ed01fa070c08c80ce80a3465477a83cf231e01263c28240802f44d4286919d002e4ad47c481310136465a00bd135232228648c78017022e439c02385811dea0fb4847805307fa2a7407e8a91022a2a6a023c25b14c24a1c1734017a33a466c1d48493092212c40e982be800b44d48c8901d089200d48ca878d1de9000e00280170006133c248804708a632f404683b8808f000c002804700061f4c04b404782ba253a00ec1cd004d000e002801710f2001400b8003020a4ad403b87d3001202b4007801d145e009c02380492376494479491ef0bb601d2024c04902b205ac2ed81e080930084018807d1f1a01d474b4047800a17740018105002e00240078376803b09742bb401b83861ddc42540119f1e077c7474003800a005c0088599018621bc26380510ada1f4c001841d013e16340794003800a1f4c0088599027e492c00b886f00a215b426380030a0a020c00d92151e5247bc0d791ba8037004400280170b3221bc028856d098e1414041813f004e000c3e9924b096200e400d801d060a00e4002801710de12c412d872b06e6248c38891c921aa07545e3836f0461007608391fa803746948ee8f1b003634d40f540118006001400b80110fa6015c06384bd098e042c02381a90122050415d88c918fa492c00e805b00d60124182401da21a007490d4091800a011c00b800900ae0044001800b145e009c04881cd00b502460e69214808f015c06380110006001400b8091083a027c0234091818e1f4c12e919b02b242948ee91f50d6247fa03dc0310739016e7949243223a493412390c680930e247e88e9f1ece091c7ec4011800a005c06580c70012012412e801103f628bc02d856d0952149c57a8bf1050a28f430c823d017101263e9804507c5011e8ee91f523de3c3c26a8fa4808b0a2c1398c33064e011200dc07b2219000e00280170036107402381a900ae031c25e84c702820124002801700360bf420e80470352050409e8057018e131c25e84b10fa6000c1f1868f057605d4293924b0122047405d82cd005241e40a8812f166502463e98057018e006c02381a907c6) (ReplayFast.packedGroup 6 0x2c1c28780030352455c068916d1ac2036a079c7d30b0228bc16982c5000602248b740c384ee09b204dcedf01863cca04ac031201901c60388fac80f30a943e48ad480d312c419b402ba00e23bc896401b80363adc831809b20d1006e1cb801b00d2176c010802f005601e2034ce9f012a3cda00dcf3b00d24954838801b24ad032e114820f270103163de8af88183175459240b5806a00bc7be40b1a0263cfc0b19014805709049728717005501a691280691fb901e67e88069243500ae0f283cf005601e411540ad8b160542055c50d0189027e2248dae81370f3c0f2827c811f0f14797408b89622b0a043c1c310020e1a034c00d084a379c95a850f08b6126c2408068803700bc10a801a810712cc0068d610b1e2e942558087258a1afc058407f80662892030c0891f7d005611d80150eba04740bd859b08ea08245dd82e324ba097c0b9829b0c4a071202ac3cf14a5005e2c784ad071900163e98001000646cc02a902100fe464400b9139000a022c0af90eb0ad246c2002c003000246a400280612361005e02a801700ff000c0008055204228bc89c8ce3000616041e482d300fe0b148754055800600048d985db00aa28bc89c808323621784002c003000a16042d2815505a646bc1768adc8107176c00180010106000c000806080ab000400191b30bb6047402a8c15145e08ec8d48027007202ac3f240838bc246a203ed2c726164c92000c7d30001017e28580b4800300041fa805f00fa28bc06b802680fb10fc1fa91a7145e009c01c893701963c12000c07d0002020c8de80f32046464c04790ed0ece0cca047c22d022e0592041c001072e01f400285a50b02143c1698083011e026c2cb81550f0e04d404f82ed015a409c3b39196813f048c89187672051026e000850f0b020b4c041808f00fa027c07f408f81364512041c58105a6143c000807d00be045c0478083011240ac8a18449006a0d043e48daf1e05020e8d2901f231e020c21e9324811f143c000805f234e45148168035011d000602f8001234205ac0ac401186920302000c39700fa00142d2805f0b02143c58382d30216165c0aa87871c8200840088135006200040a980d906e219c409bc4f50cd5000609e82ed000100468d391cf213212640084135a27e0bb4936410b80be042c8d291d10bb6031c781410b8b020b4c04491a71e0a472c1e3816681ff436c8a19135228a12d414b932510c22eaa047c37d1e0901f602f807d0216023c8d0816b01e6408c01a80ff004e46ec08cc2a926f1042e02f807d011e46840b580f3204603fc8dd8137159a46d207fc303236a030c87684b511de46da047c3c90b02143c19582d3160e01fc04780df8b3e04dc06dc2a917be4e7c05dcafb0c6a06d2047c08f0136027e044902b058a43d204dd02d058a43da047d1430112451203fd38703ce04e203ec055234205ac8de811d21da02ec77d405f8fa601fc02f808f006e00e40a6807d2011023e0479023006a00bc0138f8d00fb028c03e408f872e0094287813480fb0bac65c878f07d1017e077807f072e023c02f80050b1601f484790911fc641cc3b381550a1e0d3a03ec39700be001403f808f0aba01f48de919301e646ec08c90ec80fb0e5c0128581018a143c07f809f05a601f4176814080bf01dc03f808f00be03cc8dd8a0d21d9023e08b807f011a026c8de919301e6408c04791ba8137045c02fc397004a160428782d300fa022402f408d854e09d49bc8ce7011a1c2203fc07f07ea026c01c833281470034259409b81de01fe06d8397000a01fc04d855d2375026e2c583970a1e00940aa809b228501fe06d80df02da01fc8de80a31df501fe1cb850f004a1604169807e81bf045c46f80df0216026c01881a31f2d03ee36680fa82db0e5c87690730a1e00942c090db06463daa085c11711be037c04d810b052209d41698251022621ac7208c0900f9026e8e8809b2391042e085832e81bf037c287816d227d037e06f802682db143c2c080c5228a0b4c17691408217237c06d82610386498c085926104520aac06f820d05a605067c882f3227d042e178919c81b7350402a81f502d6042c0b6829102de10fc0ba814101b600cc7478f9503fe3d5a06dc43f141a036a0bac43f1ed643c401983fe82df46f477d91bb212207fc876416d802a08ec9bc81c50c9e095c9a141678baa015a0b2c10d237505761e3878505e105660638efa82a7108447340c58026031209fc4b511dd0316062813e82a3003425084a30a1610ac21484dc829b00dc0b24141a3a23c143c49098827f0e5c2c784ab174a14042c3850709ae13bc050413d9f2600c48a040c58b1e12ac5d28501079a141c260817481830d6414e80b880ab030408e8015182a08ec0cb820906c64974226825f00aa031209ac3390c7a3de2093c43f15024a5c5434123a32a1e1c8cc411d818208ec1538209270e05e41384119896a0a5c0a684468147464c051909082170a9c11d81b3270e06e416382b481bf0bac06f409b9f2a00c449d809a82130d8c55a8058812b175404a40ff88721124203902d2052102407f9026820f233c4b14105868e0d4c11f8bba81ff0bb40a980fe81e710fc93b40e3806a2b0a06fc8df0731036e49d8a812391035e21f86c4819f0f1402b40cb8f921f7c3de8402818f0f1c02b40c38b3627ea05dc0151a82)))) (q (q (ReplayFast.packedGroup 6 0x3efa023cfa900f6483200dc7d30136011c038801b00d630cc2c8828b05fa31944188aa70cc2161a035c0bb1eca01ac866401b8176006c2138c330b220a2c148827305fa0b4c1718c6503fa4db4553849302e6045c10e8125039e095c457808501a5006e00d80cf078e023a00dc0bb1d3a3f3c00d80c5010608a438c8955052249e47a782711ee64a040cc820880e301c485690b11d86077c619828b079e0a4417e8bd718ca037c3bd407181c602ec00181a91f623a4c4ce8fad00e20a2c068877b05fa319406fc7dd1cf220c204dc58d008e039407980df0b020f2417e82e301ce3b3486c85db0136434a06fc0bb1eca3a2c7b480db0f064a5c040832501bd03ce05d90b11eb6036c018838081cb02ec2c680470b020f240aa80e305fa0b4c17180e501cf0a2c06a40e59fb202247ed40df81763f1c7e58e970516036c13987830efe0b4c97292f910aa12c419493251f91036e2c68c3305160a4413982fd03620b8c0e780d5824a08745398b6481a73d2c1628f6e808f1f4c05d80df01b6011c06980e500620df47648ed1078a176c02b40d381c6036c24c80bb01be011c31080d30a0203546ff8d4d0f6a10e4937840710aa12c42488e19086d035606a8ea081a702bc4298fc2808f1f4c1fa8621008e02bc25880e7081a06fc06940e79ec21c7c7b4407180e23a4a06fc58d0fa6036c06f80e71da24cfc06340e78bb60a4c06392f90b02055416993251d9d03967458f5f02ba3da206fc0bb01c61f4c06a8ea11bfe4a1c1518fd681ab176c12580c710d602660118e9a808f00e424c80d5008e060c04c40db8fa6036c06f90b50b020b4c17690ae81bf02ec06f80e38646160206fcfab0b0214341698fb505da3eba06dc0bb023603ba06ac5df12f1034e03590d0819f00c40288a610e7612c406740d181763ec47d682e91865033e09784910926034c15c82f2819b031438c8342817728bc00581a9011a1604111820906420a0c171831b04b208fa05ac48f026e12ba058c00310fd02b6838830720c902a67078102814342f485b90bb08320b84054409d801e12ca04dc3190df102661e38ea0812f1cec95640958baa176c911408d8336088c2c6819f041233bc138408b86be0eec014401b80360272041c01b17ad01f601b80331e9501e605a80951e8901de33a883080cb01942ec85df2475019691485d7245d017e138876104e5013e00180ac8057013c138402580060092011cab10b0100762c784ab0b0e0f3428080a100de2e9200dc7030189005e00280170b3e0aa413a87d3065a2f7c04582cb0272125c0118586802f28bc01587d3002e023480281a3200d005e00d8027002e00ac00e87d318e2093449b9041018e3aba00ec00320961f4c04c9054803700ac00b850d0036381c12092e50b02017c1698bbd003a411c0679062803b111c13f801c80bf14340158e07048a4be400b858105a6017c838906905aa41b202fc58105a600ac703824125ca111c21c8407081200742cd85870112412480d814b00c9007625a8089209227dc832401b9c0e000c829905501f6160200bc01b003a017c0158def000602340418ffb200e4014800843f048a04343ed82290fd605a40138f3d002e0bac65c82250621017e015808d1ff9007600d802b00061434012850f011a160480390051e7a3fcc169807d1fbd006e06a805f00360fd400e401b81aa00ac03c801b1bde417482c8083096a417c36682bf048a0a4497c827526f20b4c03b86a10d5e416a00dc02b00f23584287850d1c0e000c012836d0b020b4c00d824504824be497284470872101c20480b1264a047a03cc0032096414c28685810392415200bc0030a0a028c5d2850b09ae15cc0998433002d01de0018076809f124431b89a2809b0a9c13a81290e1100ae517802b011612c4154827517be09dc2cf804d009e06d41658139092e073c0f188f880ef291c5d2402b809a01dc671802b004e1f4c03c8709096223e43df92a9012d01e697d8170805701dc0268ce3005612c43848491092614342248079195e0f141e3858105a6026c0448edc80f301dc671802b09621c24286858105a601e42ed800301124434871802501ca090203cc00321ca443c012810e8057143403b804d11f24b9412085db011a00aa03bc079023201da045c2a9073609d203bc07700f20aa40268027019a00d4045407780f2143403b4079945e000c05d845d00f2013467180270fa6038c2588491056e052416282d304e618ec068844916c61a645b040d1925a494205dc50f00f2013406884b10922124c05d858105a60b142248caf078e3bc205dc0790a1a01342c082d3058a463405d918481a3013403c850d0b020b4c1628a57231902ee8b080ab058101e602680bb00f20cca05dc04d0a1a04fc28784b514ae160416982c5230d020e04181ac812f0a9c0f380e7027209d202fc2eb26f232e4282878f0542017c18781730a5a0512026c92d0fa6013406d80030b02023458380df222501363e98097000603cc026922d17be20f42cf82a9036a09dc78f867505961eb40969226809b03cc3e980030352160428782d3058a03448b68bdf0552013204bc0970fa603fc0018581011a2c1c8819113273e35845ef859f055202ea07fc7d3012e036e0018581011a0b4c0449114812f000c3e980f301b6480c04b922c81b7160416982c50b02) (q (ReplayFast.packedGroup 6 0x406a03fc01900aa157400c805500fe025e00b81f1012d01fe01680af018a006c1398271000a0b4c14880a70d5e02ec1248245040602cc40e92f924c60604350807f24c1029e00d800500061f4c82a9049014e417c18b8eb8814f00e4395407f8bfa17ca034c17326da02e202ac06900aa02ba034c0a700310156016801b000a1f4c03a8eb903463ada026cba5015612c4022827719760624148877126f249bc4318210808b32e4075827280330064057802d0036001403a824900fe3ac200cc7d3002e21ec00c859f055206d200cc0170032003c2c9869b04ee12842498045011e000c026802d0151013601680170032003c2c9869b09422a8c2498277008a023c3e980ad00d60924830802d0ff61cd45228eb71fde015495884b114f2401200cc0cd015e01140478019009a104c01680c707521264751404d805a03340578017003221ec8218eab00aa01a40264019805a03340578045011e1f4c001903f20aa413400c8291055203e48294019808a023c001827104ee3ab47f383d109322d5c1b087bd20a61cfc00c92b11ff501160228016819b00b4001801b000a033481f819d2099033601680cd2086006c06740cd8036001403d8aff1d6101962c78ba509560bac032408f811e0332067c2f90009023e00d808f2071033601680172072001403a8eb4809b411c0169043079e015450e84b11ff201346718708818b00b413b87d30176412418f80af0036001413b80c50962058424840c58fa6000c82a88551d71030601681bc817702bc01682ed05a609d41488249049a1c0c954801b000a062c1078192815f1f4c81e80af034640ea057c0030ad2007c057902f1fca02ec53f8004817702ec81c8ea9000615a4057902f1fee40c46a8855d206902ee01680030ad2007c057902f256a3d0c81880ab20661e5c0f940af805a000c81880c71d51025e46d895905522f7c24b842704ea09bc0c687e8804300b401040918122005a016c7d3005a0256046808f94ee0bf446d80e0805b053c047850d018a02bc0478097005a2c5405d83250a1a025404b808f005a2c542868131004a0302062c50f011d02ee001808f0a1a4cf2057c5db040100b600d802d011d029e0d380168143000c7e0409b8ce21f1c343829f1345025e2ea85db0fa63ce2049c209067e082a047c7d32495023600a8016810b075c0ea8f3281073294203407980f20322040c0d9094a0a5203fd2a900ed01ee0ea83c714560c741ba407783ae289c0c3407180360012032c27504e6198c1448100808f09dc02340618636029a028cd950695011e249806a8057002c11182fd145e2fc4104808d04b2011a014cc3118860e5200dca2f0fa600a400d800f0b261a6c13b84a1092610ec05d800300a20194015916b217a3ef49159237255a00c42078738805712842498003005645bc03591688057000c02884a10926019405082490e6a1fec95686311f821abc7dd40298fa600ac00d8593001e0144014869b04ee10ec05d8061268e01fc7c1405180a21282030c4a109260184014803301dd01867c3806b1f0100ae3e9801b0b26003c250802b00a3161c589849a8057006c00785930d3609dc2508493087602ec02880610942124c03b85df00563d94869840f06d20ed2015c0390942124c01588371fa5014600d800f0b261a6c13b84a1092602ec0288071007201ec7b490d7081e1adc1e083b1072101ee2c9800f0942124c34d827700e200e401588371fad0146250849300d601ec028406b8d5e175c035407b887e02043ec926f0762024a03bd0c500563f1a038d0c900563f2a035cb030491018686c802b1fb501467e290c30057025c028401b8fa600ac001801b22de16041e482d300c201ac8b58c330b220a2c09292f301d219845b2406b85da45a2030c58105a6000c2c68155011245b2015c7d30055011e14181728057006c001817f0056011c3d9806100d601c42c8926d0f0a3bbc8c181df10321a22038c58105c60bf41e480bb0036000c0d485870b461d540b9821d024a08240d0823d1dde3e0c8be80cd202d01ae030858105a6000c015801b008e1ecc3c2881900d605748c3918103be1a22035cef305da3bb2030c0030056006c02387b300524d1c02b40478036163402385810792055417e82d305c6039c8c580892311011e2c6802b0036188402380290b020554030908d1de6463424c83c7018e0c946b884b51a9a18043c184b121ca11249308e0320360a44653876280c30b4c0ae80891de1011e31083f5015e12c40c8402b80363b94023915b079e00ac8af8c3305160a4417e8c6500ee1b42015c01b0055011e00d91630b1a00ac8af828b01b609cc3bf82d325f2055499291608057458c2c082d305da457200dc7d30006006c015804700c201ac0388ec5217a42e461982910396105485d4071809601ae05d80031d2a3ef47dc8c3305220bf49b38c65092607f2030c0030b1a018485e828b04e60bf417183c901a90186025858d0176000c7de8fc1051609cc169815500c1011e01580bb00063ea4854920905160144139875905a64b1a015c0bb0006188403583ed008e00ac76290b907a2077c2c083c914f610645ca402b8176012c24c80031d2a3ee49b38443179e0a447df8f6d09a200aa035c0bb000616340358f5d00f642fa035c04b00063f042ed824b10d616040aa82d3264a) (ReplayFast.packedGroup 6 0x202014c017001e002400d8001005228bc2c082d305c60b64283802b0f0e016c08b808102e6008400c802f006a0b1417980c91edd00be51785070b020b641718173004200bc004807922b500862b98501017a0082017ca2f00122bfc18b8eea80571604004850d002e0b4c517801b000200ac017808922c60c5c779402f801228bc0158017003600048b083171de100ae2c080090a1a005c169800f00360004179802b062e00bc0d18ea0805f002400d8001001e143400b858105a60bcc01583171d3d00ae7d980891f6900a6004800f0b020b4c01588af0a1e006c0148000802f003400b80250057002400d80010012143405d805525f23a7404c8ea0802f0034004801b000200ec00b800f0b020b4c179802980fe00549548eef06263bb200bc009003604241a383510079003e00b87d3001e068c768402398ca0d64034400f8026003c00b8ecd0f0e3b3a010c23502b60292009c009003600143e980bb25f2005476880231d95003e004800f0036004c00240178012006c002801580aa0022009c0551d91003e0228008801715942b980b08013008400b808d002e01240078009173600ac0454009802e29dc00980150016368c0cd8c1500121d7c0db817305c61c8200ac017001e012400a808a8027236c00b400f802e29dc007859b03e216346d1802904420b5c00981730472071c1988cfc802716340098bf526c62c42014c017001e07c453b85c1173a0d94105400f802e236c00b82df002e1d7400b822314ee186c110820f009202fc019800f005e3f147e18e9702ae018c20492e500520e1404f8003010d00a65c38143078228547db400fa0ae3d2482c860f02ae1054020803f2082290c0078593005100ce019803700fa3d3474482ad02ae3d1c20581431e89005e0248047000600e400b404d811e1f0201cc049008e0134517802701ae1f4c01c404d8092011c0268033009203bc023404d8092011c21f804d00ea4b9494b822b0782014c2048b8700563e62026c04d018e3c2a026c049024e011a025d2a724b1012604880950fa600e40018049015e054c2c080250ce20b4c18582e300ca012c252849109de190c51e828500ed01260488095000601cc2878105013a01348a48ee30092451a04ec5011bce109495a93530779024604a8091013a012c062886b012a1f4c01c850f0046453a04ec091012a000c006850f228e45240638ee281230254048804b00ea031443580950fa600e409880231f4102460018095001a01d40988f9b1f32031c748406585da01d48ec91e3064a3c2a027cc530411010e2c082e3014e09c2009c1ef0b36004a01cc065008e010c8aa80390531010e8538065008e000c8f38f11016e477c04891010042025c01987131f4e013c8fb8c9b00864672048c065008e000c8f38f11016e477c08380af11be0242032c09d00ca3e9a04ec02523be3c44001804923cd01960328020810b1f4c042409187163e9a032c031145e4552030c13b00fd01460288c9a808b036c038401d81764be40114017804200e4517914880272fd42e5400d801a1a5c00b801300ca011200bc01d002e0a242558491001a1a5c2c792c507a61b1a022c01d095612442a1800d0d2e000c1088515044e226a00ec4ab002e0a24248800d0d2e163c00e856b09de1b1c31f401d8f0e005c14284ab0922150c258809d0146003434b83830006135c088801d00c209d407882d3028e04a41088027078202b402281210eae094a030c017070612ac24887870a86000c26b8285001a1a5c00e80a3051233cc04e826b01da04ac013851500063594030835f0041011601c80311f6d005e255858f0c8e0c2c139400d8b1e12ac00187d3001a0114248809d0a86005c26b84ef01be18fa00bcd41002d011600687d309561c3404e8091177a0074103400d808a1f4c00191e7001a02ac023400d808a1f4c00191e7095612cc00684911f4e12c40198a4a809b00d401040458fa6006c001804d217e46cc00e804501463c8413b80a103aa038414880d281c309d49bc82d305e6009a069c01b197646ca026c0d3003a013479540d3809a10fc05180d31d41013603881d50099037e25584910b1e13bc322828918c903760b98077843e024a016c02d00ed036e01682f881ab00b40fb4049805a012202bc02d00ad031e01680c681a700b40f940d1805a0612067c02d01b9033601682b2818b00b412540bb805a0912029c02d07f5012e029804b008e1f4c900800301ae4792029ca2f22a1012e025800323c9012e851850f0b0202ec8a88a9d05a60ff487e82c5009602bc012815323b63c34029867101fa0f1c0998a91153604541be40bb8fa648042c082d3022e0e7a025c50f22a23e8c02590a2808f011c05d91d4808f011c8f540bb8006478401680c71e1102ce016824c808f1f4c8f880b3001e164c21d804723d902ce8c98a2f005a1f4c00191e1016647b45d281ab042102ce84e802d04f602cc2c591e9049a1de45498f08816700b413d87d323e20934035877909260c4c250800d1f39011e007869b008e1282056c02d14a502a60168bb880cf087c03340a7853e05ca04bc02d0405023e954807f805a092203ac02d048101560168074803301fc04780550f0e006203fc02d0032015404b80af0036001403f80751d6501fe03f801900aa025c3e9855d018a09cc65c82d305da))) (q (ReplayFast.packedGroup 5 0x1474006841a801f004c005c00900160154793400b80121f4c02a800b1e550036517828c801700240598779005a0154791858900121f4c00d8a2f004e033400c800d05b20b8c01180090b12006c5178027019a006400682d90016025c42387d318ca003c1388641052219d44c1400f8012006c5178027019a006400682d9063609dc1ab80c0801b09cc3c7827705120c6c95e80c08017003c005800900aa3ca2005c117001a000c004878700163c8c03d920e80172bfc8828f152422183c028400380060014004801b2352015478f400780e20022002c003001e001c004801b000a002c00880170b020b4c00f8021004a0074044923d1f7e0034018812f258e012c90540258a1a0bcc7e040218016009401d401f8b020b4c283850d003e007417980391f81007e2c082d905c60b4c2838113003e054c0108043147a0bcc7de401f8a0e160406c80810136124c24d920900664a447de40178a1a48ec2c0850705a6022491c82f300723eea008c0070022143c8b440118022002c003801d0a1e45ac2c082d305c60b64283808922da016c040802102e50046003850d145e45ba005c0090036001403f80972552498c6ae8019019a001c5178ee6800f002400d8001000e01641b1820f045201fc05492a90522030c0c54007801600a401e800903520414015850d18ca141c2808009035204145598ce30b020b8c1698397006a006c000850d000e005c104804f00da08a41ac8421069a017c2528277092207a410d806f274e004479940178012083c10f80b900d20a442c49365197e02140ea801181123cc2003c507156616041718011000e05cc1a6821f00d9002e1cb8029007a00d400481a9020a00ac00b83c90b02338c01b850705c6002c003834d0ce20cec203847d08fe174a003cca7098203d44a2829d000e019c0b9400b801206a4082800b003e020c0dd804f005e0d6402f403d805600a400b83970077054c00481a907921604338803302660d6411b803b0b4600dc2c384a5050a2c8201dc68d0ba500de00d81a90b2a4d6a015c029002e16040158507006e00e60a9809b006500de28385010b020b64559811700122c1c171800f003600041cb81a9003200d401b87c701b2026c14a8083149203dc05a84f502e610241488597043e082411492610f061dec3dd92a906ba1fb46bd910b0ece457a01bc58105b215cc2108e03080e01b42588439041e087c1d0804303821efa01ac00903520bbc02e8cab080d00ce16c82e301b900be004801b03520a3c1ac804f003e06ea015c58105b20b8c01480090352016c0b9821f0412024c537858105b20b8c02d8173043e2acc283806d0842) (q (ReplayFast.packedGroup 2 0x9dc14880b30ef21c0c001400180ea0004004801b07ea2aa401340038316032c9304001800a000c004801b000200243e9800b002a00347958f15001e075c7638f2304f601342c58f25042a01ac74b849313e1003e0308ec6801b003c00584990012000c00d807501a2015c02680d51d06033c0e883c30602) (ReplayFast.packedGroup 0 0x12001c0008cb926f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42898 : (runProg 6 (evenMask 217) (s42898,get4 s42898 0) p42898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h69 h74 h85 h89 h105 h109 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u89 (R u65 Z452 65) 89) 105)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u45 := (R u109 Z2295 109)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u113 (R u105 (R u89 Z2939 89) 105) 113)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s42898 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R Z7063 u118 118),(R u1 Z13 1)⟩,⟨(R Z1041 u68 68),Z4683,Z7631,(R Z1041 u68 68)⟩,⟨(R Z1896 u45 45),Z5581,(R Z1896 u45 45),(R Z1896 u45 45)⟩,⟨(R u55 Z2803 55),Z6410,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨Z314,Z3979,(R Z7189 u74 74),Z314⟩,⟨Z1333,Z4876,Z1333,Z1333⟩,⟨(R u112 Z2065 112),Z5813,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3080,(R Z6688 u118 118),Z3080,Z3080⟩⟩,⟨⟨Z573,Z4185,Z7331,Z573⟩,⟨(R u32 Z1534 32),Z5087,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 (R u105 Z2326 105) 109),Z6042,(R u109 (R u105 Z2326 105) 109),(R u109 (R u105 Z2326 105) 109)⟩,⟨Z3327,(R Z6803 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z894,Z4399,Z7478,Z894⟩,⟨Z1753,Z5359,Z1753,Z1753⟩,⟨(R u49 Z2501 49),(R Z6202 u74 74),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3503,(R Z6941 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z158,Z3813,Z7086,Z158⟩,⟨(R u85 Z1126 85),Z4733,(R Z7761 u118 118),(R u85 Z1126 85)⟩,⟨Z1954,Z5649,Z1954,Z1954⟩,⟨Z2946,Z6535,Z2946,Z2946⟩⟩,⟨⟨(R Z348 u69 69),Z4033,(R (R Z7222 u74 74) u118 118),(R Z348 u69 69)⟩,⟨(R u89 Z1397 89),Z4936,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2162,Z5852,Z2162,Z2162⟩,⟨(R Z3127 u57 57),(R Z6730 u68 68),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z4231,(R Z7383 u118 118),(R (R Z644 u9 9) u45 45)⟩,⟨(R u32 Z1579 32),Z5154,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R Z6084 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3380,(R Z6855 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R Z931 u81 81),Z4463,Z7523,(R Z931 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5393,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2617 113),Z6258,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,(R Z6966 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z256,Z3848,Z7129,Z256⟩,⟨(R u32 Z1203 32),Z4761,Z7805,(R u32 Z1203 32)⟩,⟨Z1990,Z5704,Z1990,Z1990⟩,⟨(R Z2994 u121 121),Z6572,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z403,Z4083,(R Z7266 u74 74),Z403⟩,⟨(R u96 Z1444 96),Z4989,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2219 105),(R Z5954 u68 68),(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨(R Z3205 u118 118),(R (R Z6751 u68 68) u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z720 u74 74),Z4291,Z7408,(R Z720 u74 74)⟩,⟨(R u32 Z1632 32),Z5227,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),Z6119,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3422,Z6887,Z3422,Z3422⟩⟩,⟨⟨Z981,Z4577,Z7554,Z981⟩,⟨Z1818,Z5473,Z1818,Z1818⟩,⟨Z2670,Z6310,Z2670,Z2670⟩,⟨Z3644,Z7008,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z291,Z3865,(R Z7158 u118 118),Z291⟩,⟨(R u96 Z1242 96),Z4816,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2028 u119 119),Z5776,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3034,Z6622,Z3034,Z3034⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4139,Z7301,(R (R Z534 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z5025,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2254 48),(R Z5998 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6779 u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z772,Z4355,Z7451,Z772⟩,⟨(R u96 Z1656 96),Z5290,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z6160,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3454,(R Z6911 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z1001,Z4635,Z7597,Z1001⟩,⟨Z1850,Z5547,Z1850,Z1850⟩,⟨Z2736,Z6362,Z2736,Z2736⟩,⟨Z3672,(R Z7038 u74 74),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3765,Z7068,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4709,Z7738,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z5586,Z1924,Z1924⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6418,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R Z323 u3 3),Z3989,(R Z7196 u74 74),(R Z323 u3 3)⟩,⟨(R u89 Z1340 89),Z4900,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2073 112),Z5824,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3092,(R Z6713 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4197,(R Z7357 u118 118),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1548 96),Z5105,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u109 (R u105 Z2333 105) 109),Z6050,(R u109 (R u105 Z2333 105) 109),(R u109 (R u105 Z2333 105) 109)⟩,⟨Z3335,(R Z6810 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4413,Z7486,(R (R Z907 u2 2) u50 50)⟩,⟨Z1757,Z5369,Z1757,Z1757⟩,⟨(R u113 Z2550 113),(R (R Z6214 u74 74) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3510,Z6946,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3822,Z7092,(R (R Z162 u2 2) u3 3)⟩,⟨Z1148,Z4741,(R Z7771 u118 118),Z1148⟩,⟨Z1963,Z5669,Z1963,Z1963⟩,⟨Z2965,Z6546,Z2965,Z2965⟩⟩,⟨⟨Z353,Z4043,(R Z7248 u74 74),Z353⟩,⟨(R u89 Z1401 89),Z4941,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u105 Z2168 105),Z5862,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R u109 Z3147 109),(R Z6735 u68 68),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4245,(R Z7389 u118 118),(R u109 Z660 109)⟩,⟨(R u96 Z1600 96),Z5175,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 (R u109 Z2378 109) 112),Z6096,(R u112 (R u109 Z2378 109) 112),(R u112 (R u109 Z2378 109) 112)⟩,⟨Z3392,(R Z6861 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z936,Z4501,Z7531,Z936⟩,⟨Z1799,Z5399,Z1799,Z1799⟩,⟨Z2646,Z6270,Z2646,Z2646⟩,⟨Z3616,Z6992,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z267,Z3853,Z7136,Z267⟩,⟨(R u32 Z1212 32),Z4774,(R Z7810 u118 118),(R u32 Z1212 32)⟩,⟨(R u55 Z1996 55),Z5714,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2998,(R Z6582 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z472,Z4095,(R Z7271 u74 74),Z472⟩,⟨(R u96 Z1451 96),Z4999,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2227 105),(R (R Z5962 u68 68) u74 74),(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨(R Z3210 u118 118),(R (R Z6758 u68 68) u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z735,Z4307,Z7414,Z735⟩,⟨(R u96 Z1644 96),Z5237,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 (R u109 Z2431 109) 112),Z6134,(R u112 (R u109 Z2431 109) 112),(R u112 (R u109 Z2431 109) 112)⟩,⟨Z3430,Z6893,Z3430,Z3430⟩⟩,⟨⟨(R Z985 u81 81),Z4587,(R Z7559 u118 118),(R Z985 u81 81)⟩,⟨Z1825,Z5503,Z1825,Z1825⟩,⟨Z2675,Z6326,Z2675,Z2675⟩,⟨Z3651,Z7014,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3869,(R Z7165 u118 118),(R Z295 u69 69)⟩,⟨Z1250,Z4828,Z1250,Z1250⟩,⟨(R u48 Z2035 48),Z5785,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3045,(R Z6656 u118 118),Z3045,Z3045⟩⟩,⟨⟨Z548,Z4155,Z7310,Z548⟩,⟨(R u85 Z1507 85),Z5040,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2261 48),(R (R Z6010 u68 68) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6785 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z4363,(R Z7456 u118 118),Z777⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5307,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2476 112),Z6168,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3462,(R Z6916 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z1014,Z4645,Z7606,Z1014⟩,⟨Z1865,Z5557,Z1865,Z1865⟩,⟨Z2748,Z6370,Z2748,Z2748⟩,⟨Z3679,(R Z7045 u74 74),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3773,Z7074,(R (R Z87 u68 68) u74 74)⟩,⟨Z1108,Z4717,(R Z7743 u118 118),Z1108⟩,⟨Z1936,Z5618,Z1936,Z1936⟩,⟨(R u55 Z2843 55),(R Z6430 u118 118),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z333,Z4003,(R Z7207 u74 74),Z333⟩,⟨Z1360,Z4911,Z1360,Z1360⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5832,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3101,(R Z6718 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4213,Z7362,(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1558 96),Z5125,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u109 (R u105 Z2340 105) 109),Z6066,(R u109 (R u105 Z2340 105) 109),(R u109 (R u105 Z2340 105) 109)⟩,⟨Z3351,(R Z6817 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z922,Z4429,Z7492,Z922⟩,⟨(R Z1761 u97 97),Z5376,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2557 113),(R Z6228 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,(R Z6954 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3827,Z7098,(R u1 Z199 1)⟩,⟨(R Z1169 u21 21),Z4745,(R Z7782 u118 118),(R Z1169 u21 21)⟩,⟨(R Z1973 u118 118),Z5683,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6560,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z374,Z4051,(R Z7254 u74 74),Z374⟩,⟨Z1413,Z4953,Z1413,Z1413⟩,⟨Z2189,Z5872,Z2189,Z2189⟩,⟨Z3165,(R Z6742 u68 68),Z3165,Z3165⟩⟩,⟨⟨Z677,Z4255,Z7396,Z677⟩,⟨(R u96 Z1604 96),Z5189,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),(R Z6104 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R Z6872 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4509,Z7537,(R (R Z960 u3 3) u51 51)⟩,⟨Z1809,Z5412,Z1809,Z1809⟩,⟨(R (R Z2650 u50 50) u51 51),Z6282,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3620,Z6998,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3857,Z7142,(R Z272 u2 2)⟩,⟨(R u32 Z1219 32),Z4785,Z7817,(R u32 Z1219 32)⟩,⟨Z2014,Z5749,Z2014,Z2014⟩,⟨Z3009,Z6594,Z3009,Z3009⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4115,(R Z7282 u74 74),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5013,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2231 105),(R Z5970 u68 68),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R u55 Z3229 55),(R (R Z6763 u68 68) u74 74),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z742,Z4323,Z7420,Z742⟩,⟨(R u96 Z1648 96),Z5257,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),Z6139,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3439,Z6899,Z3439,Z3439⟩⟩,⟨⟨Z990,Z4611,Z7566,Z990⟩,⟨Z1834,Z5508,Z1834,Z1834⟩,⟨Z2679,Z6338,Z2679,Z2679⟩,⟨Z3656,Z7025,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z299,Z3875,Z7172,Z299⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4848,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z5794,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3049 u121 121),Z6668,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z559 u73 73),Z4163,(R Z7315 u118 118),(R Z559 u73 73)⟩,⟨(R u85 Z1512 85),Z5056,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2275 112),(R Z6022 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3318,(R Z6791 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4375,Z7462,(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1734 u2 2),Z5330,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2480 112),(R Z6178 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,(R Z6927 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z1019,Z4663,Z7611,Z1019⟩,⟨(R Z1869 u68 68),Z5562,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2755 u50 50),(R Z6382 u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3716,(R Z7052 u74 74),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3799,Z7080,(R u65 Z128 65)⟩,⟨(R Z1119 u21 21),Z4725,(R Z7754 u118 118),(R Z1119 u21 21)⟩,⟨Z1946,Z5635,Z1946,Z1946⟩,⟨(R (R Z2887 u118 118) u119 119),Z6444,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z344,Z4019,(R Z7214 u74 74),Z344⟩,⟨(R Z1381 u25 25),Z4923,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2156,Z5837,Z2156,Z2156⟩,⟨Z3109,(R Z6725 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z626,Z4221,(R Z7372 u118 118),Z626⟩,⟨(R u32 Z1574 32),Z5137,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z6080,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3359,(R (R Z6843 u68 68) u118 118),Z3359,Z3359⟩⟩,⟨⟨Z926,Z4443,Z7498,Z926⟩,⟨Z1770,Z5386,Z1770,Z1770⟩,⟨(R u113 Z2604 113),Z6238,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3540,Z6961,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3842,Z7104,(R u1 Z212 1)⟩,⟨(R u85 Z1185 85),Z4754,(R Z7789 u118 118),(R u85 Z1185 85)⟩,⟨Z1977,Z5694,Z1977,Z1977⟩,⟨Z2990,Z6568,Z2990,Z2990⟩⟩,⟨⟨Z382,Z4063,(R Z7259 u74 74),Z382⟩,⟨(R u32 Z1430 32),Z4973,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2211 u41 41),Z5922,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3177,(R Z6747 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z695,Z4279,Z7402,Z695⟩,⟨(R u96 Z1608 96),Z5198,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),Z6114,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3415,(R (R Z6877 u68 68) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z971,Z4559,Z7543,Z971⟩,⟨(R Z1813 u97 97),Z5417,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2662,Z6290,Z2662,Z2662⟩,⟨Z3637,Z7003,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z287,Z3861,(R Z7147 u118 118),Z287⟩,⟨(R u96 Z1235 96),Z4792,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u119 119),Z5765,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6606,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4123,(R Z7291 u74 74),Z519⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5018,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2242,(R Z5990 u68 68),Z2242,Z2242⟩,⟨Z3260,(R Z6771 u68 68),Z3260,Z3260⟩⟩,⟨⟨Z748,Z4337,Z7445,Z748⟩,⟨(R u96 Z1652 96),Z5284,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),(R Z6149 u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3446,(R Z6904 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z995,Z4619,(R Z7592 u118 118),Z995⟩,⟨Z1844,Z5526,Z1844,Z1844⟩,⟨(R u49 Z2687 49),Z6346,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3663,Z7034,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z304,Z3881,(R Z7180 u74 74),Z304⟩,⟨Z1322,Z4862,Z1322,Z1322⟩,⟨(R u48 Z2050 48),Z5803,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3066,(R Z6680 u118 118),Z3066,Z3066⟩⟩,⟨⟨(R Z564 u73 73),Z4177,Z7324,(R Z564 u73 73)⟩,⟨(R u32 Z1530 32),Z5072,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z6030,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3322,(R Z6797 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4389,Z7467,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z5339,Z1749,Z1749⟩,⟨(R u112 Z2484 112),(R Z6194 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,Z6932,Z3496,Z3496⟩⟩,⟨⟨Z1037,Z4671,(R Z7624 u118 118),Z1037⟩,⟨Z1875,Z5568,Z1875,Z1875⟩,⟨(R u55 Z2789 55),Z6394,(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3756,Z7058,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3762,Z7065,(R u1 Z14 1)⟩,⟨(R u85 Z1070 85),Z4687,Z7733,(R u85 Z1070 85)⟩,⟨(R Z1897 u45 45),Z5582,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u55 Z2807 55),Z6412,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z320,Z3981,(R Z7192 u74 74),Z320⟩,⟨(R u89 Z1335 89),Z4877,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2067 112),Z5814,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3086,Z6704,Z3086,Z3086⟩⟩,⟨⟨Z588,Z4187,Z7353,Z588⟩,⟨(R u32 Z1535 32),Z5089,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 (R u105 Z2327 105) 109),Z6046,(R u109 (R u105 Z2327 105) 109),(R u109 (R u105 Z2327 105) 109)⟩,⟨Z3328,(R Z6804 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R Z904 u2 2),Z4405,(R Z7480 u118 118),(R Z904 u2 2)⟩,⟨Z1754,Z5360,Z1754,Z1754⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6204 u74 74),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3505,Z6943,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z159,Z3817,Z7087,Z159⟩,⟨(R u85 Z1127 85),Z4734,(R Z7762 u118 118),(R u85 Z1127 85)⟩,⟨Z1955,Z5652,Z1955,Z1955⟩,⟨Z2958,Z6536,Z2958,Z2958⟩⟩,⟨⟨(R Z349 u69 69),Z4035,(R Z7224 u74 74),(R Z349 u69 69)⟩,⟨(R u89 Z1398 89),Z4938,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u105 Z2164 105),Z5857,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R (R Z3130 u45 45) u57 57),(R (R Z6731 u68 68) u74 74),(R (R Z3130 u45 45) u57 57),(R (R Z3130 u45 45) u57 57)⟩⟩,⟨⟨Z647,Z4237,Z7385,Z647⟩,⟨(R u32 Z1580 32),Z5158,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 (R u109 Z2375 109) 112),Z6090,(R u112 (R u109 Z2375 109) 112),(R u112 (R u109 Z2375 109) 112)⟩,⟨Z3384,(R Z6857 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R Z932 u81 81),Z4465,Z7525,(R Z932 u81 81)⟩,⟨Z1796,Z5394,Z1796,Z1796⟩,⟨(R Z2626 u119 119),Z6260,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3613,Z6968,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z261,Z3849,Z7131,Z261⟩,⟨(R u32 Z1206 32),Z4764,Z7806,(R u32 Z1206 32)⟩,⟨(R u55 Z1991 55),Z5706,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2995 u121 121),Z6578,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z404 u68 68),Z4087,(R (R Z7267 u74 74) u118 118),(R Z404 u68 68)⟩,⟨(R u96 Z1445 96),Z4992,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,(R Z5956 u68 68),Z2223,Z2223⟩,⟨(R Z3206 u118 118),(R (R Z6754 u68 68) u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z721,Z4299,Z7409,Z721⟩,⟨(R u32 Z1633 32),Z5229,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 (R u109 Z2428 109) 112),Z6120,(R u112 (R u109 Z2428 109) 112),(R u112 (R u109 Z2428 109) 112)⟩,⟨Z3424,Z6888,Z3424,Z3424⟩⟩,⟨⟨Z982,Z4579,Z7555,Z982⟩,⟨Z1819,Z5480,Z1819,Z1819⟩,⟨Z2671,Z6312,Z2671,Z2671⟩,⟨Z3645,Z7010,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z292,Z3866,Z7161,Z292⟩,⟨(R u96 Z1244 96),Z4818,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2029 u119 119),Z5778,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3035,Z6624,Z3035,Z3035⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4149,Z7305,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5028,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2255 48),(R Z6000 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6780 u68 68),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z773,Z4357,Z7452,Z773⟩,⟨(R u96 Z1657 96),Z5291,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z6162,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3455,(R (R Z6912 u74 74) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z1002,Z4639,(R Z7600 u118 118),Z1002⟩,⟨Z1852,Z5548,Z1852,Z1852⟩,⟨Z2742,Z6364,Z2742,Z2742⟩,⟨Z3674,(R Z7039 u74 74),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3767,Z7069,(R u65 Z67 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4711,Z7739,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1930,Z5597,Z1930,Z1930⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6420,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R Z326 u3 3),Z3993,(R Z7200 u74 74),(R Z326 u3 3)⟩,⟨(R u89 Z1342 89),Z4903,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2074 112),Z5825,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3093,(R (R Z6714 u68 68) u74 74),Z3093,Z3093⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4199,Z7359,(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1549 96),Z5107,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u109 (R u105 Z2334 105) 109),Z6051,(R u109 (R u105 Z2334 105) 109),(R u109 (R u105 Z2334 105) 109)⟩,⟨Z3337,(R (R Z6813 u68 68) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4415,Z7487,(R (R Z908 u2 2) u50 50)⟩,⟨Z1758,Z5370,Z1758,Z1758⟩,⟨(R u113 Z2551 113),(R (R Z6216 u74 74) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3512,Z6950,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3823,Z7093,(R (R Z164 u2 2) u3 3)⟩,⟨(R u55 Z1166 55),Z4742,Z7773,(R u55 Z1166 55)⟩,⟨Z1968,Z5671,Z1968,Z1968⟩,⟨(R (R Z2967 u50 50) u57 57),Z6548,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4045,(R Z7249 u74 74),Z354⟩,⟨(R u89 Z1402 89),Z4942,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u105 Z2170 105),Z5869,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z6738 u68 68),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4247,(R Z7390 u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5176,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),Z6098,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R Z6862 u68 68),Z3393,Z3393⟩⟩,⟨⟨Z941,Z4503,Z7533,Z941⟩,⟨Z1800,Z5400,Z1800,Z1800⟩,⟨Z2647,Z6272,Z2647,Z2647⟩,⟨Z3617,Z6993,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3854,Z7137,(R Z268 u2 2)⟩,⟨(R u32 Z1215 32),Z4775,(R Z7811 u118 118),(R u32 Z1215 32)⟩,⟨Z2004,Z5726,Z2004,Z2004⟩,⟨Z2999,(R Z6584 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z475,Z4107,(R (R Z7278 u74 74) u118 118),Z475⟩,⟨(R u96 Z1452 96),Z5001,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2228 105),(R (R Z5964 u68 68) u74 74),(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3211,(R (R (R Z6759 u68 68) u74 74) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z736,Z4311,Z7415,Z736⟩,⟨(R u96 Z1645 96),Z5240,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),Z6136,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3433,Z6895,Z3433,Z3433⟩⟩,⟨⟨(R Z986 u81 81),Z4605,(R Z7560 u118 118),(R Z986 u81 81)⟩,⟨Z1826,Z5504,Z1826,Z1826⟩,⟨Z2676,Z6328,Z2676,Z2676⟩,⟨Z3652,Z7015,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3870,(R Z7166 u118 118),(R Z296 u69 69)⟩,⟨(R u89 Z1281 89),Z4831,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2038 48),Z5787,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3046 u121 121),Z6662,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z555,Z4157,Z7311,Z555⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5043,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2269 112),(R (R Z6012 u68 68) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6787 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4365,Z7458,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5308,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2477 112),(R Z6170 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3463,Z6918,Z3463,Z3463⟩⟩,⟨⟨Z1015,Z4647,(R Z7607 u118 118),Z1015⟩,⟨(R Z1866 u68 68),Z5558,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2749,Z6372,Z2749,Z2749⟩,⟨Z3708,(R (R Z7048 u74 74) u118 118),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3774,Z7076,(R u65 Z125 65)⟩,⟨Z1113,Z4719,Z7745,Z1113⟩,⟨Z1941,Z5621,Z1941,Z1941⟩,⟨(R u55 Z2844 55),(R Z6432 u118 118),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z334,Z4011,(R Z7209 u74 74),Z334⟩,⟨Z1368,Z4912,Z1368,Z1368⟩,⟨Z2136,Z5833,Z2136,Z2136⟩,⟨Z3103,(R Z6721 u68 68),Z3103,Z3103⟩⟩,⟨⟨Z618,Z4215,Z7368,Z618⟩,⟨(R u96 Z1559 96),Z5128,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u109 Z2341 109),Z6070,(R u109 Z2341 109),(R u109 Z2341 109)⟩,⟨Z3352,(R Z6839 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z923,Z4433,Z7493,Z923⟩,⟨(R Z1762 u97 97),Z5378,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2558 113),(R Z6230 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,Z6956,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3828,Z7099,(R u1 Z201 1)⟩,⟨(R u85 Z1175 85),Z4750,Z7784,(R u85 Z1175 85)⟩,⟨(R Z1974 u118 118),Z5684,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2986,Z6562,Z2986,Z2986⟩⟩,⟨⟨Z377,Z4053,(R Z7255 u74 74),Z377⟩,⟨(R u32 Z1420 32),Z4956,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2198,(R Z5874 u68 68),Z2198,Z2198⟩,⟨Z3166,(R (R Z6743 u68 68) u118 118),Z3166,Z3166⟩⟩,⟨⟨Z678,Z4259,Z7397,Z678⟩,⟨(R u96 Z1605 96),Z5190,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),Z6106,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z6873 u68 68),Z3399,Z3399⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4511,Z7538,(R (R Z962 u3 3) u51 51)⟩,⟨Z1810,Z5413,Z1810,Z1810⟩,⟨(R (R Z2651 u50 50) u51 51),Z6284,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3632,Z6999,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z284,Z3858,Z7143,Z284⟩,⟨(R u32 Z1221 32),Z4788,(R Z7834 u118 118),(R u32 Z1221 32)⟩,⟨Z2016,Z5757,Z2016,Z2016⟩,⟨Z3018,Z6596,Z3018,Z3018⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4117,(R (R Z7284 u74 74) u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨Z1466,Z5014,Z1466,Z1466⟩,⟨Z2232,(R Z5974 u68 68),Z2232,Z2232⟩,⟨Z3234,(R Z6764 u68 68),Z3234,Z3234⟩⟩,⟨⟨Z743,Z4331,Z7421,Z743⟩,⟨(R u96 Z1649 96),Z5269,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),Z6140,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩,⟨⟨Z991,Z4613,Z7588,Z991⟩,⟨Z1839,Z5511,Z1839,Z1839⟩,⟨Z2680,Z6340,Z2680,Z2680⟩,⟨Z3658,(R Z7028 u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z300,Z3877,(R Z7174 u74 74),Z300⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4859,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z5795,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3051 u121 121),Z6670,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z560 u73 73),Z4167,Z7317,(R Z560 u73 73)⟩,⟨Z1519,Z5059,Z1519,Z1519⟩,⟨(R u112 Z2279 112),(R Z6024 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,(R Z6792 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4383,(R Z7463 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5332,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2481 112),(R Z6180 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,Z6929,Z3491,Z3491⟩⟩,⟨⟨Z1022,Z4665,(R Z7618 u118 118),Z1022⟩,⟨(R Z1870 u68 68),Z5563,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2756 u50 50),(R Z6384 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3719,Z7053,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3800,Z7081,(R u65 Z129 65)⟩,⟨Z1121,Z4727,Z7757,Z1121⟩,⟨Z1948,Z5636,Z1948,Z1948⟩,⟨(R (R Z2888 u118 118) u119 119),Z6448,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z345,Z4021,(R Z7217 u74 74),Z345⟩,⟨(R u89 Z1388 89),Z4927,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2157 u41 41),Z5848,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3114,(R (R Z6726 u68 68) u118 118),Z3114,Z3114⟩⟩,⟨⟨Z632,Z4223,Z7374,Z632⟩,⟨(R u32 Z1575 32),Z5138,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z6081 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,(R Z6846 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z927,Z4455,Z7499,Z927⟩,⟨(R Z1787 u3 3),Z5388,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2605 113),Z6242,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3564,Z6962,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z247,Z3843,Z7105,Z247⟩,⟨(R u85 Z1186 85),Z4758,(R Z7790 u118 118),(R u85 Z1186 85)⟩,⟨(R u55 Z1980 55),Z5695,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2991,Z6569,Z2991,Z2991⟩⟩,⟨⟨Z383,Z4067,(R (R Z7260 u74 74) u118 118),Z383⟩,⟨(R u32 Z1431 32),Z4981,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2212 u41 41),(R Z5934 u118 118),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3181,(R (R Z6748 u68 68) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z697,Z4281,Z7403,Z697⟩,⟨(R u32 Z1627 32),Z5204,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),Z6116,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,(R Z6883 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z972,Z4563,Z7544,Z972⟩,⟨(R Z1814 u97 97),Z5442,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2664,Z6292,Z2664,Z2664⟩,⟨Z3639,(R Z7004 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z288,Z3862,Z7149,Z288⟩,⟨(R u96 Z1236 96),Z4798,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,Z5766,Z2025,Z2025⟩,⟨(R (R Z3025 u51 51) u57 57),Z6608,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z522,Z4127,Z7293,Z522⟩,⟨(R u89 Z1498 89),Z5019,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2247 48),(R Z5992 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3261 u119 119),(R (R Z6774 u68 68) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z749,Z4339,Z7447,Z749⟩,⟨(R u96 Z1653 96),Z5286,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),(R Z6150 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3447,(R Z6907 u74 74),Z3447,Z3447⟩⟩,⟨⟨Z996,Z4625,Z7594,Z996⟩,⟨Z1845,Z5529,Z1845,Z1845⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6348,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3665,Z7035,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z308,Z3973,(R Z7182 u74 74),Z308⟩,⟨Z1327,Z4866,Z1327,Z1327⟩,⟨(R u112 Z2058 112),Z5805,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3075,(R Z6682 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z565,Z4179,(R Z7327 u118 118),Z565⟩,⟨(R u32 Z1531 32),Z5075,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R Z6034 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3323,(R Z6798 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4391,(R Z7474 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z5342,Z1750,Z1750⟩,⟨(R u112 Z2485 112),(R Z6196 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,Z6933,Z3498,Z3498⟩⟩,⟨⟨(R Z1038 u68 68),Z4677,(R Z7625 u118 118),(R Z1038 u68 68)⟩,⟨(R Z1892 u45 45),Z5571,(R Z1892 u45 45),(R Z1892 u45 45)⟩,⟨(R u55 Z2795 55),Z6396,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3758,Z7059,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3763,Z7066,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4689,Z7735,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u109 Z1899 109),Z5583,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6414,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R Z321 u3 3),Z3983,(R Z7193 u74 74),(R Z321 u3 3)⟩,⟨(R u89 Z1337 89),Z4880,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2070 112),Z5815,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3087,Z6708,Z3087,Z3087⟩⟩,⟨⟨Z590,Z4193,Z7354,Z590⟩,⟨(R u96 Z1546 96),Z5092,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u109 (R u105 Z2328 105) 109),Z6048,(R u109 (R u105 Z2328 105) 109),(R u109 (R u105 Z2328 105) 109)⟩,⟨Z3331,(R Z6805 u68 68),Z3331,Z3331⟩⟩,⟨⟨(R Z905 u50 50),Z4407,(R Z7481 u118 118),(R Z905 u50 50)⟩,⟨Z1755,Z5362,Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z6210 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,Z6944,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3820,Z7089,Z160⟩,⟨(R u85 Z1129 85),Z4735,Z7768,(R u85 Z1129 85)⟩,⟨Z1957,Z5666,Z1957,Z1957⟩,⟨Z2959,Z6538,Z2959,Z2959⟩⟩,⟨⟨(R Z350 u69 69),Z4039,(R Z7225 u74 74),(R Z350 u69 69)⟩,⟨(R u89 Z1399 89),Z4939,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u105 Z2165 105),Z5858,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R (R Z3131 u45 45) u57 57),(R Z6733 u68 68),(R (R Z3131 u45 45) u57 57),(R (R Z3131 u45 45) u57 57)⟩⟩,⟨⟨(R u109 Z648 109),Z4239,Z7386,(R u109 Z648 109)⟩,⟨(R u32 Z1582 32),Z5159,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 (R u109 Z2376 109) 112),Z6092,(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3385,(R (R Z6858 u68 68) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R Z933 u81 81),Z4467,Z7529,(R Z933 u81 81)⟩,⟨Z1797,Z5395,Z1797,Z1797⟩,⟨Z2628,Z6262,Z2628,Z2628⟩,⟨Z3614,Z6969,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z262,Z3850,(R Z7132 u118 118),Z262⟩,⟨(R u32 Z1209 32),Z4767,Z7807,(R u32 Z1209 32)⟩,⟨(R u55 Z1993 55),Z5707,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R Z2996 u121 121),Z6580,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R Z405 u68 68),Z4089,(R Z7269 u74 74),(R Z405 u68 68)⟩,⟨(R u96 Z1446 96),Z4996,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,(R Z5958 u68 68),Z2224,Z2224⟩,⟨Z3207,(R (R Z6755 u68 68) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R Z723 u74 74),Z4301,Z7410,(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),Z5231,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 (R u109 Z2429 109) 112),Z6130,(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨Z3427,Z6891,Z3427,Z3427⟩⟩,⟨⟨(R Z983 u81 81),Z4581,Z7556,(R Z983 u81 81)⟩,⟨Z1821,Z5490,Z1821,Z1821⟩,⟨Z2673,Z6314,Z2673,Z2673⟩,⟨Z3647,(R Z7011 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z293,Z3867,Z7162,Z293⟩,⟨(R u96 Z1245 96),Z4822,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z5783,Z2030,Z2030⟩,⟨Z3043,Z6628,Z3043,Z3043⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4151,Z7306,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1505 89),Z5030,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2259 48),(R Z6006 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6783 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z774,Z4359,Z7453,Z774⟩,⟨(R u96 Z1658 96),Z5299,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z6164,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3456,(R Z6914 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z1005,Z4641,Z7602,Z1005⟩,⟨Z1856,Z5555,Z1856,Z1856⟩,⟨Z2743,Z6366,Z2743,Z2743⟩,⟨Z3675,(R Z7040 u74 74),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3769,Z7072,(R u65 Z68 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4713,Z7740,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1931,Z5610,Z1931,Z1931⟩,⟨Z2840,Z6426,Z2840,Z2840⟩⟩,⟨⟨Z331,Z3995,(R Z7201 u74 74),Z331⟩,⟨Z1351,Z4904,Z1351,Z1351⟩,⟨(R u112 Z2076 112),Z5826,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3098,(R Z6715 u68 68),Z3098,Z3098⟩⟩,⟨⟨(R Z614 u74 74),Z4207,Z7360,(R Z614 u74 74)⟩,⟨(R u96 Z1556 96),Z5117,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u109 (R u105 Z2338 105) 109),Z6062,(R u109 (R u105 Z2338 105) 109),(R u109 (R u105 Z2338 105) 109)⟩,⟨Z3339,(R Z6815 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z920,Z4417,Z7488,Z920⟩,⟨(R Z1759 u97 97),Z5374,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2552 113),(R Z6224 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3515,Z6951,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3824,Z7094,(R (R Z165 u2 2) u3 3)⟩,⟨(R u55 Z1167 55),Z4743,Z7774,(R u55 Z1167 55)⟩,⟨(R Z1971 u118 118),Z5679,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6550 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z360,Z4047,(R Z7251 u74 74),Z360⟩,⟨Z1406,Z4943,Z1406,Z1406⟩,⟨Z2176,Z5870,Z2176,Z2176⟩,⟨Z3158,(R Z6739 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z671,Z4249,(R Z7391 u118 118),Z671⟩,⟨(R u96 Z1602 96),Z5181,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),Z6100,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R (R Z6869 u68 68) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z958 u51 51),Z4505,(R Z7534 u118 118),(R Z958 u51 51)⟩,⟨Z1801,Z5404,Z1801,Z1801⟩,⟨Z2648,(R Z6274 u118 118),Z2648,Z2648⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3855,Z7139,(R Z269 u2 2)⟩,⟨(R u32 Z1216 32),Z4778,Z7815,(R u32 Z1216 32)⟩,⟨Z2007,Z5728,Z2007,Z2007⟩,⟨Z3005,Z6590,Z3005,Z3005⟩⟩,⟨⟨Z478,Z4111,(R Z7280 u74 74),Z478⟩,⟨(R u96 Z1456 96),Z5002,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u105 Z2229 105),(R Z5966 u68 68),(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R u55 Z3222 55),(R (R Z6761 u68 68) u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z739,Z4315,Z7417,Z739⟩,⟨(R u96 Z1646 96),Z5248,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),Z6137,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3434,(R Z6896 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R Z988 u81 81),Z4607,Z7564,(R Z988 u81 81)⟩,⟨Z1827,Z5505,Z1827,Z1827⟩,⟨Z2677,(R Z6330 u118 118),Z2677,Z2677⟩,⟨Z3653,(R Z7022 u118 118),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3871,Z7170,(R Z297 u69 69)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4839,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2039 48),Z5788,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3047 u121 121),Z6664,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z557,Z4159,Z7312,Z557⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5046,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2273 112),(R Z6018 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6788 u68 68) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4367,Z7459,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,Z5309,Z1712,Z1712⟩,⟨(R u112 Z2478 112),(R Z6174 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,Z6923,Z3467,Z3467⟩⟩,⟨⟨Z1016,Z4659,Z7609,Z1016⟩,⟨(R Z1867 u68 68),Z5559,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2750,Z6378,Z2750,Z2750⟩,⟨Z3710,(R Z7050 u74 74),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3793,(R Z7077 u118 118),(R u65 Z126 65)⟩,⟨Z1114,Z4721,Z7746,Z1114⟩,⟨Z1943,Z5624,Z1943,Z1943⟩,⟨Z2866,Z6438,Z2866,Z2866⟩⟩,⟨⟨Z336,Z4013,(R (R Z7210 u74 74) u118 118),Z336⟩,⟨Z1377,Z4918,Z1377,Z1377⟩,⟨Z2150,Z5834,Z2150,Z2150⟩,⟨Z3104,(R Z6722 u68 68),Z3104,Z3104⟩⟩,⟨⟨Z620,Z4217,Z7369,Z620⟩,⟨(R u96 Z1560 96),Z5129,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u109 Z2345 109),Z6072,(R u109 Z2345 109),(R u109 Z2345 109)⟩,⟨Z3355,(R Z6840 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z924,Z4435,Z7495,Z924⟩,⟨(R Z1763 u97 97),Z5380,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2574 u118 118),(R Z6232 u74 74),(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3533,Z6957,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3829,Z7101,(R u1 Z205 1)⟩,⟨(R u85 Z1177 85),Z4751,Z7786,(R u85 Z1177 85)⟩,⟨(R Z1975 u118 118),Z5686,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2987,Z6564,Z2987,Z2987⟩⟩,⟨⟨Z378,Z4055,(R Z7256 u74 74),Z378⟩,⟨(R u32 Z1425 32),Z4969,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,(R Z5875 u68 68),Z2209,Z2209⟩,⟨Z3175,(R Z6745 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z680,Z4275,Z7398,Z680⟩,⟨(R u96 Z1606 96),Z5191,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z6108,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R (R Z6875 u68 68) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z967,Z4523,Z7540,Z967⟩,⟨Z1811,Z5414,Z1811,Z1811⟩,⟨(R (R Z2652 u50 50) u51 51),Z6286,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3633,Z7000,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z285,Z3859,Z7144,Z285⟩,⟨(R u96 Z1229 96),Z4789,Z7842,(R u96 Z1229 96)⟩,⟨Z2018,Z5760,Z2018,Z2018⟩,⟨(R (R Z3020 u51 51) u57 57),Z6598,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4119,(R (R Z7285 u74 74) u118 118),Z512⟩,⟨Z1482,Z5015,Z1482,Z1482⟩,⟨Z2235,(R Z5978 u68 68),Z2235,Z2235⟩,⟨(R Z3258 u119 119),(R Z6765 u68 68),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z746,Z4333,Z7422,Z746⟩,⟨(R u96 Z1650 96),Z5271,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z6146,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3443,(R Z6901 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z992,Z4615,Z7589,Z992⟩,⟨Z1841,Z5513,Z1841,Z1841⟩,⟨(R u55 (R u49 Z2682 49) 55),Z6342,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3660,(R Z7029 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z302,Z3878,(R Z7175 u74 74),Z302⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4860,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2047 48),Z5798,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3052,Z6672,Z3052,Z3052⟩⟩,⟨⟨(R Z561 u73 73),Z4173,Z7318,(R Z561 u73 73)⟩,⟨(R u32 Z1522 32),Z5063,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),(R Z6026 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3320,(R Z6793 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4385,Z7465,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5336,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2482 112),(R Z6182 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,Z6930,Z3493,Z3493⟩⟩,⟨⟨Z1024,Z4667,Z7621,Z1024⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨(R Z2757 u50 50),Z6390,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3721,Z7054,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3810,Z7082,(R u65 Z130 65)⟩,⟨(R u85 Z1122 85),Z4729,Z7758,(R u85 Z1122 85)⟩,⟨Z1950,Z5637,Z1950,Z1950⟩,⟨(R (R Z2890 u118 118) u119 119),Z6533,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z346,Z4023,(R Z7219 u74 74),Z346⟩,⟨(R u89 Z1389 89),Z4931,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2158 u41 41),Z5849,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3120,(R Z6728 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R (R Z640 u9 9) u45 45),Z4225,Z7375,(R (R Z640 u9 9) u45 45)⟩,⟨(R u32 Z1577 32),Z5148,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R Z6082 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z6847 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z928,Z4457,Z7500,Z928⟩,⟨(R (R Z1788 u3 3) u51 51),Z5389,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2615 113),Z6244,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3566,Z6963,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z249,Z3845,Z7106,Z249⟩,⟨(R u85 Z1188 85),Z4759,Z7794,(R u85 Z1188 85)⟩,⟨(R u55 Z1983 55),Z5697,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨Z2992,Z6570,Z2992,Z2992⟩⟩,⟨⟨Z389,Z4071,(R Z7262 u74 74),Z389⟩,⟨(R u32 Z1432 32),Z4984,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2217 105),Z5942,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3184,(R (R Z6749 u68 68) u74 74),Z3184,Z3184⟩⟩,⟨⟨(R Z718 u74 74),Z4283,Z7405,(R Z718 u74 74)⟩,⟨(R u32 Z1628 32),Z5223,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z6117,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,Z6885,Z3418,Z3418⟩⟩,⟨⟨Z979,Z4567,Z7545,Z979⟩,⟨(R Z1815 u97 97),Z5453,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2668,Z6294,Z2668,Z2668⟩,⟨Z3641,Z7006,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z289,Z3863,Z7150,Z289⟩,⟨(R u96 Z1238 96),Z4803,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2026 u119 119),Z5767,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3032,(R Z6612 u118 118),Z3032,Z3032⟩⟩,⟨⟨Z531,Z4131,Z7297,Z531⟩,⟨(R u89 Z1499 89),Z5020,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2248 48),(R Z5994 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3262 u119 119),(R Z6777 u68 68),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z761,Z4343,(R Z7448 u118 118),Z761⟩,⟨(R u96 Z1654 96),Z5288,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),(R Z6152 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3451,(R Z6908 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z997,Z4627,Z7595,Z997⟩,⟨Z1846,Z5534,Z1846,Z1846⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6350,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3668,Z7036,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z309,Z3975,(R Z7187 u74 74),Z309⟩,⟨(R Z1329 u25 25),Z4867,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2061 112),Z5811,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3077,(R Z6684 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z567,Z4181,Z7329,Z567⟩,⟨(R u32 Z1532 32),Z5078,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R Z6036 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3325,(R Z6800 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4395,Z7476,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,Z5345,Z1751,Z1751⟩,⟨(R u112 Z2487 112),(R Z6198 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,Z6936,Z3500,Z3500⟩⟩,⟨⟨(R Z1039 u68 68),Z4679,(R Z7626 u118 118),(R Z1039 u68 68)⟩,⟨(R Z1893 u45 45),Z5574,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u55 Z2796 55),Z6398,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3759,Z7060,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,Z7067,(R u65 Z19 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4691,(R Z7736 u118 118),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5585,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6416,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R Z322 u3 3),Z3987,(R Z7194 u74 74),(R Z322 u3 3)⟩,⟨(R u89 Z1338 89),Z4882,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2071 112),Z5816,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3088,Z6712,Z3088,Z3088⟩⟩,⟨⟨Z591,Z4195,Z7356,Z591⟩,⟨(R u96 Z1547 96),Z5101,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u109 (R u105 Z2332 105) 109),Z6049,(R u109 (R u105 Z2332 105) 109),(R u109 (R u105 Z2332 105) 109)⟩,⟨Z3333,(R Z6808 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4411,(R Z7482 u118 118),(R (R Z906 u2 2) u50 50)⟩,⟨Z1756,Z5363,Z1756,Z1756⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z6212 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨Z3509,Z6945,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z161,Z3821,(R Z7090 u118 118),Z161⟩,⟨(R Z1147 u118 118),Z4740,Z7770,(R Z1147 u118 118)⟩,⟨Z1959,Z5668,Z1959,Z1959⟩,⟨Z2962,Z6540,Z2962,Z2962⟩⟩,⟨⟨(R Z352 u69 69),Z4041,(R Z7226 u74 74),(R Z352 u69 69)⟩,⟨(R u89 Z1400 89),Z4940,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u105 Z2167 105),Z5859,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u109 Z3141 109),(R Z6734 u68 68),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 Z654 109),Z4243,Z7387,(R u109 Z654 109)⟩,⟨(R u96 Z1599 96),Z5164,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 (R u109 Z2377 109) 112),Z6094,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3388,(R Z6860 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R Z934 u81 81),Z4483,Z7530,(R Z934 u81 81)⟩,⟨Z1798,Z5396,Z1798,Z1798⟩,⟨Z2645,Z6264,Z2645,Z2645⟩,⟨Z3615,Z6970,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z263,Z3852,Z7135,Z263⟩,⟨(R u32 Z1210 32),Z4768,(R Z7809 u118 118),(R u32 Z1210 32)⟩,⟨(R u55 Z1994 55),Z5713,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R Z2997 u121 121),(R Z6581 u118 118),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z471,Z4091,(R Z7270 u74 74),Z471⟩,⟨(R u96 Z1450 96),Z4998,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2226 105),(R Z5960 u68 68),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R Z3208 u118 118),(R (R Z6756 u68 68) u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z724,Z4303,Z7413,Z724⟩,⟨(R u96 Z1643 96),Z5234,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 (R u109 Z2430 109) 112),Z6132,(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨Z3428,Z6892,Z3428,Z3428⟩⟩,⟨⟨(R Z984 u81 81),Z4583,(R Z7558 u118 118),(R Z984 u81 81)⟩,⟨Z1822,Z5493,Z1822,Z1822⟩,⟨Z2674,Z6318,Z2674,Z2674⟩,⟨Z3649,Z7013,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3868,(R Z7164 u118 118),(R Z294 u69 69)⟩,⟨(R u96 Z1247 96),Z4825,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z5784,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3044,(R Z6654 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z546,Z4153,Z7307,Z546⟩,⟨(R u85 Z1506 85),Z5039,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2260 48),(R Z6008 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6784 u68 68),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z775,Z4361,Z7455,Z775⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5302,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2475 112),Z6166,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,(R Z6915 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z1010,Z4643,Z7604,Z1010⟩,⟨Z1858,Z5556,Z1858,Z1858⟩,⟨Z2744,Z6368,Z2744,Z2744⟩,⟨Z3677,(R Z7044 u74 74),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3771,Z7073,(R u65 Z71 65)⟩,⟨Z1095,Z4715,Z7742,Z1095⟩,⟨Z1934,Z5613,Z1934,Z1934⟩,⟨(R u55 Z2841 55),Z6428,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z332,Z3999,(R Z7202 u74 74),Z332⟩,⟨(R Z1359 u74 74),Z4905,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u109 (R u105 Z2110 105) 109),Z5827,(R u109 (R u105 Z2110 105) 109),(R u109 (R u105 Z2110 105) 109)⟩,⟨Z3099,(R Z6717 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R Z616 u68 68),Z4211,Z7361,(R Z616 u68 68)⟩,⟨(R u96 Z1557 96),Z5124,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u109 (R u105 Z2339 105) 109),Z6064,(R u109 (R u105 Z2339 105) 109),(R u109 (R u105 Z2339 105) 109)⟩,⟨Z3341,(R Z6816 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z921,Z4419,Z7491,Z921⟩,⟨(R Z1760 u97 97),Z5375,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2556 113),(R Z6226 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3527,Z6953,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3825,Z7097,(R u1 Z195 1)⟩,⟨(R u55 Z1168 55),Z4744,Z7775,(R u55 Z1168 55)⟩,⟨Z1972,Z5681,Z1972,Z1972⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6552 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z365,Z4049,(R (R Z7252 u74 74) u118 118),Z365⟩,⟨Z1411,Z4948,Z1411,Z1411⟩,⟨(R Z2188 u74 74),Z5871,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3163,(R Z6740 u68 68),Z3163,Z3163⟩⟩,⟨⟨Z676,Z4251,Z7395,Z676⟩,⟨(R u96 Z1603 96),Z5182,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R Z6102 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R Z6871 u68 68),Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4507,Z7536,(R (R Z959 u3 3) u51 51)⟩,⟨Z1808,Z5405,Z1808,Z1808⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6276 u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3619,(R Z6996 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3856,(R Z7140 u118 118),(R Z270 u2 2)⟩,⟨(R u32 Z1218 32),Z4780,Z7816,(R u32 Z1218 32)⟩,⟨Z2010,Z5747,Z2010,Z2010⟩,⟨Z3006,Z6592,Z3006,Z3006⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4113,(R Z7281 u74 74),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5012,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2230 105),(R Z5968 u68 68),(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u55 Z3225 55),(R (R Z6762 u68 68) u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z741,Z4317,(R Z7418 u118 118),Z741⟩,⟨(R u96 Z1647 96),Z5254,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),Z6138,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3437,Z6898,Z3437,Z3437⟩⟩,⟨⟨Z989,Z4609,Z7565,Z989⟩,⟨Z1828,Z5507,Z1828,Z1828⟩,⟨Z2678,(R Z6332 u118 118),Z2678,Z2678⟩,⟨Z3654,Z7024,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3874,Z7171,(R Z298 u69 69)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4843,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2041 48),Z5792,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3048 u121 121),Z6666,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z558,Z4161,Z7314,Z558⟩,⟨(R u89 Z1511 89),Z5053,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2274 112),(R Z6020 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R Z6790 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4371,Z7460,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,Z5312,Z1723,Z1723⟩,⟨(R u112 Z2479 112),(R Z6176 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,Z6926,Z3488,Z3488⟩⟩,⟨⟨Z1017,Z4661,Z7610,Z1017⟩,⟨(R Z1868 u68 68),Z5560,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2754,Z6380,Z2754,Z2754⟩,⟨Z3712,(R Z7051 u74 74),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3794,Z7079,(R u65 Z127 65)⟩,⟨(R Z1116 u21 21),Z4723,Z7747,(R Z1116 u21 21)⟩,⟨Z1945,Z5634,Z1945,Z1945⟩,⟨Z2885,Z6440,Z2885,Z2885⟩⟩,⟨⟨Z343,Z4017,(R Z7213 u74 74),Z343⟩,⟨Z1380,Z4921,Z1380,Z1380⟩,⟨Z2153,Z5836,Z2153,Z2153⟩,⟨Z3105,(R Z6723 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z621,Z4219,Z7371,Z621⟩,⟨(R u96 Z1561 96),Z5132,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨Z3357,(R Z6842 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z925,Z4439,(R Z7496 u118 118),Z925⟩,⟨Z1765,Z5381,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6234,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3534,Z6958,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,(R Z7102 u118 118),(R u1 Z207 1)⟩,⟨Z1180,Z4752,(R Z7788 u118 118),Z1180⟩,⟨(R Z1976 u118 118),Z5692,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2988,Z6566,Z2988,Z2988⟩⟩,⟨⟨Z379,Z4059,(R Z7257 u74 74),Z379⟩,⟨(R u32 Z1426 32),Z4971,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2210 u41 41),(R Z5887 u74 74),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3176,(R Z6746 u68 68),Z3176,Z3176⟩⟩,⟨⟨Z693,Z4277,Z7401,Z693⟩,⟨(R u96 Z1607 96),Z5192,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),Z6110,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3413,(R (R Z6876 u68 68) u118 118),Z3413,Z3413⟩⟩,⟨⟨Z968,Z4539,(R Z7541 u118 118),Z968⟩,⟨(R Z1812 u97 97),Z5416,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2660,Z6288,Z2660,Z2660⟩,⟨Z3635,Z7001,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z286,Z3860,Z7146,Z286⟩,⟨(R u96 Z1232 96),Z4790,(R Z7848 u118 118),(R u96 Z1232 96)⟩,⟨Z2021,Z5764,Z2021,Z2021⟩,⟨(R (R Z3021 u51 51) u57 57),Z6600,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4121,(R (R Z7286 u74 74) u118 118),Z518⟩,⟨(R Z1489 u25 25),Z5017,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2240,(R Z5980 u68 68),Z2240,Z2240⟩,⟨(R Z3259 u119 119),(R Z6769 u68 68),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z747,Z4335,Z7444,Z747⟩,⟨(R u96 Z1651 96),Z5283,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),Z6148,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3445,(R Z6903 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z993,Z4617,Z7591,Z993⟩,⟨Z1843,Z5524,Z1843,Z1843⟩,⟨(R u49 Z2686 49),Z6344,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3661,(R Z7030 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z303,Z3880,(R Z7178 u74 74),Z303⟩,⟨Z1307,Z4861,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z5801,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3054,(R Z6678 u118 118),Z3054,Z3054⟩⟩,⟨⟨(R Z562 u73 73),Z4175,Z7319,(R Z562 u73 73)⟩,⟨(R u32 Z1523 32),Z5064,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R Z6028 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3321,(R Z6796 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4387,Z7466,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5337,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2483 112),(R Z6184 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,Z6931,Z3495,Z3495⟩⟩,⟨⟨(R Z1036 u68 68),Z4669,Z7622,(R Z1036 u68 68)⟩,⟨Z1874,Z5565,Z1874,Z1874⟩,⟨(R Z2759 u50 50),Z6392,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3724,Z7055,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u68 68),Z3811,Z7085,(R Z139 u68 68)⟩,⟨(R u85 Z1124 85),Z4731,(R Z7760 u118 118),(R u85 Z1124 85)⟩,⟨Z1951,Z5648,Z1951,Z1951⟩,⟨(R Z2892 u118 118),Z6534,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z347 u69 69),Z4027,(R Z7221 u74 74),(R Z347 u69 69)⟩,⟨(R u89 Z1390 89),Z4933,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2159 u41 41),Z5851,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R (R Z3126 u45 45) u57 57),(R Z6729 u68 68),(R (R Z3126 u45 45) u57 57),(R (R Z3126 u45 45) u57 57)⟩⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z4227,Z7376,(R (R Z643 u9 9) u45 45)⟩,⟨(R u32 Z1578 32),Z5151,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R Z6083 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3378,(R Z6848 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z930 u81 81),Z4461,Z7522,(R Z930 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5391,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2616 113),Z6254,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,Z6965,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z251,Z3847,Z7128,Z251⟩,⟨(R Z1199 u119 119),Z4760,(R Z7803 u118 118),(R Z1199 u119 119)⟩,⟨(R u55 Z1989 55),Z5702,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R Z2993 u121 121),Z6571,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z400 u68 68),Z4075,(R Z7264 u74 74),(R Z400 u68 68)⟩,⟨(R u96 Z1440 96),Z4988,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2218 105),Z5950,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3191,(R (R Z6750 u68 68) u74 74),Z3191,Z3191⟩⟩,⟨⟨(R Z719 u74 74),Z4287,(R Z7406 u118 118),(R Z719 u74 74)⟩,⟨(R u32 Z1629 32),Z5225,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z6118,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3420,Z6886,Z3420,Z3420⟩⟩,⟨⟨Z980,Z4575,(R Z7552 u118 118),Z980⟩,⟨(R Z1817 u97 97),Z5464,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2669,Z6298,Z2669,Z2669⟩,⟨Z3642,Z7007,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z290,Z3864,Z7151,Z290⟩,⟨(R u96 Z1241 96),Z4812,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u119 119),Z5775,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3033,Z6620,Z3033,Z3033⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4133,Z7299,(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1500 85),Z5022,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2253 48),(R Z5996 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3264,(R Z6778 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z768,Z4353,Z7450,Z768⟩,⟨(R u96 Z1655 96),Z5289,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z6158,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,(R Z6909 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z999,Z4633,Z7596,Z999⟩,⟨Z1847,Z5543,Z1847,Z1847⟩,⟨(R u49 Z2698 49),Z6352,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3670,(R Z7037 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z310,Z3977,(R Z7188 u74 74),Z310⟩,⟨(R Z1330 u25 25),Z4875,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2064 112),Z5812,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3078,(R Z6686 u118 118),Z3078,Z3078⟩⟩,⟨⟨Z569,Z4183,Z7330,Z569⟩,⟨(R u32 Z1533 32),Z5086,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z6038,Z2292,Z2292⟩,⟨Z3326,(R (R Z6801 u68 68) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z883,Z4397,Z7477,Z883⟩,⟨Z1752,Z5353,Z1752,Z1752⟩,⟨(R u49 Z2500 49),(R Z6200 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3501,Z6938,Z3501,Z3501⟩⟩,⟨⟨(R Z1040 u68 68),Z4681,Z7630,(R Z1040 u68 68)⟩,⟨Z1894,Z5576,Z1894,Z1894⟩,⟨(R u55 Z2797 55),Z6400,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3760,Z7062,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42898 ok42898)
