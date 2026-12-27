import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s22453 : Store4 := (node (node (node (node (node (node (lf 17314627618) (lf 6862900443329807499280) (lf 17314627618) (lf 17314627618)) (node (lf 3825639465) (lf 1157555955648282638) (lf 3825639465) (lf 3825639465)) (node (lf 51133398278171) (lf 1071984262045827092) (lf 51133398278171) (lf 51133398278171)) (lf 69826975227967)) (node (node (lf 29139004497941) (lf 9371873816738053865500) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564849) (lf 17248632906) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 15972810788) (lf 778321) (lf 778321)) (lf 3195163)) (node (node (lf 8191210140627843104918) (lf 9371783753541599313964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14698520779) (lf 675614712372822024) (lf 14698520779) (lf 14698520779)) (node (lf 13429734148749316948012) (lf 16375513156) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3227987)) (node (node (lf 131403519221903) (lf 8855419050058031251528) (lf 131403519221903) (lf 131403519221903)) (node (lf 133055269994707) (lf 111060204470286) (lf 133055269994707) (lf 133055269994707)) (node (lf 1684412239320891446) (lf 9076843028238220197958) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3506557))) (node (node (node (lf 900812294652559497) (lf 8043618169236979400728) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 67624193450011) (lf 17247862804) (lf 67624193450011) (lf 67624193450011)) (node (lf 122610245066955) (lf 10066886678) (lf 122610245066955) (lf 122610245066955)) (lf 1056881)) (node (node (lf 118209782161559) (lf 7822203200455068467230) (lf 118209782161559) (lf 118209782161559)) (node (lf 614467) (lf 141303619682354) (lf 614467) (lf 614467)) (node (lf 1777873) (lf 1098987168514752548) (lf 1777873) (lf 1777873)) (lf 3227943)) (node (node (lf 10773132750418941878306) (lf 9372080991117006307372) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 990906280989769868) (lf 108860778528776) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131957436039342) (lf 135253487173706) (lf 131957436039342) (lf 131957436039342)) (lf 3490145)) (node (node (lf 7583703081) (lf 9298113889528636407886) (lf 7583703081) (lf 7583703081)) (node (lf 134154915848402) (lf 10066509844) (lf 134154915848402) (lf 134154915848402)) (lf 66528440393833) (lf 837755297094647836))) (node (node (node (lf 11611119757) (lf 9150296715071022415900) (lf 11611119757) (lf 11611119757)) (node (lf 16980091067) (lf 17248239642) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 9076843001849941131286) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 1269787) (lf 9371783745845017919518) (lf 1269787) (lf 1269787)) (node (lf 13826064583) (lf 1126008769299300422) (lf 13826064583) (lf 13826064583)) (node (lf 1621361844068098120) (lf 130853024677926) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3506487)) (node (node (lf 1384489) (lf 9372026952319524274228) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 9224281838754483224584) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 134156391448686) (lf 16443662547) (lf 16443662547)) (lf 3211631)) (node (node (lf 33538661834789) (lf 9372081032898448162936) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 1044926379994693652) (lf 135804116164807) (lf 135804116164807)) (lf 68727732002875) (lf 927837185984978990))) (node (node (node (lf 113811198713999) (lf 8043591149838238384156) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325103) (lf 141304022384676) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 891797393312874522) (lf 8523604059) (lf 8523604059)) (lf 3440913)) (node (node (lf 8117414157133615939724) (lf 9298077839840896450600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128106595147913) (lf 1157560359734657128) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 557106) (lf 7449976939) (lf 7449976939)) (lf 3211591)) (node (node (lf 59927477723173) (lf 8855355991966666555450) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416017) (lf 130851279847436) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205973) (lf 134148204101682) (lf 136905641205973) (lf 136905641205973)) (lf 3375481)) (node (node (lf 65424633258007) (lf 141296639967244) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 108856349327380) (lf 8120901717) (lf 8120901717)) (lf 68727732019261) (lf 1144016568389754938)))) (node (node (node (node (lf 40134926016521) (lf 9371720687753653223440) (lf 40134926016521) (lf 40134926016521)) (node (lf 8120639529) (lf 1107963582316724238) (lf 8120639529) (lf 8120639529)) (node (lf 52232909840411) (lf 135247849947156) (lf 52232909840411) (lf 52232909840411)) (lf 115457138711704186097745982)) (node (node (lf 1243039678521868309) (lf 9150566931048665137180) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1548465) (lf 15570575464) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 111055640870948) (lf 1056857) (lf 1056857)) (lf 3391773)) (node (node (lf 270367) (lf 9150503889449974857772) (lf 270367) (lf 270367)) (node (lf 59928551710789) (lf 891787497707831304) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 115462009143366) (lf 69826572574799) (lf 69826572574799)) (lf 3391829)) (node (node (lf 855780697969049742) (lf 9298086866831360507980) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158341) (lf 130851414065166) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 9003083075740035301450) (lf 140204444672183) (lf 140204444672183)) (lf 3408255))) (node (node (node (lf 1269903) (lf 6346391615862070296604) (lf 1269903) (lf 1269903)) (node (lf 1126004373065261210) (lf 10066599958) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855771) (lf 130851950936086) (lf 138003407855771) (lf 138003407855771)) (lf 2105585)) (node (node (lf 117659959230615) (lf 6863008537417445982238) (lf 117659959230615) (lf 117659959230615)) (node (lf 1459208065542299714) (lf 141300800766020) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1712289) (lf 1126010965704917028) (lf 1712289) (lf 1712289)) (lf 3424553)) (node (node (lf 1315079681447600162) (lf 9297996778346138517550) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 43435743043599) (lf 9127690248) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 130855977467986) (lf 62129856946281) (lf 62129856946281)) (lf 3195235)) (node (node (lf 11879702673) (lf 9298276019115222040654) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587159) (lf 82470620020756) (lf 48934106587159) (lf 48934106587159)) (lf 113643749955258445950812216) (lf 981871586225709086))) (node (node (node (lf 112711552868493) (lf 8043537106642709839900) (lf 112711552868493) (lf 112711552868493)) (node (lf 9298010295745849426076) (lf 294945) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241755165) (lf 91269800181786) (lf 6241755165) (lf 6241755165)) (lf 3514795)) (node (node (lf 50031738740763) (lf 8043708244528061857822) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259987013) (lf 111061479817290) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 91264028917798) (lf 132506789388457) (lf 132506789388457)) (lf 3440961)) (node (node (lf 57727112241161) (lf 9371783759039157452854) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 9395404812) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 137455329034356) (lf 2007157) (lf 2007157)) (lf 3457393)) (node (node (lf 64324987297813) (lf 141300800765985) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571270) (lf 13556596756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13946306040904549089338) (lf 837769590745808950))) (node (node (node (lf 927837191354318991) (lf 7379535384781250838556) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325175) (lf 2105394) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 945840591391571994) (lf 8523604047) (lf 8523604047)) (lf 3178773)) (node (node (lf 34636696870935) (lf 7600842279266732589100) (lf 34636696870935) (lf 34636696870935)) (node (lf 8560262142083443769480) (lf 141303216980076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960523) (lf 15570108466) (lf 7449960523) (lf 7449960523)) (lf 3457353)) (node (node (lf 103365905588364) (lf 9298086856935755857978) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448465) (lf 891789696731480076) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 1126015363751493700) (lf 139104664330421) (lf 139104664330421)) (lf 3473785)) (node (node (lf 101717107859607) (lf 1157559254048997388) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 134148203773972) (lf 8120901657) (lf 8120901657)) (lf 114852675792889672658288700) (lf 1135019264605519939)))) (node (node (node (node (lf 92919001391241) (lf 9372080975723843518480) (lf 92919001391241) (lf 92919001391241)) (node (lf 16711622839) (lf 270356) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 1126035154961088532) (lf 67626072694811) (lf 67626072694811)) (lf 9445881521099734106334)) (node (node (lf 30238650343447) (lf 9372080982320913285148) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515681) (lf 15973228654) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 108856349327396) (lf 1827033) (lf 1827033)) (lf 3522847)) (node (node (lf 1319071) (lf 9298086849239174463532) (lf 1319071) (lf 1319071)) (node (lf 59929625468997) (lf 1107960283042840584) (lf 59929625468997) (lf 59929625468997)) (node (lf 13503584177088541573198) (lf 134153707094086) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3539287)) (node (node (lf 8781505959783715618958) (lf 9298140910026889052236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 1107963581577969678) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805995245751) (lf 9224480033421971603530) (lf 135805995245751) (lf 135805995245751)) (lf 3539327))) (node (node (node (lf 1155085) (lf 6862900449926877265948) (lf 1155085) (lf 1155085)) (node (lf 4094124077) (lf 1157552657650221078) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 82470620397590) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847)) (node (node (lf 13745439023113) (lf 7527109338470707314718) (lf 13745439023113) (lf 13745439023113)) (node (lf 47834058006599) (lf 141303619682372) (lf 47834058006599) (lf 47834058006599)) (node (lf 1982692) (lf 1126035154961088548) (lf 1982692) (lf 1982692)) (lf 3457327)) (node (node (lf 1324083581899038754) (lf 9372080992216517935150) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 100949364644900102929465414) (lf 891787497708224520) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991730552880) (lf 15570141288) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3342691)) (node (node (lf 16174686377) (lf 9298239994716249522262) (lf 16174686377) (lf 16174686377)) (node (lf 65426781003799) (lf 294932) (lf 65426781003799) (lf 65426781003799)) (lf 9445854497302812360920) (lf 783720897659125804))) (node (node (node (lf 25840603766799) (lf 9297933718055750565916) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341883) (lf 17247387684) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 111061009776666) (lf 16980353243) (lf 16980353243)) (lf 3211529)) (node (node (lf 981886983952629915) (lf 9150566932148176764958) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 99135754527527676485877828) (lf 1157560357721391178) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803241) (lf 1125991174495567910) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 128104984289447) (lf 9371900852629469298742) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125265038) (lf 91268860657676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 7248314418) (lf 68727329169461) (lf 68727329169461)) (lf 3178869)) (node (node (lf 16376070325) (lf 141296371859464) (lf 16376070325) (lf 16376070325)) (node (lf 9076798002144061472918) (lf 15972810772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1144052860663513274) (lf 918836583665786938))) (node (node (node (lf 82209907429036952849072140) (lf 8043618171436002656284) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 516157) (lf 2105412) (lf 516157) (lf 516157)) (node (lf 14967070927) (lf 1107976775717404708) (lf 14967070927) (lf 14967070927)) (lf 3162391)) (node (node (lf 52231030431771) (lf 7822230229749414133804) (lf 52231030431771) (lf 52231030431771)) (node (lf 58829979623499) (lf 137449758998636) (lf 58829979623499) (lf 58829979623499)) (node (lf 68726792478797) (lf 16509747250) (lf 68726792478797) (lf 68726792478797)) (lf 3244363)) (node (node (lf 12617883788) (lf 9298122885732774887482) (lf 12617883788) (lf 12617883788)) (node (lf 16174948497) (lf 82472901722126) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618382004) (lf 135247849947204) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3219847)) (node (node (lf 135802505322663) (lf 9529729038) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 1098987168514752532) (lf 14564384921) (lf 14564384921)) (lf 9445872513900345000124) (lf 1135024762163740707)))) (node (node (node (node (lf 92369178460297) (lf 8043483061248158040088) (lf 92369178460297) (lf 92369178460297)) (node (lf 16711622825) (lf 17247387668) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 909809593067274262) (lf 121510733439179) (lf 121510733439179)) (lf 2105473)) (node (node (lf 1252030385236410391) (lf 7527046288075924013086) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 2105505) (lf 16778215457) (lf 2105505) (lf 2105505)) (node (lf 1810649) (lf 134148203773988) (lf 1810649) (lf 1810649)) (lf 3309861)) (node (node (lf 303139) (lf 9298140892434703007788) (lf 303139) (lf 303139)) (node (lf 114912724082829) (lf 9127100424) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191861423) (lf 127556905664586) (lf 132507191861423) (lf 132507191861423)) (lf 3375457)) (node (node (lf 3288719377) (lf 9298276018015710412876) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400518164) (lf 1044913186124136462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1117028513516011702) (lf 1143993478645571600))) (node (node (node (lf 42334217805837) (lf 7822131141761518780444) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107765) (lf 1098966829831716886) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 8560181045397803286550) (lf 6241869909) (lf 6241869909)) (lf 3285391)) (node (node (lf 84628054252200188107194376) (lf 8043618172535514284062) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1468220762355195970) (lf 945864784204152902) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 66528037642313) (lf 111061815083046) (lf 66528037642313) (lf 66528037642313)) (lf 3277107)) (node (node (lf 100067236446375) (lf 7822347327737772490804) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405666967751) (lf 891787500258377736) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464106941382832) (lf 15972810860) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3342697)) (node (node (lf 1378133375302656034) (lf 9372026973210245202010) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 119311441748167) (lf 115454224138260) (lf 119311441748167) (lf 119311441748167)) (lf 2056315) (lf 1135001672419401772))) (node (node (node (lf 1216014782356914191) (lf 7822203199355556839452) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 4228243487) (lf 17247862820) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 130852219371546) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 85837127663781805736280076) (lf 9372080983420424912926) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 128107132035271) (lf 1157559258746617938) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621449384) (lf 1125991174495895590) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260741)) (node (node (lf 8560118009301034123400) (lf 9372080996614564446262) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436448841) (lf 111060070252556) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 1098989367538040882) (lf 139104664576181) (lf 139104664576181)) (lf 3211639)) (node (node (lf 31339772796967) (lf 9395511308) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401673) (lf 111055640870932) (lf 5973401673) (lf 5973401673)) (lf 2072701) (lf 1080966172667043898))) (node (node (node (lf 114908697043081) (lf 9371783744745506291740) (lf 114908697043081) (lf 114908697043081)) (node (lf 466993) (lf 17248600134) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 13556596772) (lf 14967038111) (lf 14967038111)) (lf 3408153)) (node (node (lf 86441664369572614550765582) (lf 7527109346167288709164) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12175328519691929477186) (lf 1157560360539963508) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 68727060930605) (lf 14093533252) (lf 68727060930605) (lf 68727060930605)) (lf 3457357)) (node (node (lf 11142328850567662002190) (lf 9371927876426256826426) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1522266157712302146) (lf 91268994875406) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2023543) (lf 1126034055449444420) (lf 2023543) (lf 2023543)) (lf 3342715)) (node (node (lf 1107986675685179542) (lf 141296774184974) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711885001) (lf 1107996566926999572) (lf 16711885001) (lf 16711885001)) (lf 69827243729007) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 1122313) (lf 7526983229984559317008) (lf 1122313) (lf 1122313)) (node (lf 3825639449) (lf 1098966829294845966) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978075) (lf 1108013059601661972) (lf 67626206978075) (lf 67626206978075)) (lf 115457138711704186634747998)) (node (node (lf 46731190542357) (lf 8043735265026314502172) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564833) (lf 14093533217) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 16375513124) (lf 761945) (lf 761945)) (lf 3244315)) (node (node (lf 8191210140627843104910) (lf 7600977387255553949740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14698537163) (lf 74769206771720) (lf 14698537163) (lf 14698537163)) (node (lf 13429788191944845393964) (lf 16509747268) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3277139)) (node (node (lf 105015105872015) (lf 9298239987019668127816) (lf 105015105872015) (lf 105015105872015)) (node (lf 133055538430163) (lf 115458251046926) (lf 133055538430163) (lf 133055538430163)) (node (lf 1684415537855774774) (lf 1107994367904022598) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3539325))) (node (node (node (lf 1171597) (lf 9372026936926361485336) (lf 1171597) (lf 1171597)) (node (lf 67623924949019) (lf 130852689133588) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356819) (lf 111060741341206) (lf 138003676356819) (lf 138003676356819)) (lf 2105599)) (node (node (lf 118209782210711) (lf 8043564129339985739806) (lf 118209782210711) (lf 118209782210711)) (node (lf 680003) (lf 141304022384690) (lf 680003) (lf 680003)) (node (lf 2105561) (lf 1071967769371164708) (lf 2105561) (lf 2105561)) (lf 3260711)) (node (node (lf 10773132750418941878306) (lf 7600896323561772761134) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 120960239378572) (lf 111059801817096) (lf 120960239378572) (lf 120960239378572)) (node (lf 1144046262788145326) (lf 137452510462026) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3514795)) (node (node (lf 7583703057) (lf 8855419053356566134862) (lf 7583703057) (lf 7583703057)) (node (lf 134155184283858) (lf 82467935666196) (lf 134155184283858) (lf 134155184283858)) (lf 66528440393817) (lf 783713201077731358))) (node (node (node (lf 13758603405) (lf 9297870667660967264284) (lf 13758603405) (lf 13758603405)) (node (lf 12685058221) (lf 141297579819034) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1071939182069121046) (lf 8389369941) (lf 8389369941)) (lf 3416479)) (node (node (lf 32437673631771) (lf 8043681222930297585694) (lf 32437673631771) (lf 32437673631771)) (node (lf 14362935495) (lf 1157562556476244038) (lf 14362935495) (lf 14362935495)) (node (lf 1621357445551554600) (lf 134151559610406) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3350935)) (node (node (lf 26940786663461) (lf 9372080995515052818484) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532717199) (lf 1071931485487726600) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 135255903092846) (lf 16846348531) (lf 16846348531)) (lf 3244399)) (node (node (lf 29140480991253) (lf 88520216551438) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 409620) (lf 118211661586583) (lf 118211661586583)) (lf 68727731871803) (lf 1080959575597277230))) (node (node (node (lf 13892837519) (lf 6863008536317934354460) (lf 13892837519) (lf 13892837519)) (node (lf 17114325179) (lf 1125991177113255974) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 84669643653146) (lf 6376087583) (lf 6376087583)) (lf 3457297)) (node (node (lf 990895282853224588) (lf 8855419032465845207080) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128107132035209) (lf 1126027460996972648) (lf 128107132035209) (lf 128107132035209)) (node (lf 8255283307) (lf 13288128562) (lf 8255283307) (lf 8255283307)) (lf 3293511)) (node (node (lf 59926403915789) (lf 9298077849736501100602) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 134149814779916) (lf 7583965201) (lf 7583965201)) (node (lf 136905641074869) (lf 1098987168514752580) (lf 136905641074869) (lf 136905641074869)) (lf 3408249)) (node (node (lf 65424633159703) (lf 909815644810723340) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 111055641018388) (lf 5973385241) (lf 5973385241)) (lf 68727329366109) (lf 1080976068271767587)))) (node (node (node (node (lf 1188989885655154697) (lf 7822203192758487072784) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 8120639513) (lf 1125988427059118094) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195803) (lf 1108016358136594452) (lf 67626341195803) (lf 67626341195803)) (lf 115457138711701987074490430)) (node (node (lf 1243039680132481045) (lf 9298140883638609985564) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1548449) (lf 17248878696) (lf 1548449) (lf 1548449)) (node (lf 729121) (lf 115454224252964) (lf 729121) (lf 729121)) (lf 3490077)) (node (node (lf 270365) (lf 9298077842039919706156) (lf 270365) (lf 270365)) (node (lf 42336231399437) (lf 909801896485748744) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 127556637229126) (lf 69826572574767) (lf 69826572574767)) (lf 3539285)) (node (node (lf 1071961176731410598) (lf 8855401037858544992332) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 46734814781461) (lf 134149948997646) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 9076870052035007725642) (lf 136905775308983) (lf 136905775308983)) (lf 3441023))) (node (node (node (lf 1663119) (lf 6420178592157042720796) (lf 1663119) (lf 1663119)) (node (lf 137451571470490) (lf 10805755926) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003407790235) (lf 134150485868566) (lf 138003407790235) (lf 138003407790235)) (lf 3162371)) (node (node (lf 963870386419859607) (lf 8043600158137004769310) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1459212463588810818) (lf 141302814277700) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9445732885817342951584) (lf 1098993765584617508) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506473)) (node (node (lf 1368103) (lf 9371783754641110941742) (lf 1368103) (lf 1368103)) (node (lf 61029271330891) (lf 130851011411976) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129856946225) (lf 134154512400466) (lf 62129856946225) (lf 62129856946225)) (lf 3228003)) (node (node (lf 16174686383) (lf 9372081009808703979598) (lf 16174686383) (lf 16174686383)) (node (lf 52232641470535) (lf 1107967979624251412) (lf 52232641470535) (lf 52232641470535)) (lf 113643749955258445145505848) (lf 1134993975838007326))) (node (node (node (lf 112711552966797) (lf 6862963500321660567580) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341815) (lf 1318948) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 10335174682) (lf 8389369885) (lf 8389369885)) (lf 3547567)) (node (node (lf 1270046982769180699) (lf 8043735266125826129950) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 40136939708425) (lf 141300801044554) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899593) (lf 909818389160411174) (lf 136904835899593) (lf 136904835899593)) (lf 3473729)) (node (node (lf 57727649128485) (lf 9371846809433940754486) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297862) (lf 84671790792716) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 137455463252086) (lf 68727597867093) (lf 68727597867093)) (lf 3482023)) (node (node (lf 12617973941) (lf 137449759055994) (lf 12617973941) (lf 12617973941)) (node (lf 8191327264458147414166) (lf 14093533204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204578857179) (lf 1144014369366392867))) (node (node (node (lf 9346855575561) (lf 7600896313666168111132) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819226783) (lf 557089) (lf 12819226783) (lf 12819226783)) (node (lf 6375989279) (lf 11140382756) (lf 6375989279) (lf 6375989279)) (lf 3277077)) (node (node (lf 52228882915351) (lf 7822203208151649861676) (lf 52228882915351) (lf 52228882915351)) (node (lf 1044953874766045320) (lf 141303619682412) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 8255266891) (lf 884786) (lf 8255266891) (lf 8255266891)) (lf 3490121)) (node (node (lf 12617908397) (lf 9371873833230728282170) (lf 12617908397) (lf 12617908397)) (node (lf 14027432137) (lf 945832894810177548) (lf 14027432137) (lf 14027432137)) (node (lf 134705544077493) (lf 127550597431364) (lf 134705544077493) (lf 134705544077493)) (lf 3506553)) (node (node (lf 135802102669479) (lf 1157562552583929868) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 135247849619476) (lf 14564384981) (lf 14564384981)) (lf 114852675792889672121417788) (lf 1080977167783411779)))) (node (node (node (node (lf 110511187435657) (lf 5829873772398985314328) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622761) (lf 1318932) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 84672461881366) (lf 67626072629275) (lf 67626072629275)) (lf 9445881521099733975230)) (node (node (lf 47830836387863) (lf 6862945487022662680606) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105529) (lf 17248927854) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 111055641018404) (lf 1827025) (lf 1827025)) (lf 3178789)) (node (node (lf 1319069) (lf 9371873825534146887724) (lf 1319069) (lf 1319069)) (node (lf 59928551661581) (lf 82472499068936) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538449985582) (lf 135253218738246) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3391835)) (node (node (lf 1071961176664227982) (lf 9150666036628746534988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 78072573886478) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204310192311) (lf 1071984262045859944) (lf 140204310192311) (lf 140204310192311)) (lf 711647910458277904))) (node (node (node (lf 24740957921293) (lf 7379409283991684235292) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124061) (lf 88520753250326) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 1098960780235669526) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227907)) (node (node (lf 31337759301653) (lf 7600896314765679738910) (lf 31337759301653) (lf 31337759301653)) (node (lf 12027664488512367419458) (lf 141303753916484) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16443580645) (lf 11140481062) (lf 16443580645) (lf 16443580645)) (lf 3506479)) (node (node (lf 1324087979945549858) (lf 9371765743541136310324) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 100949364644900102929465358) (lf 909801896486141960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279994892218925104) (lf 130857453863016) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3178857)) (node (node (lf 16174686353) (lf 9372026971011221946454) (lf 16174686353) (lf 16174686353)) (node (lf 65427317907479) (lf 4563697684) (lf 65427317907479) (lf 65427317907479)) (lf 9445854497302812229816) (lf 918828887084392492))) (node (node (node (lf 43432789811215) (lf 9371720694350722990108) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228309039) (lf 141300800765988) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 115459056353306) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 15944730714125) (lf 9298140884738121613342) (lf 15944730714125) (lf 15944730714125)) (node (lf 99135164195684672269221896) (lf 1157562556744679498) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 8781559997477323096102) (lf 132506789159081) (lf 132506789159081)) (lf 3178821)) (node (node (lf 128105521160359) (lf 9371909859828724056118) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465225) (lf 9395650572) (lf 5436465225) (lf 5436465225)) (node (lf 1675405039931916340) (lf 130849266237490) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3277173)) (node (node (lf 16376103093) (lf 1157559253780561928) (lf 16376103093) (lf 16376103093)) (node (lf 9076798001593970114710) (lf 16375513108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1144052860663316666) (lf 954865381221621818))) (node (node (node (lf 82209907429036952849072136) (lf 8855274910680699322396) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 516153) (lf 13288128545) (lf 516153) (lf 516153)) (node (lf 14967070879) (lf 409636) (lf 14967070879) (lf 14967070879)) (lf 3211543)) (node (node (lf 52228882882575) (lf 9150395803058917769260) (lf 52228882882575) (lf 52228882882575)) (node (lf 99740291233317385855918146) (lf 141304022384748) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792478765) (lf 16778215474) (lf 68726792478765) (lf 68726792478765)) (lf 3293515)) (node (node (lf 103365905588364) (lf 8855419042361449857082) (lf 103365905588364) (lf 103365905588364)) (node (lf 1728595) (lf 7305586271203111387150) (lf 1728595) (lf 1728595)) (node (lf 9150688575524852891828) (lf 1099009158747635780) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3244411)) (node (node (lf 135801968320663) (lf 10805690382) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 111057922768916) (lf 14564368585) (lf 14564368585)) (lf 1153060609606779068) (lf 1135039055815114819)))) (node (node (node (node (lf 109961364504713) (lf 6862900447727854010392) (lf 109961364504713) (lf 109961364504713)) (node (lf 16711622809) (lf 141300800765972) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 1125982378402283542) (lf 138003542139091) (lf 138003542139091)) (lf 1056895)) (node (node (lf 1252047977422454807) (lf 8043555122140730982430) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9445588753034933305504) (lf 16778535034) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 909835981346619428) (lf 1810641) (lf 1810641)) (lf 3326245)) (node (node (lf 319523) (lf 9371927868729675431980) (lf 319523) (lf 319523)) (node (lf 121509793849485) (lf 91268592222216) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773255855) (lf 13556875338) (lf 140203773255855) (lf 140203773255855)) (lf 3408225)) (node (node (lf 3288702993) (lf 9372081008709192351820) (lf 3288702993) (lf 3288702993)) (node (lf 134705007206611) (lf 9076842997451894620174) (lf 134705007206611) (lf 134705007206611)) (lf 1144050661371592886) (lf 837753098071392280))) (node (node (node (lf 1207006483456327693) (lf 7895918118056491204636) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 4094009373) (lf 1125988427595989014) (lf 4094009373) (lf 4094009373)) (node (lf 6241869901) (lf 9002920917566147346454) (lf 6241869901) (lf 6241869901)) (lf 3293443)) (node (node (lf 101715094462601) (lf 8855274911780210950174) (lf 101715094462601) (lf 101715094462601)) (node (lf 1468220762757849154) (lf 1157552660871446598) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 66528037642281) (lf 115459861659686) (lf 66528037642281) (lf 66528037642281)) (lf 3309875)) (node (node (lf 11678318759) (lf 9150512901047276126260) (lf 11678318759) (lf 11678318759)) (node (lf 114912858267791) (lf 909801898767892488) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011328954544) (lf 16375513196) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3457387)) (node (node (lf 1378133375436873762) (lf 9298276037806919712880) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 135804250415303) (lf 7248052244) (lf 135804250415303) (lf 135804250415303)) (lf 69827377979499) (lf 1144008871808360492))) (node (node (node (lf 1216014783430770703) (lf 8043564128240474112028) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8523341871) (lf 141303619682340) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 134150754304026) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 85837127663781805736230924) (lf 9371765736944066543656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912455614601) (lf 1157562557281550418) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992018976014504) (lf 9003083055948826001446) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3293509)) (node (node (lf 1044936280432255112) (lf 8043681238323460374586) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7583965261) (lf 115458116829196) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028069) (lf 1107996566926999602) (lf 139104933028069) (lf 139104933028069)) (lf 3252619)) (node (node (lf 34638307680295) (lf 10805673996) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901719) (lf 115454224252948) (lf 8120901719) (lf 8120901719)) (lf 68727732084845) (lf 1116994970222878778))) (node (node (node (lf 7674638256168252850316) (lf 8043681221830785957916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96718788214909369626001440) (lf 13556596769) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 14093533220) (lf 17114587343) (lf 17114587343)) (lf 3424537)) (node (node (lf 87421577519247) (lf 8043618180232095678508) (lf 87421577519247) (lf 87421577519247)) (node (lf 12175328519692063694914) (lf 1157562559563251828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722466349) (lf 15570108484) (lf 62129722466349) (lf 62129722466349)) (lf 3359055)) (node (node (lf 91277957943850287122137102) (lf 9298239979323086733370) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1522266157846519874) (lf 9529868302) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827109511255) (lf 9002920943954426413126) (lf 69827109511255) (lf 69827109511255)) (lf 3391869)) (node (node (lf 1107989974220062870) (lf 1157552657113350158) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564270233) (lf 1126010965704917012) (lf 14564270233) (lf 14564270233)) (lf 69827243663455) (lf 8043483056850111528976))))) (node (node (node (node (node (lf 22541666230281) (lf 7822131135164449013776) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639541) (lf 1157559254183215118) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905995) (lf 130849266565140) (lf 52232909905995) (lf 52232909905995)) (lf 115457138711704186634747966)) (node (node (lf 46732801155093) (lf 8043744272225569259548) (lf 46732801155093) (lf 46732801155093)) (node (lf 2105535) (lf 14094180434) (lf 2105535) (lf 2105535)) (node (lf 761937) (lf 16509747236) (lf 761937) (lf 761937)) (lf 3277083)) (node (node (lf 8191210140627843072142) (lf 8043699245025388494892) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119860593524939) (lf 747672307484491784) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 16778215492) (lf 1957999) (lf 1957999)) (lf 3293523)) (node (node (lf 131404458746023) (lf 9372081006510169096264) (lf 131404458746023) (lf 131404458746023)) (node (lf 133055538446547) (lf 127552879132686) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775538391) (lf 9224471024023693590598) (lf 136905775538391) (lf 136905775538391)) (lf 3359103))) (node (node (node (lf 1269901) (lf 9372080980121890029592) (lf 1269901) (lf 1269901)) (node (lf 104466222637210) (lf 141303619682324) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003676356811) (lf 127553416003606) (lf 138003676356811) (lf 138003676356811)) (lf 2105597)) (node (node (lf 100066162573463) (lf 6862999530218191224862) (lf 100066162573463) (lf 100066162573463)) (node (lf 46734412161093) (lf 141300532297796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777825) (lf 1098989367538040868) (lf 1777825) (lf 1777825)) (lf 3309863)) (node (node (lf 1315075283132653602) (lf 8043618181331607306286) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1695823) (lf 115457848393736) (lf 1695823) (lf 1695823)) (node (lf 139654017433774) (lf 127557442535506) (lf 139654017433774) (lf 139654017433774)) (lf 3539297)) (node (node (lf 11879702701) (lf 9150666037728258162766) (lf 11879702701) (lf 11879702701)) (node (lf 134155184308437) (lf 891795194289242132) (lf 134155184308437) (lf 134155184308437)) (lf 66528440393785) (lf 837756396606275614))) (node (node (node (lf 95118293082253) (lf 9371657643955939688476) (lf 95118293082253) (lf 95118293082253)) (node (lf 16980091061) (lf 1157555956453589018) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1107967979624955926) (lf 6241820701) (lf 6241820701)) (lf 3449251)) (node (node (lf 50029859676187) (lf 8043699237328807100446) (lf 50029859676187) (lf 50029859676187)) (node (lf 14362984647) (lf 1044946175029739594) (lf 14362984647) (lf 14362984647)) (node (lf 1621361843598065704) (lf 135251071254566) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375425)) (node (node (lf 22542605918217) (lf 8043618185729653817398) (lf 22542605918217) (lf 22542605918217)) (node (lf 131406606491847) (lf 1107960283043561480) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577880275) (lf 137454926381166) (lf 16577880275) (lf 16577880275)) (lf 3285391)) (node (node (lf 64324987412517) (lf 10805583892) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 557076) (lf 135804116164759) (lf 135804116164759)) (lf 69827243499579) (lf 1135002771931029550))) (node (node (node (lf 13892968591) (lf 8043600157037493141532) (lf 13892968591) (lf 13892968591)) (node (lf 12819292335) (lf 409633) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1071941381092048922) (lf 8523604055) (lf 8523604055)) (lf 3490065)) (node (node (lf 1302559) (lf 9298239969427482083368) (lf 1302559) (lf 1302559)) (node (lf 1044953874766045382) (lf 1157562558757945448) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315742795) (lf 13556596786) (lf 7315742795) (lf 7315742795)) (lf 3342663)) (node (node (lf 59927477723149) (lf 8043708259921224646714) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027448521) (lf 135249326424076) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461525) (lf 1044946171204288580) (lf 139104664461525) (lf 139104664461525)) (lf 3424633)) (node (node (lf 93696104730989123407855638) (lf 141296640294924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 127550328700948) (lf 8120901705) (lf 8120901705)) (lf 68727329366077) (lf 1080976068271767619)))) (node (node (node (node (lf 1188989886728896521) (lf 9371765723749927010320) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12416639145) (lf 141297310679060) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 1108019656671526932) (lf 67626072694859) (lf 67626072694859)) (lf 140204578889967)) (node (node (lf 1243039680132513813) (lf 9371927859933582409756) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 2105533) (lf 1319020) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 130849266090020) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359007)) (node (node (lf 270361) (lf 9371864818334892130348) (lf 270361) (lf 270361)) (node (lf 59928551710733) (lf 1044909887320129544) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129856700463) (lf 13288439878) (lf 62129856700463) (lf 62129856700463)) (lf 3359063)) (node (node (lf 1071953480082833550) (lf 9298122895628379537484) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 64327135158293) (lf 135249460641806) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 9076897073632771997770) (lf 140204310421719) (lf 140204310421719)) (lf 3473791))) (node (node (node (lf 1663131) (lf 6641539521041959993372) (lf 1663131) (lf 1663131)) (node (lf 137451705688218) (lf 17248206870) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224371956933029675210) (lf 135249997512726) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3187075)) (node (node (lf 117659959279767) (lf 9371765731446508404766) (lf 117659959279767) (lf 117659959279767)) (node (lf 1459212463857246274) (lf 17247862852) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 194620672196642) (lf 1126027458379579428) (lf 194620672196642) (lf 194620672196642)) (lf 3391789)) (node (node (lf 30239724216359) (lf 8855355985369596788782) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556239) (lf 134149546344456) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279995991999184944) (lf 135254024044626) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3260771)) (node (node (lf 16174686381) (lf 9298239993616737894484) (lf 16174686381) (lf 16174686381)) (node (lf 65426781003847) (lf 10334978068) (lf 65426781003847) (lf 65426781003847)) (lf 113643749955257345633878072) (lf 1144001175226966046))) (node (node (node (lf 918828892453732493) (lf 7527046286976412385308) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228341807) (lf 1056804) (lf 4228341807) (lf 4228341807)) (node (lf 14832853205) (lf 10335322138) (lf 14832853205) (lf 14832853205)) (lf 3383707)) (node (node (lf 1270064574955225115) (lf 8043744273325080887326) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 57729259986953) (lf 1157555959674814538) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474212521) (lf 91266713272358) (lf 128108474212521) (lf 128108474212521)) (lf 3506497)) (node (node (lf 57727112224777) (lf 9371864823832450269238) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 7748326142271943819276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867061) (lf 108856349327410) (lf 68727597867061) (lf 68727597867061)) (lf 3506545)) (node (node (lf 134153036562613) (lf 141296371138568) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061571222) (lf 15570108436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204578857147) (lf 1144014369366499382))) (node (node (node (lf 44533509398537) (lf 7822257242551085383708) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114325167) (lf 1318980) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 909818389160312868) (lf 8523603999) (lf 8523603999)) (lf 3293461)) (node (node (lf 34636696870927) (lf 8855220876281263800364) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663051) (lf 135250735710316) (lf 1663051) (lf 1663051)) (node (lf 13355992209000642732106) (lf 15972810802) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3539273)) (node (node (lf 11812577420) (lf 8043735281518988918842) (lf 11812577420) (lf 11812577420)) (node (lf 16174948553) (lf 9529622542) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513108) (lf 130849266565188) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3539321)) (node (node (lf 135802102669463) (lf 141296773791758) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 909835981346619412) (lf 14564384969) (lf 14564384969)) (lf 114852675792886373586534460) (lf 1144027563506122819)))) (node (node (node (node (lf 110512261177481) (lf 6862891440528599253016) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622837) (lf 2105364) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357961242) (lf 693636810550755350) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445881521099197104318)) (node (node (lf 47832447000599) (lf 8043537107742221467678) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450145) (lf 17248977012) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 115454224400420) (lf 2105567) (lf 2105567)) (lf 3195173)) (node (node (lf 1319065) (lf 9150539918246993887276) (lf 1319065) (lf 1319065)) (node (lf 100344827939109294114947084) (lf 7453160220494521352200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735759) (lf 137452242026566) (lf 140203907735759) (lf 140203907735759)) (lf 3539291)) (node (node (lf 3288719405) (lf 9298239989218691383372) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 1071934784022282254) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661371822294) (lf 1108016358136594540) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 783705504496336912))) (node (node (node (lf 42333143965709) (lf 7526983236581629083676) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107771) (lf 141297311383574) (lf 8389107771) (lf 8389107771)) (node (lf 9224362949183415074970) (lf 1107967979624628246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3252619)) (node (node (lf 84628054252200188107210772) (lf 7822257243650597011486) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12027664488512367419458) (lf 137449758998596) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16376463589) (lf 11140628518) (lf 16376463589) (lf 16376463589)) (lf 3162419)) (node (node (lf 1324087980348203042) (lf 8043618184630142189620) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 100949364644900102929432590) (lf 1107960283043233800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192074449) (lf 135255500439656) (lf 132507192074449) (lf 132507192074449)) (lf 3211625)) (node (node (lf 32439284441139) (lf 9372081014206750490710) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 108856349065236) (lf 65426780905495) (lf 65426780905495)) (lf 9445854497302006923448) (lf 963864884028997667))) (node (node (node (lf 43433863553039) (lf 6715398554930970476572) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228309023) (lf 141302814277668) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 127553684439066) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 51129237069845) (lf 9371927861033094037534) (lf 51129237069845) (lf 51129237069845)) (node (lf 99135754527527676485877768) (lf 1157552661676752978) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835670185) (lf 9002920926362240368678) (lf 136904835670185) (lf 136904835670185)) (lf 3195205)) (node (node (lf 128104447402121) (lf 9372026953419035902006) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965263) (lf 9395798028) (lf 7583965263) (lf 7583965263)) (node (lf 1675407238955171892) (lf 137447141310514) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3309941)) (node (node (lf 134153036562613) (lf 1125988426656464904) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777753) (lf 16509747220) (lf 1777753) (lf 1777753)) (lf 1135045111048782010) (lf 963872580610580538))) (node (node (node (lf 82209907429036952849055752) (lf 9150422815860589019164) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 516145) (lf 13288874054) (lf 516145) (lf 516145)) (node (lf 14967038159) (lf 557092) (lf 14967038159) (lf 14967038159)) (lf 3277079)) (node (node (lf 52231030431767) (lf 9297969755648862617644) (lf 52231030431767) (lf 52231030431767)) (node (lf 12175256455500821782594) (lf 1126030759531855982) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 59930564993069) (lf 13288128580) (lf 59930564993069) (lf 59930564993069)) (lf 3342667)) (node (node (lf 1433647) (lf 9150566947541339553850) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 84671925010446) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298262528114529304756) (lf 1108016358136594500) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3277179)) (node (node (lf 1107989974287311014) (lf 17248141326) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885013) (lf 1071967769371164692) (lf 16711885013) (lf 16711885013)) (lf 1153060609204125884) (lf 1144046255204073539)))) (node (node (node (node (lf 109962438246537) (lf 8043492068447412797464) (lf 109962438246537) (lf 109962438246537)) (node (lf 1531963) (lf 141302814277652) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 91269531746326) (lf 121510733439131) (lf 121510733439131)) (lf 1056893)) (node (node (lf 1252047979033067543) (lf 9371720695450234617886) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 565315) (lf 17249026170) (lf 565315) (lf 565315)) (node (lf 2105565) (lf 945864778902454308) (lf 2105565) (lf 2105565)) (lf 3162407)) (node (node (lf 417827) (lf 9372026947921477763116) (lf 417827) (lf 417827)) (node (lf 120960239378634) (lf 9127215112) (lf 120960239378634) (lf 120960239378634)) (node (lf 139654084813006) (lf 130855440597066) (lf 139654084813006) (lf 139654084813006)) (lf 3440993)) (node (node (lf 7583703085) (lf 8855392031758801862734) (lf 7583703085) (lf 7583703085)) (node (lf 1098999269854716114) (lf 1071934784022609934) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1144050111280234678) (lf 711654507528044572))) (node (node (node (lf 1207006484530069517) (lf 8043492070646436053020) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8389107757) (lf 10335035418) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 9076707893861119770646) (lf 8389369947) (lf 8389369947)) (lf 3318163)) (node (node (lf 972878685320454294) (lf 9150422816960100646942) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 118211393167559) (lf 108862456561734) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 127554489745446) (lf 62129453998121) (lf 62129453998121)) (lf 3326259)) (node (node (lf 12215189671) (lf 9298086853637220974644) (lf 12215189671) (lf 12215189671)) (node (lf 122609439695047) (lf 9002920909869565952008) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 16509747308) (lf 16577896691) (lf 16577896691)) (lf 3178861)) (node (node (lf 1482805) (lf 9372063014101892137072) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 134148203511828) (lf 119311441649815) (lf 119311441649815)) (lf 69827377979483) (lf 837765192699297838))) (node (node (node (lf 11745239183) (lf 9371729701549977747484) (lf 11745239183) (lf 11745239183)) (node (lf 8523341855) (lf 141303753916452) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 135250265948186) (lf 6376087639) (lf 6376087639)) (lf 3244303)) (node (node (lf 990879889489084556) (lf 8043618178033072422952) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128107668906183) (lf 141302814310504) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020815994978472) (lf 9224443984833743274022) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342661)) (node (node (lf 1417261) (lf 9150485882748046737466) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 127552744914956) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028053) (lf 1126010965704917042) (lf 139104933028053) (lf 139104933028053)) (lf 3277175)) (node (node (lf 30239992635415) (lf 17248124940) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 127550328553492) (lf 5973401625) (lf 5973401625)) (lf 68727732084797) (lf 1135009369000722467))) (node (node (node (lf 7674638256168252850312) (lf 8043699236229295472668) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564861) (lf 13557309514) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 15570108452) (lf 17114587295) (lf 17114587295)) (lf 3490073)) (node (node (lf 122606218043535) (lf 8855274919476792344620) (lf 122606218043535) (lf 122606218043535)) (node (lf 120410416455883) (lf 1126035157578367094) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 884804) (lf 68726792233005) (lf 68726792233005)) (lf 3162451)) (node (node (lf 97318524477583) (lf 9372026955618059157562) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410953392339) (lf 9530015758) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 8781695123058330501190) (lf 66528440148023) (lf 66528440148023)) (lf 3416479)) (node (node (lf 3825655833) (lf 88520216379406) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 1098993765584617492) (lf 16711884953) (lf 16711884953)) (lf 69827243663423) (lf 9371648630159615164432))))) (node (node (node (node (node (lf 40133852274697) (lf 8043492064049366286352) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825541145) (lf 1107974028549603342) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905947) (lf 134148204101652) (lf 52232909905947) (lf 52232909905947)) (lf 115457138711704186634616894)) (node (node (lf 1243022086335823893) (lf 8855419025868775440412) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1548473) (lf 17248698450) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 16778215460) (lf 729169) (lf 729169)) (lf 3375389)) (node (node (lf 1318945) (lf 8855355984270085161004) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 9126969352) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 111063962566726) (lf 69826572574827) (lf 69826572574827)) (lf 3342675)) (node (node (lf 131403384938639) (lf 8855365009061525962828) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 9530343438) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 8781695125257353756746) (lf 140204444672215) (lf 140204444672215)) (lf 3383707))) (node (node (node (lf 1663117) (lf 6198817663272125448220) (lf 1663117) (lf 1663117)) (node (lf 137451705696443) (lf 141297310793750) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003407855819) (lf 10067214358) (lf 138003407855819) (lf 138003407855819)) (lf 2105593)) (node (node (lf 117658348617879) (lf 8043591150937750011934) (lf 117658348617879) (lf 117658348617879)) (node (lf 11953868503918762827842) (lf 111061479538756) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 2105553) (lf 1107996566926999588) (lf 2105553) (lf 2105553)) (lf 3326247)) (node (node (lf 1315079681179164706) (lf 8855274920576303972398) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 61028197556295) (lf 127552476479496) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 14093746258) (lf 1974385) (lf 1974385)) (lf 3162467)) (node (node (lf 11879702697) (lf 9298239990318203011150) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 909809593067159572) (lf 1761367) (lf 1761367)) (lf 66528306077753) (lf 927828389891956766))) (node (node (node (lf 112710479126669) (lf 6862945485923151052828) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091053) (lf 1157562553523453978) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 10335059994) (lf 8389369933) (lf 8389369933)) (lf 3482023)) (node (node (lf 50031738724379) (lf 9298077834343338311710) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646665) (lf 1157552661139882058) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 137450094542886) (lf 132506789388489) (lf 132506789388489)) (lf 3408193)) (node (node (lf 57727112241189) (lf 9297996782744185028662) (lf 57727112241189) (lf 57727112241189)) (node (lf 122609439662223) (lf 78074720927756) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846315731) (lf 135256305746036) (lf 16846315731) (lf 16846315731)) (lf 3441009)) (node (node (lf 64324987412501) (lf 1319041) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 13288128532) (lf 135804116066455) (lf 135804116066455)) (lf 13946297033705294348346) (lf 1144009971319988270))) (node (node (node (lf 113811198828687) (lf 9371765730346996776988) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292319) (lf 1318962) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1098962979258925082) (lf 6376054815) (lf 6376054815)) (lf 3522833)) (node (node (lf 17044242358287) (lf 9372080988917983051816) (lf 17044242358287) (lf 17044242358287)) (node (lf 972891882211819656) (lf 130850541650028) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8255299691) (lf 14093533234) (lf 8255299691) (lf 8255299691)) (lf 3424585)) (node (node (lf 11068532865974057410572) (lf 8855364999165921312826) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948559) (lf 137448349712396) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461493) (lf 1098989367538040900) (lf 139104664461493) (lf 139104664461493)) (lf 3449251)) (node (node (lf 93696104730989123407757334) (lf 1157555955514064908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 7248314388) (lf 5973286937) (lf 5973286937)) (lf 114852675792889672658419772) (lf 1135019264605519907)))) (node (node (node (node (lf 1188989886728962057) (lf 8043618164838932889616) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416639129) (lf 17247272980) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 1126034055449444372) (lf 50033349713947) (lf 50033349713947)) (lf 140204578824383)) (node (node (lf 1237015) (lf 9372026939125384740892) (lf 1237015) (lf 1237015)) (node (lf 1515697) (lf 2105452) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 137447141163044) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 270353) (lf 8855364991469339918380) (lf 270353) (lf 270353)) (node (lf 59928820162629) (lf 1071931485487005704) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438094895) (lf 130855172161606) (lf 69826438094895) (lf 69826438094895)) (lf 3424599)) (node (node (lf 1071961176731410574) (lf 8855419052257054507084) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 48933972254741) (lf 137448483930126) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421687) (lf 9224471026222716846154) (lf 140204310421687) (lf 140204310421687)) (lf 3506559))) (node (node (node (lf 111061010333836) (lf 6715326497336932417564) (lf 111061010333836) (lf 111061010333836)) (node (lf 4094124085) (lf 1044923634303172630) (lf 4094124085) (lf 4094124085)) (node (lf 8191345281055680184474) (lf 137449020801046) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195139)) (node (node (lf 1253401) (lf 7379535385880762466334) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 141303216980036) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1126030756914511908) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 10846928735012546469922) (lf 9298077843139431333934) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 61028197523471) (lf 135249057988616) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991998988336) (lf 137453047332946) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3309923)) (node (node (lf 11879653521) (lf 9372081013107238862932) (lf 11879653521) (lf 11879653521)) (node (lf 47834326425623) (lf 945840589646282772) (lf 47834326425623) (lf 47834326425623)) (lf 136905775554793) (lf 837761894164414504))) (node (node (node (lf 1171471) (lf 8043555121041219354652) (lf 1171471) (lf 1171471)) (node (lf 4228341791) (lf 2105380) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 108861986488346) (lf 14832853197) (lf 14832853197)) (lf 3178761)) (node (node (lf 1270064576834289691) (lf 8855419026968287068190) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 57729259970569) (lf 1157559258209747018) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 1125991174495420454) (lf 136905372803273) (lf 136905372803273)) (lf 3522881)) (node (node (lf 89464347826477860678582280) (lf 9371873831031705026614) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8781650092566125297806) (lf 9395535884) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 127550328700978) (lf 66528305913909) (lf 66528305913909)) (lf 3539313)) (node (node (lf 134153036562613) (lf 9127075848) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076770979996205891734) (lf 884756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1144052860663513306) (lf 900822184887869498))) (node (node (node (lf 82209907356971112272592904) (lf 7896044218846057807900) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 17114325151) (lf 1056836) (lf 17114325151) (lf 17114325151)) (node (lf 14967070935) (lf 1071947978161569828) (lf 14967070935) (lf 14967070935)) (lf 3326229)) (node (node (lf 52228882915343) (lf 9371729710346070769708) (lf 52228882915343) (lf 52228882915343)) (node (lf 58829174317131) (lf 141303753916524) (lf 58829174317131) (lf 58829174317131)) (node (lf 68727060930667) (lf 16375513138) (lf 68727060930667) (lf 68727060930667)) (lf 3162443)) (node (node (lf 103365905588364) (lf 8043744288718243676218) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027399313) (lf 1098956382188765198) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618513076) (lf 134148204101700) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3187075)) (node (node (lf 105015642742935) (lf 141296773922830) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 108858899480596) (lf 16711885015) (lf 16711885015)) (lf 139105067245757) (lf 1080981565829988387)))) (node (node (node (node (lf 110512261243017) (lf 7526974227183351070744) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524441) (lf 10804936724) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 10066624534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445881518900173848766)) (node (node (lf 47832447049751) (lf 6862963501421172195358) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105521) (lf 17248993398) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 7248314404) (lf 1826977) (lf 1826977)) (lf 3260709)) (node (node (lf 1319057) (lf 9298113870836938735660) (lf 1319057) (lf 1319057)) (node (lf 100344827939109294114897932) (lf 675614718144200712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735727) (lf 115462277578826) (lf 140203907735727) (lf 140203907735727)) (lf 3318163)) (node (node (lf 3288719401) (lf 9372026965513663807564) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632852) (lf 1098956382189158414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822262) (lf 1108019656671527020) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 837748700024881168))) (node (node (node (lf 42334217707533) (lf 7600770212876601507868) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074909) (lf 1071945232067444758) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956382669815962) (lf 1125982378402545686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260675)) (node (node (lf 84628054252200188107210760) (lf 7896044219945569435678) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1468216364308684866) (lf 141304022384708) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1908841) (lf 108862791794726) (lf 1908841) (lf 1908841)) (lf 3195187)) (node (node (lf 100617059377319) (lf 9371864822732938641460) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 7453376393276635529224) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731607728) (lf 137454523727976) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3309929)) (node (node (lf 1378131176279400482) (lf 9150666044325327929434) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 103367511432038939215151126) (lf 111055640756244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445854496202495295672) (lf 1080958476085649452))) (node (node (node (lf 43433863667727) (lf 6862972507520915324956) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523341879) (lf 10805411876) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 10335649818) (lf 16980353237) (lf 16980353237)) (lf 3326221)) (node (node (lf 51129237069837) (lf 9372026940224896368670) (lf 51129237069837) (lf 51129237069837)) (node (lf 99135754527527676485861384) (lf 141301337915474) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117024664621449416) (lf 9224281855247157641254) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227973)) (node (node (lf 1044936280432255142) (lf 9372062982216054931510) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436465169) (lf 108861046964236) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 1071967769371164722) (lf 139104664576213) (lf 139104664576213)) (lf 3162487)) (node (node (lf 1499191) (lf 1157503178955145228) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 16778215444) (lf 5973401685) (lf 5973401685)) (lf 1144052310303523002) (lf 981886979388497978))) (node (node (node (lf 79724190736521) (lf 9297996768450533867548) (lf 79724190736521) (lf 79724190736521)) (node (lf 1056831) (lf 13288611910) (lf 1056831) (lf 1056831)) (node (lf 17114587351) (lf 13288128548) (lf 17114587351) (lf 17114587351)) (lf 3293463)) (node (node (lf 86441664369572614550798358) (lf 9371765739143089799212) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12175328513094859710530) (lf 1157562559160598638) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 68727060930637) (lf 13556596804) (lf 68727060930637) (lf 68727060930637)) (lf 3391821)) (node (node (lf 61026049777679) (lf 9298140900131284402234) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522263958689046594) (lf 9529753614) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9298276040562678857908) (lf 1108019656671526980) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3309947)) (node (node (lf 1107989974287310998) (lf 88520216051726) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564368537) (lf 1098989367538040852) (lf 14564368537) (lf 14564368537)) (lf 2089087) (lf 5829873768000938803216)))) (node (node (node (node (lf 109962438312073) (lf 9371765728147973521432) (lf 109962438312073) (lf 109962438312073)) (node (lf 67624059232283) (lf 10805411860) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139083) (lf 10066739222) (lf 138003542139083) (lf 138003542139083)) (lf 1056889)) (node (node (lf 1252047979033116695) (lf 6862972508620426952734) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 581699) (lf 17247862834) (lf 581699) (lf 581699)) (node (lf 1810593) (lf 1071965570347876388) (lf 1810593) (lf 1810593)) (lf 3211559)) (node (node (lf 29140078370853) (lf 9298276000423524368428) (lf 29140078370853) (lf 29140078370853)) (node (lf 990906280989769868) (lf 9127362568) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654084812974) (lf 134153975529546) (lf 139654084812974) (lf 139654084812974)) (lf 3473761)) (node (node (lf 3288670225) (lf 9150539936938691559502) (lf 3288670225) (lf 3288670225)) (node (lf 120960776315090) (lf 1098956382189486094) (lf 120960776315090) (lf 120960776315090)) (lf 2039929) (lf 774704902311346204))) (node (node (node (lf 1207006484530167821) (lf 8855148809891132719132) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8389107741) (lf 10805788698) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 9224281846451064619030) (lf 6241869853) (lf 6241869853)) (lf 3326211)) (node (node (lf 972878685320454280) (lf 9297996769550045495326) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 117661570236615) (lf 141300532609094) (lf 117661570236615) (lf 117661570236615)) (node (lf 66527500509225) (lf 11140956198) (lf 66527500509225) (lf 66527500509225)) (lf 3359031)) (node (node (lf 12215238823) (lf 9298239976024551850036) (lf 12215238823) (lf 12215238823)) (node (lf 131405532717255) (lf 9076707886164538376200) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 16778215532) (lf 16846332147) (lf 16846332147)) (lf 3244397)) (node (node (lf 31339638579237) (lf 9372081028500401651824) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976631495) (lf 11140382740) (lf 122609976631495) (lf 122609976631495)) (lf 69827377979451) (lf 918829986596020270))) (node (node (node (lf 13892722831) (lf 6862999529118679597084) (lf 13892722831) (lf 13892722831)) (node (lf 12819325111) (lf 137449758998564) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 137449289236506) (lf 6376087631) (lf 6376087631)) (lf 3408145)) (node (node (lf 990895282853224602) (lf 8855355982071061905448) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 119310502125705) (lf 1157559260223012968) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621220008) (lf 9076897053841562697766) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3162439)) (node (node (lf 33538124849165) (lf 8043699252721969889338) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965257) (lf 9396125708) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028021) (lf 130849266565170) (lf 139104933028021) (lf 139104933028021)) (lf 3309943)) (node (node (lf 65424633258023) (lf 88520081833996) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 7248166932) (lf 5973385289) (lf 5973385289)) (lf 68727732019293) (lf 1135009369000796218))) (node (node (node (lf 7674638256168252833928) (lf 8043708243428550230044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564857) (lf 13557047370) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 884772) (lf 778329) (lf 778329)) (lf 3522841)) (node (node (lf 8191075032088930599054) (lf 9297996777246626889772) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893214411) (lf 1157562559697469558) (lf 13893214411) (lf 13893214411)) (node (lf 13429788193594314407980) (lf 15972810820) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195219)) (node (node (lf 131403519221927) (lf 9298276008120105762874) (lf 131403519221927) (lf 131403519221927)) (node (lf 119861130461395) (lf 108861181181966) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684415537923154006) (lf 9003056051943247773766) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3473789)) (node (node (lf 8120639543) (lf 141296774512654) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 127550597431316) (lf 1794139) (lf 1794139)) (lf 69826975227999) (lf 6346391609265000529936))))))
set_option maxRecDepth 524288 in
private def p22453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa641498a21017e0e7c40f80b1146a0f0c05441b781ea000c3148627094e128c24e8315036e0bac26c84b3074906de311862912aa0c5446d80f5000618944ac84a305320a4c0db84f91cb223da0dbc6250c462564313895712a2152c3148955062a236c25d830715ba2bac25981b6862b03d400184a709460c5425b82ea862b0c547288aeb060e2b74266832b036f0b1c31187cb0f9a189c3128577037a2a7c0db86b50c5a1b4c1548aac86570c5456e84cd1ca22bac251849d1ca60e7a18ac0f50006188c31489550c4a256425384a3093a13e43a388f70c82203419182eb0062012c25b8867047a254418a852d02cd0c5607a80030c46189c4ab84a305320a4c1f48e5682cf18943118959047e112c314895506c6068c087862712ae186414c8166847b18943118959047e112c314895506c6068c087862712ae186414c854b07c2059e2d687630eca190c32286890cc21c7406c8071091a0304077804f1c8222b207ac4a709460d5425b82eb0c4618a44aa862712ae0d5425d88db096e18944ac86191cb6397c00b8015103e203408683e906c603d44a6844709ee059c01880750cbe198433186650c86191432386490dee19ec38f874d062a02dc246852f0656253c6cc89530b360ecc57741678c4618a44aa862512b213dc4f2803502cd03d6311862912aa189c4ab83550976236c00a880d002e207c72f8e5b094e127407a832282cf392443340f58c4618a44aa83630c4e255c1f4810d0c4a256401880750cbe198433186430c8a191c34486ad0cf61b2c38f80b701ea219c02588f709f208f40b340f5811e189431189590c32125414c8285089608fc24680d904f603d4060810111590d56311862912aa18944ac84a7093a0d5427b894d157f0c744e8c02706451d1e311862712ae128c14c82930416397c72b43558c46189c4ab862912aa18944ac861913a22b741708e5b06aa1d1c32287651cbe2afc4a8854b07c216b255fc6230c4e255c4e88e5f15ba0b845568abf058e1f341c38e5d07b60ae41558e619b921b7a72fc2090416236c00b881e9cbb274456e82e10c4618a44aa8e5b06aa1d1c32287650c4e255c30c84a3093a16b4296c54907490d56311862912aa1864253849d092a14cc296835b06aa0d8c282894d129e2034191807706a1396e0d081a311b60054406477b8efa1dea728c6250c46189c4ab8e5112b13966320880d000a395e05f881e8c83129c14c8297009201fa1cbc3970e121d8a090ca55155619040904e558d321b6e38b86da8d37075449946418d3619041564e538a8212c233fc64b0cfd39462a4854b1be22542550c6230c4e255c312895905260a340ea89330a9a296c51281c31541393e1548e4d895a1b4c725c76f0e4d392624e8299051a038a723c2a105ed1c0e1bd863780021c0c3a286368c9f1dbc3274e4587860b12721c1c902512146721823504622142721c84b047a21da71ac4950c4638d2720c285092a040a71fc11301bd38f624686070f0a1c6271dc53f096127860d2816e8a7718a41b6853a93bf277c4f0829a9c7318a429d46c78d8e09ea71bc37f0702151c2194e2f9c5e09ea71ac51f06a138ce32587249c6319143b247098efa1c22390c6490e421232717c6c50f0b1e1c3c246738ee219ca380c0cf0e021a0e3ad86829c5b12641754e2b89aa16da52fca5f14c20a6a714c5430961073612181cc9c4f29a4533829a9c4b13945e74a159426285414d4e238de21c023bbc7170eed1a863508e218eb6197270fc60d0b39182e30d860a9c3b1874225827b01b61b1c70dc77d0d113866310853104f61d243a586ca9c2f1d6c3b9470d8f0e1c3237dc7870df518f638285550c7a1d5239ec76f0e791ca639484ac8d471a8c33ac7450ce91b8e38b86e29c2318cc34146418c821b72353c6410d4d36de1518e108d03039c067805b0d02196e3b8865a8c630f0c0564135823618c409a46b9823636da31cc6b90c72385631b80009c2718a4311851c9c230aec1bd86e18dc21dc437f46f18eb61bc2707c2ad1c1b1b4c316862b8c5600026f5c11b1bd5382e27084ac9c13190434d437985460de2703cdc90df93816149828d039d36f60008dbd025119a63b786689bef046c6fb4e038e2e1c12396c72d0959380625683790e5b1cb46ffc7450e051a7e256869f0ee21ca26fec2250ba137ee151837b037637e638287170d7537de0bb81349bab37542e84df5828e04ca6f9c11b03be376e2568ddb037518c634f86310d6e06ea6f8c4a3093a0e926f7c0d3011937b66d286b69bd7077c0dd4de98e5a12b26f3c6b51bcb1dbc3494de39bc2376c2564de1838a06e2329c76f0ca5377e15084e50c6937766d486f09bb71cb46ecc7450d7118ce3ad86329baf373417d4dd5851a0a141124dd38e2e1bca6e8c2a106120be231ac2f90de218d46e7c633000137366d786f09b971bbc6e4c76f0da5371e3138623078216526e2c2a10959370e09a8db59b6a1a7a6e0c4ad0e5e18ee31e863b000136fe0008dbd8d261dbc3154dbb81a600fa6dcc2bb1b6f1b846dac6310c5f18bc0004db38e5236c63b886e09b4f369c53c4daf8c6a36b639584ac9b570f0c1c24da98eb61caa6d3c327150136963b8869e9b4713845474da1823604d26cfc11d036d36761af81a1097a14c26cdc2970526055e09b81569b33129c25182bd05c9) (ReplayFast.packedGroup 6 0x44408452d8c4a188c25384950a0a0cbc1a889aa8767037c3128623094612741ca85228727188c31280f3104a189c4e0898507ca012c1af80df0c521864149828d09be055400881d51022250c0d182050322141429887490e9604141d94191894e125414b8285032103ce079808f0c4a188c31389c1130a0f940018619021a082c05b867d0e461dac2d6810581be189431186271382128c24e8293051a07541d289430a9e26ba079c6230c4a236c4128985000603cc312862301be128c24e8293051a07544a18393144a021429140f38c46189446d8825092a0a1414c810511b2261400180df14b6289c07989ee872718943118495050a0a6408288d9039228344f680f381e6042431286230c4e27041f2804b09720d7c06f86190946127424a820b012626d41e885790b561d943b587670e461c7433e848d01720e4c291c3a5135d06461a881910c4a188c4d5804b126214343128623135618a4498852300aa28020e5c7230cc906de0d1836300e1057655d8a31075e2b5206fc6250c46037c0e5894281bf037c0de857081bf189431180df02ce248206fc0e30532127414680df01c612cc253849d02ba009c18e415d82ba189431186271382012c4cd852d009a13ec56e84b90976261400a88e681c718943118299093a0a340db880901c624844cd868d00722242429c53d108b12cc25848238786029a346c68d0c812026253849d06451a2e391868a8ffb0a7472746458a7a12c218fc31f111a21e40648844863f0c7c46080c512f1190e2a08daa81b3290454e822314d101760db87fd01b2017202fc9e506162ab202ec02b093a0a3414c80e10c46129c190864102de1914321805f00ba217402586231c262ba428688808ffb1274146829901b203842538297050a01ec0db802f02de0c0417f8e13031e2a3c24e828d0532038402586250c461ff444884f910a51ff614c8e41094e0a5c03d804b0c4a188c3fe84f9102224c44d5803300aa275a3fec04b0c46244c477889d123614340628a4482df1904322816e8c87290c4f280d314410c7e06380c311a90366253849d05320a5c1468643005201ec07180d90c8205be3118297051a27940b7831f0ffa00e4404431f806a00dc42940d9893a00b4253831e809718a4311849d05320a3402580d901c6223a346c64513c91a2602989fe81b3012c253849d064619040258297051a036434489e481b3012c3148623052e0a3401c80d88d1305bc3224643894e127414b828d005a05bc19083158c8a190206cc1691239012e31286230c5226fc31389bd00620364411810d07d2082c0e58941009623dc18a404b8c4a188c31489bf0c4e26f40e589410a9a1a3446b80d91046082c1f480310c320a4c142808f0122012c0fb85790b521d8c3218689103e23dc447481f821a112c040881e8eb304343ac467b8ece19ea18ac88f0896020440f831501691b26364827a8d1b0a64011865e8d0f18a431184a71c6a148a326c10d017201d4324c67b0ece198206cc8db011e00c4314862305320a341428023004a009c47b8e41111e235c4868937009602844d98467126618943118629137e08fc225810b0c320a3414280d90d0e1a2c32686490d1a1e0407b85e9049e16e4114897c926f18943118629137e08fc225810b0c32127424a8255126e0364343868b0c9a1924346878101ee17a423185b9086626e249bc6230c520a341428933818608944be46bf8f0e1afa486c6230c5218944df8627137a0a4c14685490a9a073c4a048f7893a0a6414680de91b70a6414984a3017922b6391867c90cf29c453c82c91515207e11f80da901b08142d647cd8c52189c0a084bb09be2b7a38ac7cb0e31198e33d87670e39191e32386628c97192c38a47cb8f0e1a323acc0b9062a036a3a3c5830e4f1adc37bc7710eb11ba61118dda8da7046408e8a508cbf009472046458c52189431186450cbe26fa356caef0d372acc1848ad08cf30f2c2ca465f89f6248203fc6250c4618a44df84a705320a5c146807f02e62044490803709f62792322c6290c4613dc27e891c8c83188c31489970c4a266c32084f902ce2432320ca9f14b2188c0e5893703862882316c2ad1caa049a2bbc64b0ccd0ace1598db3095915c63138625094612742b780f50a820e7a296c4a705320a5c026802300f9037e01280de87671da42d643559c9a0ab2195c72709590bde2568ddd05ed072e149828d03950c56344877d0cf108f63238748836f0a5c146816882cf0a5c146816a82431d2c37440f58aee12bc2b8404b954218a431380f5062a15240db83870c4618a44aa862712ae03d44a584b907ca1f2c31289590f9a129c24e8add09f213dc47b894d064600c4024804b101a219c0b38209040a04820dbc6250c462564313895712a2152c314895501ea252c25c84a7093a0a4c14681b7129a0c8c018835506562bac27c88f70092012c4068867047a081434d4355893a129c311862512b218a44aa80f5129606dc4a683230062189c4ab84b905260a3456e84f911ee0124025880d10ce08f410281cb12650cae3148627062b12cc26b41b789ee0a9455640f58c46189c4ab862912aa18944ac84a7094603d400181b7129a13dc18a89510a962bac1758aad096615b42a08ad70716288218ac0f50006128c25382e70c4618a44aa862512b206dc4a684f7093a)) (q (ReplayFast.packedGroup 6 0x2de08680b68bd318742f445ed8c3a17b22f5c61d0bd50be615082f885eb0a8417a42f385420bca17dc2a105f514be310852e8d1f1c8c34740018d86000235ec6c30d7919be361866e8caf1b0c32b46778e2e19da336c7170cd913b63a584ec8df31d2c37c46b18e961ac2387c7670e1d1b9e3b386e68e271df438947338e8a1d4a342c7450d0919ae3a2866a8e5f1d6c39f46558eb61952392c7710e6919463b886508e3f1dbc3a8471d8ede1cca276c73b09d912b639784ac891b1c94246471b8e3e123238cc71d09191b3638d848c8d971c64246427b8d9a09ea31fc6cb04f5000631f800086ef0a8c1bb437b85460dea039c10f00e51d9608e8de0837304740dc4133823604ca097c11b025d04c608d813085770a7c15d40f9821203e23a0c4e70e8106de08781b68427046472141cd8426073203ec11700f901ee08b807a81bb044c06e40e182260382080c111020114e631485388a6f18a429b40bf822a02fa2fac6250be916de31385b68c2f188c30b45b58c4e16d22d9c6270b6516c631385b081ff044407f41038222040a30ac6230c29184e31186128c23188c30845f38c4a17ca2f8c6250be1011608a80448d531d9c354475d8a4e0c9429046cf84f6123471986ce8d8b1b1413d46d184f61b44367475986920b123a4c11b1be91d0e27584e31a351d062708d3e832712b46d48742831b063414081928e630c246ef472d89d21384565451389ce144a357c7870d5d19e62cb81f30cf11bce08e8dfa8c97047431386230b2e075c32545c98b921ddc379464b895a1cbc6ed87170a5a192a344c4e70bf21a22020c6250c460102395c4e309ce2ba2215c6250c4610ac2a185ce8d1b046434647158b421602382c6250c46109c2e746ed8e8a1d72094c11902511bae3a287748d571aac54b46e98856173a349cac30d262bfa355ca87075a29e234fc5db00211a4e1d68ada837704740dd42b7853e0ada348c29f053a2a92346c129095a392c349462d823218b2242c4e70bb6382c2e38e170e550d7e27b8640862b2b4456585f906290b5e24e8495086618a43128ae9159a0d7c24282d68d1317246d787728cfb04746ed46678c52189c4c089b7097e238a332c11d0dd114c631486270c4a14c2331c3930c52188c4b3850b12d5197e14f8db88cbb1cb41bd464b8e0a0dea319c69f0265144e2fc85128ae31dc43a045578e6212b2298c9bb11ca12fc4c1452d8b8a170c00845238c4a19044b185bd12bd121e476850911d112164f3830d15d1112647c85c51209105647d85bf12310ece4f5830d15e50e4e287850d00950d7e522841315ed0c5e3958dc485cf014c02a88a285af26444c784f912090b5632086290c4a261c284890309f22622169c0e700b60004319865c8533042c0418207017106862ab81918aca12c2082c36b089e12aa07bc6210a6103ce31282150abe16ca050c23f0bd50116050820f0089038e1528359062d037e246871501f1032e1ef82a505a502f607b84150c961a4203fc10f006a112406d404980023844065404784160fa42468663016901161f880bc8023038c01180108083150c2e8401181be00440828a0480230044020804505c2037c31286230532128c24e8293051a075405f8105074a250c41280471449011602080df0c4a188c31389c10096128c24e829705260a340ea8049128612ec473815b002e01141d28825008f02144d740418082011a024c0df15be2954312862305260a340d0404780961894311898506be189c4e083e500220abc25c82d50dd61c8c3b580df0c320a4c14681d5020a20344a140418c4a188c4c28299094e0a5c001807d102201ac02040438a8a371a020c6230c4a0a6414984a3017e209406f86271382012c003804713a60ecc4e640118082004425386250c461274191807f1335010631286230082224425382970532004403e80431021011e1f483630346043c25c800700ea0b5c33386d10dd9010e311862505320a4c25180bf104a037c253849d05ce0e944c289af000e020c4e640418c4a188c021804111b1010e14c865e8083188c31284a7052e0a64008807d1022012c24a80270082010c1a68921133626ac27d86888023189431186271382012c25384a3002212dc25c82e51309011606f86250c460a4c1468a2503aa283c4a181c51431004600880f3090a188c31280451022043c00180470e46199403a80310c4a188c253849d052e0a341918173133600dc49040478c461894022881100220e4c24280f30006189c4e0804b0c321aac3a685310a0a0644095815511ce08240a740458022000c06f86250c46189c4e08299094e0a5c03d8015002600c4473882504120fa40238049135e148c49080451122121c11b8e051285148e31186251336037c02584fb15d62ab41d98a208093037c6f840478c4a188c31389c107d200c406f84a3093a01240238921112208ec2918487810611143ac44858006037c31286230c4e27040258299094e128c24e8297090e12141b1835b1022266c03d801500260124023803111ce20944908891041208ec3ac80830a450e4e00884a709460b920d0ca1d03aa07244a140f38096189431181a10346239c00a88108023000c06f86250c46189c4e0804b0c3226141af83e501e620941c98adf13f62aec50e83b305ae1bac391874d0a5a14c46ce81a311ce) (q (ReplayFast.packedGroup 6 0x1ca46f4871d0ae237fc1bd8379074e1a4c16182c5058e0c9455b85110712197657284b315f512161ff8a8f09c202f425786270c4616541d3804115b60a8c551811d0cb90d0e25786250c461ba205ec0bd151d038614f8dc0817b00b41a180e1017a1c14146828504521a1c54e8a410a5212143408a94890b0a34312849d0bb61f7c3ee8485018a38fc43b46878e0a036217ecde50251038605e80e10e0a0a34142802d04521a1c17e80d90c52189414b828d12f6258427e816b11f91a1e3828285051a00b4114804b0c52189424e80d91c7e25ec4b988730b7a031452340bd817a00b4520468189662a2a080c029020102f63828285051a030411480bd092a04041a186290d02036445d4681850a030424a81010a522a74142828d0452189406c8a8b117e12cc291c5db15290d0e070852307fe00b419280bd0e0a0d0c0278a93067e1a1c0ba80d9145a1a045204523924600b4382828d050a009c11480d9151e2a744ee8523062629c2491c2ff01c10d0e54980e1068627d247fc8b71152025440d40e18e0a0a34142802d045200b438280d901c1212e5478a931442198c025869f8966111e2948a8a81c3111c07082851c260a5c52c4663953a288434f8a94888f384c54940bd8e0a0a5c1468285017a384c016822901b200ac0c7816f952603863318922817b023c38283730c521894253849d092a0a5c146828515ba0f0c113802d0056009c17f830301b238d4081807b13c203840b78ad111f223fc42588fb112e111c23085bd018a097405e4add895e0c0c1c24ad58bca1b3a517c387145d0ace2bd82b291cf2a3c14b8293051a0a145408e270542139408e88e709591dce0f0877295a32a3c527816313b92b36253849d06392b2e5698309156d2b0e2a284b095770c245384ab3828e04c2556c1c9024d286650c81b8954b1a9c39c4635854218d2550c2b714f128865108a92953f0464517442b8c52188c14b8285031606241a1851c80830a341428041085608922bfc5a10afd1c162a3870494d3039c02d4a598056063a528ce55025129163148623067e1472521c1f7027928d634c8124946305dc0984a2f9c9a0aaa513c77b0d99289608e84ac924f10341bd4923924618a431189271255288654e85f9152d249e2848926943b2b942fc8ae08a0f141c2564a199bf20de234ac6951b4a04ca489cdb5026523be6f28124890f18a43118913090e23ba489c3930c52188c487850b1225283e6e485ed855229c22d3c2c91c9d14ce0d18363047e112c08587810e9a17ac2f6852f0a66169c2fe827a941b146c30b4279821e1c6c38c86470cf601cc13c80b8940b11342194a0182a604f24ffc1ab0a6d27ee0c6818f034e04f24fcc26b020527de1f983eb057d24de29489370a0127be4fb89f9095510a62a38429070527b6701837a902305d440849e7946228bc14d49e58bd21dec36345118a5213042bd851092a30c244a849d7870e0ffc1c149d383ae04f24e6c0d3007e19546e749c1818e00fa4dfc1df026526f60f1813293730e1c1c049b7885224c24dac1e10375258e150896293670e242aa49af83be367a0d6c1ad0a6d26ae29384c29337179421e86ce932f0eb415c499186ce0b024c2ce2f0c112606406873a92fb0e9c162482585423834412497986ee0b1c1d382c292d70e9c15d4967878639141618365058624c416e894292c7373c48c86f10eb525662a3838307020ee44a149578bae173c12085f4842308442d9495586720b6416041fb8552395409241f983f609fc0fc495385920aa24a8c2f907fe0e0c1c382ac929f151c16c82dd128624c41c183bf073612aa446c175111925360a481328eb70b1c3ad494b87fe0e9c49849438836108c25549418baa17d413e8616926f1cf4195493388ae1752498c547070924866e482a8923b0b1c16049199c1a0aa2486c15303d204f218bce470de20c5a482c3670a6d240e0a8813a91ef14fc42248ed83c2236232bc6570db91dd616282c3064a0b1c3ba48e9828a0492473c2a10c75238e347827a91b70a8418482f691b307146cf48d785920ae203bc077003923562d08552813b02c404e86751c29230631d86bb1b3d22760e38d9e8ec71d8c3bd85e891230ca432f488f85960ae242ec36710b922362fb85248eb71d6c160488187120e345d9487999320e2c5de485d836238e2412c30907160ab2408c1d7027d048e0a08122901b0e9c19282c49013103c16082c3064a0e9c17d8e230e751e1e0a0813a8efb061c09d475d82ea1d72035c38b0e9500f60358dcf0caa00f23bbcde702511dd67238dcb05511dce39485818dee16023b8c7210f1d1ac6358863e8edf0a8c000476786120ab23adc3251c8d1d4e6d882b88ea3388c17c474b86ee381c1564745861a391a39fc30905511cee207837a8e6b0ca415d47238b060dec2fb83ff0bad02f608480bc808f043402347178216387214cc3e30531032e1ac80ca81c7110407140a18c3a0282361c6271c550ab614e82ac8b5b187c2d645ab8c3e16aa06dc10b01b5181e30d86068c13186c30446038c36180a302c61b0c0901be087806e854f0a7415342ab853a0aaa154c29d055116a630f85a88bcf18742f341258232049215ac29f05690ae614f82b8824f046409341238232048a03ac10f00e901c608780708a67188429940b9821a02e205ac10d0169) (ReplayFast.packedGroup 6 0x13ac05e84a7093a0c8432086290c46010c28e83250b7a0bcc3778de5051a0a5c0b980bd094e127419086290c4e293c5688907121212ec092405f8bb62a3a02ec29705260a34142805f061a277c184805e8087128c253812100861334172828d052e05ac05e8a9300ba0094568802902c101763118625095e375414681210086133425786270c460a14114805d0b2a165c15e8d9b01b205ba02ec49d017a0a340218121099a0a4c14b815b02d6005418782c70282017471f804c80bb127424a8433050a0a34114829702d60a4c568805d05ae059c1048ab7076607ec52f42098bf21ab42244167862a2b4a090c0bd02422a020b0c4a7092a0a5c142834f031e121a090ca9302420a3414b816b151e129c05e849d063a12cc538830902ce0b0454a8309051a0a5c0b584a7017a127418e82a10086050431386250412242c4848161149d082625380bd092a0d3c0118ad082cf129c24a834b1b4e0b520b0c54d0a9618b2090ca8f02420584557412182ce14a4090416782c22aaa090c4a7017a127418e8167157604820b0ca9302ce0c2425380bd093a0c742238121852e02f431484a7092a0a144838ad100460d3c0c782d5072624b208fc40f06f1010e547804315762a3c090804309f62a4c29480bd0e5a294c563811909662aa4567829d0aae38241098a1a80872a4c0218121151e14a405e872d0c52189c31284a7093a047c5298ac70232137c18e8aa9058e1fa4727411f9526010c00881210a162a3c294852b023e144405e84af0c4e18943118619094e125415082d1061e262449788e113321f9c1a782bd00ce08242ca898d118e15ec1ed84650212097452e85ab0ec21db43c286d10c0e058424242d18c52189c26f8a93151e111c090c043023e14441578a8f017a12bc31486270c4a188c253849d1376269c4728209068615e42ca82bd09be260c29883e5158e16ac3b4812105a20c744ca42d186b20c241684343894e02f431286290086047c4d38627137600442888a8f093a0d7c259831d132a1a6c2bd89b106863664184853115550d7e3148625061e265431286270c5226ec00880bd096a1a6c26f857b057a26c2187c0bd1599010e08f8511151e2a4c05e84af0c52189c253849d063a0d0c18784b509be0d7c02580431576264c4c382bd131615ec54b40438c52189c31184a3093a165402182bd073a26944c3899d0612152c558435f858e129c05e849d063a12bc3138623052e0a3427b835f0b2a0af40b582d486bf13e427b84a7017a127418e86410e5a0f841af8afb156e192c530435f895e189431185cf07fe0bcc50786ee861f2a4c547869f061e188c31284af0b9e0ffc1a184a7017a127418e811f151e2a4c3968abb054218a43f18310861f012c25983430542129c05e849d063a047c2888a8f15261cb4314862706be287418783e1854202f439685f90b7a297434d811906210d7e02584b30542129c05e849d063a18a424a8043085a0d7c5558ae5061216f44c7435f893a02f424a8043085a12bc31186270b2a012c253831d0e5a18a41af85bd061f2adc565899311be0c3c25f82a886bf18a44d182bd0ccd0c466e682f2823f2a4c05e86290c4a129c24e831d023e190418885091329047e253849d1526047c1968a8f0946125414b8293051a0a14184830d13de008c4ef431195262a3c25380bd093a0c741af811f05420c94288872d05820b1c25380bd093a0c7431485ed061f1f8c726414b9c621c6208fca93064a144454780bd0c5218944e48a530ae2004428484690fe6239416082c71552047c56384b3159e052c4d683951435052e05e8a5315520464549872d145d047e3148625094e02f424e831d132a0c3c18886271376082439684b7029612d41f083870ad60aac49f86d7023e1cbc27f43e18a921894313862913761fcc0088619135a03d41f081bd0e4212343b585a90c021a340b086d08ae32a3c54980bd094e127418e857106bf14241af4571817a294c5548119151e2a4c39686290c4e15c456784b509be0b1c3fe84fd0c970a7408c8557065638246e481290aa20aaa2b8ca93017a294c554829d094e127418e8119064a2a3c39686290c4e12cc563857109fa237c4c984bf1c9d15c605e8aa914a61444549872d053a0464313862506561a346e481bd01ea0e1c289c91d0555144605e8a931b4e0a3414b816b017a129c24a834b151e18a4312849d0a2224444d384fb063a2622288c28d052e05ac05e84a7092a0d2c5478a93093a144c27e85108a270a3414b816b017a129c24a834b151e2a4c314849d121e13dc288c31d05a9064e0c985128a0737a4215cdd91b3d0d0e54080bd82ce140c15180bd095e18a43128623094612541a18a450a3a147c53c832508562a3c28883c90d560aec6d8857107fe173c54e84e30e521fc43da84f90fdd15c61a18a4514f2188c314851d064a02f4257851f085614443558db70a050d0e1a18a92897b12f409242fd8a9a0bf2288c6270c46128c24a86788a0702f45434343817a2a1c1a18a8f09c212bc3138623052e0a4c14682850546140c1a185b90a0a212a281c595074e192c713448589c20cac49b873d15c2140c25985db15f10d0e25786230c4a0d0c2e78a9c868702f425786250c46127424a828d050a0d0c6fe8430868712141ff8a8f09c202f41a18adb15fe2a8c151811d0656)))) (q (q (ReplayFast.packedGroup 6 0x22e4236825d022a208408b880f0c3612941488107040e07f4105820311ba25144ba89350d8625cc1b186d30b6a08542bc858b12da182c4b783d70ee11b4e25b84d501ee256c3a683e70e411b0e254829509a238e2360c49f051616e42f9811102260c7c18a85bd10e225dc11f88b908da097408b880f0c3612a414a85050a6e25cc28581a306c60c3c08a8821022e203c08888b9020e0a54141818b031e013c2df8945026e237400282070b8b01cc323863e8b7f02440fe88e301f10c5608881130b8a16fc18a45bd8222044c2de8311862222fa2e4c4e90446104c14b85f90b911ab634886e5056d1aae29c805e8d3f220443c469b8c6e0de223ec68d08f91a4e47b8612842b08542b185b68d23046c000468f83e61212346c2c306ca0b12279c4f30aa91a1e2f684110e011a0670a866b1bb2023406381b88cf31bd417d466f85520bbc15b466787160de2331c3c105891976270832a82c30a740b0465985463802325c16302491926306851c8c83045c08a801a8c730a2c14182268c670b1c0a084dc8c5b0e042b085948c531ddc0dc46278222045441146258cf61b22311c29105160a541418a148c3308fc2f44601812228aa2fec639037501861b480608bf70a7431d45ed88220dea0b8c2e1058105b60b6828902e116460d1836301ed0f4e10583e9016e192403943cf87a612441e7457180a2096407c435d86ba110438c4159841a069c09b81588ad704646df81268ab3082c2d4453b88220de229cc3f307d60b0a298c3bf058914b62ce8597077616da295c3771c0e0aaa291c53b132238e2288c3ef0b6114261d7837689ff19bc36e41ef83de04fa26cc20f027911f617582c284df09bc23e810289af11442f941a986d638b419140618352018403d434387120d0a262c5d3097f175c29f85f4895709a430944a78a3a128e29281ab1c71127616082c500cf11bc033447988f227e224aca270bd1122e3298658890f0db429c4485830e04fa227c119023a31ca224c47b0c29111e16582a8885b11ec50643e5842e02921f0c4d502b50f6e21389308767055409d406787da019a1c9c32d05f50d7e1ca82aa869b0474533434b857a0d321a1c2ad1c0e0de2190c3670a3206ac29c42fd88f203fa179c60d0b290b4628f852510ba04ea14dc1d701510a5e275841305f50a4e1508dd6851b046c0ee8912850f162c108419d89f20672142c4830912122c2df825113c908b61e285450701086610c86c2840b08142a685a8833b0674297410188ee08b2051c06908f2028c1338100845b09a42c98612829305242628aa5026508ae71c81ff8be607ae47b85f483cf0f1c16241d387fa16da0e8c5590961057621385470705054e22784550705048e0a981eb02790046008894e820b00444b340f58022256206cc0111285019e008810480bf0044255404b80220a6a021c22b04fa08b2020c1d3050e0742008c8e700221894311828d050a01041ff85d3005a0892020ca8f0022239c3828a870da6010415180430d5629e41bd8dff1bd213845498e13064a36da021c01105e614fc54a88e70e0a2a1c142828d05260a5c36982a305a22a4c6d184ad1c060de41c68a148083239c0208011951e1b4c02188e7002229143484043953a138c02186290c4e012c26b82c70e5236c447380111c260c945228aa08097239c0088e13064a291454e8a8f09c6293c53c8119053e1ca46d88867056d004654986d306420a8c54e872b0aae12b47048e03151e017c03380110096189c312852909f203641c380f5037a010c31486271516293c09184d881b3019c025801109f20a34142822706422a74311829702d60de448083ff05f9017e54a8a9d00ce017c0084067951e019c1798a210a7a148c54e406791ce019c01680d880cf2a7454985fd0bf60a3414282f31442089c190837311ce010c31486270c4a0a5c4bd850b0a1214a449489690316063c095804f0682019c45f81e70b2204dc0f9897109b205720f3c6250c4e25fc2bc8623094612542cd8947079607fc04781e701f21a3c360432186420bcc543854514410c861798a9d00220c8429e854515b2176c56b4321950e2a3c17985410cc50c5602e88d28623031443b430f925224ac2de892485fb188c29685bf12350bde36d875485e7010c25842d78d7a06e216ac2ab1caa049a168ca4511cd08a614e8dc0842711b412e8e3c82c3058415642098f0a18220fdc87d118a030c4af416f91f22134061889882cf20a444d80c7112d02ce05986ce82c304647264121823618ca05ec1dd1b3d01764bb80c31115010e05e8a810086009402e8a8f0242290454e8413149e04646ef405d95762a3a021ca8f13ba0c3414286230c52010c28e8325095e01741468293052e189471385cf023a2a3c27283ff05420c42090c6230c4a12bc6ea405d80ba0a3414b8173017a129c24e83210c4618a4021851d064a189c3128293050a04840b08af314be27ac27281631c8e242c48482fd0ddd0586146829702e62b4405e84a7093a0c84312805f1215048615086290c46010c28e832502421974275816114aa046417b4161851a0a5c0b980bd094e127419086230c52010c28e83250c4e12cc5758a5b156227a40b18e47120e24243778de51b92049415482c70f99048605e84a7093a0c840b0812115390586146829702e61894568890a8243) (q (ReplayFast.packedGroup 6 0x20f424b810705061b44362827b0eda1abc0e585ad0ab212e425d857910f6212430b83b702ae0144029885b085a21fa0abc5050222044c41e81070b7e05e4432815710b50ede08981170ff6044441e84a5095211ac23380ef10fe221403982bd00060ba20abc291052a055a13cc11300de222c24f828b043f12fc2f941ff95222a242948a8c839f127c14581fe835b125c14188530d2501be0888113107a093c08b87fb056612a42ec823500de222410583e9043e174c13c84b7039e066c0cc81a3109e216c44385170359073e1f4820b0c3a044c148810705161b443b685ad0a9215340e7886084f3176410583e9043e174c30e8113022e1fec24b810709520a541418e39110e068c1b186d10eda09e42d58e190af2141430b42798f06176403682790bce168457685430ba909e60898295095238e4443811109ee07ec254849f157d087e30e8113022e1fec088883d00da125c08384a9052a0a0c578821f0c260c7c2368279096e38e444381a30a52261213cc111022620f4236861d022e1fec0838279110e068c1b186d10d9e1db42f185ac84f30444089883d08da187408b87fb020e12a414a85370a0a18243c5878f0f2238c436885ad0332178c42d87210a320d5c43f421f8c3a044c08b87fb00da044408384a90af2087c25b85ab0ec21db43c286d1033606640d1884f10b6221c0d685170a0a181418f421f8af201b4578861d0226045c3fd810709520a5471c8ae3110e068c25d84f90da22124427876d0b5208142a481cd10c101be11a861d0bb20444089883d049e045c3fd82b300da1294148810709520a5403785d3063e2bc410f8e390b6a16dc57188870af2152429481a30c0a1e243c8877b0da217a4101844310c2158c441421f80da044c08b87fb03ca2754003800510f6135442441e5822e045432084d500310256010800513a901be2ec84a5092e0a44141806f0c2616cc29f85d480df0444089883d056604542c4858710ca02ac300406d892e04440898283022a16e4037861303ca16242c380ab00da087c1598095018622144328097145502560888115015622ac46680951455087e08881150156127c14585b90be6045c083811309520a5445c880f12ee21c4410896f128a1874225823f012e0f7423381fd04aa28cc2ed8a390b5e38e44b981a306c61b3a036c5b9092e0a0c30985790c2a127c14585f30222041c08a84030822102c10f82770622187403680c504f223fc45b83dd016f1c6438783b680db187408881150156045c083811310621fe4431886f012207f412a83dd076e28cc388870d0bc219fc36286cb00da02da10fc111022610520f2c06f093e0a2c2dc85f30222044c0f2821f082b032406385c31085087e2dc84970506184c2bc8615022e044c1eb821f082a09e406287f906c60d5c439851510d5105613b83e90416127c14585b90be60c4430e840b0806045c083811309520a540a58721096e1dac71c85a90bba1b3c18a80c50ff2068c4394315822e044440081a31175087e24f828b0b7217cc1888277092e0a0c30a85050c2615e418a821e87af044408988bd018a21d2188c11102260c4218ac117022609e406282590ff2215c1b1851710e509e608b811110020d8c1ab88bb0a2a22ca13bc1110226045440a80c51035087e13a827304ee102c2018111020e044c254829507d2052c39084b70ed61d3471c85a90bb614bc45d80c510e507962dc8497050601bc30a85050c2615e424f828b0be6045c088810709520a5408a81e51c720f5c10f88b9101e25dc410897512e6187411f820b07d2068c1b182790aee19fc36880ed01d208860db80d30169087e08b8111020e087c11082b3018623444698807062a233a1ebc117020e044c08a8871111622243fd8819110e087c11083158c3a082c1f481a306c61b4413cc76d0e9e16a42ed852e83cb16e424b828300de184c2bc8615093e0a2c2f98111022612dc13c8223043e088418a81e51112030c46841e5856615e408b81070226187c10583e90b561d843b4876d0d7e08f436883d702961054061846b08ce03ac3fd887f110a07940cc851b0b26215220ac505022e044440385910332233c28b88a287af141408b811107ae030c403859106ae233c28a88c887af141408b81130ff616441ab88870a2a21fa18ac49f051616e42f9811102260c3c44585df15190c3e061844b11a50ace0888113022a207406188188297187c10583e9029616aa13cc505022e04440838113022a22e4407897710e220844ba861d0896082c1f485ab0ed21dac11e859112e614544b2846b06ae1c82037c49f051616e42f981170222041c08984a9052a045418f861b062a16f445c880f12ee21c4410846d08961b04159819b0346067c0cc841512e6237418781ad1c721344269851912ea256c4b283e9000e0d84029871b04f2191c069806e8567044c438849f051616e42f98977089608fc08888b908da097408a8821022e203c30d810709520a541eb827b0da21e443b6860b0af21b4c4b98e39096e0acc4ba84cf12b60d841f386ce8567044c438849f051616e42f98977089616ec08888b908da04544108117101e1f5c30d834d020e15ec1f4896f0e4216b41b083570bb6256c1598965057a2af2369c1070da21d3c08a8821022e203c252829106c6164436784b707d216d44ba43d78222) (ReplayFast.packedGroup 6 0x7f451983dd146e14a44f385af0bea28e44cd831080df045c08980c50ff20d8c310846304ee041c282851b10d6014c041806f07ae110c118886310de02441ee80de80df0fa4037408382260a2c24f843d087221dc4368073834217d2037c11702261fe41b181a30c42129408384a90e421b2c246874d0df615dc07b833500e612dc25c82af00060ba4434405d822e044c02380c50ff21e8413b806d069a044413a825d01da03a412c8255063e215c4318415088621cc1eb836307a6001431d88470d4a04dc097842d14c6183423340478222044c03788b9008e25cc02e825d04b20c7c20a892480bb044c0378871022222e42548295008e25cc29b8e39039e017411f844b0a0a0454410808312ea0fa410580db022e203c036810701aa0c7c23686090f1e1e4439086d106ae06644b285191249035625482950a6e045c40781111172041c20a8515124a25940cc846b06ae1b3a05ac7630b59011e08a806f1042020c4ba83e90416036c0898871022e203c08888b9020e0a2c24f829503460d8c023805d0bea035405a823b02d623ea06ac1151042045c40781111172044c12e80ed01d2096412a831f07a624944a281ad000600140ac88dc816b03bc1b181a30d9e09ec06a80d7039622b40db80e7016903be0d180ee808f068c1f4820b047e011c077c0f101de03ac13d81cb115a0882023c23f08960d8c0d183e904161b3c24680ed01d215dc0db80d3008d020e06d806f022a20840898871022e203c08888b900da129414881070516127c1258083040e07f410188dd128a24d4361844312e60c7c1b1846d01e617d42d9821900ba15e44ad844b07ce084a079c1151042044c43881111172041c2a485630abe25b402e844507c6125206dc06f022222e40368113051612a424f82950c4218744e5897300ba07ac71c408380de09cc12580db022a20840898871022e203c08888b900da129414881070516127c14a827b0d8e072c45682330ef6256c04188dd000a0a644b680f30bea16dc02e84cf089602844b9836309f201d447d803102e5020e03782730496036c08b880f00da1b0c041836312e509ce08888b90226097412a831f08862512125c11300de21c408888b90516127c11b823f126a11a402e4083822a20840898871022e203c08888b9094a041c13d86c7115a1dec119895b043203cc4b6844507c6020c36780eb016908ce45681cb07ce0f82079c5490aba017422585e881b7045c407819f03462374361897280df01b408b8111020e044c159806f018608cc40380db08fe122424183e307ba0f9c1f488cb119a230c46880f304620c7c12582730da2067c0d188950806233a139c4a50222081c1018895114e158c10c424b894a0a4408887910f06181c2bc85b30a9215741cc4231894a125c14882830b0e07ee2da86930b6503ce0888113049609444558443063d036e088806f0186045c4038233056601b4148810702260a2c06d8895000a067c10380f3063e07ec467862106c608c412588ab0886234425d82730c9a01d40408661114e38c42d6854903a909ce088811305160a54018803302e6059a118c207033e001413d8231039609e20fdc1170222201c08384a9052a14dc28a8415119201a4451835705ce09344e185c481e70acc10381170222030c403819f000a08cc08384a9052a186c12882310da209ec0698791039601d424083630c12233c282853681b7044403780c3022e201c159806d020e044c145849f03f6036c13981fd0416080c45588d1114e1b0c467836308860c7c07985790b16233423286070f1e1c8418784698abe17d2079c1110226030c221831f022e201c1b18233094a0a4408380f30b6a084418788d30ba612dc2a48afd0bd21dfc3c0823d0e4217fc2c84443894a125c14882830b1216d4349821081b701bc061811100da044c06d824d0496094445188ab063e04dc216844308cf0a4414181f48887183454d442d852a0a0c0c5441589520a5428b853681b701bc06181fb022e0444403806d020e044c14584a9093e0a5406d81990346228c46785370806141428c85171186232418f84c506c211a42f98609061e1dc21ccc5e911a5036e03780c30222036c45382b3022e201c08381fb04661b2433d827b03960f844618403119e1a2c368870b0f061ea41a6828b093e10542fa85490ad2232c222807e81b7041c03780c303f608cc364867b0566020406d80b880ff020c03f89190731105603780c300da0444089828b052a0c3c46980a1081713e40b58166880712a414a84d31c710f860038361073b02e413cc0d300e907ee08886210c3e233c36188d081b7044403780c3051612a424f829501b6188430e88cf0456234a06dc06f0222030c3d4834d0566045c40380010dba001c4618003010208cc03684a5020e044c254849f04f61a2c03f81fb01b6232c1538ab505d6133425888f70a8e0e7206dc4a9093e111406d815780620c8a037c2b30522045c088810702260a2c24f8295107a1fec127806f111617d40ab855f0aba2184441822f040602141f189c504622124361888703461b2433d80b90006001c1f0887a846300140cf86250171055e24f828b022601bc44585f5022220f412782b309520a5444481cf1c72221c13c81570462213c1dbc28b052a05aa0abc113022e1fec1b181a307d2082c30f85490222))) (q (ReplayFast.packedGroup 6 0x187408b87f7022a204c03684a50522041c39087810bd215240378833000e01c442086c30b6600844ea860d0ba501c62a481110226129424f854b074a20e2037c5490222044c25482951c72073c42182910516020c420854d03aa20b202ec111022a044c40983e707d220cc0418840800b000c08880470192031c08984a9052a14dc71c81cf108608d430e8505022e1fdc08a881300da041c240835706c220dc41980910a32020c18f882b108209440cc820b1309000e023806d022e04440838113051612a424f829504ee0174418880101ae01bc1eb820b000612041b18357117622cc29b80910a3208ac282831f113e0c4412d8199047e2612001c04704ee01bc1eb83e90416035c088811300ba20c421f8117100201b408384a9052a000c18f84610e4212343c785770cfe01c429b85050c1209d41f080d5115e0014201889280e3011c13b806f07ae0fa4083811102260174418843f01ae000c18f84610e421d343c0878f022e20043d2806d069a0a2c24f88bb0c7601fc0388505012a182430185f304e216842f4831080ff141c2c840718222045c02e8801008e09dc089883100de0f5c1f480d7087e041c001831f08c222ec390806d0516127c10f811102260c7c18885d30a6614a457a4003808e09dc03783d707d2082c06b811102260174418843f0f4a01b41a68497020e0a2c254849f052a0a0c04087210ed61e0400185370c2e22ec2bc85a90a9217d418880a109de3702001c0d7008e09dc03783d707d20444089805d106210fc0838081091a15dc08b880101be22cc0018415113e066402a80ab00e1000e088805d01be22cc28280d7008e09dc03783d707d2044c418843f020e0204246867f0aee1b2c37d87210e9a082c08b88010f4a0d3425284a911760c5403f852f07c20354457800305d20abc19884e51b81037e06b804704ee01bc1eb83e90222044c02e8831087e041c040848d0cfe15dc1058117100212942548091062a01fc1f088af01aa036e00182ea81ab19fc2bb839c8103011c03783d70222044c02e8831087e09dc036828b093e0a5422e8409080e117c45b88b3012222ec03f808101aa02d42f98af108160c4205ac60d0169035608882bd067e22bc25c8ac4816b129424b828b093e0f242a385d500e60e0a040c3e90222044c41884970516127c14186170c2a15e42c685d5096217d42b385490aca22942ac88b501020e5a03fc4b700ba0444023827700de0f5c1f4820b022620c421f806d039e0c4411f80b50a92153403f88a4812312a414a85150a6d01be06b811100ba011c089809101aa01bc22e8461116e08c418f40d782220174089828b0952127c14a86210c36187445d831f117e38e40d685f481ab044402e81131062011c13b84a505220f8c1ee83e7116a22dc4578231063e020c18a80ab01aa16d42db82150b16157445288a9062208e4040820304ae1c5a06ac083062a044445d8091022e200414a8283096e13544498005040e01d433081cb0d521d340a780f702561414285818b113d02ae08881171002044c41884a9093e00c401a83231161020e2548295010502460888117100212a414a836306c222ec4578083899e38e2037c0470222044c02e8831087e045c4008277020e12a414a87210d9a12343c08e1b0e1215dc33f806f117638e436184cf112622bc0cf820707c101be023811102260174418843f022e200413b806d051612a424f81a300de15242fa8311014213dc458807f114a055c40f407f85220a2c0ea406f8222045c400811310621e941a6828b093e186445f85f50aba157c45a88a5040608dc1f0807e80bb0a2c24f806f043e024408b8113008e03143fc808310e60d8c0d1811100de0c7c30d805d08c609dc03681070622174c21e8af115ea14a457180ab07ae082c1f486cf0e4217943b585ac8157045c08987f903ca2754003800510d213544234091822e044c02380c50ff2020c439836303460444037831f0c360174231827700da129414881070516127c28286090f1a1e3c11e80f7096e02542f98311087a1c841f483d7012216da04ac28b093e1312048c5490f121dec3c78107022610f42f4872104720f8c42f856310d9020e088811300de0c7c30d805d022e011c06287f908c609dc03684a9052a045429b8e390a0a12dc0e786090622174c3c5878f0f2210f45788e3101060f5c36184cf012a211a041c11702261fe4083820b07d216b439085e506ae1b4443581990a32215a037c05d022e044c02380c50ff2118c03684a50522044408384a9052a01bc43985371c72105428a81cf10ae21ac034808306220664028835713fa282c30e860d11ee281c2d98a0307ae168c2d28ad480df01740898047018a09dc03684a5092e0a440888283022a01bc06a80d707ae110c11888630156024451d860d03f5035e2828117022603143fc885700a20d8c0d186210f42118c13b834d020e0fa404187210d961acc3a687cb02f603dc2b884bb0122244a06ac047018a017424b828301a901be02e8047018a125c141806f01ab185c2bc80d507ae020c023827707d2082c08b8113018a1fe41b181a30c42017423181070516127c14a86cf0e421dac2d485490bea05ac42840d5892e0a0c30b8117022603143fc836303461884231827705220444083828b093e0a5408a84430462218c055886f0122) (q (ReplayFast.packedGroup 6 0x36b419586db0e5e379417382a8866307843a3431f83e604f218dc6e106f50c6635e8778862b0004340870706f107fe1d7829f03fd0a46165838905210c46165838b05210c3e16582b685e7103c34d42f189fe0ab2175c41109ce1962174c38b178d0b9e25e850085bf1834251864885ab0e241c58bf085670e241c58bd2810b383404242998c6e1422148c2ab1cc20a1a147c2c91bca372438e812512a613ec2614287875e0ae2142c55b0ba108ce2388a04812b05c40aa813b027a0254119427b8db6380c13cc979055509de2728e4c8487090c0b54221859e053416a41cd970213945c341cb895e08820d1c1cb0346073213aca51055909ce393871484e31b9415c415185020a3c0a88a4282af0c640ab425f867a14c212cc1550279006e16d801a84af097c12b40c7895e096202ec27100ba20b406388a680bb032402e427190be24d406288a484bb0b7c161425b9c1205d43c3812684b30ee429c838083d307a41f2813c84af098409f4255891e12441d2424b8c1a173a11dc38104760e1211fc26d031d08f62708dc084670af411982bd09be0d9c28c8536847711341d2423987720b741614237824e08d62158696846706ac26f42319c121af410a422b838a0852110c60d0b2d087e20782f884331a6435d8215842a049a023c1c506ee011c37e8de51b9204a427e82ac842b05044e98d9e8427113c412420b85b60b02103c29d000108163b7855684070b741de82c283ff0004383873a83fb0cfc16241fb838a26ba0f5c44d00bd079608c822882f705ec6cf41d585c20b0a0e9c6f505f102f60e280bc83a30e8c24c83a0839f07140cfc1cb033e073615686dd0db2382439984f30251067e27a84f10252067c2aa41cb82320a746f4855702c21ccc704855509fa04a20dbc0b90aad06b6178869a834713d427881291366067e3998696833b0a74272830906a9062e20684eb0cb105ee0eb859882e70e9c0eb859f0b31059e1d781598446104437941578636017a0a7c1c50297088c2088a18826f2e3c2718b86825f1c1c29d410187120e2c5b740f7823a140a079c11d0ee503c614e891881df047438140ed8232378a06fc4e511b5036e08e800081af043c1ae40d5853a373a068c1190c7502e614f8690816b150c70f40ab8a860bca050c21b03a502561f7828681230ffc1d38384810b0b3c155408386d201ea040c437091e10d203fc1f3027d01d60d085f080e70f1c1614071826e062a037c547096101b66f786690c5501760618860808f071431e837680430c9414940078a8a0f041c240058bf2160a001c1110226034451f84a50522045c088810702260a2c24f811500da011c00180c9018e204c3fb8005107e18840d18363000e01742828021063e025412885f30c12210c3c4878d0f0a10f411a877b047a1b2c2f480f707d2152425b85b71081008602e8505000e044c02380030192045c08880c70fee001441f83630c42041c145849f00de00842c8874d00e61c82010c04700060324063806f00ba001c089811702221fdc002883f06c6188403684a50522041c145849f096e00842bc860d0be62bc4421843d046a13e4366871902ce1dec71885e90a9216dc42084bb040a209c0e6882c804312dc0898111022a204c25282910516127c2da8841041612e44198071004201ce21e8439108601cc41c402180de1414089811702221fdc1b181a30c420454409879d069a041c145849f0e321c6c33d8647047a02e403a852f1b9e195403f88430bea00840d0882d010a20e203fc19d09ee00fa038c4a50952036a02ec0070226011c00180c9022e044406387f7000a20fc1b181a30c420454409806d094a0a44145849f00ba17d4421843d046a01c418f85d304a22bc457a852915c601fc1ee83e707d220ec41988410b66132c2c284b080ff044408a81131026129408386cb0d9e1e140fe820b0c0e20bc4208579042101c608980470006032408880c7093e0a2c2fa8843046a10f400381170fee001441f83630c4201b4083829500de1b343bd840b0bd501be0898111022a204c1ee83e9107608c4420405d800e044c02380030192045c08880c70fee001441f83630346188408a881300da041c2a4805d108610f411a85e90f021c841f183dd07d220e441d88410ac608c4416831f04060a1202ec549000e044c02380030192045c08880c70fee001441f83630c420454409810700ba157c2b488411072082c1f484390e3238c42d684b703fd017624f828b0be6001c08980470006032408880c7000a20fc2628113022220b424f828b0be614fc08b87f706c604544098497020e0a0c30b8579096206842ad8839108210e40428a1f029614a45114007808e000c06481130222031c08a8813092e0a2c24f828308ba118441d831f000e185c30a85930b1a20bc25885d50bea15942b38839105a02140da8a16800f044c0238003018e0324088828b093e001c11a822f108620b42fa80218ace0742003c003008e032406381110226118418f845f106e146c415824d0a0a0454409845d107608c4420820b022e1fdc002883f06c6068c3ce806d020e386425c8833057a02d40808ac1027e0ad435c8a62800b011c00180c70192044408984a9052a14dc002846108be0c7c28a8836800b011c00180c9018e01740028111022612a414a85371c72073c4218235087a) (ReplayFast.packedGroup 6 0x354040829d02f50bce14e8d4b0632348216ec0db05aa145460842d5823a161a0bdc0db091a14541c48c0c8203071414e82dc81ab020414e83b11a2502060bd80d50a8602042d784b3023a0a74080417b8102047414e817b05e600041c484cd1a7505ee040811d053a0b5417940d58102035414e83190b3a214c0bd8530863304742dd417b8716303a080c101070e15a40de85fb02f6179206ac081081e0bb414e859d01aa177408083871a2a12cc111831882f70e9c35d817a81ab361411180d485bb04742834101823a0bca040c0810202105416e8c78881714545e442dd85ba13c42058e28846308c424642dd85ba12cc68f8389038a112c35d86b50db6379438f82ad025226cc27e8d1a85bb150c1b9829d05ba12341c383891a3e15a40de811d0a0e32e216ec6bd05ba347c225c0bd19710b7635e82dd197207746cf81bd0add105604081011a0d05ce1c481c50aa60ddc0b98d9e85d716bc0554101820238a425b829d01b612341c482eb067e192426382c085d704740a7c46b047a10f2080c4b71c52040408e8d0d07ca009c5ab40818be2020469188531a2a053c1c48d48829f047414e8637067e25f41bb4101871211a2040c0811a8a047414e87411b8102062e384b701020404225814f19450406259802b02020e246a04101892a2e22040c5c7096612dc06083730202020402182eb07121052175c22308220dcc0e8896c820312cc01582230822047414e810105d5171e2e38d450b8e3204322814f1a81125611184110929171e2f5838b0be22f5a2c5c08f023a38546ec858a863314f42b485e1037a17640dc83190b8d04061dd81008be3088c20880d48bd70bac14e8d1501b612322f4c34105890bae08e82ea840b0a7410241f19a0e129468640c98cea032404f408982160434044418383e2060c09f45e7875a0dda158c2a505620bd22f2c40f01dd052e0a58bbe81f31f2c07c45e3838e2ec22f0c53d0b5e15b22a4cdd90dd606e42a485c68bbf138c68645dd9a2a13ac68345c59952139c65145c3881e0bea0d7c1af00f916fe23b86108b7b103c38386f513020bea2d6c29d0b5916ee275802087630ec40f0811d1c2a03bc33a8dd9013e03244da457789ce15da2d6c4e9004113c61c484f1091916ae0ef8df68b5336d46fb4021895a380c39d840f0041169e66384e7198116960e18d9f0d7a14522d1cd2f09ce34a22cfcd1709d634ba2cec3890a63047429845959a46139c68e45938e8634fa281c11d0a0516461118d3e81ab047414e80d51c2a03bc04bc6831bb2025a13cc38904f1162608e8588829f0e240a7414b83860e2c0a54021874e0084162458d871219622c5c1b91b3e088c61781dd198d133627286dd0dea13322b7c5af0ad215bc22b839e846b08d41d145898462155a2c2c0e70b0a38522c3c41104460eee07383bb1c2909a613485948b0b19d404f45779bd21bb40024529878e14a22b9c53d0ad115c62718d448ad316bc2b945678b5e1652266c3090999098e13186168ac70d240c385208abf046c6e0455b89ca156a2aec4e51a45156e18487748a9317642a445598446321a2a4c1bd0ae914ee0ee8dc28a6f071c65045338d6a1c7c46a4531853a0bca268c119028e1342297c26d0a36112210fc4e50612087a294c26f0b390b9e14e831302c60b9a28bc21d037514561c5848c8a0f0774460450383ba17f227fc2cf01e113ce0e380f689e3382435e822a811702c404544cb8996346a221c4e5088513be1e080b4872f046431d839689a336d4518433b868e0cec02f44cf8d320e8a266c75b055112262448396899713a469c44c5889e000225fc345058912f627484ac8327139c0c944bb82c60c4c069803f05590f9614e83e4897313945e44095812a07521b1c29d1c1d028e3ac8349030e12143be84b906c6028a25cc7590692061c242877d0146005416044a5881e1cc204bc0cf012e06ea1ddc685019d087e10f88090dde0b1c490425d87760972251c26503111256073870106f1123638386dd04f112261c5827a890707746fb44818446345223fccbd0966330a235cd41096634ca234cd110966342a134c59904d2112216ec2dd07760b0a01ec163007910de272843681c3113c0704467881e13946e844458c6e111221bc309086d118e194835d0cf1067608c819c88c307245ec445f99d212cc677444b9b1212cc6c34315823a0c52199c6cb0df60cca222c3af0e75110e2708d1c887f359c2598d64810f042c0868086850f0b24143443d9a6212cc69d4335866a301a21ccc7d0966320a21bc40f0ea2047e1c4811e886b0a7c2d342f186260bc46f7442d871210b20cec389033910b61ca8bca8857070c5e444159a32102e2598d1e807f195c01f4409864a25aa201c355028e1a746f283a287d318342eb43e783923582036c119039201b21f2c3131c1d0a6608e829f05310f8e33486b4810706bc04143e1862603c21eec38b17990f5e189895287a707140e18bd2879337b41aa43bd8cb601621d2c6950745067e1ca81c9033d0e8e0e181268743317c2718c56873b138c3324399853e18ea1cbc1c304310d560a3835486d304fc106813a86c706bc195436197d212cc5f2435d853e00021aac1dd02650c6e1d7831b050d0d36057808a866b12cc5ff41a3871207140d1432b827604fc106815a808f0e2402342e7895a))))) (q (q (q (ReplayFast.packedGroup 6 0x66c0b280eb01d20d5c0594283822e044c2c289da84cf104c1b14035822e04440898899105200d43ff422781ce17e43d641d3864a14c2001c28b0506089c0018497093e0c64016826713b614ec00183ff14da2a6c53e830b09d6074a18cc28b0506089c533831900060ffc1818a6d153628fc14e822306c617ae01589f28bc30b1c078431d8952127c18e4303860628aa2ccc5430b31176618980f08baf071411b45d1861211122e3c2a10621170627287448b77193c20a452b871614aa2d6c3a70b0d167614f859d026116a619685a589d2170a2cec3110d4916361ff85878546161a2c5cdb107610c0e1818a668b0f15a41bd43038606189c53a829f0222045405281d71496188c0e185768b0b0edc02645178ea61ada11ac1c3046909c614f827086070c0c5424513828a15aa181c3030222045405281d7014e0e9c14f80ef06220ffc35d8517000510be2598e28860729d45368a850222045405280a7074e075c509838b0b4a0ddc37e87071b921af40dd821d000610bc1818512885f125c24f842f004a295c1c5876700d60c4c4f145778aa6367a2b7c2a306f215a626287068aaf0a742a9c3110d7509c626282708a770a741508aa683a713140e944bd861612f2291c2a1061a148c72345318a460bea0a4c5a1029114b615b84c50dc9148e378840a88670ca415b4319892e127c2198318897b0a741ca84bc889f113c48941ef889e07ba28cc44f0e6106f622781bc840b113c1024207889e081a284c44f0aed06de22781b68043113c010418b889e062a114c44f045113fe22784fe894b113c2524507889e1632278c44f0b0908f6227823c87cb113c1f2417b889e05ea231c44f08c50b9e22782e6886b113c21a44c7889e36f21aec44f06b912f62278e0e8733113c1cc4001889e00020ffc44f03fd06b622781ac895b113c6e04495889e2242235c44f0cb90a4e22782928327113c0c94469889e18d2225c44f0d1111162278962862f113c18b40df889e037a04ec44f0139105e227862e882b113c315440b889e373a201c44f1c290fc6227855687c3113c6f443c9889e36b21ddc44f09590ec6227872885a7113c16943a9889e197a024c44f00910dc622789cc86cf113c2fd4363889e0eea125c54304950c6e18380f1889e03c218cc63900050c46227863a85f3113c1b142f3889e1b7436c86db0d7a1ccc25681b90b821552178c13d034e04fa174c3f107ee0e0216fc3eb08ae017a133c025004e10ca07fc267015203fa16ec6cd0e26105a16ac4b309b5033620780cc80f70dc403d4299873609da148c2c9029507be151863a830b06140f742878d560d42142c3670a3227fa0d9c22f04021b1203dc1b300f509de2a08382843f11341f5846f00bd07c639f8cbe83970c2c17c41bf88e2017a0dec2770e7d066667f81771969046e0b181288233046c2d4403d823200f20bdc2a109790006150800081df0a8c077414b853e1ab208ec4e512a1025e0168c46810b08dc0e18bc6808f021408e814b010a025c0238c7d02f61c1c1ee850882f7382435e8215029f070c5e64097810a047404b814b850e081c37240c9804e2d4204bc047010a032465e4085853a02140a5817b043e025c1d88d3c812f05ec10f829d012e0874023811d033216b40a78d388333087c14e83191a7d06260d8852282f70a7406d840a829f150c06083730c1a175c2e88451085e124c1a282de8297021408e81f08203047429d4097881e04742f28dcf012e3852042c085023a0a7406d8515004e0a745e78b49047a0f845e882c7067e0b02042cc77008e04040158d0b16fe0ba408e829d0c5e19cc3158de51b9e388406d86dd0e0e039c0428e0f060e0de41bb82ab07fe0ea41ac8305064a0b4c02c8175033204ec09f814103ae0e8c0928127013200dc0df864c820304040de8101008e0a741d88d35190a100c5ea410182960404635414b82960404023829d031200ac0bd814f023a18bc6d28b77090632020c4ce29053a04040bdc5590a05052e63b8101808e05ec0a582910202053c08e829d198208f465f414f805612bc0c44101805612bc0238101029e062619f860d0c9214940d5818904fe0994130852d050a072a0a7c29d023a0a640a74291996e05ec14e8101053211a20bdce290297011c14e817b0522331c14e804702960a461488d370533051c146429183ba088c16a815903760e9c35b85e91b4a0d545c2417b808e34541118cb703ba06ec1e48d0a81030b8426e4047808e0a7404083b102f62cbc1888bd482f705ec14888f7008e0a7404083b1075e09640eb81591a950a46023829d01020ec416e8d4705222cba023c081075e0a6425982f105e60a44594804716310bce596831117a50bc625982dd82f6020412c81d705ba0a7408e83af0b0a320c5c5802317a60acc69d8b6307a60bc214cc0811c520a6442982dd165a0b2c6a4841106350a660bd8e2901020ebc12c81d702b20b744298d4882f705ec04080c9037b0a741d88cc481930a74064417b853a02040bd853d09660a641c38569037a38a42c540c983ba0ebc08e8e1501de0324281417b853a020408e844502f60b7468f417b82f60b761c4829882f70a7466183af005604740ee85851715035625980948103020414e83b081030354040817b05ba23dc17942dd82f6020406a829d11ee00ac16e8b8c82f7) (ReplayFast.packedGroup 6 0x3742298298823b1b7408e422584c209f4112424184c2090218ac1c705460c52007c5bb001d0cae1958369122a154448f43698a9e153448b432b91ea23cc2a588f0850313ac2564217842e13620fbc13f06d20cac14081f685af16f411182d6872f0a841cb430d828e0c3229bc4e50b8514b62728cfc861b14b41d14021804233fa08bc4e5061a045a010c2a309d20082296c0d10d31146e27283b689ab0a8427283f0899f058c2634001800216f20ccc19916f90fe620c805e869711d41a5403b848a00ec16243e3853e14b20dec2a103790a261fc8288871b0e341f142678542099a24ec2a10bc9122e14f83e080630a7c01844778a7a159a224c34905810fce1f9849c86df02245414245801629ca0d6c2a1035906de14f81b6835f16bc29e84b30ada09142b9401586de00540d7420f854614ea0f6c1ed041d0ff60b188e887d3058c5c343bd82c634e2065c3df01950ade15b81c3038a2fc215bc537176909ae15181ef1449098e0e18bca83e711dc13141e780a60154450414d856e05345d8407f838a058c3bb876480e701cc0f383c703e601fc18f80ad09aa09ac2cd851b07790f2e213830486cb0f0419e836505850c5e185831680e3069c1328070877b079c1e385990892166a0a6c145029a2f021a2ccab038e322a15bcb0d07d22c0a15ac3fd043616d2071c44107be1c6c37c80e284bf05140a38b2684a3051458f420997722ff40e28bda8367186c1288209036507b624984a10795043e164852a821b0c1410782c480930f1c2a280490459042e14f83ba810f176c2c940778592147c46b40498a7211f43468e45052a36ac0fe85e904be10640f6403b801629cc0448a83078628a41d3810d0212026c33886691422292404381c314c9002e024800b077a27c2005c00b139e042c163803b13b20a7c03b814114920c4450884cf14c9042e0858db1056e01260248a7b00762764194802313e1042e14f841680b30b2c33782b505f60e9c1ff82ab070e0dfa005ca6b053e043408782cb0015012601d802713b100ee535829f0216043c02489f1082a194c01d830b005629ea024c04914d60ef41928345070e016453d80891506042c087837d09160c12024c29f14d6016453d85cb147a022454183db1532012453243bd853e043c08483bc8b9729ac02c802d14f5122e183803b0cae0ab21a2ca6b00b229ec14f802d147a29940448a830092057454c40598216043c084830b065200ec2458058801716ec0054049821604241118048819b042c08480cc850713ac1414089811229aa19cc3450671022650880890cd60a8c201408987160222251c6490a4a06ac25145b789ca2ca22c9c0e7117d161616489968517078c14544379a1a341c6848c4f1a2210dc67a439389d20e4a1dec3bd082d039607283a7015915be1e08471870a11361c082c50d1a11c4226853900bd15a627383ba8ac315141e0823a87eb0fd4055455d8386085229dc56906ed14ce207856e87c7071c29989ae8117367c1f1808a8a630a842b442e581ce0ebc343400d801a04c2167c41f0b96017c1b6851c803f223c73084468033007c00c836f05c9052616781488a47148424f851c8293077c0a4451f874e26e4155443589ca0c2421a400d80aa00320b4c4af02d20e12106c1b1041a012a1a8c60d0a3d0a2625083ef05860d4213ec27d0512063a265c9e1034a09f40c744a988e20d3a24fc26d0c25121e20984eb05250e960ef83a48483090402540d78362134c24340cb81ae1b9c065449d88aa0dac02f449798ee34340b18b5688e70efc3218473014d110e4aa823900be0efc25f4331866226d21b2c3f906ca017a216c0fb01490fde0e181df16210fa60a38b0487cf0b2469a43398672017a1dbc2a1095903fe07f8102873f1a7c64a8cab072a2ee219dc363067634aa1c8c1c51a750e3e6708d05044631321b1c42d19f20d5e1c68bc486770acc680431d863a070c1f3431d97be07146034319988e2d2c0b18c56860711c41624113814e02b41fb811285bf03ec05342959c8a36ac1e18105040611c4119868d083a017a145cda10d46027a143c54307d108ce1c0823307090a0e2068292843f1d0c2ae85928007000c16f420f8006087a0f6c003050d07ae001833a82af000c0ab41d380061272033c00300cd00460018010820b000c08240f5800603d206cc00301b1017e001805e8097000c02541bf800213320cdc54507820e141e0854502d3000c16284710d1a0e0406381ea814315841fa80a10b6e07b40544165800611341cf83c10d1a06fc1624117881e11a208ac0a70227083c05f411189d20a4a034c26500d1041e1948e4681d70c4435d89b481d30f044db40b38542074a01cc443099500d62f082c0800700d400184a9093e274201bc2c901e100d618e8002806313841dd400394da0c0c1458295006e00c401c800301ce05a401a4003800600b451f40398bd6000a01bc9db004e000e141800306160c4c56440038166000c0148a3e806b00dc01a40039426000c05989f3147e29f4546829d098a1b7427287670426148c0788387064a0ca4163842905822ae201bc1170222044c01b88350066200a01bc1170222044c01c80370fed02ce14183b706060a7420a8653040e1bd40888107022604544e38a7d14262a3418580d307ca139442688350076205c1c783911c8e)) (q (ReplayFast.packedGroup 6 0x664077813b002a11c40b741e7805607420d8c0430fc10646150829d032233da0d3c24902ea0a740cc813b002a0b120c8c249053a33fa08ac115015902c659f80b117f1015e150829d19ee0bfc02b82c501dd05b61c780430fb1015602a8ce282af0e141bf854104a904362a2836504d1015e151829d01de00fc67f805703220a7408685f91a090436077829d054633e41e08d0280af0a7414f805719ea064414e82a3007e07f42df40718a82211202bc29d053e33d402b87bb002a00ac151829d007e009c265813b03321f1a02bc0ef010601c414e82a319f22d541df805680e30a740384083853a33f2038c16318e9015e1dc815680ab1204627405189ee1eda00ac29d054633e400a80ef07860a74610401581de0a8c14e81fd053a340c0c8829d1a0a023c0e8801500aa015c1e8848f0926014202bc08f002a01541e781b1053a0a7c25083ed07de38e426484b10a82358c6a681e1021901560d881d1054600d406b89050581005600a816e80a7123c249849100a311d40138056802b09bc07783bf077206442df81d10056005419b8027010600b402a81d100f6017c14c81910b7e023c17e81e700a617e43d687990f8e01441f4816d0f75014e04782fd053a35b46328b950bb6039c0c480030f5500560e8802b011e064401682fd00aa014c00a82c080ab0a740d38071031e063412b838f0fc21f240f081e880a7014c02a85f90fea14343f64055853a319402a8b9480a70a743e087950f8e1e8c2fc8053172909be12481d0841330ec59e80b117ed064606981d081bb0db4160405581ce1e9c3c980550f45034e07780d3054600d406e816f0a8e0efc1e08427023b255c0f9894081bb0a8c14e80dd0a8e33e206ec0ef083e03742e782a30baa06a408e40dd85460a7422b820881a7074401681910a7e0a74151829f1c7605bc213815d004e15940b680dd0baa06a45f08c6116d2125c06941a9806a06a2069c0d30f3d06460e8816f084e14fc2e7819102b9092614e829f006633d2113c147074908260ae8cf883fb0f0467c41e99aaa17e46a941e7853a319c6b98d79044e2e5a0e9c0430f790746150829d19ed06a61e081f283130a740ae8043071e1e920bfc273113905be151811d853a33e2086c29d053e13740a085d7192103be14e829f19e9031637a811c810f088c5eb4033867e00d401981fd05820b1c043831b060900ce01a80331a0a00b462684110b5a07f2043c3a70b1900f62c784aa806b00fc19f803d006901762698188807b00ac019803f00ba009c01e81fd067e00b423784310936129c693826f02da114c1808c7b0086021c5ad831302de314a01ec03f00ba0cfc013802b02e200f4693831316b500f614e803c810f058c5ad40679a4e138c697405d80ba0cfc16282c10772021c03d405d867e00d61828307006900fe01f8cf900ba0cfc03382c1010f124c019833f06da148428e82c50782127a033c067067e39140168c15006630dc015837f060a09dc1df83b905fa010c1c78c3300be30c42ed845b08b222fc43b80c512ed01ee21083f880cf0cfc210841900be0ee4162405d867e0b040fe83bf06fa0fcc182403f99f200cc19f803f060a009c2108419058207f41f683c100ae0db4291403f83fa0cfc16083bf0772055c1e0808f005600b417e803306d6019c1f9832304ee11641c78d05008600fc5c98c631ae2354407389b50f4a154a01fcb7d008634040438c4c80670cfc01382c103fa0b1c019807b01de00fc2ec8b48807f0b1c016805d071631ec5ad8c530626058c069803e80bb0e9c163802d05561b646ff805c81df01ec019833f058207f41d382c7179e14ac693407b804e0cfc0ae8455079500ce19f82c10066009c0fe83ed005a01ec16d8057083e0a64182830719f233f41518c7516aa2f14626816306e101ee19f82c1006623dc01381fd074e06a41e5830507fe03ba019c02d004e00cc086815d067601ec6808cf9178a313418a8ce080f700cc013810d02ba0cec19f81fd05820fb44aa8057083e0c1418383a7058e0a74153874b0a9a1b7202ec377071a2d6a02bc05f064611bc182403f807e0aa2020c6f70e4a16842bf84c10bee149c28e4033896a0cfc258804100660c12020c33f058207f41f68425059d00ce013816d09620cfc160836b094e1734015802d04de009c191845908b6074c183804100de07440fe8e290a220e9c0bf852100f607a402e82090a960cac1f4833b0066079c02b880484130cec3a58d0080bb34ac195831900ba08240e4834482ff009c03781fd060e0e9c0bf81e996922d540358b5a82ff0cfc160836b094e183c015802d04de01bc71481fd07da009c191848f079a116422d804109621734124817f060e074428883a706760e343a58d0118ea32d40f4816306550e3667c8d2718f6314c25d8bca83d335ac5f38d6f1ae20e346a8417f82fe07a4025454d81b6339a01ecb251a4e2e0c5ad803d18f50fa65a383e916ed03be67080ef19f11156160836b08a9043619f8955021a115622a83228a97153449c893b0a9624f22a6c5510a9a267a2a8c54f0aa226a22a6c54d134100ce42c880b006623aa2b3c3ad0e69147e27583f0895f12bc37186db0a3e0ae229ec4eb03c914ee19483e289b30eb40858e030bd90a2e073828a86eb05dc24186a114d10da607383af013d09861ba82f481bb) (q (ReplayFast.packedGroup 6 0x38a4159838902e62d4c1f28cea851302e438382890712179c17c8d3d06262d92144c2890caa07bc35d8d3b1a8e2d8c67781630626082c0ef89c103750af60a3839d17990ace21e8b6305660f9208ec027057a00ac0198363023a097e58f8cff06462df208ec11d057a00ac1b182811bfe09a401983e307da23dc1f0825f07b90fb65968b8b064635021f1c6dd04f10d8e08e82bd06c600ac019814707bb0ef41ea436386c62d7467d8d3107ba0f921b1c1d511ee0a046ff83a706e60f8c680836306ed0f8e1d382b306ed0f865938b85064634ca1dec14705fe07bc5b083bd14690f560f7869907d204921e8cbcd17a20bfc5b6439d87162d741f28d30871b071410242bd857a338c685830d178d0af6013849711ee344415e8ce286371384173428b98720bfc5b941a983be0462036c39500d904760d4811d004e23dc060828a851b071418d428b9a562d6c1b1838c823b04740d4405382ba0f6c2a3842700a506a60d4828b00560a345c14323828a0c8c518428d82ee34941918ab2802b14a400a428b884e00ac1ed83a7073a0f24003828b170a2dc45bd814705190a2e0bb82ff184a0a2c69a439d80562dfc17f8d0a835306a468480331a510cfe0ef839c83530cfc08ec8f7084e151c1ed815d07a200cc029c053000e047422b85d50352173a1e8c02702ba0e1c6868b5707ca33d219fc33f006634a40158033084e0f241ed8007074e2e246a18c29079f078c17e433f879e009c5ab833f028e192c68643cf9a1600cc69943cd828a26f21d2c147074a2eb2085c9ed02150f262a381b0878f09a4372829d1b920b24337807482fb05f448140ef81de0a4a142c1c50507034410c41eb850609cc1928e0303d60b1204ac15507660254170817109660a1426d405d8892158c02e877c87770c2c22242ef8752252c14942bd838a0af2078c2c903ca0f8c17780f0876313241a841a584fe382413e8dd9045501e60e181a4803701e400d439d838a0c521bfc5c704310dc60e2834e81030554040436b936a034435d43658b0209ba1adc4e904510d3e0f08314868b155c4da434180be0b64065433f83ce1a6217bc76705ee155219ec1c3057904c66d28db10c1a04cc09881d702ea02d42048524866f070c6cf432b84d20312191c1e70d490026004851e801f0024007430d80120c32190c0090ad50c6e00484ce862f00242b440eb801203aa18ac0090aed0bce00482f286230024227410180120402182c0090a110c06004850285ff002426842fd801213c2171c0090abd08f6004823c85a7002427942cf80120e7215ec009098d01b6004806c81b7002406d42a7801211aa146c009051903ce00480f2832700240c942a38012112a068c00901a10a860048690813b002404e429f8012105a14ec00908290a26004840a85030024201427f80120fc213ec00907c109de00483c884e700241dd426f80120ec2134c0090989099600482d284b7002433e4257801237ca124cc570a363142123c5430add06660eb819884170eb42c342058012144a0fec38b03a107ae1d38926820f0c2408341e9859606f20f3c009062103b600480ec83a70f0c0c64161861611a44eb81608197032c16141d1840a06b417c41b1878611346d540a9828a0482052c0a508f202a20d5c10b0dc6069e1d6888e8243002409041a58012162207bc00901ed063e004818e833336c46d282b90c6604ca0c8c2e30a6a137a0c7c58b111d04660048118831b150422686428197032c160408b872a022a0c4c00909ce064c12d83f082db15142b7416b870e055e1ff80dc821b0024140410988360a6207fc05f0672082a077c80d0b0d03761e1837e81af077c0ee8c3c81a70c9c18b40cb877207aa05bc47b0c2102b60e18bac8127002454f408381fe029a03dcceb0b22315a03ac0090959015e16d805e80a331ec60b8dab18ed0026150829d001233da01fc34f0952055a01ec15b04fe27ea00ac3c701590026151829d19f200ac00480d307b5002600482a3053a03bc01f801508ae00f413e8074807b00b401e4015805a005401ec03d053a0e3c0e94015802a0a140418051034a03bc151829d007e09f40b5401581de0a8c14e803f031a0b1400a813d004e0994265818f0356014467e400980ae0024077802b02ba0a8c14e803f007a009c041807b0126135c13e82470f7e1ec427d87c2812700f402b80510996035a03dc0ef00121064210807b058a0ee406e805e80f700b40ae829d071e0574004842105460a74077803f08320cdc03d83b9021a1844016802b07720f5401e80570546010c3e987bd0fa21f543f0844113f2119430d87a504720a24161810906421f6c1fd816d0af61e6c1ad8093016d002602b815d01de00b401e829d053e0e3c02187d30f7a1f440158305004e0cf4297806113f21f841bf87970312186c2368015057a1ebc3e780090195014602b8051032213e427e87e48323015c3f484fb0fe505be11181b881af1efc3e284f70f85014602b87b900a21eca01ec29d053e33d40e881910a0a0a7401e802b033100f601e81910a0a05d409d801501ae0b0a01ec1d1032214140ba829d007a142c28787eb01de0d040cc816f027600540b4806f005a05b614e816c807b079c07781d1032214140ba829d0056069c0cc816f067a04fc2a3802d007a0e3c0d841e7832214140ba829d03ce) (ReplayFast.packedGroup 6 0x128425489f6823f0a7c6d2803100a2047c61082511379047e14f8da50a8e0cac0f28165079a2ca2061cb170646310a060c00b0062151c14a8ce281630514556408d9a0e151c14a808d0182039c140867508e20e9c1e080b1013503062a38295174e30f458a842f040a072461d408d98460a7c6d289bd028a2c8a041c32d06e90146055811f0062151c005829f1b4a04940288329092a0bbc1d384e507020e1c041805b17fe06b41aa8ba280b7079c34c829f0cb60a046ec866b03860e8c04683150372030c096805a80a30a7c6d280db0a8e028404180c10382050c0288355061a2e92028c2811bb2151c61c8d7d00a202f43068e29074e18b46bf41c1853e369406d86f509060e4c14583ff000d030614f8da501820d541868baa818336046208051074e11c2050c29f1b4a077c4df84d5062a051c0e18bfe81070a0433585470182053c0e083c5045a02841c2838707a2108c0e1834d0105070669a830d17a9053e14f8da503be26fc18a8147029d06d6622832b1869066625b82811bb2077c26a88d9087a01ba092c2811bb20304092832905de13940cc81c110a6059405e8d3a83330a046ec88f707a626bc69e4125824a0a046ec819900a202f41d381d511ee34420ccc16500e904961408dd901b6151c06082950382049447b831d135e360a0b9cd8b02e62fd208bcba702e630f2055c11f0062002c08b829f03b207ec68e81990369028671483c5045a028405541d9818206d40e088f70502376461180bd1a3d07062a383c510a608b411d825505d2020a0dacbc902e6348208bc0310a8e002c0da8d07022e11c20dac3c91a0d06b61948290832b339419482ef09ca33aa0b2c4e5184d047e005803119ca151c08f4143800e0f0412e8165070104960628cf4823f33841958cea822f0e9c1e08c23079e348207cc2e1101100c60188b830512002c0188d17065233e406f8d26819b139408340318512002c0188b81053e045c06681b709d213945ce82b3173103361408685019a07bc352869901721c1c207820b173628240a3874915660c840928b9103b2076c0ca81c1036a07fc39d86c5019e0eac07c4117970202e43838117036e13a4272873b173a0e9c5c9860d023e11dc5cf41179702103c1058b8c81c70eb410583a904e2083c11e840708020d4c1ef833280630a241ae8281053e1b9437a86850062050c24a83290ace14ec20785a9019a0d8c1d5853705ea06b41528d0301c604c40a38d6a81c70d6408b8ae701c5050e0058143053e07ec68e819984ea04c20a1c5b906de34840a18ce48063002c144835d0dea00c4194853b081e0d8c29b82f5035a0a9467e41918156165c1d3819881cb075c0724031853e19441ae86e507321a942dc836f19ca346c0188d1d0286348409881410322347c0d18cf683231834095853f096633dc0068b230b5e02ac2cb84a309ba06441a5414387321d7c35d86a5075a082c203814286c7103c231433d99ee067c5e4428985120c6600583119a2e0bfe28d8d2685130a24146c00b051a146c6988ceb00ea0c34712428d9a3634646728075061a12e2144c00b05120a3413486f505fe119c29b88f719c20c946808171038a081458f42ff850237fc67e811f11ee34ea146c00b04f30a046ff829d1b9233dc47b82791a3d0a2668382690dea34342338cf4822f045c13486f50b5207bc34c8d5f1b26051c1d18c0484eb051c68c41fb85fe34620a1c1df0b5626fc6f589af0b06050c0d940ad89d2079200ac163062636ec5e4400b805600540058096802b005400580ad057a31d2028c1dd05f900560058c77015a151c213800b002a0e140038b7700a20e9c1e78c84806b00d447b8052815b002c00a8c7a8017009c01680ad00163132056c02d001600540fd8289084e151c1c18387169602b418c8c57062609d2144cb4d18d2058c19e8bae83f7002c6254015804e005201bcc4f0066316200ac02d002a2d2c01681fb002a313413486dd006e315c1c483d70512316a08cc1dd02310a2647b8c5483f700540168c4f0066316411e8c56808f0e2c0e18274806f315c1f28b4a802b0dcc0158027002a002c63a8289006d00560fd828d008e002c18780c100290c3e63b8033190100565bb8c77182e04640eb81df190a150c00a428d801631ca01bcb4f18fa00dc1898c7e85132d3c47b8253873e0f9463f41fb98ea002e013800a839f05145568d7682e7070c0ef831482bf04ac0a68c030262300208ecbcd03f62f3a005c02b039e002c5bd8b85061a2db2005c1cf02e604742dc82ed001633845aa8a6f19f6079c17f81470d320c44092859d00ea192c12981d9032a057c276863e83f7051c32541cf82e633845aa88f71a020a3467e400d828a0c3c165800c82e7073c0b9811d05120af40fd4289857a339c6968d2503be051c18841fb970634940a3829f05fe04c469441cf82e604740fd8853057a339c6958d270512073a0fdc173023a0e6435d88f7057a339c69681fb1a550af61ed815d074e0e1c1d482f9064a0c1c1e54289870e0e540ae8bca82e705cc1448b85028e0f52144c28902e6047414f8363057a04c21b1c1ef077a34cc0188d308567051c098428982e6047405c829d0dba1c1c08e828907160acc69a8d3d028e0a3a159c6e50b0a2f32144c5e707ce0aaa0b9c4b7023a02e438381ef0eaa1aec47b82890a86)))) (q (q (ReplayFast.packedGroup 6 0x104c0588c6f054631c2058c223082613ac0768cdf0546336a056c3490cc63074662836b18d502562a0811f08e2024e1dc80b080fb31ac47686bb0db607c201fc00505da33ec10f85d11a610016176809307860b14346803f01260f0c1628325000a02546678cc909d60a4c03e8156812b024c1e182c5064a001417680950492121c668855b19b102561e18203058a0ce40c6841d01ba0e1c6638c6b196a32fc66183d30bb60bda049c16d000a024c60e8cc518d632d40f08315038a330c2a0813281270014659407d853a37241c38767199901ee27584e919b9001617680d1000a0922039c1e1059d0016068800507860b141928073090e321a039c3c305860b1c16281d500e61a3411c807b030a12fc081811480f70c9417684a901ba0e1c03d8d451a0a13a4049407b852e1bbc6e482ab19c2340c2e48cfe800b034403e80050a8a150403d8b8d16f62dc41b88b8a80fb31cc2ac8c8716ee099c60b400582da00145c78b8d16fa2dec5b8804d84460d12002c471074e05b40a880d105da001404a8955088601f40a9807b09660a641cd845308a215d4121804d005d01ee0a1807b19e60a146a4407b824a09a413384cd00f5001600280ac81a30344221811f004a051463a8c83169e12f45d84145828605141e9837e828b2f0c67784bd16a5049660f8285185503460b680d118e632046438b77190a0cb409285411906064c00481750d7a04fc0eb889d17610496176829508e2305c1d38124825b01e45b640d185da04b405684eb01a215040f2814399c20a1468040ad9a8a02b468240d188e20e9c0b6800589d607946708d0319fe30840f0800501a21d7a099c32b197d04b61e1868d007e3912094c5b304222802092c1e10609047e20e8298823b079c18b400d801a0a3208bc1c307160882085c3ad0215044627282e681f31ac40bc40e3864e103c14940c387321aea058c3bf068100360038029001902260118b48801b0034018c00b002b047467b400d801a005400380230a8e0cac25b803116be0c2c03782f9087a0e547124015801609240038023053a194c5ac80151a350036005800d0621004608480110195016e2e781f30ba900c6058802184d21bd418581cb13ae0be2006c00d0016092402d840f004202e4299849d041613541d380310112030c1ab8d0081870bac6b8408981721b7437a86e5081e06dc158866e806302e437a803109aa35b40fe8c048043016c006800b0492001c01088f701121d641d3849c81130dcc21b402191ee02240108cf4811302240568b2b071a3502044c40f011213a428380f91a2102266a0802306860c2c5b0405b801633dc061800d0016092402d80070112347c0d18d1a8113013c68d8a7f011212cc29f829f01c6348430685af0321030e0058cf7001600e40f2405b8016016a055c2690919016e13c8d06801b002c1248bc300b6338420785310ccd001e006800716fa02ac5c1854706562e1a055c1fd16d9003600680078016001c1248025015502f636d8e03055a0aac1bb811106f102ae00580bd0016001c12480ab0132070c06185c70d32045c08ec26909aa33f208bc30b02520be40b18387071610a469340c3813202ac00580c30179044622e843b07b20d6416e40c383ce1a640e1812902c6346a060c32903a209a429d84950dea0a9413040bd96b201d42728b5e81630cac5af40ab969202ac0f3869907fa2f3a055c00b17922c1c05581e70d320472055c2690dea02c45e38329015502c613486f502e20c94055c5c1179d02860468ce48133016c046c51b19d5020e01c807480b7002c6724059881e0146193811080630c9c2d2400d80162e02003c0070062002c2a38b8105422df40628b86800f02ac00380510062151c0958269053e079c3728da50d32003402c8329029e1cd421982ef074e13a41c0838700b605340af8133024e0b340eb83f7016a2c3a02cc29f1b4a151c02c814501060d54186807509ca2fbc0d88ba88107079c34c854709620e8c09381c506c20cac19a405984d2028414f8da5164e0d541868b0916020124588400d8062002c0ca829f1b4a02ac0038031001a051402c8083129a075c67184ef0a8e06c414f8da5028a33c44de8c1e8107079c34c854717ba2ab4037843d0656353a02cc32319d900360288b1c800f001c0288031001a0ca425b80b903ce0bbc37286f50dba1a64272806f087a020c0a28059155a2f9a041c5b705dd00360038051006212dc00580b9053e079c37286511b4a1a6447b806f001a2ccc5f180b1087d00360068b0b1676067c59e4007896e014401885470016023406d828103ce376434c809901820a5400388f700de06640a1812d036a0cac05e8d76800f151c14a800701b60a7c6d2811701860cac61a80831ae9030e06180831b29045e2d589bf09aa05145a140c18a8e23dc15b820516620cac59c409983ce1a641408dd90cea151c0608295023e23dc0a1811701ce077405e82090131047e2a3811f000f10bc003411f823e2cfc1918172823f0a7c6d285790b5605ca060cbed166e051455688f71af502360288031001602340608ce303ce1a6401884b700a2151c005811f024a23dc0378143025a0cac5f581cf166904b6096843c8287151c1e0856107ea0e02096cc0901622d12092c25f0a8e0cac03784b3000e36541918b44800f0f0400385610702) (q (ReplayFast.packedGroup 6 0xf2008c035002233c201ac011183e004408c8003006a11241638ce519c206f46754035802233b40268041002200d408c8ce501d233cc01d81e3007e027458e403f81e6075201dc011019500d604c8cb2802300d4001801108920b1c08c8d211a0606f469e40358232000c0088449058e00d46118081184100d601a80110082046401f821f00061d641d383490a0a013c01d8072807f000c3ac8093074e25541a482390a8e036402f80f5043a24ca01ac04d198a013460e8041002201340018449058e046425b8cb9196a00d4037803e806b12dc03e847e8023004408c8d210106350a008c011023201340fc80a303be00d402b8043011a34746918c510bf2022a046c035020a0eda01ac00d00720edc63c4011809a33140268c1d03c2010402680110b4e00d40598cc28117088c4a440578b7e02dc16240358022331c04a80571891004666081e10006151c01a8cb9007232fc65a82a701ee00446e4808d198501060518041011600cc0268cb319ca312c04c8cf30826338428c8cea8083028c0204081837a309a02fc1dd0662223409a4041809a022c0208003069200ec3ac83a700661414027821f00be02046098c2d020630ba040c1dd00e631746a582cf1a7901ce0ee825706ca048413980f704de187c33b8da5013e368412781970189017e6638c1d1892331402bc073197d01060018759074e1124163834900ae017c0408c21185630b4612814900822c4c36a80e68103003463e8c8503ba00340018759074e320c0bf8bb080bf330c60e8cbd198a01040f086b711b231aa02bc0030a8e1d641df83b9006611241a4810900ae017c1b6852102ea02040068101182d020665a8cb9197e2c6c0408cbc811703540458ce10232339404c80ff19e5035604580cb809a32ca059c2d3177d028e01480028117046401c804d076e32e468c80d70242051c63c408386b6340a040c30909fd0136001805d010633b40418c290146020c0268cff047202cc0408d431a822cac0f08c8117a20f4c045408181aa0202026c0a3010633fc6a1809518b2032c0268d448197004400140a3800600ac04180030146347467f81bf1a71025604a800280af11c41df83b90006015c065408381060466015800281db31d45e2807919c1039e16382db05560e1c07a40838a0a020a024cc3f0092364204bc4b917e5014e13f86bd1a3e22745e4403d9b1e0b4c5fd402f89ce001611180ec80070014001802f00663392017c00300660014017803d1832324c1e182c30792074c1638ca9194a014c5db403d8006025c0b681d3000a039c019803c812f000c0178005012d039e001802f000a025c0e9800500660a1468f40978066308a01eccb91a3e0cfc690402f800600cc002802f18f100de0198c78805f000c0198005005e07742158314805f000c0028033197200cc0f386990d7610ac10a401b80f22f22001c003007a33b2001c02f0036000c1578037061e2ddc6438c6b02ee025c111813503be05b4642405b844603aa01bc02f0036000c02d8d45198200b401b8c5904460a046ec87651852074c6a04037855e00dc11183008137070c0b7405b805e006c001805b171e139c016816d16f22dd40818b8c80ff139c0f2405b823a00bc001805b00fe15140d88c2e80ff352c0d48cc680b70464663402f800600bc6398ced19e6139c0f28ce0805f006c157802f007a0c3a017c02f0036000c01e82af005a009c6a28037044630a45b081d31a8201fc69c4053838e0d7c1ca82f2805f006c001802f00a605b404b822301d63212029c003003600bc01e82af02da00b414e82811bca376410a81c3006e088c4da8c0a807b000c08e802f9a8a1d0403a401b800600142ca8074800f139c03c40038006109c2a383730962066c1ed815d00b606840294003800600bc21483870006001467b8b5907ca346a001c005004e000c63c80071971000e0138005004a006c5c082490a8e11c41df83b9074e06c40b68005007a308c17e809b03ae0c9409f89fb0582089413682d90005026e17e881104c900f61d3800503ee308c17e81d705e200f409e401b804e00941248547036200146118b810a8e11c41df83b9074e009407382fd053e075c33982f1027e026c112823f015e006c001c0f501b2000c2e941038446095a07cc197049a0316117820101f100160818005001a031428d8c96818b0014081800d0a8e09a40628c7e823f13ac682410589d213ac6a240ff840e0022079c3a706090376272843d0961031e27484eb195d02760548c72800b040c1238004811b139423883a701e6153c3b340058206001404682ed039a01d2046c08d022a04140378169018e04241df80ff00ea05a41d383c905da13946138d3d013a037208ac2ed0105041625a806e8207171c176821f04e503a62758cf281bb078417e824881a309cc6e986db07860b0c72282c7064a0aac0b582fa800b001406880dd01d233842a3832a81d333ac06ec0dd020a308408281bf184d037606e8c7f037e31d206ec51b02da23dc1c8834f050a365a04ec9b701d22ca41d38d3d03c202745e740d1800a151c65f832b1969014e0198052816704a42d840b188de0c0a01ac373006902b61be81ec807f331c01f82ed09d600a41248413044602b405880b30cc502c605885410966088c20984eb05260c9416280930736152414040b18446) (ReplayFast.packedGroup 6 0x17201cc02b007200ac67b805d8002000c683827f1c1209cc36d82770e5e346c0118b5906260f5c0b1864b0552140468c8141058e149c16a4059805631e2028c31b004e2d4a018c7410101006e032800180360164000401b8062000400d801119d500c6000801b002233841098bc2803700c4000802b00ba00e4672802b003500f60398c8c806300f400040058b061bdc1374001806200040158d091a2e061c67c8d27000a0c2421a82731a4a1b6c1d98447164900c60008ce70002020c0158d291a2e13a4017401f80563392000c093005600040288ce319ca33ac639801f012a33ba00fcceb0efa00c46708cf106120eb421a801f19d2055458e40318a7e1df4242818703061a3c1a8860d041a0b4401885ef0b9d02560ce8ce080a3024c0158ce500520924671840f00a233b2049c093012a1df40a0848503ae02160428c76812b00ac01c809300f631da049c0950056000404e81870efa026c306809305a1026e01482490136103c1db84e5041634f204dc77d028212140eb818701360ecc16885f71a36348467b8d19075a0a3c3ab858281371df40a08d1b1a4233dc59183ad034e026c00f86df09ea23ba04ec02b0072038204dcb231a420eb40c78cf6812b010424281d70002061c0158c7918fe139404a82d10bee18342458c850dda0eb42c1409598f231fc272804100021df40c383b3163202540498c84812b06ac63a4093876238a2048cbcf17a20c6c5e6408f875a1c8a046c073193d001e0038bc48117339c0088d168107010464e404b81d23392018c031015a11da018c18302fa048c0d7804a800300c4000805999ce00440158d1680030164018805d005600a4124808300022f22041c24900ba020c124805d0912070c67b8d05020a0b5a041cce5000304140004059806200f602e8056806300c468480310056341c5e38d15007a33d2018c02b005209240188c7b179634bc67380c3013500c6014802b006209240418059090a1df434781d7028202341d7808b0822161a045c1ff1a45016602c84110116023c0288bd0811f07bc35d809b02f633b202ccd2300b23512041c041190e31cc242868f03ae059c60b4031805600c4014802b011e09240488095030e0ecc04e809317aa352c2758082813b34845e48d19075a043c67b4095812a3484691859509b1024601580290492023c0488095090a075c0498bd503ce1aec19b8cf0812b041404980e31a85024e207820a812334846918c5116460eb42f686ff1b62069c67b408f805201046238c85190e12141d681d702b231ca046cc1f046a2e82045c595179201e4672408380f233c2040c5711a7101f65e78163169101ee03c8bc680e7141402b406384d204ba02bc04100c6015a034c00b18d501960208063800631da02fc27b062d013624a80910525003e165800e8083320402b8041009a31e41938c7501be31fa026c02b07b62ddc1d3804c8083010403a4057990231ec639826b09c231fa026c32f075101262718c7e8083321c2738c8080230bb4008403b83860a0a018c59f00e900be03c8bca804b06fc6754011807600c40088049004a13ac0174025804a09cc6e981fd17ae2d2420681ca807700ec001812b0081012601d803100060c64006807509ca07441c58bba806300c408f83b6806300c401d403d8716062a01dc03d00ea00d42728c7f0a5a00ec28a8e248077382435e803a80230044124403d8022092401e8003000900f60128003007a33e2008c01119ca0134024801118f2003410f4053871202aa026c2e3009300440268cb900a6012402b80111a36122425c4057802233da026c04d00a7004463c404d8022006c65c40498022000c68b4041876e167c18c8cba807b000c0df83bb16d500be0fe8bd68023004401e802f043e0002017c02f0a7a000c697403d802200f408f8000807b000c0868d68806b139465f4011802200f401a84a518fd00f6008803d006a12940068cbe807b004401a840f094a00f4000403f80060cec1e98230807b33ac01e8e030cce389201ec6990d7600ee2ae8e24806b14b4000402f800631ea009c1970365004600182fe800b1394693400380220f0c00185e9014601046288013008200146728003002205b41e187590082015c01f808f006a329c6c58d8d005e012201ac035007a040c65440358b2a077c12b80a904462d02002c003002205b401f801300ae01041e18759006a391419280051aba332c6ad8c891ab2355c2308188800b015c020803f000600441e18759009a335c01d8c6d000a3352026c03f000600441e18759008216544868203017e0a6c0294035809a004e0208003005204646288003002205b401f801300be01041e18759023232e467285951a42077c01a8256802704640018011078605b402f8029002501060018011007e0f0c3ac80630081004e01f85410c860e041198a05057e03f423986310176004c03481f4808333840018029000600441e1875902da010401f8105071e095c6814041808200441e18003007e1d64031c10501a1017e00883c305860b14001806300ca029c00b813a80af00fc00883c30006150432183810162281407d8112809b00441e18003058a0b0c23e8347093214e41fd82df1c6d010665a80110786000c01f8759020a03b201fc3c9002305b4008403d818e171201dc07b19a6139c66b40358446))) (q (ReplayFast.packedGroup 6 0xf941648389197a23dc6614021996a32fc2718cc702ba009c1c383e516a1004e01a8cb8800f33042708cbe800b00a4003800d004231ec0208a4d055e09142828011009e16e4176826f04fa36c46ff8005190a150c30681310026075c0ee80b50b2e305c1d382bb0e760dec192824907fe149421682870496060410d8240802709bc6d2825b004603da002c27d1bb209bc6d281df02160eb412b89bf135e368420280130009008e07c8da08043151c014800d002231d40108023169d001e00680110b7200bc0398c810eb20e9c63f82ed000e31d4184806b176100a601b800d005100de176821e805f31dc0068d14804b2f1c0198bd0803f0d9c11186bb1bd5007669884e31a6d005e00b8ce2803735242718d3a802f33940198cec800f000c04540018002001a008cb77003a001c00b80690021005e00d8074801f01146394009979e138c5eb4007800e0024639400780122ddc004800f000e004663a8c7904d21bd40668c7e801f00b40038009004a00440078c470a8a12c41cc86bb0ab2036c63a803f0372178c21c400f801231d400b8c470012004400383990ab21aec0dd81d7027e04f412c8141003e0294057800f1631007e2ac802f183603ac65840178012311c0038009002231d4021839901b6156435d86e50376075c178813f027a007c0528217056a056c00b8c8518fa0b2415c857d12b9007e2ac801f005f00bc642401f995a306c65882c9003d009600480250076001c01e8c7a804b001c004801118f600b41cc826905021aec3838685190e00dc0128c46803f0ed428b89b48023001c004801f0072151c008404581b631f401fc6dd0dca01da01cc007003e0af401d401f8076002401c803f003e08a201fcc7511ee009c1298b4e8073002463e8007001200e463a82c90a7631e201ec0c118f100ee0048c748073001c0048c7518fa31fc01382c90bb22d3a01bcc8718f6311c60b822305c900be02d8c16803f00a463c401b8092321a008cc790052004200cccfd09c6341200acb5f09c62d9a004c00916f600540048137025900560048b7b0012001c00c8015003607345c08b87086a007c47b8b84803705741c38027005a2dd45c38b4709762db200cc00916f6002400a8019039a08a200ccb83004e0fa45a38b870626011c5b6401596fa002600a8009000e006467582690dea33840668ce4803333ac67080270036006403a401b82ba0e1c1f28b52802b0024003801b002a00bc1cc86990d7608ac10a81c303ca087c037843d01e22fca017c015073209a434c86bb0dea08540e184b9020e2f2200dc00700360e6435d86990aba2f3a00dc0070012006c1cc82690d321aec36e821503860f4c0388bcd004e0f5c5a4401b87321a6435d821503862f12004c0090142339c670802719d62d4c01c83e48013001c004831100ea00ec00d80c1012d006e2968cf68013001c00483990d321aec1318214801300b400383990d761a64115829f0ce609a4383875f0076009c00d8141027a075c5d6836903762e8410e8223063e2f4c0048bd50a7e023a00fc1a51715006e01d839900fa28d200cccf309c633aa008c3290099001e0038c77000e000c0088c8b0032323c00f801b1911007e003801f00230044003803700ad001e0038ce30032001c01785dd00e900be0138007003200b402a8bc70386125c3144007800e000c00c802f007a012c67281eb19cd00f6003800319ce00cc017800719da33845e1838b00bd00e61c58bc2805f001c00c8cf2804b088c20885ed004a06ea00dc40d09d603ba003c0070006022c003801a804b039406740078066000c00c80070b4600ba003c03300320094003807f09122f5a003c0071a09009667f848917a1007e019803c80330064671801918e6007c672802519c1007e670801f19de38ec675845f00660144676401f8006339c0298ce08033006400ec01d007231e200ec073061d006600c801d178e0e5c683401d8006022c00dc01b178a2f2400f8bce803712241cb8cf6803300fc00c88f7050a344200cccf5178e070c1768d0b00b22c840138b5700ba05741ed801b070e0fac6f7866b0d2e1b6409382ad0556050418382c700320f2c00e804500c204e202ecbc719ea009c5ab81c314ee091417685b91a120e2c10c866d1bde02f202cc1c30442045c1c3815d1a1100fe01d803300062f2c5e2803f11ee02440138b48803f13940f2401b8006341c0168c4e8013079c34c8b6717ae34fc0e1811a80030004001800919c6002400f8059004631cc5a9801b030e0ecc6708ce9022233aa02cc009003e2c7467081e919d5002600080090efa050424281d700b2000c042400980b200040048547003e000c02e8d0f09d233d40b0802316ad017600080030119016600080090a8e007c00d84850efa075c0a0805901c2139411b81c501ba0f1c67e40598052038201cc0750053139463f401b822a007a004c01f05da002402583b68013006c3be8141090a075c004801f05da00a4124821f046a021c12d401b803e04140048001000601ec00f8009020a01e45e88bc501a60222004c01f05da006c24281d7005209242ac81bb0d7a0024643401f8056339401c877d028212140eb801f0bae016201cc001003e00ac0018039067a346a00fc01f0056347a01cc0411935007e02c801f005633dc01c84850efa075c0a08235012e) (q (ReplayFast.packedGroup 3 0x34005800518f1000e10f8003000e0064004802d07410026038801b0022009c00a806d0011000e00380030032005c2a28013001e31da009c01d0032005c003800100622b0c2a280030026051c164803f095e1a9c39b8ab309861d7414840178062001c00c8001002200b400b8c5518ba0e946254017802e33a469a801f1a6d005e0018505002e051c164859d029602e40ba83250e7226ac290401785da31dc6858d13002e089c012400780ce087c003801180560042003c21f000e0062009c5df005d001e016802707420054004838b00c612ec69f40018002001c0098021197600cc65b8cb5019232fc2718cc70bb2) (ReplayFast.packedGroup 0 0x750002000c04c80010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22453 : (runProg 6 (evenMask 217) (s22453,get4 s22453 0) p22453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h115 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22453 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4773,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R u32 Z1424 32),Z6156,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2302,(R Z7279 u74 74),Z2302,Z2302⟩,Z3229⟩,⟨⟨Z471,Z5171,Z471,Z471⟩,⟨(R u96 Z1645 96),(R (R Z6464 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3443⟩,⟨⟨Z773,Z5463,Z773,Z773⟩,⟨(R u69 Z1906 69),(R Z6748 u74 74),(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R Z2757 u50 50),(R (R (R Z7649 u21 21) u85 85) u98 98),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3701⟩,⟨⟨Z1184,Z5779,Z1184,Z1184⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z7110 u21 21) u85 85),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7785,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3878⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5007,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1482,(R (R Z6216 u74 74) u118 118),Z1482,Z1482⟩,⟨Z2332,(R (R (R Z7333 u21 21) u85 85) u98 98),Z2332,Z2332⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z548,Z5228,Z548,Z548⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6524 u89 89),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2481 112),(R Z7536 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3501⟩,⟨⟨(R Z904 u2 2),Z5508,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1974 u118 118),(R (R Z6820 u21 21) u85 85),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7665 u21 21) u85 85),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3762⟩,⟨⟨(R u32 Z1219 32),Z5821,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R (R Z7176 u21 21) u74 74) u85 85),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3054,Z4147⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5070,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u96 Z1549 96),(R (R Z6304 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),Z7386,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3328⟩,⟨⟨Z618,Z5267,Z618,Z618⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6598,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7574 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3578⟩,⟨⟨Z989,Z5649,Z989,Z989⟩,⟨Z2016,Z6862,Z2016,Z2016⟩,⟨(R u113 Z2927 113),(R (R Z7682 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3820⟩,⟨⟨Z1312,Z5872,Z1312,Z1312⟩,⟨Z2229,(R Z7221 u74 74),Z2229,Z2229⟩,Z3114,Z4391⟩⟩,⟨⟨⟨Z336,Z5122,Z336,Z336⟩,⟨(R u96 Z1600 96),(R Z6400 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R Z7444 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3394⟩,⟨⟨Z721,Z5388,Z721,Z721⟩,⟨Z1854,Z6668,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3644⟩,⟨⟨Z1113,Z5721,Z1113,Z1113⟩,⟨(R u48 Z2048 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2986,(R (R Z7724 u89 89) u118 118),Z2986,Z2986⟩,Z3858⟩,⟨⟨Z1376,(R Z6064 u98 98),Z1376,Z1376⟩,⟨(R u48 Z2254 48),(R (R Z7248 u74 74) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3167,Z4551⟩⟩⟩,⟨⟨⟨⟨Z160,Z4812,Z160,Z160⟩,⟨(R u32 Z1431 32),Z6163,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2310,(R (R Z7285 u74 74) u118 118),Z2310,Z2310⟩,Z3235⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5184,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1649 96),(R (R Z6470 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5478,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1930,(R Z6755 u74 74),Z1930,Z1930⟩,⟨Z2795,(R (R Z7653 u21 21) u85 85),Z2795,Z2795⟩,Z3708⟩,⟨⟨(R Z1195 u85 85),Z5794,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2144,(R (R Z7114 u21 21) u85 85),Z2144,Z2144⟩,⟨Z3032,Z7812,Z3032,Z3032⟩,Z3882⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5058,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R Z1516 u85 85),(R (R Z6245 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2340,(R (R Z7339 u21 21) u85 85),Z2340,Z2340⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5247,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6540 u98 98),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2485 112),(R Z7545 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3510⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5540,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1990,(R (R (R Z6824 u21 21) u85 85) u118 118),Z1990,Z1990⟩,⟨Z2841,(R (R Z7669 u21 21) u85 85),Z2841,Z2841⟩,Z3767⟩,⟨⟨(R u96 Z1235 96),Z5835,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2193,(R (R Z7183 u74 74) u118 118),Z2193,Z2193⟩,Z3075,Z4235⟩⟩,⟨⟨⟨Z289,Z5083,Z289,Z289⟩,⟨Z1570,(R (R (R Z6353 u21 21) u82 82) u85 85),Z1570,Z1570⟩,⟨(R u48 Z2363 48),(R (R Z7411 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3337⟩,⟨⟨Z634,Z5287,Z634,Z634⟩,⟨Z1821,(R Z6610 u118 118),Z1821,Z1821⟩,⟨Z2667,(R (R Z7578 u89 89) u98 98),Z2667,Z2667⟩,Z3616⟩,⟨⟨Z999,Z5662,Z999,Z999⟩,⟨Z2022,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2022,Z2022⟩,⟨Z2946,(R (R Z7686 u21 21) u85 85),Z2946,Z2946⟩,Z3829⟩,⟨⟨Z1327,Z5922,Z1327,Z1327⟩,⟨Z2236,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2236,Z2236⟩,(R Z3131 u57 57),Z4471⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5138,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1605 96),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2409 48),(R Z7469 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3412⟩,⟨⟨Z736,Z5423,Z736,Z736⟩,⟨Z1869,(R Z6676 u118 118),Z1869,Z1869⟩,⟨(R u49 Z2693 49),(R (R (R Z7637 u21 21) u85 85) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3656⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5730,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u112 Z2065 112),(R Z6992 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R Z7753 u98 98),Z2991,Z2991⟩,Z3862⟩,⟨⟨Z1394,Z6092,Z1394,Z1394⟩,⟨(R u48 Z2261 48),(R (R Z7254 u74 74) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3181,Z4615⟩⟩⟩,⟨⟨⟨⟨Z184,Z4903,Z184,Z184⟩,⟨(R u96 Z1446 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R Z7292 u74 74),Z2314,Z2314⟩,Z3258⟩,⟨⟨Z518,Z5192,Z518,Z518⟩,⟨(R u96 Z1653 96),(R (R Z6478 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),(R (R Z7522 u82 82) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3467⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5486,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1941,(R Z6762 u74 74),Z1941,Z1941⟩,⟨(R Z2808 u51 51),(R (R Z7657 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3724⟩,⟨⟨Z1199,Z5809,Z1199,Z1199⟩,⟨Z2154,(R Z7126 u89 89),Z2154,Z2154⟩,⟨Z3041,Z7817,Z3041,Z3041⟩,Z3886⟩⟩,⟨⟨⟨Z247,Z5062,Z247,Z247⟩,⟨(R u32 Z1521 32),Z6272,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2344,(R (R Z7357 u98 98) u118 118),Z2344,Z2344⟩,Z3320⟩,⟨⟨Z567,Z5259,Z567,Z567⟩,⟨Z1770,(R Z6560 u98 98),Z1770,Z1770⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R Z7566 u82 82),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,Z3540⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5586,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1998,(R Z6839 u98 98),Z1998,Z1998⟩,⟨Z2865,(R (R (R Z7673 u21 21) u85 85) u118 118),Z2865,Z2865⟩,Z3774⟩,⟨⟨(R u96 Z1245 96),Z5858,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2205,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z2205,Z2205⟩,Z3099,Z4315⟩⟩,⟨⟨⟨Z308,Z5100,Z308,Z308⟩,⟨(R u32 Z1576 32),(R (R Z6360 u82 82) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),(R (R Z7426 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3352⟩,⟨⟨(R Z667 u73 73),Z5304,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1839,Z6624,Z1839,Z1839⟩,⟨Z2672,(R Z7596 u98 98),Z2672,Z2672⟩,Z3620⟩,⟨⟨Z1022,Z5692,Z1022,Z1022⟩,⟨Z2028,(R (R Z6959 u21 21) u85 85),Z2028,Z2028⟩,⟨Z2965,(R (R (R Z7692 u89 89) u98 98) u118 118),Z2965,Z2965⟩,Z3842⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6012 u118 118),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2240,(R (R (R Z7234 u21 21) u74 74) u85 85),Z2240,Z2240⟩,(R Z3153 u117 117),Z4519⟩⟩,⟨⟨⟨Z377,Z5143,Z377,Z377⟩,⟨(R u32 Z1627 32),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2429 112),(R Z7499 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3422⟩,⟨⟨Z740,Z5436,Z740,Z740⟩,⟨Z1879,(R Z6686 u118 118),Z1879,Z1879⟩,⟨Z2742,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2742,Z2742⟩,Z3665⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5741,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2076 112),(R (R Z7056 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2995,(R (R Z7761 u98 98) u118 118),Z2995,Z2995⟩,Z3868⟩,⟨⟨Z1404,(R (R Z6121 u21 21) u85 85),Z1404,Z1404⟩,⟨(R u112 Z2275 112),(R Z7262 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3207,Z4685⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4916,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,(R Z7312 u82 82),Z2326,Z2326⟩,Z3264⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5213,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z6489 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2477 112),(R (R Z7528 u82 82) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5501,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1954,(R (R (R Z6794 u21 21) u82 82) u85 85),Z1954,Z1954⟩,⟨Z2823,(R (R Z7661 u21 21) u85 85),Z2823,Z2823⟩,Z3758⟩,⟨⟨(R u32 Z1209 32),Z5814,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2162,(R Z7158 u118 118),Z2162,Z2162⟩,(R Z3049 u115 115),Z4047⟩⟩,⟨⟨⟨Z267,Z5066,Z267,Z267⟩,⟨(R u32 Z1532 32),Z6282,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2349 48),Z7364,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3324⟩,⟨⟨Z591,Z5263,Z591,Z591⟩,⟨(R (R Z1789 u3 3) u51 51),Z6574,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2645,(R (R Z7570 u21 21) u85 85),Z2645,Z2645⟩,Z3559⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5625,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2009,(R Z6851 u118 118),Z2009,Z2009⟩,⟨Z2891,(R (R (R Z7678 u21 21) u85 85) u118 118),Z2891,Z2891⟩,Z3800⟩,⟨⟨(R (R Z1279 u9 9) u57 57),Z5865,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2217,(R (R Z7208 u74 74) u82 82),Z2217,Z2217⟩,Z3105,Z4363⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5108,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1580 32),(R (R Z6384 u82 82) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),(R (R Z7430 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3382⟩,⟨⟨Z695,Z5312,Z695,Z695⟩,⟨Z1850,Z6644,Z1850,Z1850⟩,⟨(R Z2676 u115 115),(R Z7626 u118 118),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3637⟩,⟨⟨Z1040,Z5707,Z1040,Z1040⟩,⟨(R u48 Z2041 48),(R (R Z6974 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2979,(R Z7709 u89 89),Z2979,Z2979⟩,Z3852⟩,⟨⟨Z1362,(R (R Z6053 u21 21) u85 85),Z1362,Z1362⟩,⟨(R u48 Z2247 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3158,Z4539⟩⟩,⟨⟨⟨Z392,Z5147,Z392,Z392⟩,⟨(R u32 Z1636 32),(R (R Z6460 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩,⟨⟨Z749,Z5455,Z749,Z749⟩,⟨(R Z1896 u5 5),Z6704,(R Z1896 u5 5),(R Z1896 u5 5)⟩,⟨Z2749,(R (R (R Z7645 u21 21) u85 85) u98 98),Z2749,Z2749⟩,Z3675⟩,⟨⟨(R Z1172 u21 21),Z5746,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7095 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2999,(R Z7767 u98 98),Z2999,Z2999⟩,Z3872⟩,⟨⟨(R Z1410 u89 89),(R Z6132 u98 98),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2285 112),(R Z7270 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3222,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4775,Z141,Z141⟩,⟨(R u32 Z1425 32),Z6158,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2305,(R Z7281 u74 74),Z2305,Z2305⟩,Z3232⟩,⟨⟨Z472,Z5173,Z472,Z472⟩,⟨(R u96 Z1646 96),(R (R Z6465 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3445⟩,⟨⟨Z774,Z5473,Z774,Z774⟩,⟨(R u69 Z1912 69),(R (R Z6750 u74 74) u82 82),(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R Z2759 u50 50),(R (R (R Z7650 u21 21) u85 85) u98 98),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3703⟩,⟨⟨Z1191,Z5784,Z1191,Z1191⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7111 u21 21) u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7789 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5053,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨Z1485,(R Z6218 u74 74),Z1485,Z1485⟩,⟨Z2333,(R (R Z7335 u21 21) u85 85),Z2333,Z2333⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z557,Z5230,Z557,Z557⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6532 u89 89),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2482 112),(R Z7542 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3503⟩,⟨⟨(R Z905 u50 50),Z5534,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6821 u21 21) u85 85),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R Z2838 u115 115),(R (R Z7666 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3763⟩,⟨⟨(R u32 Z1221 32),Z5828,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z7178 u74 74) u98 98),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3055,Z4199⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5071,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u96 Z1556 96),(R Z6332 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z7388 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3331⟩,⟨⟨Z621,Z5272,Z621,Z621⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6600,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7575 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3613⟩,⟨⟨Z990,Z5652,Z990,Z990⟩,⟨Z2019,(R Z6874 u118 118),Z2019,Z2019⟩,⟨(R u113 Z2930 113),(R (R Z7683 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3821⟩,⟨⟨Z1315,Z5883,Z1315,Z1315⟩,⟨Z2230,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z2230,Z2230⟩,Z3115,Z4407⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5127,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R u96 Z1602 96),Z6446,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),(R (R Z7448 u98 98) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3395⟩,⟨⟨(R Z723 u74 74),Z5408,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1863,Z6670,Z1863,Z1863⟩,⟨(R u49 Z2686 49),(R (R (R Z7634 u21 21) u85 85) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3649⟩,⟨⟨Z1114,Z5723,Z1114,Z1114⟩,⟨(R u48 Z2050 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2988,(R Z7738 u98 98),Z2988,Z2988⟩,Z3859⟩,⟨⟨Z1380,Z6070,Z1380,Z1380⟩,⟨(R u48 Z2255 48),(R (R Z7249 u74 74) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3175,Z4605⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4819,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1432 32),Z6166,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2311,(R Z7288 u74 74),Z2311,Z2311⟩,Z3236⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5185,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1650 96),(R (R Z6472 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2467 48),(R (R Z7515 u82 82) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5479,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1931,(R Z6756 u74 74),Z1931,Z1931⟩,⟨Z2796,(R (R Z7654 u21 21) u85 85),Z2796,Z2796⟩,Z3715⟩,⟨⟨(R Z1196 u85 85),Z5803,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2145,(R (R Z7115 u21 21) u85 85),Z2145,Z2145⟩,⟨Z3035,Z7813,Z3035,Z3035⟩,Z3883⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5059,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6246 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2341,(R (R Z7340 u21 21) u85 85),Z2341,Z2341⟩,Z3317⟩,⟨⟨(R Z563 u67 67),Z5253,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z6548 u98 98),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2487 112),(R Z7549 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3514⟩,⟨⟨Z936,Z5541,Z936,Z936⟩,⟨Z1991,(R (R Z6825 u21 21) u85 85),Z1991,Z1991⟩,⟨Z2844,(R (R Z7670 u21 21) u85 85),Z2844,Z2844⟩,Z3769⟩,⟨⟨(R u96 Z1236 96),Z5837,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2200,(R Z7186 u74 74),Z2200,Z2200⟩,Z3077,Z4247⟩⟩,⟨⟨⟨Z293,Z5091,Z293,Z293⟩,⟨(R u32 Z1573 32),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3339⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5293,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1822,(R Z6612 u118 118),Z1822,Z1822⟩,⟨Z2668,(R Z7580 u89 89),Z2668,Z2668⟩,Z3617⟩,⟨⟨Z1002,Z5671,Z1002,Z1002⟩,⟨Z2024,(R (R Z6934 u21 21) u85 85),Z2024,Z2024⟩,⟨Z2958,(R (R Z7687 u21 21) u85 85),Z2958,Z2958⟩,Z3830⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5951,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2237,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2237,Z2237⟩,Z3143,Z4509⟩⟩,⟨⟨⟨Z354,Z5140,Z354,Z354⟩,⟨(R u96 Z1606 96),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7489 u21 21) u82 82) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3417⟩,⟨⟨Z737,Z5424,Z737,Z737⟩,⟨(R Z1870 u98 98),(R Z6680 u118 118),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2698 49),(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3658⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5731,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2067 112),(R Z7017 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2992,(R (R Z7754 u98 98) u118 118),Z2992,Z2992⟩,Z3863⟩,⟨⟨Z1395,Z6100,Z1395,Z1395⟩,⟨(R u112 Z2269 112),(R (R Z7255 u74 74) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3182,Z4635⟩⟩⟩,⟨⟨⟨⟨Z185,Z4904,Z185,Z185⟩,⟨(R u96 Z1450 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R (R Z7295 u21 21) u85 85),Z2315,Z2315⟩,Z3260⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨(R u96 Z1654 96),(R (R Z6480 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),(R (R Z7523 u82 82) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5487,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1943,(R (R Z6767 u21 21) u85 85),Z1943,Z1943⟩,⟨(R Z2813 u51 51),(R (R Z7658 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3735⟩,⟨⟨(R Z1200 u85 85),Z5811,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2155,(R (R Z7132 u98 98) u118 118),Z2155,Z2155⟩,⟨Z3044,(R Z7833 u118 118),Z3044,Z3044⟩,Z3983⟩⟩,⟨⟨⟨Z261,Z5063,Z261,Z261⟩,⟨(R u32 Z1522 32),(R Z6274 u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2345,(R Z7359 u98 98),Z2345,Z2345⟩,Z3321⟩,⟨⟨Z568,Z5260,Z568,Z568⟩,⟨(R Z1786 u51 51),(R Z6564 u98 98),(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2550 113),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3542⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5597,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z2001,(R Z6840 u98 98),Z2001,Z2001⟩,⟨Z2866,(R (R Z7674 u21 21) u85 85),Z2866,Z2866⟩,Z3793⟩,⟨⟨(R u96 Z1247 96),Z5859,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2208,(R (R (R Z7205 u74 74) u82 82) u98 98),Z2208,Z2208⟩,Z3101,Z4335⟩⟩,⟨⟨⟨Z309,Z5101,Z309,Z309⟩,⟨(R u32 Z1577 32),(R Z6372 u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R (R Z7427 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3372⟩,⟨⟨Z676,Z5305,Z676,Z676⟩,⟨Z1840,Z6628,Z1840,Z1840⟩,⟨Z2673,Z7608,Z2673,Z2673⟩,Z3632⟩,⟨⟨Z1024,Z5697,Z1024,Z1024⟩,⟨(R u48 Z2035 48),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7693 u89 89) u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3847⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z6020,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2241,(R (R (R Z7235 u21 21) u74 74) u85 85),Z2241,Z2241⟩,(R Z3155 u117 117),Z4527⟩⟩,⟨⟨⟨Z378,Z5144,Z378,Z378⟩,⟨(R u32 Z1628 32),(R (R Z6457 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2431 112),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3424⟩,⟨⟨Z742,Z5440,Z742,Z742⟩,⟨Z1892,(R Z6688 u118 118),Z1892,Z1892⟩,⟨Z2743,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2743,Z2743⟩,Z3668⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5743,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2083,Z7059,Z2083,Z2083⟩,⟨Z2996,(R Z7763 u98 98),Z2996,Z2996⟩,Z3869⟩,⟨⟨Z1406,(R (R Z6122 u21 21) u85 85),Z1406,Z1406⟩,⟨(R u112 Z2279 112),(R (R Z7267 u74 74) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3208 u118 118),Z4715⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4926,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1458 96),(R Z6204 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2327,(R Z7319 u82 82),Z2327,Z2327⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5217,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1658 96),(R (R Z6490 u21 21) u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),(R Z7531 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5502,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1959,(R (R Z6806 u21 21) u85 85),Z1959,Z1959⟩,⟨Z2833,(R (R (R Z7662 u21 21) u85 85) u118 118),Z2833,Z2833⟩,Z3759⟩,⟨⟨(R u32 Z1215 32),Z5816,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2168,Z7161,Z2168,Z2168⟩,(R Z3050 u115 115),Z4079⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5067,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1533 32),Z6290,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2350 48),Z7374,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3325⟩,⟨⟨Z599,Z5264,Z599,Z599⟩,⟨(R (R Z1791 u3 3) u51 51),Z6580,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2646,(R (R Z7571 u21 21) u85 85),Z2646,Z2646⟩,Z3560⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5629,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2010,(R Z6858 u118 118),Z2010,Z2010⟩,⟨(R Z2892 u118 118),(R (R (R Z7679 u21 21) u85 85) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3806⟩,⟨⟨(R (R Z1280 u9 9) u57 57),Z5869,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2223,(R (R (R Z7210 u74 74) u82 82) u118 118),Z2223,Z2223⟩,Z3107,Z4367⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5110,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1581 32),(R Z6392 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R (R Z7431 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3384⟩,⟨⟨Z697,Z5362,Z697,Z697⟩,⟨Z1851,Z6652,Z1851,Z1851⟩,⟨(R Z2677 u115 115),Z7627,(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3639⟩,⟨⟨(R Z1041 u82 82),Z5712,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u48 Z2044 48),(R (R Z6975 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2983,(R Z7710 u89 89),Z2983,Z2983⟩,Z3854⟩,⟨⟨Z1371,(R (R Z6054 u21 21) u85 85),Z1371,Z1371⟩,⟨(R u48 Z2248 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3163,Z4543⟩⟩,⟨⟨⟨Z403,Z5152,Z403,Z403⟩,⟨(R u32 Z1642 32),(R (R Z6461 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩,⟨⟨Z761,Z5459,Z761,Z761⟩,⟨(R Z1897 u5 5),Z6708,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2750,(R (R (R Z7646 u21 21) u85 85) u98 98),Z2750,Z2750⟩,Z3680⟩,⟨⟨Z1173,Z5748,Z1173,Z1173⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3005,Z7773,Z3005,Z3005⟩,Z3874⟩,⟨⟨(R Z1412 u89 89),Z6148,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2286 112),(R Z7271 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3225,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4777,Z158,Z158⟩,⟨(R u32 Z1426 32),Z6160,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2306,(R (R Z7283 u74 74) u118 118),Z2306,Z2306⟩,Z3233⟩,⟨⟨Z475,Z5178,Z475,Z475⟩,⟨(R u96 Z1647 96),(R (R Z6466 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3446⟩,⟨⟨Z775,Z5476,Z775,Z775⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6751 u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2787,(R (R (R Z7651 u21 21) u85 85) u98 98),Z2787,Z2787⟩,Z3704⟩,⟨⟨Z1192,Z5788,Z1192,Z1192⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7112 u21 21) u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3028,Z7795,Z3028,Z3028⟩,Z3880⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5056,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6224 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2335,(R (R Z7337 u21 21) u85 85),Z2335,Z2335⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5236,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1723,(R Z6536 u98 98),Z1723,Z1723⟩,⟨(R u112 Z2483 112),(R Z7543 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3505⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5537,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1977,(R (R Z6822 u21 21) u85 85),Z1977,Z1977⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7667 u21 21) u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3764⟩,⟨⟨(R u96 Z1229 96),Z5832,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7179 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3056,Z4211⟩⟩,⟨⟨⟨Z287,Z5072,Z287,Z287⟩,⟨(R u96 Z1558 96),Z6336,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),(R Z7390 u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3333⟩,⟨⟨Z622,Z5280,Z622,Z622⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6606,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7576 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3614⟩,⟨⟨Z992,Z5658,Z992,Z992⟩,⟨Z2020,(R Z6876 u118 118),Z2020,Z2020⟩,⟨(R u113 Z2933 113),(R (R Z7684 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3823⟩,⟨⟨Z1316,(R Z5887 u74 74),Z1316,Z1316⟩,⟨Z2231,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z2231,Z2231⟩,Z3121,Z4415⟩⟩,⟨⟨⟨(R u69 Z342 69),Z5133,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R u96 Z1603 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),(R Z7449 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3397⟩,⟨⟨Z724,Z5413,Z724,Z724⟩,⟨(R Z1865 u98 98),Z6672,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2687 49),(R (R (R Z7635 u21 21) u85 85) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3651⟩,⟨⟨Z1115,Z5727,Z1115,Z1115⟩,⟨(R u112 Z2061 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2989,(R Z7742 u98 98),Z2989,Z2989⟩,Z3860⟩,⟨⟨Z1383,(R Z6084 u118 118),Z1383,Z1383⟩,⟨(R u48 Z2259 48),(R (R Z7251 u74 74) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3176,Z4607⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4848,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1444 96),(R Z6172 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R Z7290 u74 74),Z2312,Z2312⟩,Z3248⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5186,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1651 96),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),(R (R Z7518 u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5480,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1934,(R Z6758 u74 74),Z1934,Z1934⟩,⟨Z2797,(R (R (R Z7655 u21 21) u85 85) u118 118),Z2797,Z2797⟩,Z3716⟩,⟨⟨(R Z1197 u85 85),Z5805,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2146,(R (R Z7116 u21 21) u85 85),Z2146,Z2146⟩,⟨Z3037,Z7815,Z3037,Z3037⟩,Z3884⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5060,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6248 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2342,(R (R Z7341 u21 21) u85 85),Z2342,Z2342⟩,Z3318⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5257,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z6552 u98 98) u118 118),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z7556 u82 82),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3528⟩,⟨⟨Z941,Z5555,Z941,Z941⟩,⟨Z1993,(R (R Z6826 u21 21) u85 85),Z1993,Z1993⟩,⟨Z2862,(R (R Z7671 u21 21) u85 85),Z2862,Z2862⟩,Z3771⟩,⟨⟨(R u96 Z1242 96),Z5848,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2203,(R (R (R Z7190 u21 21) u74 74) u85 85),Z2203,Z2203⟩,Z3078,Z4251⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5093,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1574 32),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7424 u21 21) u85 85) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3341⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5298,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1828,Z6616,Z1828,Z1828⟩,⟨Z2670,(R (R Z7583 u89 89) u118 118),Z2670,Z2670⟩,Z3618⟩,⟨⟨Z1005,Z5679,Z1005,Z1005⟩,⟨Z2025,Z6939,Z2025,Z2025⟩,⟨Z2959,(R (R Z7688 u89 89) u98 98),Z2959,Z2959⟩,Z3831⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z5964 u74 74),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2238,(R (R (R Z7232 u21 21) u74 74) u85 85),Z2238,Z2238⟩,Z3144,Z4511⟩⟩,⟨⟨⟨Z372,Z5141,Z372,Z372⟩,⟨(R u96 Z1607 96),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2411 48),(R Z7493 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3418⟩,⟨⟨Z738,Z5427,Z738,Z738⟩,⟨Z1871,(R Z6682 u118 118),Z1871,Z1871⟩,⟨(R Z2705 u21 21),(R (R (R Z7639 u21 21) u85 85) u89 89),(R Z2705 u21 21),(R Z2705 u21 21)⟩,Z3660⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5733,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2073 112),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2993,(R (R Z7759 u98 98) u118 118),Z2993,Z2993⟩,Z3864⟩,⟨⟨Z1396,(R Z6104 u74 74),Z1396,Z1396⟩,⟨(R u112 Z2273 112),(R Z7257 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3184,Z4647⟩⟩⟩,⟨⟨⟨⟨Z186,Z4910,Z186,Z186⟩,⟨(R u96 Z1452 96),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2318,(R Z7297 u98 98),Z2318,Z2318⟩,Z3261⟩,⟨⟨Z522,Z5203,Z522,Z522⟩,⟨(R u96 Z1655 96),(R (R Z6484 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),(R (R Z7524 u82 82) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5491,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1948,Z6771,Z1948,Z1948⟩,⟨Z2821,(R (R Z7659 u21 21) u85 85),Z2821,Z2821⟩,Z3741⟩,⟨⟨(R u32 Z1203 32),Z5812,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2156,(R Z7133 u98 98),Z2156,Z2156⟩,⟨(R Z3046 u115 115),(R Z7844 u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3995⟩⟩,⟨⟨⟨Z262,Z5064,Z262,Z262⟩,⟨(R u32 Z1523 32),(R Z6276 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2346,(R Z7360 u98 98),Z2346,Z2346⟩,Z3322⟩,⟨⟨Z588,Z5261,Z588,Z588⟩,⟨(R Z1787 u3 3),(R Z6566 u98 98),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u118 118),(R (R (R Z7568 u21 21) u85 85) u98 98),(R (R (R Z2574 u82 82) u98 98) u118 118),(R (R (R Z2574 u82 82) u98 98) u118 118)⟩,Z3553⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5603,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2002,(R Z6846 u98 98),Z2002,Z2002⟩,⟨Z2872,(R (R Z7676 u21 21) u85 85),Z2872,Z2872⟩,Z3794⟩,⟨⟨Z1255,Z5862,Z1255,Z1255⟩,⟨Z2209,(R (R Z7206 u74 74) u82 82),Z2209,Z2209⟩,Z3103,Z4345⟩⟩,⟨⟨⟨Z310,Z5103,Z310,Z310⟩,⟨(R u32 Z1578 32),(R Z6380 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),(R (R Z7428 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3375⟩,⟨⟨Z678,Z5306,Z678,Z678⟩,⟨Z1843,Z6632,Z1843,Z1843⟩,⟨Z2674,Z7609,Z2674,Z2674⟩,Z3633⟩,⟨⟨Z1025,Z5704,Z1025,Z1025⟩,⟨(R u48 Z2038 48),(R (R (R Z6972 u21 21) u85 85) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7696 u89 89) u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3848⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z6026,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2242,(R (R (R Z7236 u21 21) u74 74) u85 85),Z2242,Z2242⟩,(R Z3156 u117 117),Z4531⟩⟩,⟨⟨⟨Z379,Z5145,Z379,Z379⟩,⟨(R u32 Z1629 32),(R (R Z6458 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2432 112),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3427⟩,⟨⟨Z743,Z5441,Z743,Z743⟩,⟨(R Z1893 u5 5),Z6698,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2744,(R (R (R Z7643 u21 21) u85 85) u98 98),Z2744,Z2744⟩,Z3670⟩,⟨⟨Z1148,Z5744,Z1148,Z1148⟩,⟨Z2084,(R (R Z7070 u21 21) u85 85),Z2084,Z2084⟩,⟨Z2997,(R Z7764 u98 98),Z2997,Z2997⟩,Z3870⟩,⟨⟨(R Z1408 u89 89),(R (R Z6124 u21 21) u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2280 112),(R Z7268 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3210 u118 118),Z4719⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4932,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1466,(R Z6212 u74 74),Z1466,Z1466⟩,⟨Z2328,(R (R Z7320 u21 21) u85 85),Z2328,Z2328⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5221,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6492 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2479 112),(R Z7532 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5505,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7663 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3760⟩,⟨⟨(R u32 Z1216 32),Z5819,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2183 u98 98),(R Z7163 u118 118),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3051 u115 115),Z4123⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5068,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1534 32),(R (R Z6301 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z7375,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3326⟩,⟨⟨(R Z614 u74 74),Z5265,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1796,(R Z6582 u118 118),Z1796,Z1796⟩,⟨Z2647,(R (R Z7572 u21 21) u85 85),Z2647,Z2647⟩,Z3561⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5630,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2014,Z6860,Z2014,Z2014⟩,⟨(R u113 Z2921 113),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3810⟩,⟨⟨Z1307,Z5870,Z1307,Z1307⟩,⟨Z2224,(R (R Z7212 u74 74) u82 82),Z2224,Z2224⟩,Z3108,Z4379⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5114,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1582 32),(R Z6396 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R (R Z7432 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3385⟩,⟨⟨(R Z719 u74 74),Z5368,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1852,(R Z6656 u118 118),Z1852,Z1852⟩,⟨(R Z2678 u115 115),Z7629,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3641⟩,⟨⟨Z1095,Z5714,Z1095,Z1095⟩,⟨(R u48 Z2045 48),(R (R Z6976 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2984,(R Z7711 u89 89),Z2984,Z2984⟩,Z3855⟩,⟨⟨Z1374,(R (R Z6056 u21 21) u85 85),Z1374,Z1374⟩,⟨(R u48 Z2249 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3165,Z4545⟩⟩,⟨⟨⟨Z404,Z5160,Z404,Z404⟩,⟨(R u96 Z1643 96),(R (R Z6462 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩,⟨⟨Z768,Z5460,Z768,Z768⟩,⟨Z1899,Z6710,Z1899,Z1899⟩,⟨Z2754,(R (R (R (R Z7647 u21 21) u85 85) u98 98) u118 118),Z2754,Z2754⟩,Z3697⟩,⟨⟨Z1180,Z5749,Z1180,Z1180⟩,⟨Z2110,(R (R (R Z7108 u21 21) u85 85) u98 98),Z2110,Z2110⟩,⟨Z3009,Z7783,Z3009,Z3009⟩,Z3875⟩,⟨⟨(R u32 Z1419 32),(R Z6150 u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R Z7275 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3226,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4779,Z159,Z159⟩,⟨(R u32 Z1430 32),Z6162,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2308,(R (R Z7284 u74 74) u118 118),Z2308,Z2308⟩,Z3234⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5183,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1648 96),(R (R Z6468 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),(R (R (R Z7511 u21 21) u82 82) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3451⟩,⟨⟨Z777,Z5477,Z777,Z777⟩,⟨Z1924,(R (R (R Z6752 u21 21) u74 74) u85 85),Z1924,Z1924⟩,⟨Z2789,(R (R Z7652 u21 21) u85 85),Z2789,Z2789⟩,Z3706⟩,⟨⟨Z1193,Z5792,Z1193,Z1193⟩,⟨Z2136,(R (R (R Z7113 u21 21) u85 85) u118 118),Z2136,Z2136⟩,⟨Z3031,Z7804,Z3031,Z3031⟩,Z3881⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5057,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6240 u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2338,(R (R (R Z7338 u21 21) u85 85) u118 118),Z2338,Z2338⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5242,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1734 u2 2),(R Z6538 u98 98),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2484 112),(R Z7544 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3506⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5538,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1989,(R (R Z6823 u21 21) u85 85),Z1989,Z1989⟩,⟨Z2840,(R (R (R Z7668 u21 21) u85 85) u118 118),Z2840,Z2840⟩,Z3765⟩,⟨⟨(R u96 Z1232 96),Z5833,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,(R Z7180 u74 74),Z2189,Z2189⟩,Z3067,Z4223⟩⟩,⟨⟨⟨Z288,Z5077,Z288,Z288⟩,⟨(R u96 Z1560 96),Z6348,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3335⟩,⟨⟨Z628,Z5283,Z628,Z628⟩,⟨Z1818,Z6608,Z1818,Z1818⟩,⟨Z2666,(R (R Z7577 u21 21) u85 85),Z2666,Z2666⟩,Z3615⟩,⟨⟨Z993,Z5661,Z993,Z993⟩,⟨Z2021,(R (R Z6889 u21 21) u85 85),Z2021,Z2021⟩,⟨(R u113 Z2936 113),(R (R Z7685 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3828⟩,⟨⟨Z1317,(R (R Z5907 u21 21) u85 85),Z1317,Z1317⟩,⟨Z2235,(R (R (R Z7229 u21 21) u74 74) u85 85),Z2235,Z2235⟩,(R Z3130 u57 57),Z4419⟩⟩,⟨⟨⟨Z346,Z5137,Z346,Z346⟩,⟨(R u96 Z1604 96),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2408 48),(R Z7450 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3399⟩,⟨⟨Z735,Z5417,Z735,Z735⟩,⟨(R Z1866 u98 98),(R Z6675 u118 118),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2692 49),(R (R (R Z7636 u21 21) u85 85) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3654⟩,⟨⟨(R Z1119 u21 21),Z5728,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2064 112),(R (R Z6981 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2990,(R Z7745 u98 98),Z2990,Z2990⟩,Z3861⟩,⟨⟨Z1385,Z6088,Z1385,Z1385⟩,⟨(R u48 Z2260 48),(R (R (R Z7252 u74 74) u98 98) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3180,Z4613⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4854,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1445 96),(R (R Z6180 u74 74) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z7291 u74 74),Z2313,Z2313⟩,Z3252⟩,⟨⟨Z512,Z5189,Z512,Z512⟩,⟨(R u96 Z1652 96),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),(R (R Z7521 u82 82) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5484,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1936,(R Z6760 u74 74),Z1936,Z1936⟩,⟨Z2807,(R (R Z7656 u21 21) u85 85),Z2807,Z2807⟩,Z3719⟩,⟨⟨(R Z1198 u85 85),Z5807,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2151,(R (R Z7117 u21 21) u85 85),Z2151,Z2151⟩,⟨Z3038,Z7816,Z3038,Z3038⟩,Z3885⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z5061,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R u32 Z1520 32),Z6270,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2343,(R (R Z7342 u21 21) u85 85),Z2343,Z2343⟩,Z3319⟩,⟨⟨Z565,Z5258,Z565,Z565⟩,⟨Z1765,(R Z6556 u98 98),Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R Z7563 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩,⟨⟨(R Z958 u51 51),Z5557,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1996,(R (R Z6827 u21 21) u85 85),Z1996,Z1996⟩,⟨Z2864,(R (R Z7672 u21 21) u85 85),Z2864,Z2864⟩,Z3773⟩,⟨⟨(R u96 Z1244 96),Z5852,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2204,(R Z7195 u74 74),Z2204,Z2204⟩,Z3080,Z4271⟩⟩,⟨⟨⟨Z300,Z5097,Z300,Z300⟩,⟨(R u32 Z1575 32),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R (R Z7425 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3351⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5303,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1834,Z6620,Z1834,Z1834⟩,⟨Z2671,(R Z7587 u89 89),Z2671,Z2671⟩,Z3619⟩,⟨⟨Z1014,Z5686,Z1014,Z1014⟩,⟨Z2027,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2027,Z2027⟩,⟨Z2962,(R (R Z7691 u89 89) u98 98),Z2962,Z2962⟩,Z3832⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z5981 u21 21) u85 85),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2239,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),Z2239,Z2239⟩,(R Z3152 u117 117),Z4515⟩⟩,⟨⟨⟨Z375,Z5142,Z375,Z375⟩,⟨(R u96 Z1608 96),(R (R (R Z6455 u21 21) u85 85) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2428 112),(R Z7497 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3420⟩,⟨⟨Z739,Z5430,Z739,Z739⟩,⟨Z1874,(R Z6684 u118 118),Z1874,Z1874⟩,⟨Z2736,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2736,Z2736⟩,Z3661⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5738,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2074 112),(R Z7050 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2994,(R (R Z7760 u98 98) u118 118),Z2994,Z2994⟩,Z3866⟩,⟨⟨Z1403,(R Z6116 u82 82),Z1403,Z1403⟩,⟨(R u112 Z2274 112),(R (R Z7260 u74 74) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3191,Z4677⟩⟩⟩,⟨⟨⟨⟨Z187,Z4912,Z187,Z187⟩,⟨(R u96 Z1456 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2319,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2319,Z2319⟩,Z3262⟩,⟨⟨Z531,Z5211,Z531,Z531⟩,⟨(R u96 Z1656 96),(R (R Z6488 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7526 u82 82) u98 98) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5492,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1950,(R Z6774 u118 118),Z1950,Z1950⟩,⟨Z2822,(R (R Z7660 u21 21) u85 85),Z2822,Z2822⟩,Z3756⟩,⟨⟨(R u32 Z1206 32),Z5813,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2159,(R Z7134 u98 98),Z2159,Z2159⟩,⟨(R Z3047 u115 115),(R Z7846 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4007⟩⟩,⟨⟨⟨Z263,Z5065,Z263,Z263⟩,⟨(R u32 Z1531 32),Z6278,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2347,(R Z7361 u98 98),Z2347,Z2347⟩,Z3323⟩,⟨⟨Z590,Z5262,Z590,Z590⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z6568 u98 98),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2628,(R (R Z7569 u21 21) u85 85),Z2628,Z2628⟩,Z3555⟩,⟨⟨Z967,Z5624,Z967,Z967⟩,⟨Z2004,Z6848,Z2004,Z2004⟩,⟨(R Z2890 u118 118),(R (R Z7677 u21 21) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3799⟩,⟨⟨(R (R Z1278 u9 9) u57 57),Z5863,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2212,(R (R Z7207 u74 74) u82 82),Z2212,Z2212⟩,Z3104,Z4355⟩⟩,⟨⟨⟨Z320,Z5104,Z320,Z320⟩,⟨(R u32 Z1579 32),(R (R Z6382 u82 82) u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3380⟩,⟨⟨Z680,Z5309,Z680,Z680⟩,⟨Z1844,(R Z6636 u118 118),Z1844,Z1844⟩,⟨(R Z2675 u115 115),Z7611,(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3635⟩,⟨⟨(R Z1037 u82 82),Z5706,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u48 Z2039 48),(R (R Z6973 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2978,(R Z7708 u89 89),Z2978,Z2978⟩,Z3850⟩,⟨⟨Z1360,Z6032,Z1360,Z1360⟩,⟨(R u48 Z2243 48),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R Z3157 u117 117),Z4535⟩⟩,⟨⟨⟨Z380,Z5146,Z380,Z380⟩,⟨(R u32 Z1631 32),(R (R Z6459 u21 21) u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2433 112),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3428⟩,⟨⟨Z747,Z5453,Z747,Z747⟩,⟨(R Z1894 u5 5),Z6700,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2748,(R (R (R Z7644 u21 21) u85 85) u98 98),Z2748,Z2748⟩,Z3672⟩,⟨⟨Z1167,Z5745,Z1167,Z1167⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2998,(R Z7766 u98 98),Z2998,Z2998⟩,Z3871⟩,⟨⟨(R Z1409 u89 89),(R Z6130 u98 98),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2281 112),(R Z7269 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3211,Z4751⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5001,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1476,(R (R Z6214 u74 74) u118 118),Z1476,Z1476⟩,⟨Z2329,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2329,Z2329⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5224,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6516 u89 89) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2480 112),(R Z7535 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3500⟩,⟨⟨Z894,Z5506,Z894,Z894⟩,⟨(R Z1972 u98 98),(R (R (R Z6819 u21 21) u85 85) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7664 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3761⟩,⟨⟨(R u32 Z1218 32),Z5820,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7164 u118 118),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3052,Z4131⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5069,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1535 32),(R (R Z6302 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z7376,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3327⟩,⟨⟨(R Z617 u74 74),Z5266,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6584 u118 118),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2648,(R (R (R Z7573 u21 21) u85 85) u118 118),Z2648,Z2648⟩,Z3572⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5648,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2015,Z6861,Z2015,Z2015⟩,⟨(R u113 Z2924 113),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3813⟩,⟨⟨Z1309,Z5871,Z1309,Z1309⟩,⟨Z2226,(R (R (R Z7215 u21 21) u74 74) u85 85),Z2226,Z2226⟩,Z3109,Z4387⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5116,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u96 Z1599 96),(R Z6398 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3393⟩,⟨⟨(R Z720 u74 74),Z5386,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1853,Z6664,Z1853,Z1853⟩,⟨(R Z2679 u115 115),Z7630,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3642⟩,⟨⟨Z1112,Z5720,Z1112,Z1112⟩,⟨(R u48 Z2047 48),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2985,(R (R Z7723 u89 89) u118 118),Z2985,Z2985⟩,Z3856⟩,⟨⟨Z1375,(R Z6062 u98 98),Z1375,Z1375⟩,⟨(R u48 Z2253 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3166,Z4547⟩⟩,⟨⟨⟨Z405,Z5167,Z405,Z405⟩,⟨(R u96 Z1644 96),(R (R Z6463 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R (R (R (R Z7507 u21 21) u82 82) u85 85) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3439⟩,⟨⟨Z772,Z5462,Z772,Z772⟩,⟨(R u69 Z1901 69),Z6712,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R Z2756 u50 50),(R (R (R Z7648 u21 21) u85 85) u98 98),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3699⟩,⟨⟨Z1181,Z5750,Z1181,Z1181⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7109 u21 21) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7784,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3877⟩,⟨⟨(R u32 Z1420 32),(R Z6152 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R (R Z7278 u74 74) u118 118),Z2295,Z2295⟩,Z3228,Z4769⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22453 ok22453)
