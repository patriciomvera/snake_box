import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32427 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 684626310546522128) (lf 286731) (lf 286731)) (node (lf 130303739076749) (lf 6862900449926877265948) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1157540563290570778) (lf 1728595) (lf 1728595)) (node (lf 9445854496202495295672) (lf 1098989367538040852) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 113809185431691) (lf 1116978477548462108) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638307680295) (lf 981871586225750046) (lf 34638307680295) (lf 34638307680295)) (node (lf 67626072629275) (lf 1157559258209747018) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105593) (lf 9003056033251550101540) (lf 2105593) (lf 2105593))) (node (node (lf 32437673631771) (lf 1080959579020197934) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 9298276001523035996206) (lf 16980091061) (lf 16980091061)) (node (lf 876579) (lf 127552476479496) (lf 876579) (lf 876579)) (node (lf 3260711) (lf 1062958370958917682) (lf 3260711) (lf 3260711))) (node (node (lf 303139) (lf 981902377450422358) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 137449759055994) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153054011597586640) (lf 90169483231246) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 963859940119330832) (lf 92919001391241) (lf 92919001391241)) (node (lf 104465417232550) (lf 6862972507520915324956) (lf 104465417232550) (lf 104465417232550)) (node (lf 16376332498) (lf 141298384650278) (lf 16376332498) (lf 16376332498)) (node (lf 139105067163867) (lf 891797393312727066) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 82209907356971112272592904) (lf 1080953531370700830) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639541) (lf 1144006672785145896) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967331803290) (lf 141304022384750) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3514795) (lf 1044926380397887526) (lf 3514795) (lf 3514795))) (node (node (lf 6862900449933387776138) (lf 981883685752750132) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 9372026953419035902006) (lf 12819325103) (lf 12819325103)) (node (lf 136355549880488) (lf 9003056017858387312648) (lf 136355549880488) (lf 136355549880488)) (node (lf 3326259) (lf 945864780781600838) (lf 3326259) (lf 3326259))) (node (node (lf 1368103) (lf 1135039055815114819) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 1107974028146950152) (lf 15772377291) (lf 15772377291)) (node (lf 204517216788532) (lf 137448483930126) (lf 204517216788532) (lf 204517216788532)) (lf 3178861))) (node (node (node (lf 10403045515) (lf 837759151089598488) (lf 10403045515) (lf 10403045515)) (node (lf 11879702701) (lf 1144000075715379228) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068499) (lf 14094180434) (lf 135804653068499) (lf 135804653068499)) (node (lf 114852675792889672121417788) (lf 9076743924857162055706) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1728659) (lf 1134999476013858856) (lf 1728659) (lf 1728659)) (node (lf 33539064487963) (lf 9371756731943835041836) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967070935) (lf 747672307484491784) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 134153707094086) (lf 3522833) (lf 3522833))) (node (node (lf 87971467575436) (lf 102265520717882) (lf 87971467575436) (lf 87971467575436)) (node (lf 401441) (lf 9372062984415078187066) (lf 401441) (lf 401441)) (node (lf 68727060930667) (lf 91268860657676) (lf 68727060930667) (lf 68727060930667)) (lf 3547567)) (node (node (lf 57727112224777) (lf 7600761199080276983824) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 1157516373229092878) (lf 61028197556295) (lf 61028197556295)) (node (lf 1684412239320891446) (lf 1098956382189502478) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3342709))) (node (node (node (lf 11611021453) (lf 819744752848519196) (lf 11611021453) (lf 11611021453)) (node (lf 33538661834789) (lf 6862972508620426952734) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901657) (lf 17249026170) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 115459727441956) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 14429905043) (lf 1080958479508570156) (lf 14429905043) (lf 14429905043)) (node (lf 4094124085) (lf 8043618181331607306286) (lf 4094124085) (lf 4094124085)) (node (lf 1056861) (lf 7305649318299359805448) (lf 1056861) (lf 1056861)) (node (lf 3473693) (lf 129757942218856) (lf 3473693) (lf 3473693))) (node (node (lf 105014032031887) (lf 117658683621448) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 9372062995410194464846) (lf 2105521) (lf 2105521)) (node (lf 62129856929839) (lf 7748524300655548481548) (lf 62129856929839) (lf 62129856929839)) (lf 3359055)) (node (node (lf 8560118009301034123428) (lf 5829873772398985314328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 999913480378728590) (lf 1318932) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2039929) (lf 14093533204) (lf 2039929) (lf 2039929)) (lf 3309947)))) (node (node (node (node (lf 1335435) (lf 756683904920084496) (lf 1335435) (lf 1335435)) (node (lf 1062952877965025420) (lf 8043492070646436053020) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1522266157846519874) (lf 1157562553523453978) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 68727731871803) (lf 91269800181786) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 96217938911371) (lf 1144000075715338268) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577405111) (lf 9298140884738121613342) (lf 16577405111) (lf 16577405111)) (node (lf 138003676356819) (lf 1157552661676752978) (lf 138003676356819) (lf 138003676356819)) (node (lf 3219847) (lf 111061815083046) (lf 3219847) (lf 3219847))) (node (node (lf 32437673615371) (lf 1135002771930857507) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564735) (lf 8043708256622689763380) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 135249057988616) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 111058056986674) (lf 3457321) (lf 3457321))) (node (node (lf 1368227) (lf 1144031964036055126) (lf 1368227) (lf 1368227)) (node (lf 12101532535098593320968) (lf 141296371138568) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9445818463007429755056) (lf 91268994875406) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3539297))) (node (node (node (lf 11275534473) (lf 1116982327450206224) (lf 11275534473) (lf 11275534473)) (node (lf 104465350049934) (lf 7600869292068403839004) (lf 104465350049934) (lf 104465350049934)) (node (lf 65427317907539) (lf 1157552658723962918) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372081034555501134042) (lf 1107970178647736346) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 79724190736521) (lf 774711505823563816) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 9371927866530652176424) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 630578715964833800) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 14093533234) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 1135006073083625524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292319) (lf 9298086856935755857978) (lf 12819292319) (lf 12819292319)) (node (lf 1925227) (lf 738667307118788620) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 1062958371093446726) (lf 3522871) (lf 3522871))) (node (node (lf 1324087980348203042) (lf 1135043456478969976) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1712331) (lf 1157516373094875148) (lf 1712331) (lf 1712331)) (node (lf 16980582645) (lf 1098956382189010958) (lf 16980582645) (lf 16980582645)) (lf 3285391))) (node (node (node (lf 1155085) (lf 981874339165716504) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 9150566931048665137180) (lf 11879686313) (lf 11879686313)) (node (lf 16577650899) (lf 15838576673) (lf 16577650899) (lf 16577650899)) (node (lf 139105067180221) (lf 1062934181837635610) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 151734483877909) (lf 810742501865848876) (lf 151734483877909) (lf 151734483877909)) (node (lf 11585104751533025091634) (lf 9298140892434703007788) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967038159) (lf 1098953083653881864) (lf 14967038159) (lf 14967038159)) (node (lf 3277077) (lf 127556905664586) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 963872585778118714) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 1144027563506122824) (lf 1564857) (lf 1564857)) (node (lf 1639378441399517228) (lf 108861046964236) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3293511)) (node (node (lf 97318121824421) (lf 711647910793822224) (lf 97318121824421) (lf 97318121824421)) (node (lf 100948774286038799349235726) (lf 78073983025166) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905775538359) (lf 945840589646282772) (lf 136905775538359) (lf 136905775538359)) (lf 3309943))) (node (node (node (lf 17043571204107) (lf 85766739091484) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987297813) (lf 8043591150937750011934) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040025) (lf 141303753916466) (lf 2040025) (lf 2040025)) (node (lf 140204310257855) (lf 134151425392676) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117659959230610) (lf 1144008874291871788) (lf 117659959230610) (lf 117659959230610)) (node (lf 4094074925) (lf 1080959575597318190) (lf 4094074925) (lf 4094074925)) (node (lf 663585) (lf 738665113061720072) (lf 663585) (lf 663585)) (node (lf 3408159) (lf 15838593132) (lf 3408159) (lf 3408159))) (node (node (lf 14966579343) (lf 136350381572168) (lf 14966579343) (lf 14966579343)) (node (lf 614467) (lf 9371927891819419615318) (lf 614467) (lf 614467)) (node (lf 69826438324271) (lf 1125976880844750860) (lf 69826438324271) (lf 69826438324271)) (lf 3227987)) (node (node (lf 1417261) (lf 8043483061248158040088) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 141302814277652) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445145505848) (lf 16375513108) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3473789)))) (node (node (node (node (lf 22541666230281) (lf 810737552788455440) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189316623) (lf 9371657643955939688476) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 17248321572) (lf 14698569875) (lf 14698569875)) (node (lf 13946306041455445884986) (lf 111061009776666) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 783713206245908618) (lf 810737553727979550) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287311014) (lf 783718698971414568) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003676356763) (lf 1157560358258262098) (lf 138003676356763) (lf 138003676356763)) (node (lf 3285391) (lf 11140972582) (lf 3285391) (lf 3285391))) (node (node (lf 102815008792731) (lf 1144009973803499566) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 9298140896832749518900) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642281) (lf 1062924286098292744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 129749754937394) (lf 3457325) (lf 3457325))) (node (node (lf 1315075283132653602) (lf 1135026963804553306) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 12175328519692063694914) (lf 1157516372826439688) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846348531) (lf 108861181181966) (lf 16846348531) (lf 16846348531)) (lf 3260771))) (node (node (node (lf 1812045835) (lf 1144003925214478352) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 837755297430192156) (lf 3288719377) (lf 3288719377)) (node (lf 12618104422856315822150) (lf 1318962) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9298289549712696230074) (lf 8560181047596826542106) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 97316510998665) (lf 837761900606865448) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 6715425585324827770924) (lf 12416622761) (lf 12416622761)) (node (lf 8523604059) (lf 630578717978099720) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 16375513138) (lf 3293453) (lf 3293453))) (node (node (lf 33537051025429) (lf 100066497462326) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 9371909862027747311674) (lf 17114325151) (lf 17114325151)) (node (lf 8255299691) (lf 84671790792716) (lf 8255299691) (lf 8255299691)) (node (lf 3522875) (lf 1044946171607187530) (lf 3522875) (lf 3522875))) (node (node (lf 100066833784994) (lf 1144052854756982908) (lf 100066833784994) (lf 100066833784994)) (node (lf 1663117) (lf 1157552656979132428) (lf 1663117) (lf 1663117)) (node (lf 1135043461982863540) (lf 891790798927478798) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3441009))) (node (node (node (lf 1206988890464952330) (lf 1144003925751349272) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 16174686377) (lf 9372062967922403770396) (lf 16174686377) (lf 16174686377)) (node (lf 16577650887) (lf 1319022) (lf 16577650887) (lf 16577650887)) (node (lf 1153060609204256956) (lf 9224470999834437779482) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10671562899) (lf 94562832187427) (lf 10671562899) (lf 10671562899)) (node (lf 138001528610971) (lf 9372062976718496792620) (lf 138001528610971) (lf 138001528610971)) (node (lf 14966972575) (lf 7305604282303086018568) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 135253487173706) (lf 3424537) (lf 3424537))) (node (node (lf 10551816850933027127310) (lf 1080966176089964602) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548473) (lf 1144052852273938504) (lf 1548473) (lf 1548473)) (node (lf 139104127639725) (lf 129751768203276) (lf 139104127639725) (lf 139104127639725)) (lf 3457353)) (node (node (lf 128105521160359) (lf 8043618164838932889616) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858267791) (lf 88520216395790) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310421719) (lf 11006148628) (lf 140204310421719) (lf 140204310421719)) (lf 3449251))) (node (node (node (lf 43433863553039) (lf 963859940924637212) (lf 43433863553039) (lf 43433863553039)) (node (lf 103366442524836) (lf 7600896314765679738910) (lf 103366442524836) (lf 103366442524836)) (node (lf 67626206978131) (lf 945866983227408458) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153061708849987774) (lf 945846087204618276) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10330573028833030774804) (lf 819750794189783086) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107757) (lf 9150512897748741242926) (lf 8389107757) (lf 8389107757)) (node (lf 2105567) (lf 7305658325498614562824) (lf 2105567) (lf 2105567)) (node (lf 3522847) (lf 16375513198) (lf 3522847) (lf 3522847))) (node (node (lf 270365) (lf 981897979403911246) (lf 270365) (lf 270365)) (node (lf 1468216364308684866) (lf 9298239996915272777818) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 13503584176538449985582) (lf 78072707710990) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359063)) (node (node (lf 11068316686594672459788) (lf 7600869289869380583448) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436416017) (lf 137449758998548) (lf 5436416017) (lf 5436416017)) (node (lf 136905775554745) (lf 111055640870932) (lf 136905775554745) (lf 136905775554745)) (lf 3383707)))) (node (node (node (node (lf 1188972293469110281) (lf 79169669324816) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11142328850567662002190) (lf 6862963500321660567580) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1777875) (lf 11140382753) (lf 1777875) (lf 1777875)) (node (lf 140204713140459) (lf 10335666202) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1187857) (lf 89620801454110) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 9297996775047603634216) (lf 3825655833) (lf 3825655833)) (node (lf 138003407790235) (lf 1157562558757945448) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 1044926379994791974) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558603) (lf 837768491234181172) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228243487) (lf 9297996782744185028662) (lf 4228243487) (lf 4228243487)) (node (lf 1621357445551554600) (lf 8560181037701221892104) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162419) (lf 8560199086184591867974) (lf 3162419) (lf 3162419))) (node (node (lf 810742502202319010) (lf 1117024659922944112) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99740291233317385788735498) (lf 1044909887320236040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157)) (lf 3211625))) (node (node (node (lf 5033385995) (lf 774708756306296856) (lf 5033385995) (lf 5033385995)) (node (lf 7583703085) (lf 9150422815860589019164) (lf 7583703085) (lf 7583703085)) (node (lf 14564384979) (lf 17248600134) (lf 14564384979) (lf 14564384979)) (node (lf 68727329366109) (lf 9076689881661633511450) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7674638256168252850316) (lf 963862690173468712) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 7896017206044386557996) (lf 16711622825) (lf 16711622825)) (node (lf 6376054815) (lf 78074452492296) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 115462009143366) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280084) (lf 1080963977066709046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499769) (lf 9371927876426256826426) (lf 499769) (lf 499769)) (node (lf 16846266603) (lf 90169349013516) (lf 16846266603) (lf 16846266603)) (lf 3440961)) (node (node (lf 22542605918217) (lf 9371630615761105649680) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513037) (lf 1157509776159227918) (lf 15906513037) (lf 15906513037)) (node (lf 66528440148023) (lf 945833994456023054) (lf 66528440148023) (lf 66528440148023)) (lf 3539313))) (node (node (node (lf 9731940491) (lf 774708756574732316) (lf 9731940491) (lf 9731940491)) (node (lf 1378133375302656034) (lf 6641602572536254922782) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 8120901719) (lf 17248993398) (lf 8120901719) (lf 8120901719)) (node (lf 69827243663423) (lf 747687705479266340) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 14429708441) (lf 963864889196724268) (lf 14429708441) (lf 14429708441)) (node (lf 1126004373065261210) (lf 7600878309163263246382) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778321) (lf 9076491713382424199176) (lf 778321) (lf 778321)) (node (lf 3244315) (lf 14093762642) (lf 3244315) (lf 3244315))) (node (node (lf 10551960982613844549646) (lf 1135009369000796218) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1515697) (lf 9371909873022863589454) (lf 1515697) (lf 1515697)) (node (lf 16175177901) (lf 137448349712396) (lf 16175177901) (lf 16175177901)) (lf 3244363)) (node (node (lf 128104447385737) (lf 1143993478645612560) (lf 128104447385737) (lf 128104447385737)) (node (lf 122609439662223) (lf 1107974028549603342) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371822262) (lf 1044926379994693652) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3187075))) (node (node (node (lf 9961593097067841052682) (lf 1080949679992365084) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134153036538020) (lf 9150422816960100646942) (lf 134153036538020) (lf 134153036538020)) (node (lf 52232909840411) (lf 111058056986657) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056889) (lf 7748524313849688014884) (lf 1056889) (lf 1056889))) (node (node (lf 14564139161) (lf 927837191689322542) (lf 14564139161) (lf 14564139161)) (node (lf 12685107357) (lf 9371927869829187059758) (lf 12685107357) (lf 12685107357)) (node (lf 1777825) (lf 9127215112) (lf 1777825) (lf 1777825)) (node (lf 3260709) (lf 137455329034356) (lf 3260709) (lf 3260709))) (node (node (lf 1319069) (lf 1117005968225271886) (lf 1319069) (lf 1319069)) (node (lf 1687751) (lf 9372063014101892137072) (lf 1687751) (lf 1687751)) (node (lf 111225898279995991998988336) (lf 7453178238191565750286) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3490139)) (node (node (lf 130304007577765) (lf 6346391615862070296604) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448465) (lf 10335821850) (lf 14027448465) (lf 14027448465)) (node (lf 136905641107641) (lf 945864778902454292) (lf 136905641107641) (lf 136905641107641)) (lf 3506559))))) (node (node (node (node (node (lf 548875) (lf 734170311808974864) (lf 548875) (lf 548875)) (node (lf 846773498580074636) (lf 711654507863588892) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1522266157846519874) (lf 1157552657918656538) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2056315) (lf 1099008059235991572) (lf 2056315) (lf 2056315))) (node (node (lf 96217938927759) (lf 1134996726765027356) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258023) (lf 8043744273325080887326) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961290) (lf 1157560357721391178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105585) (lf 9003074047650059616292) (lf 2105585) (lf 2105585))) (node (node (lf 50029859676187) (lf 1116988373152940067) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 194620672196642) (lf 129751499767816) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309863) (lf 108859033698354) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 1080981569252753494) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 630578723279699976) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153054011597586608) (lf 738668407570071566) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3473761))) (node (node (node (lf 92369178460297) (lf 981874338628845584) (lf 92369178460297) (lf 92369178460297)) (node (lf 96768768655502) (lf 8043564128240474112028) (lf 96768768655502) (lf 96768768655502)) (node (lf 1761367) (lf 1157536166049300518) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 945840589646479386) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 82209907429036952849072140) (lf 1116982328389730334) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 8855364989270316662824) (lf 3825541145) (lf 3825541145)) (node (lf 1126020317460381850) (lf 1157560360539963508) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3547567) (lf 1125991174495911974) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 1080962877555081268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 9372062982216054931510) (lf 12819325087) (lf 12819325087)) (node (lf 16108036264) (lf 9076842994153359736840) (lf 16108036264) (lf 16108036264)) (node (lf 3391797) (lf 9224317901636362715206) (lf 3391797) (lf 3391797))) (node (node (lf 30239724216359) (lf 1144046255204073507) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 1125988426656464904) (lf 14698504331) (lf 14698504331)) (node (lf 204517485223988) (lf 891790796242960398) (lf 204517485223988) (lf 204517485223988)) (lf 3244397))) (node (node (node (lf 13624270987) (lf 89620398800920) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 8043708243428550230044) (lf 11879702697) (lf 11879702697)) (node (lf 14967038163) (lf 17248698450) (lf 14967038163) (lf 14967038163)) (node (lf 114852675792886373586534460) (lf 9224317877447106904090) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14161240211) (lf 1144006672784883747) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 8043618180232095678508) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070927) (lf 9126969352) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 135253218738246) (lf 3178773) (lf 3178773))) (node (node (lf 103364831715482) (lf 102259413770298) (lf 103364831715482) (lf 103364831715482)) (node (lf 1056817) (lf 9372080998813587701818) (lf 1056817) (lf 1056817)) (node (lf 68727060930605) (lf 8560036924712169029644) (lf 68727060930605) (lf 68727060930605)) (lf 3162439)) (node (node (lf 57727649128457) (lf 8043483056850111528976) (lf 57727649128457) (lf 57727649128457)) (node (lf 43435743043599) (lf 9529729038) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684415537855774774) (lf 1107963581578461198) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3211639))) (node (node (node (lf 11611119757) (lf 819740898585133084) (lf 11611119757) (lf 11611119757)) (node (lf 29140480991253) (lf 783713201413275678) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777879) (lf 141300800766002) (lf 1777879) (lf 1777879)) (node (lf 115457138711704186097745982) (lf 127554355527716) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14429905055) (lf 1116987276527599660) (lf 14429905055) (lf 14429905055)) (node (lf 4094124077) (lf 9297996778346138517550) (lf 4094124077) (lf 4094124077)) (node (lf 1056857) (lf 7453223270889304653832) (lf 1056857) (lf 1056857)) (node (lf 3490077) (lf 15570157672) (lf 3490077) (lf 3490077))) (node (node (lf 122606218076303) (lf 119857706909768) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 9372081009808703979598) (lf 2105505) (lf 2105505)) (node (lf 69826572574799) (lf 891789699415851020) (lf 69826572574799) (lf 69826572574799)) (lf 3457359)) (node (node (lf 8560081976655523119240) (lf 6862891440528599253016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 999913480378695822) (lf 2105364) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528440393833) (lf 15570108436) (lf 66528440393833) (lf 66528440393833)) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 756694357259911184) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 8855148809891132719132) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 747687700647411745) (lf 14698602707) (lf 14698602707)) (node (lf 69827243630651) (lf 747682207921127450) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 113810124955787) (lf 756694358199435294) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292327) (lf 9371927861033094037534) (lf 12819292327) (lf 12819292327)) (node (lf 122610245066907) (lf 1157554860700041298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 115459861659686) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 1135002774548742190) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 8855364995867386429492) (lf 4228341815) (lf 4228341815)) (node (lf 16242262178) (lf 137448081276936) (lf 16242262178) (lf 16242262178)) (node (lf 3506473) (lf 1098989367538040882) (lf 3506473) (lf 3506473))) (node (node (lf 1351717) (lf 1080983764853276707) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 738665108095639560) (lf 1663051) (lf 1663051)) (node (lf 16577896691) (lf 8560036925811680657422) (lf 16577896691) (lf 16577896691)) (lf 3162467))) (node (node (node (lf 92369178460297) (lf 1116971880478695440) (lf 92369178460297) (lf 92369178460297)) (node (lf 1450033) (lf 8043591149838238384156) (lf 1450033) (lf 1450033)) (node (lf 65426781003847) (lf 1157560355305472038) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372081034555501134010) (lf 1125984577425653786) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 97316511015053) (lf 783718705078321192) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639145) (lf 9372026945722454507560) (lf 12416639145) (lf 12416639145)) (node (lf 1826911) (lf 6051162634893771505672) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 15570108466) (lf 3260681) (lf 3260681))) (node (node (lf 8043618172539877081226) (lf 1144013272338382900) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 9371873833230728282170) (lf 17114325175) (lf 17114325175)) (node (lf 7449976939) (lf 747674506507747340) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 9224434995226674561094) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 1144050653250650147) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513099) (lf 9395511308) (lf 15906513099) (lf 15906513099)) (node (lf 139104933028021) (lf 7453376396575170412558) (lf 139104933028021) (lf 139104933028021)) (lf 3309935))) (node (node (node (lf 15944059559947) (lf 1080953530968047640) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686289) (lf 9298140883638609985564) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068487) (lf 15839010924) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606975724) (lf 9003074042152501477402) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1243022086335823893) (lf 819749701120606252) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 94905178124558541550665754) (lf 9371927868729675431980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587351) (lf 1107960283042840584) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 129755928952906) (lf 3293461) (lf 3293461))) (node (node (lf 34636696870927) (lf 963872580610580538) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 1135026961187029064) (lf 1564849) (lf 1564849)) (node (lf 16175177963) (lf 111060070252556) (lf 16175177963) (lf 16175177963)) (lf 3342663)) (node (node (lf 101716168335525) (lf 8043492064049366286352) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 945844441963970574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140204444672215) (lf 1098962979258581012) (lf 140204444672215) (lf 140204444672215)) (lf 3375481))) (node (node (node (lf 43431850270731) (lf 89620667236380) (lf 43431850270731) (lf 43431850270731)) (node (lf 93091568025198314593337380) (lf 6863008537417445982238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777817) (lf 141304022384690) (lf 1777817) (lf 1777817)) (node (lf 1153061709118619870) (lf 135250937036836) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 117659959279768) (lf 810743593928343587) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094074909) (lf 1116988373153153070) (lf 4094074909) (lf 4094074909)) (node (lf 106390194915959185433296928) (lf 9002749773083725561864) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440927) (lf 134156257230956) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627843104910) (lf 138549404860488) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 680003) (lf 9150666042126304673878) (lf 680003) (lf 680003)) (node (lf 61030076637231) (lf 9529622542) (lf 61030076637231) (lf 61030076637231)) (lf 3277139)) (node (node (lf 33538124849165) (lf 6862900447727854010392) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965263) (lf 10805428244) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955257345633878072) (lf 16509747220) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 3506557)))) (node (node (node (node (lf 40133852274697) (lf 819744752043212816) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060967) (lf 6862945485923151052828) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309182611) (lf 141298250432548) (lf 16309182611) (lf 16309182611)) (node (lf 13946297033705294348346) (lf 115459056353306) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 927828394321764490) (lf 819744752982736926) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515577) (lf 8855220874082240544808) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 1157562557281550418) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 134151559610406) (lf 3293443) (lf 3293443))) (node (node (lf 120407194837147) (lf 1144009971319988270) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 9371927873127721943092) (lf 4228309039) (lf 4228309039)) (node (lf 62129453998121) (lf 74774173073416) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506477) (lf 1099008059235991602) (lf 3506477) (lf 3506477))) (node (node (lf 1315079681179164706) (lf 1135026961187029059) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 12175256455500754599946) (lf 9127075848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 111060204470286) (lf 16577880275) (lf 16577880275)) (lf 3309923))) (node (node (node (lf 5033271307) (lf 734172511369134104) (lf 5033271307) (lf 5033271307)) (node (lf 7583703087) (lf 7600896313666168111132) (lf 7583703087) (lf 7583703087)) (node (lf 12618104422856248672326) (lf 2105394) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372076526007534436538) (lf 8707755000186771390490) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 114910844559497) (lf 92369916067880) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 6376087583) (lf 8559919828922833928200) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 16509747250) (lf 3211535) (lf 3211535))) (node (node (lf 51129237069845) (lf 927841589735833654) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 8855419042361449857082) (lf 516153) (lf 516153)) (node (lf 7449960523) (lf 693631311784656908) (lf 7449960523) (lf 7449960523)) (node (lf 3350935) (lf 1098989367538335818) (lf 3350935) (lf 3350935))) (node (node (lf 100067236438178) (lf 5756068777307456864272) (lf 100067236438178) (lf 100067236438178)) (node (lf 15906463885) (lf 141296640311308) (lf 15906463885) (lf 15906463885)) (node (lf 2023543) (lf 7748542316153569624078) (lf 2023543) (lf 2023543)) (lf 3457393))) (node (node (node (lf 1206988891270258698) (lf 734173611149213724) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16174686353) (lf 9372080982320913285148) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571270) (lf 2105454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 9224480007033692536858) (lf 2089087) (lf 2089087))) (node (node (lf 12282175635) (lf 94568939323436) (lf 12282175635) (lf 12282175635)) (node (lf 104466222637210) (lf 9372080991117006307372) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114587295) (lf 8559982879317617229832) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 137452510462026) (lf 3473689) (lf 3473689))) (node (node (lf 10551960966121102983182) (lf 1116994973108994106) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1548465) (lf 8043744299713359953998) (lf 1548465) (lf 1548465)) (node (lf 15906726061) (lf 9396142092) (lf 15906726061) (lf 15906726061)) (lf 3490121)) (node (node (lf 128104447402121) (lf 9371783738148436525072) (lf 128104447402121) (lf 128104447402121)) (node (lf 122609439695047) (lf 78073983516686) (lf 122609439695047) (lf 122609439695047)) (node (lf 135805995245751) (lf 891802890870751252) (lf 135805995245751) (lf 135805995245751)) (lf 3473785))) (node (node (node (lf 25840603750411) (lf 963856087936163868) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098981675520925860) (lf 7896044219945569435678) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51133398278171) (lf 1157540566511796298) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105473) (lf 1044925280483164196) (lf 2105473) (lf 2105473))) (node (node (lf 10330573028833030774792) (lf 837765199141748782) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 9371873826633658515502) (lf 8389107741) (lf 8389107741)) (node (lf 1826977) (lf 7453232278088559411208) (lf 1826977) (lf 1826977)) (node (lf 3178789) (lf 16509747310) (lf 3178789) (lf 3178789))) (node (node (lf 270361) (lf 1080977167783411747) (lf 270361) (lf 270361)) (node (lf 1468220762355195970) (lf 9372026973210245202010) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1974385) (lf 1098956382188765198) (lf 1974385) (lf 1974385)) (lf 3424599)) (node (node (lf 11068532865974057410572) (lf 8043618169236979400728) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965201) (lf 738678859909857306) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 115454224252948) (lf 136905775456473) (lf 136905775456473)) (lf 3408255)))) (node (node (node (node (lf 1188989885655154697) (lf 89619861930000) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 97318524477583) (lf 8043555121041219354652) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449555) (lf 11141390374) (lf 16443449555) (lf 16443449555)) (node (lf 140204713140443) (lf 134150754304026) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 9346855575561) (lf 927831144039825438) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639543) (lf 9371783751342576058408) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967331868874) (lf 141303082762348) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 7453376409769309945894) (lf 3416479) (lf 3416479))) (node (node (lf 120409073885339) (lf 98966985834548) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 1144014369366540342) (lf 8523341871) (lf 8523341871)) (node (lf 1621361843598065704) (lf 891787500392595464) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195187) (lf 9002920943954426413126) (lf 3195187) (lf 3195187))) (node (node (lf 94569275629730) (lf 1117024657037197379) (lf 94569275629730) (lf 94569275629730)) (node (lf 14698537163) (lf 1157552656710696968) (lf 14698537163) (lf 14698537163)) (node (lf 68727597867061) (lf 9530359822) (lf 68727597867061) (lf 68727597867061)) (lf 3228009))) (node (node (node (lf 9597722763) (lf 783715955561054232) (lf 9597722763) (lf 9597722763)) (node (lf 3288670225) (lf 9297996768450533867548) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415303) (lf 13556596769) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419804) (lf 9224263834251578359834) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7674638256168252850312) (lf 981877088682983464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 8043591158634331406380) (lf 16711622809) (lf 16711622809)) (node (lf 8523604047) (lf 8559928836122088685576) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 127556637229126) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 1116992774085738550) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 9298239979323086733370) (lf 499761) (lf 499761)) (node (lf 15906726091) (lf 8560027917512914272268) (lf 15906726091) (lf 15906726091)) (lf 3473729)) (node (node (lf 57727112241189) (lf 5829873768000938803216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1941645) (lf 738678859104550926) (lf 1941645) (lf 1941645)) (node (lf 69826975031351) (lf 1044913186258354190) (lf 69826975031351) (lf 69826975031351)) (lf 3178869))) (node (node (node (lf 95118293049483) (lf 774704902311346204) (lf 95118293049483) (lf 95118293049483)) (node (lf 1378133375436873762) (lf 6862963501421172195358) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5973401625) (lf 16778215457) (lf 5973401625) (lf 5973401625)) (node (lf 69826975227999) (lf 11006263332) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14429905049) (lf 981879287706239020) (lf 14429905049) (lf 14429905049)) (node (lf 137451571470490) (lf 8855256906177794457646) (lf 137451571470490) (lf 137451571470490)) (node (lf 778273) (lf 6125057697579801018376) (lf 778273) (lf 778273)) (node (lf 3293467) (lf 134154512400466) (lf 3293467) (lf 3293467))) (node (node (lf 10671579279) (lf 1144016570873266234) (lf 10671579279) (lf 10671579279)) (node (lf 1515681) (lf 9371927887421373104206) (lf 1515681) (lf 1515681)) (node (lf 16980484269) (lf 909804095509250060) (lf 16980484269) (lf 16980484269)) (lf 3260747)) (node (node (lf 128104984289417) (lf 9372026932528314974224) (lf 128104984289417) (lf 128104984289417)) (node (lf 999913480378728646) (lf 1157560353694859278) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1117028513516011702) (lf 409620) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3219847))) (node (node (node (lf 9961593105863934074890) (lf 1080953531236483100) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1098981675520925860) (lf 9297996769550045495326) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 67626072694859) (lf 111059332350026) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056881) (lf 891802893555384356) (lf 1056881) (lf 1056881))) (node (node (lf 972878685320454280) (lf 963865988708352046) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 2105553) (lf 108860778528776) (lf 2105553) (lf 2105553)) (node (lf 3309861) (lf 137455463252086) (lf 3309861) (lf 3309861))) (node (node (lf 1319065) (lf 1135020366734786638) (lf 1319065) (lf 1319065)) (node (lf 1753287) (lf 9372081028500401651824) (lf 1753287) (lf 1753287)) (node (lf 111225898279995991730552880) (lf 8559982882616152113166) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3318163)) (node (node (lf 130304007577741) (lf 6420178592157042720796) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974481) (lf 17248239642) (lf 1974481) (lf 1974481)) (node (lf 9445854497302812360920) (lf 108859033698324) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 3539327))))) (node (node (node (node (node (lf 141841429446666) (lf 734172510832263184) (lf 141841429446666) (lf 141841429446666)) (node (lf 1062952877965025444) (lf 7600770212876601507868) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 185823237136450) (lf 141297579835418) (lf 185823237136450) (lf 185823237136450)) (node (lf 69827377979483) (lf 90170288537626) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 113810124972175) (lf 1134992876326379548) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544570728486) (lf 8855419026968287068190) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 104576584825608357357961242) (lf 1157562556744679498) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 11140481062) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442059) (lf 1116988376039227438) (lf 50029725442059) (lf 50029725442059)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 9127706632) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 1098987168514752562) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 1117010366271782998) (lf 417827) (lf 417827)) (node (lf 12101460473106039095304) (lf 1157502079175065608) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1153054011597390000) (lf 8560027918612425900046) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3490145))) (node (node (node (lf 10201727113) (lf 1080953530431176720) (lf 10201727113) (lf 10201727113)) (node (lf 104465417232526) (lf 9371729701549977747484) (lf 104465417232526) (lf 104465417232526)) (node (lf 48934106587207) (lf 945847192018108454) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204578791643) (lf 1062934181702942746) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 82209907429036952849072136) (lf 1134996726899245086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 9150512894450206359592) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 1126035157578367094) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 13288128562) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539944263826) (lf 1080962874132160564) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 17114325179) (lf 981886979388538938) (lf 17114325179) (lf 17114325179)) (node (lf 16644907176) (lf 78074720927756) (lf 16644907176) (lf 16644907176)) (node (lf 3359031) (lf 8707908146763358076998) (lf 3359031) (lf 3359031))) (node (node (lf 1324083581899038754) (lf 1144046257687216240) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 15772246155) (lf 1157503178955145228) (lf 15772246155) (lf 15772246155)) (node (lf 16980549875) (lf 909805195020877838) (lf 16980549875) (lf 16980549875)) (lf 3211631))) (node (node (node (lf 13624369291) (lf 927831143637172248) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 9371873816738053865500) (lf 11879702673) (lf 11879702673)) (node (lf 135804116164807) (lf 15570575464) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245805) (lf 9076843004048964386842) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004497941) (lf 1144006675268616232) (lf 29139004497941) (lf 29139004497941)) (node (lf 67624193450011) (lf 9371783753541599313964) (lf 67624193450011) (lf 67624193450011)) (node (lf 17114587355) (lf 74770146295816) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 137452242026566) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228684) (lf 927843788759089210) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96718788214909369626001440) (lf 1080977167783411784) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1639378441600868458) (lf 8707610877302113878028) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3211591)) (node (node (lf 89464347826477860678582280) (lf 9371648630159615164432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 61028197556239) (lf 9530515470) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204444672243) (lf 10334978068) (lf 140204444672243) (lf 140204444672243)) (lf 3252619))) (node (node (node (lf 774704907479523466) (lf 837759151358033948) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 64324987412517) (lf 8043564129339985739806) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885015) (lf 141301337702450) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711701987074490430) (lf 129753378816036) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100066162573458) (lf 1135001675037114412) (lf 100066162573458) (lf 100066162573458)) (node (lf 4094124061) (lf 9371783754641110941742) (lf 4094124061) (lf 4094124061)) (node (lf 729121) (lf 7748371176069194350600) (lf 729121) (lf 729121)) (node (lf 3522845) (lf 135255500439656) (lf 3522845) (lf 3522845))) (node (node (lf 122608365592731) (lf 131948912115747) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445588753034933305504) (lf 8855419057754612645974) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 69826572574767) (lf 9002902897670079692812) (lf 69826572574767) (lf 69826572574767)) (lf 3162451)) (node (node (lf 8560118005452542083208) (lf 702645109585575960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 999912930287337614) (lf 111061479538708) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077753) (lf 15838576660) (lf 66528306077753) (lf 66528306077753)) (lf 3391869)))) (node (node (node (node (lf 10872832138) (lf 774708755769425936) (lf 10872832138) (lf 10872832138)) (node (lf 8707709976289488437388) (lf 9150296715071022415900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1157516374705487908) (lf 14430134419) (lf 14430134419)) (node (lf 69827243499579) (lf 10335174682) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113811198697611) (lf 774708756708950046) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577454263) (lf 9372026940224896368670) (lf 16577454263) (lf 16577454263)) (node (lf 138003676356811) (lf 115459526344786) (lf 138003676356811) (lf 138003676356811)) (node (lf 3252619) (lf 127554489745446) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707979) (lf 1135002771931029550) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341807) (lf 9150512901047276126260) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 945830694041829384) (lf 1908841) (lf 1908841)) (node (lf 3522857) (lf 1044950569250865202) (lf 3522857) (lf 3522857))) (node (node (lf 29140078370853) (lf 1080983768276009050) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 1157515273314795528) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846332147) (lf 747675610851360782) (lf 16846332147) (lf 16846332147)) (lf 3195235))) (node (node (node (lf 1138699) (lf 1134996725959720976) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 6863008536317934354460) (lf 3288719405) (lf 3288719405)) (node (lf 103367511432038939215151174) (lf 1157562554328760358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372081034555501002938) (lf 7453376403172240179226) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 114908697059469) (lf 810740302842593320) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 6641611587432091074604) (lf 12416639129) (lf 12416639129)) (node (lf 6376087639) (lf 6124949611188743929864) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 15838576690) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 1144013269854871604) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 8043744288718243676218) (lf 12819226783) (lf 12819226783)) (node (lf 8255283307) (lf 9395404812) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 1098987168515080262) (lf 3391803) (lf 3391803))) (node (node (lf 819750800968704162) (lf 1144050655733727352) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14027415693) (lf 17248124940) (lf 14027415693) (lf 14027415693)) (node (lf 16712114357) (lf 7748524301755060109326) (lf 16712114357) (lf 16712114357)) (lf 3375473))) (node (node (node (lf 24740957921293) (lf 1116982327987077144) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 9371927859933582409756) (lf 16174686381) (lf 16174686381)) (node (lf 14967038151) (lf 17248911468) (lf 14967038151) (lf 14967038151)) (node (lf 1153060609606975676) (lf 1125984577426145306) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 151736094490645) (lf 837764099630121004) (lf 151736094490645) (lf 151736094490645)) (node (lf 11585104751533025091610) (lf 9372026947921477763116) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14967038111) (lf 84671522357256) (lf 14967038111) (lf 14967038111)) (node (lf 3326229) (lf 13556891722) (lf 3326229) (lf 3326229))) (node (node (lf 52228882915343) (lf 981886984287633466) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 1144034160575987784) (lf 1564833) (lf 1564833)) (node (lf 132507057873069) (lf 115458116829196) (lf 132507057873069) (lf 132507057873069)) (lf 3408201)) (node (node (lf 92919941079177) (lf 6641602564839673528336) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858300615) (lf 1044923633766301710) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672183) (lf 1107970178647539732) (lf 140204444672183) (lf 140204444672183)) (lf 3408249))) (node (node (node (lf 25840603766799) (lf 927827290380066844) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 8043600158137004769310) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711884953) (lf 1157536168196784198) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 137449960325156) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117659959279762) (lf 810743601377476654) (lf 117659959279762) (lf 117659959279762)) (node (lf 8389107765) (lf 1144009971320029230) (lf 8389107765) (lf 8389107765)) (node (lf 1827033) (lf 9076536749378697986056) (lf 1827033) (lf 1827033)) (node (lf 3473695) (lf 135255768875116) (lf 3473695) (lf 3473695))) (node (node (lf 1318945) (lf 139648916504648) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9372026971011221946454) (lf 1630279) (lf 1630279)) (node (lf 69826438094895) (lf 78068681179150) (lf 69826438094895) (lf 69826438094895)) (lf 3293523)) (node (node (lf 59926403915789) (lf 8043492068447412797464) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465169) (lf 17247879188) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554793) (lf 16778215444) (lf 136905775554793) (lf 136905775554793)) (lf 3539325)))) (node (node (node (node (lf 40134926016521) (lf 837759150552727568) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637770711055) (lf 8043537106642709839900) (lf 34637770711055) (lf 34637770711055)) (node (lf 133605361344659) (lf 1157552658589745188) (lf 133605361344659) (lf 133605361344659)) (node (lf 13946306040904549089338) (lf 127553684439066) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 927837190414786698) (lf 837759151492251678) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655861) (lf 9150368779262130241576) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 1157560359734657128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3318163) (lf 135251071254566) (lf 3318163) (lf 3318163))) (node (node (lf 102814874558611) (lf 819754099167117364) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 9372026952319524274228) (lf 4228309023) (lf 4228309023)) (node (lf 66527500509225) (lf 1098953083654127624) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 137447141654578) (lf 3359023) (lf 3359023))) (node (node (lf 1315079681447600162) (lf 1144034163059310682) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 12175328513094792527882) (lf 17248092168) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 115458251046926) (lf 16846315731) (lf 16846315731)) (lf 3342691))) (node (node (node (lf 1812062219) (lf 734173610880778264) (lf 1812062219) (lf 1812062219)) (node (lf 3288703017) (lf 8043618171436002656284) (lf 3288703017) (lf 3288703017)) (node (lf 119311441748167) (lf 13288128545) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 891797395997245466) (lf 2072701) (lf 2072701))) (node (node (lf 6493974569610265067656) (lf 927833887449874467) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622837) (lf 810742495758942252) (lf 16711622837) (lf 16711622837)) (node (lf 6376054863) (lf 8707493781512778776584) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 16778215474) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025421) (lf 963870386754863158) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 9150566947541339553850) (lf 516145) (lf 516145)) (node (lf 8255266891) (lf 693631315811188748) (lf 8255266891) (lf 8255266891)) (node (lf 3375425) (lf 9224471026222716846154) (lf 3375425) (lf 3375425))) (node (node (lf 1384489) (lf 5829855753602429288464) (lf 1384489) (lf 1384489)) (node (lf 1941713) (lf 1157560353560641548) (lf 1941713) (lf 1941713)) (node (lf 69827109511255) (lf 8560199055398266290190) (lf 69827109511255) (lf 69827109511255)) (lf 3482023))) (node (node (node (lf 1206988891270283277) (lf 711654507528044572) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 32439284441139) (lf 6862945487022662680606) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777753) (lf 17248977012) (lf 1777753) (lf 1777753)) (node (lf 69827243729007) (lf 91270471270436) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14429659283) (lf 927836086473162787) (lf 14429659283) (lf 14429659283)) (node (lf 137451705696443) (lf 9371756733043346669614) (lf 137451705696443) (lf 137451705696443)) (node (lf 9371950412022486253726) (lf 693629116787933192) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490073) (lf 127557442535506) (lf 3490073) (lf 3490073))) (node (node (lf 10551960982613844549658) (lf 1116994970222878778) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1548449) (lf 8855401038958056620110) (lf 1548449) (lf 1548449)) (node (lf 16980517101) (lf 134149814779916) (lf 16980517101) (lf 16980517101)) (lf 3162443)) (node (node (lf 97318121808009) (lf 927820693310603280) (lf 97318121808009) (lf 97318121808009)) (node (lf 113813078204559) (lf 1098956383061966862) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310192311) (lf 1062939679260966932) (lf 140204310192311) (lf 140204310192311)) (lf 3506553))) (node (node (node (lf 43433863667727) (lf 981874339434151964) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036562613) (lf 8043618172535514284062) (lf 134153036562613) (lf 134153036562613)) (node (lf 51133398212635) (lf 1157552661139882058) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056895) (lf 1062939679261081636) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107194376) (lf 95668450951214) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 8855419035764380090414) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 8560036922513145774088) (lf 1777873) (lf 1777873)) (node (lf 3195173) (lf 16778215534) (lf 3195173) (lf 3195173))) (node (node (lf 270353) (lf 1080977171206242382) (lf 270353) (lf 270353)) (node (lf 1468220762757849154) (lf 9298276025712291807322) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 62129856946281) (lf 84671925010446) (lf 62129856946281) (lf 62129856946281)) (lf 3539287)) (node (node (lf 90673421238059478307602444) (lf 9372026936926361485336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712335) (lf 10335035418) (lf 1712335) (lf 1712335)) (node (lf 136905775456441) (lf 129749620244500) (lf 136905775456441) (lf 136905775456441)) (lf 3441023)))) (node (node (node (node (lf 1188989886728896521) (lf 79169669586960) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 105015105872015) (lf 9297933718055750565916) (lf 105015105872015) (lf 105015105872015)) (node (lf 2007251) (lf 11141128230) (lf 2007251) (lf 2007251)) (node (lf 140204713140411) (lf 135250265948186) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 26939175854093) (lf 963859941058854942) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825639465) (lf 927833887450136616) (lf 3825639465) (lf 3825639465)) (node (lf 999919527894007962) (lf 1126029660020228204) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3449251) (lf 891803993067012134) (lf 3449251) (lf 3449251))) (node (node (lf 120407194820747) (lf 927840490224205876) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 9298140897932261146678) (lf 8523341855) (lf 8523341855)) (node (lf 136905372803241) (lf 8560199052099731406856) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277107) (lf 9076707920249398837318) (lf 3277107) (lf 3277107))) (node (node (lf 98967322140834) (lf 1135039055815114787) (lf 98967322140834) (lf 98967322140834)) (node (lf 15772278987) (lf 88519813742600) (lf 15772278987) (lf 15772278987)) (node (lf 204517485248629) (lf 134149948997646) (lf 204517485248629) (lf 204517485248629)) (lf 3309929))) (node (node (node (lf 10403029131) (lf 810737553325326360) (lf 10403029131) (lf 10403029131)) (node (lf 7583703081) (lf 9371783744745506291740) (lf 7583703081) (lf 7583703081)) (node (lf 16577667287) (lf 17248632906) (lf 16577667287) (lf 16577667287)) (node (lf 114852675792889672658419772) (lf 9224281848650087874586) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7674638256168252833928) (lf 1080956280485314600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9150418326558640242840) (lf 8855247897879028072492) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6375989279) (lf 639585921259388936) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 129755660517446) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736230924) (lf 1135007172595253302) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 9372026955618059157562) (lf 466993) (lf 466993)) (node (lf 16846250187) (lf 8707601870102859120652) (lf 16846250187) (lf 16846250187)) (lf 3506497)) (node (node (lf 57727112241161) (lf 6862891436130552741904) (lf 57727112241161) (lf 57727112241161)) (node (lf 129756332376204) (lf 738668412871671822) (lf 129756332376204) (lf 129756332376204)) (node (lf 1684415537923154006) (lf 1062927584767868942) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3277173))) (node (node (node (lf 95118293082253) (lf 783715955829489692) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 8043555122140730982430) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 16778535034) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634747998) (lf 108862657576996) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12282224787) (lf 981879282807103532) (lf 12282224787) (lf 12282224787)) (node (lf 137451705688218) (lf 9150404811357684154414) (lf 137451705688218) (lf 137451705688218)) (node (lf 761945) (lf 90169080578056) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 135254024044626) (lf 3375389) (lf 3375389))) (node (node (lf 12819095707) (lf 113254932742179) (lf 12819095707) (lf 12819095707)) (node (lf 2105529) (lf 9150666037728258162766) (lf 2105529) (lf 2105529)) (node (lf 1135039063399415980) (lf 76973196328972) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3293515)) (node (node (lf 128105521160329) (lf 9372062961325334003728) (lf 128105521160329) (lf 128105521160329)) (node (lf 8191291231262545068174) (lf 1157562552718147598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144050661371592886) (lf 13288128532) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3244411))) (node (node (node (lf 9961593105864873598986) (lf 1080949679992627228) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1499191) (lf 9371783745845017919518) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 141300801060938) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105599) (lf 9002902910864219226148) (lf 2105599) (lf 2105599))) (node (node (lf 1269787) (lf 981880387217866798) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 1712289) (lf 111059801817096) (lf 1712289) (lf 1712289)) (node (lf 3326245) (lf 909835981346619442) (lf 3326245) (lf 3326245))) (node (node (lf 1319057) (lf 1144027563506122787) (lf 1319057) (lf 1319057)) (node (lf 14362984647) (lf 9372081032898448162936) (lf 14362984647) (lf 14362984647)) (node (lf 111225898279994892218925104) (lf 693632415322816526) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3375457)) (node (node (lf 103915460010125) (lf 6641539521041959993372) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712273) (lf 891797397272313882) (lf 1712273) (lf 1712273)) (node (lf 9445854497302812229816) (lf 1098987168514752532) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 94568939282476))))) (node (node (node (node (node (lf 1204363) (lf 734173610343907344) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 7895918118056491204636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 185823505571906) (lf 1157560354500165658) (lf 185823505571906) (lf 185823505571906)) (node (lf 69827377979451) (lf 9076536759274302636058) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 113811198713999) (lf 1144003926019784732) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639143) (lf 9150566932148176764958) (lf 12416639143) (lf 12416639143)) (node (lf 122610245066955) (lf 1044950573076250706) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 1116988373153112110) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 8043618184630142189620) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283)) (node (lf 3424553) (lf 1044946171204288562) (lf 3424553) (lf 3424553))) (node (node (lf 1351843) (lf 1135024764781297750) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 725157614459142152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1153054011328954544) (lf 738668411596603406) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3514795))) (node (node (node (lf 11275468937) (lf 1080943082922860560) (lf 11275468937) (lf 11275468937)) (node (lf 855780697969049742) (lf 6862999529118679597084) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232641470535) (lf 1044926379994693665) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204578660539) (lf 1098962979258777626) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 82209907429036952849055752) (lf 1144003926154002462) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 9298140890235679752232) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 1157562559697469558) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 13556596786) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263818) (lf 1116991674574110772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292335) (lf 8855364999165921312826) (lf 12819292335) (lf 12819292335)) (node (lf 136355549880488) (lf 639588120282644492) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506487) (lf 1044943972583931974) (lf 3506487) (lf 3506487))) (node (node (lf 1324087979945549858) (lf 1135043453861691427) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1053962173398212746) (lf 76974471151628) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104664576181) (lf 78072707956750) (lf 139104664576181) (lf 139104664576181)) (lf 3244399))) (node (node (node (lf 909811796654784651) (lf 963859940656201752) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16174686383) (lf 8855419025868775440412) (lf 16174686383) (lf 16174686383)) (node (lf 14430134471) (lf 17248878696) (lf 14430134471) (lf 14430134471)) (node (lf 139105067245757) (lf 9224416956638909235226) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1243022086335823893) (lf 783720904101576748) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 67623924949019) (lf 9371873825534146887724) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967070879) (lf 1044909887320129544) (lf 14967070879) (lf 14967070879)) (node (lf 3227925) (lf 115462277578826) (lf 3227925) (lf 3227925))) (node (node (lf 103364831715468) (lf 927843783054745658) (lf 103364831715468) (lf 103364831715468)) (node (lf 1564861) (lf 1117005965339246664) (lf 1564861) (lf 1564861)) (node (lf 1639371844329750572) (lf 9395650572) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3227975)) (node (node (lf 89464347826477860678565896) (lf 6862900443329807499280) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 61028197523471) (lf 17248141326) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905775538391) (lf 891797393312530452) (lf 136905775538391) (lf 136905775538391)) (lf 3277175))) (node (node (node (lf 1171471) (lf 837755297094647836) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 6862999530218191224862) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384921) (lf 141302814277682) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889951) (lf 11006754852) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 117658348617874) (lf 1135001672419401772) (lf 117658348617874) (lf 117658348617874)) (node (lf 8389107771) (lf 927837185985019950) (lf 8389107771) (lf 8389107771)) (node (lf 1056849) (lf 8560027915313891016712) (lf 1056849) (lf 1056849)) (node (lf 3359007) (lf 137454523727976) (lf 3359007) (lf 3359007))) (node (node (lf 12819095695) (lf 131952334995528) (lf 12819095695) (lf 12819095695)) (node (lf 581699) (lf 9298140915524447191126) (lf 581699) (lf 581699)) (node (lf 62129856700463) (lf 9076842996352382992396) (lf 62129856700463) (lf 62129856700463)) (lf 3195219)) (node (node (lf 8560118009301034123400) (lf 7600761203478323494936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1712209) (lf 141301337702420) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 901140) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3416479)))) (node (node (node (node (lf 1122313) (lf 783715955024183312) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 9297870667660967264284) (lf 1433647) (lf 1433647)) (node (lf 16309248211) (lf 11006148641) (lf 16309248211) (lf 16309248211)) (node (lf 13946306041455445885018) (lf 108861986488346) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 113811198828687) (lf 783715955963707422) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388711) (lf 6641602578033813061672) (lf 16577388711) (lf 16577388711)) (node (lf 122610245001371) (lf 1157559258746617938) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 129753513033766) (lf 3260675) (lf 3260675))) (node (node (lf 10404369013426366930954) (lf 1144009971319816227) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228341791) (lf 9150566944242804670516) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642313) (lf 1044909887320375304) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 1098993765584617522) (lf 3391789) (lf 3391789))) (node (node (lf 10773132750418941878306) (lf 1117012565295038554) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 50033081278475) (lf 747672307484598280) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662547) (lf 9529868302) (lf 16443662547) (lf 16443662547)) (lf 3228003))) (node (node (node (lf 1006739467) (lf 1134986279256612880) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 8043600157037493141532) (lf 3288719401) (lf 3288719401)) (node (lf 12618104422856315822162) (lf 409633) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372081034554964132026) (lf 7748524308352129875994) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 114908697059465) (lf 819747502097350696) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 9371729710346070769708) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 76974940848136) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 901170) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 837769597188259894) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 9298122885732774887482) (lf 17114325167) (lf 17114325167)) (node (lf 7315742795) (lf 1098955282677137420) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 1126008766681956422) (lf 3506491) (lf 3506491))) (node (node (lf 95668787273890) (lf 1144050653250650179) (lf 95668787273890) (lf 95668787273890)) (node (lf 1941707) (lf 1157540562351046668) (lf 1941707) (lf 1941707)) (node (lf 16980549813) (lf 8560181040999756775438) (lf 16980549813) (lf 16980549813)) (lf 3408241))) (node (node (node (lf 9887652997286160605194) (lf 1134996726496591896) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11879653521) (lf 9372026939125384740892) (lf 11879653521) (lf 11879653521)) (node (lf 16577716439) (lf 901153) (lf 16577716439) (lf 16577716439)) (node (lf 1153060609606910140) (lf 9076897047244492931098) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 151736094523413) (lf 837764093187670060) (lf 151736094523413) (lf 151736094523413)) (node (lf 138001394393243) (lf 9298276000423524368428) (lf 138001394393243) (lf 138001394393243)) (node (lf 17114587343) (lf 693629112761401352) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 134153975529546) (lf 3408153) (lf 3408153))) (node (node (lf 52231030431771) (lf 981886979388497978) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 1144046255204073544) (lf 2105535) (lf 2105535)) (node (lf 16980484331) (lf 127552744914956) (lf 16980484331) (lf 16980484331)) (lf 3424585)) (node (node (lf 128104447402149) (lf 783705504831881232) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858300559) (lf 1157552657113350158) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775308983) (lf 1125984577425457172) (lf 136905775308983) (lf 136905775308983)) (lf 3424633))) (node (node (node (lf 43432789811215) (lf 927831143905607708) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702859460773) (lf 837756396941819934) (lf 134702859460773) (lf 134702859460773)) (node (lf 1794139) (lf 108859033698337) (lf 1794139) (lf 1794139)) (node (lf 1153061709118423230) (lf 891802890870865956) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1253401) (lf 819750800632234030) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 8855364992568851546158) (lf 4094009373) (lf 4094009373)) (node (lf 1827025) (lf 747672308289945608) (lf 1827025) (lf 1827025)) (node (lf 3490079) (lf 137454792163436) (lf 3490079) (lf 3490079))) (node (node (lf 270367) (lf 963883580894396494) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 9150666044325327929434) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503521126143666798638) (lf 909805195020632078) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3342675)) (node (node (lf 59927477723149) (lf 6641602569237720039448) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965257) (lf 141303619682324) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554777) (lf 108856349179924) (lf 136905775554777) (lf 136905775554777)) (lf 3359103)))) (node (node (node (node (lf 40134926082057) (lf 837748700024881168) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 6641602571436743295004) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089990970954113170) (lf 1098968479837356068) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204713140467) (lf 129752707727386) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 927837191354310794) (lf 837756396606275614) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655849) (lf 8043618178033072422952) (lf 3825655849) (lf 3825655849)) (node (lf 138003407855771) (lf 1126027460996972648) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 137450094542886) (lf 3326211) (lf 3326211))) (node (node (lf 120407060603027) (lf 837768497676632116) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 8043618185729653817398) (lf 8523341879) (lf 8523341879)) (node (lf 1621361844068098088) (lf 1107960283043086344) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457327) (lf 7748542346939895201862) (lf 3457327) (lf 3457327))) (node (node (lf 99517413531813) (lf 1117024657037197347) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175328519691862294538) (lf 945844441561317384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1126035163149394130) (lf 127552879132686) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3178857))) (node (node (node (lf 5033287691) (lf 756694357796782104) (lf 5033287691) (lf 5033287691)) (node (lf 3288702993) (lf 8855274910680699322396) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415315) (lf 13288874054) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 9002902905366661087258) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7674566190327676371080) (lf 927833893154439208) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416524441) (lf 7600869300864496861228) (lf 12416524441) (lf 12416524441)) (node (lf 8523604055) (lf 6124958618387998687240) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 111063962566726) (lf 3375377) (lf 3375377))) (node (node (lf 85835946946058649289785356) (lf 981884785264377910) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516129) (lf 9298140900131284402234) (lf 516129) (lf 516129)) (node (lf 13355992209000642732106) (lf 9002704739286475030540) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3408193) (lf 1108013059601711208) (lf 3408193) (lf 3408193))) (node (node (lf 26940786663461) (lf 7600743184681767469072) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712269) (lf 88520215658510) (lf 1712269) (lf 1712269)) (node (lf 69827109511223) (lf 9224281842053018107918) (lf 69827109511223) (lf 69827109511223)) (lf 3506545))) (node (node (node (lf 95117487743115) (lf 756694358065217564) (lf 95117487743115) (lf 95117487743115)) (node (lf 1378131176279400482) (lf 8043537107742221467678) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5973401673) (lf 16509747233) (lf 5973401673) (lf 5973401673)) (node (lf 69827243663455) (lf 747687701452734500) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 12282224793) (lf 927836092177694764) (lf 12282224793) (lf 12282224793)) (node (lf 1126004373065261210) (lf 819750794525327406) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778333) (lf 9002704737087451774984) (lf 778333) (lf 778333)) (node (lf 3522841) (lf 129756465823826) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572614550798350) (lf 1135009371618508858) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105533) (lf 9298122896727891165262) (lf 2105533) (lf 2105533)) (node (lf 139104396091565) (lf 135249326424076) (lf 139104396091565) (lf 139104396091565)) (lf 3195211)) (node (node (lf 101716168319113) (lf 981863889644355600) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439694991) (lf 1157559254183215118) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144050661371822294) (lf 11140382740) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3539321))) (node (node (node (lf 9961448981879765196810) (lf 981870486714081308) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134152768102564) (lf 8855274911780210950174) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232909905947) (lf 1157554860163170378) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056893) (lf 7453376408669798318116) (lf 1056893) (lf 1056893))) (node (node (lf 14563877001) (lf 927837185984806947) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 9298140893534214635566) (lf 12685107373) (lf 12685107373)) (node (lf 2105561) (lf 747672312316477448) (lf 2105561) (lf 2105561)) (node (lf 3227941) (lf 135256305746036) (lf 3227941) (lf 3227941))) (node (node (lf 1319071) (lf 1117005965339246627) (lf 1319071) (lf 1319071)) (node (lf 14362984647) (lf 9372063002007264231514) (lf 14362984647) (lf 14362984647)) (node (lf 111225898279995991999184976) (lf 7305604285601620901902) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3359067)) (node (node (lf 97318390243469) (lf 6198817663272125448220) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948559) (lf 10805788698) (lf 16174948559) (lf 16174948559)) (node (lf 136905641238713) (lf 909835981346619412) (lf 136905641238713) (lf 136905641238713)) (lf 3473791)))) (node (node (node (node (lf 1188989886728962057) (lf 927831143100301328) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 855780697969049742) (lf 9371720694350722990108) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 2007257) (lf 17248337958) (lf 2007257) (lf 2007257)) (node (lf 139105067229403) (lf 137449289236506) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 44531361898509) (lf 981874339568369694) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825639449) (lf 1080956277062434856) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331868826) (lf 137449758998638) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3482023) (lf 909818391576526886) (lf 3482023) (lf 3482023))) (node (node (lf 120409073901723) (lf 963869287243235380) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 9150666024534118629430) (lf 12819325111) (lf 12819325111)) (node (lf 16644964585) (lf 1044909887723470856) (lf 16644964585) (lf 16644964585)) (node (lf 3309875) (lf 9224281872839343685702) (lf 3309875) (lf 3309875))) (node (node (lf 98967590576290) (lf 1135039058432458864) (lf 98967590576290) (lf 98967590576290)) (node (lf 13893197963) (lf 1098966828892192776) (lf 13893197963) (lf 13893197963)) (node (lf 1675407239156768820) (lf 135249460641806) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3457387))) (node (node (node (lf 13624254603) (lf 819744752580083736) (lf 13624254603) (lf 13624254603)) (node (lf 7583703057) (lf 981870486714122268) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631495) (lf 14093533217) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658288700) (lf 8560235090792355086362) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269907) (lf 1116985077504344104) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 9150395803058917769260) (lf 1531963) (lf 1531963)) (node (lf 8523603999) (lf 738665108095533064) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 13288456262) (lf 3490065) (lf 3490065))) (node (node (lf 103914386186381) (lf 1144014371850010678) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 9298276008120105762874) (lf 1056825) (lf 1056825)) (node (lf 1941613) (lf 9002749775282748817420) (lf 1941613) (lf 1941613)) (lf 3522881)) (node (node (lf 57727649128485) (lf 702640711539064848) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 747686058359308302) (lf 1695823) (lf 1695823)) (node (lf 1684415537923153974) (lf 9224434964440348983310) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3309941))) (node (node (node (lf 10537279629) (lf 810737553593761820) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579237) (lf 9371720695450234617886) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973286937) (lf 16778272890) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634747966) (lf 111061680865316) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14429708435) (lf 1080958476085461027) (lf 14429708435) (lf 14429708435)) (node (lf 1548349) (lf 9297978763947629002798) (lf 1548349) (lf 1548349)) (node (lf 761937) (lf 738665109035188232) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 137453047332946) (lf 3391773) (lf 3391773))) (node (node (lf 14966579355) (lf 113260637044808) (lf 14966579355) (lf 14966579355)) (node (lf 1450145) (lf 9298239990318203011150) (lf 1450145) (lf 1450145)) (node (lf 69826572574827) (lf 1098955282677383180) (lf 69826572574827) (lf 69826572574827)) (lf 3342667)) (node (node (lf 6789194545579406164104) (lf 9372080975723843518480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 936862535504150670) (lf 270356) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1144050111280234678) (lf 13556596756) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3277179))) (node (node (node (lf 96216999387275) (lf 1116982328255512604) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772796967) (lf 927828389891997726) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694811) (lf 1098989370558283850) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 1044925280886259748) (lf 2105597) (lf 2105597))) (node (node (lf 17044376608779) (lf 1080959575597105187) (lf 17044376608779) (lf 17044376608779)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 1153043564894748832) (lf 115457848393736) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3211559) (lf 945864778902454322) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 1144027565989544014) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 134151224172660) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789224625) (lf 6125057700878335901710) (lf 132506789224625) (lf 132506789224625)) (lf 3408225)) (node (node (lf 130304812884133) (lf 6715326497336932417564) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948497) (lf 1157536165243994138) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302006923448) (lf 1062960569982205972) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 102265520676922))))))
set_option maxRecDepth 524288 in
private def p32427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4416c84a117ba411659e860916e53fa67f48344a04b1a6c38781f08e5305cc07a80a70dbb1b443e886ba8d431a8406ac6830cfa268c33f8b7b0d022de433980d1208a035406980c1017e2a345278b6d1636177422c85b905360c546038c9118d2040c0808f93167a179c7fb87d7050a1a8c39446a180921a0c33e89a506c60d5c1a7800d007600f401f90250232293c5469047209a2c6c06d8b6d0972412c33f867d0d062dec17984a902e219cc1ab834f02761b7437186a50d421b9c3f581550c7e0c3c827c60305b22cf2826c67f0cfa1a0c5bd82f3095205c433984f1062a413409d86dd0dc61a9435086e70fd6055431f84b30c0612845b9504d8cfa1a0c1ab834f209704041698b3ca0931fc439250478cfa1a0c33f8b7b0d022de41ae83570b32166c13a8b14a08b0d8c1ab80bf028540961b183572049410e7de813aa0831f5436ac7870da940fe021800ca0570c541a2413d85e604f2803c59b200d2a86341867d1542143c8154aa18d0619f45508b4ea07b40e43be46bd8da21f443c0469f8d3e1af281dc7ad20731fc437347c38fb61f0a609c181030a304a81bc1cd0339095e0c286810cfe19f42c585d70bb216c4211827d04ba10147c68256a0631a0433e9030a06b00f408c50338d0219f41ae834f0522162c818c4510bad3e060c18f80a05f1a0433f85090b6140b628f81e0a0571454555419d830e0672550c511154140a61539004a04f1a0c34085270cfa2de44fa8aab169e145400b8b9a8d831a8c3605025807a050a811c6830d02073c290502185220a0c58d478b8f16140a80fc0331e8f140c7a38394a03b1b7c3f386ce8f671a7c3d9501b86ba0d5c80cc59904f5405e1b0835704094056061800ca0271f4c3a8c7b50ea11ec6100855c8d3b1ec434e874f071140460c5827a8e1b1a8c386500f832e0812806c0bf0019402e022800ca01308fc1f9857ca00f0bb4321500585e612a42f586430f9a400e3f387e4a00313ec1b1836100c202f2591c19704f51b5e35186d69643326463a847b19112c6e33e868116461a0c5908b1b0a3e3ffe2878c469ffb041c7fdc60918113fe63ec878a9fef0d5c1a7869105ad3fd61b4803707291dae020812a8d1f1024002876b0f521a3a353c7d90d4d3fce061804100193fc613481949fdf19f426784fe943b14743004a1994320b9c1718a1c943328641788a3a9fdb19e422c84ad09d53fae1a285e91fd31f3c39c4119869e13c40b54115823204540064fe785fe3f960bc81429fc713ac33087ef0ef9049e0bc81269fc305e417c831f06c93f7e2c6850a9fbb09041044127898613fa092c127000e04922c4c6830b113f6e39b83449fb315d42b74a7f87360ef2531ca7f00e201bc5314a7f94fe01b45734fc99f920d127ebc1870312077a7eac58b0bb13f4e2c885d69fa31a8c3c447cf8d3a1f3a7dec4eb0dbe1f9c3bf41379f7a04da7e7c7e70e1d3f360bc806302891e16350878509d51c4638887b50fd13f2e1a28fb31f931cd43f7c7f10fdd3f1e3b486d98f8a1b627e2c24905fa065c1014fc38b22142a7e0c19705fa09ca7dfc5390a153ef637183451f771a8439e4fb9986630c41b24c1f9836307c1b24fb78a5e37925f0cbe117c60d927dac7590ed11ad63e286b48e571fc439546658cea12ec3324fb38cea19927d8c7e70dbd3ebe1a287b30f6a1cea7d6c7691f571f143ee47718fe21dc27d4c7ad0fe21d823d0c7d90f413e9e37f81a48f1b1e342814fa58d0619fc33e8b630aca2d7a7c3c5931f0d1d263bd87488e0b16c421046998d321c123a2c70506ea1a643a546898d120d9c3a283749f470dac7cc46b38fb61aca7d0c6830d02147a7cfc7490ef61c0a7cec68f00093e6e1b5842b1f330dd42048f5b8e8a1f6c3b347598f8a1d62348c67f0cfa0d5c1a78f5b0d220b4c31746858d0a00127bfc1831efd3e5e29585028dfb1a6437e440786d6101a7cac35d06ae09d27acc0051eb20652361c7d90d85043e018812f021d06a60c181a89f270dac2cd82591f1a101a3b6c77b0ed91e463c885029f23140c20387918f223e2e3d4876a8d233e2c62184f1093a314c1b5818308de3e4434887910a060ebc7a04f9186d61dac20346ff8a061bfc3ed878c9f1f0dac204825b1f1b1db43bd871e8353085c0d44f8b9eb619fc33e85951ec618aa7c4c18305063dae2818f6b04b53e1e340867d0892175a7c2c12f019d3e0e7a2871a9f03095c38d86890dfe069a7bfc28304b53df63c885029ef71c647bcc7d90de53dde7b98f759ed6140a7b9c26504b13dc61b4852f0d193d1e7a387589edf099c7b6c50304b23dae3c8871d8f521c727b4c0a9007602527b3c53318793d967b083989ec70d5c1a782d28ebb1dec3ae468d872e1d64346868b8d1600127b0cf4d0eb11d5e7a787569ebf1a0433e84450bad3d761b485029ea33d4437f4f5b8a7a3d6c61e48f18d0219f447889130b6e241a7adcf5b17f51a5628187930d271a5434980049eb700e41b485290306140c3c986950d26060c0024f598de61f643424053825e014a7abc03b00193d561ba8f538e8a3d4634486878d0e00127a7c7db0e893d363468f4b8f1e140a7a4c447082d3d1e3e2878e9e8b1f6c37f4f4386ce0da46364f418a56313279fc18303513cf60c2825688070dac2014f3b87de08f4289857a9e730d841ae81ab03c1) (ReplayFast.packedGroup 6 0x1ebc2be850f14811a8633f867d14a619cc27886430c7a129430184a11499149e7d7857c88530274340867d1682144454d426b820e040454541f182860d841ab8047075e08220a9c67d02a628920e1c6091941054e33f867d160a2be47fe8ae48287011402084fb09e2045e1f0837881bf30a464a828318cd0276341867d06c60d5c06f809d028e293a08ac5390c5d0356101855c81430d5c1a782d4813f0a6c1898344813b19fc33e868316f60bcc254868116f219cc1ae8357013a1a6c3f2809f014214fc803864320322c52050c0df175a028433e868301be0d5c1b0809f041a2b340f68c10814319f4341809f013a1a6c3f2867f16f60bcc254868116f219cc803864320362c5204fc18b013a1a6c3f287230e1e19fc33e868316f60bcc25480df134a1a045bc867306c20d5c050809f022a2c542cd82a1200e031431f826b0a7e27d406a800d0286010408b82091599050e301867d0d060d5c1a782d7167a0b1c5fd409f813e037c341867d134a1a045bc84fb06c60d845508527176204bc0138c0301720476020900c822b062c04e869b0fca1c3c33f867d0d062dec17984a9134a19cc0cb8acd022e3e542cc863f022a003420e86030cfe19f43418b7b09e20d5c1a782d5167a18245b980bf093d045e33f867d0d062dec17980df09f60d8c1b080b913b6013411b81f0822b19fc33e868316f60bcc25480df0ce613ec2788357069e010402183bd0a7e1574320853909420b6482240a186c20d741ab834f17c1027e050867d0d060d8c1ae84f701f627d40628b1509f60d8406f80bd13b62d3c813809f032e013456640a18cfa1a0c5a7867d0d0613ec1b0836301be02f44ed84f706ba03ec5c4801313e9027e33e868309f60d841b180df017a276c27b835d170a004c07d89f4813b19f4341817101be1a045bc84fb06c60d84367809d13ea118415380f3001e02f44ed8013169d02763e680df0cfa1a043418b790ce613ec1b18361022a2db422c809d13b602f408b80211556149c1528bb117d217a4097809e813b19f4341809d162a04545b680a1023904f604c8026823b0d8c1ae84f701f6003c33e86810d062de422c877f0d7219fc5bd84a902e226943398b4f07e213ac7f680a509722dcc0338a8d01a2046408e800c822b19f434187370cfe2dec17981710d022de433980d901b62a3458d829b062a0d1433e8683013a2c54374817101be1a045bc84fb09ee0d8c1b0835d01f602844ed80210172045c293806717d22ec409781508143037c341867d047608dc5558fc51599027633e86830d022de404e845d169d027633e86830d022de4367811513ea0a8433f8b7b0b3609743e686b902e219cc27b836306ba17ac07d800f013a045c4ed813d0142029a09ec6830cfa0fc45a740a1801e037c341867d06c20d5c1a7823704622b3457f8b4f04060fc481b80a100ce087a08bc021154102761b1867d0d061a045bc86cf022a27d408b82a10cfe2dec2cd86730f9a179c39b86e905e605c406f84fb06c204bc04f8b6d01b2036c5468b1b062a05441a28067013a04f204fc77f0dd219fc33e868316f612a40b880df0d022de433984fb06c60d842dc8b1b01ae2a3425c84eb02a6019c04f813d8172276a08bc67d0d021a0c5bc82a10cfe2dec2cd86730f9a179c2f586cf022a27d45f7867f0d020d8c1ae84f701f6003c2d9877f0e9a19f43418b7b095205c45bc867309e210745f38b4f154200844ed83f109d60e14214836d08a62db208ac2a102e2118406280f081bf19fc33e868316f61a045bc80490d4227d40b98461054e070c58a813d0cfa1a0c06f8a8d0d4227d40b989a506c60d5c0a180fd007a045480e800d167a1f8c08b830f0d4a2dcc37384b302a9407633f867d0d062dec3408b7903862c542cd82ed134a19cc01e8115001a2cf408b8b73094a182431f4ffb82063fea0e1c1c320391c263da8708a03b1a840149026838719f434180df151a1a84024836306ba0d5c13882750316065c2cc8acd03862c6c07280bf0286293c1d8904c9fab1a0433e8fd4838719fc33e868316f60bc406f8a8d03861a045bc86a113ea0a9c0b980490ce606ac57f8319045a0d1481287369fef02fc603c03d00191c961a280f30e721b463e886d081bf1c94341867d134a037c5e0c0dd0019037e58d87250cfa1a0c4d280df001904f652784a9018a04f480e80f08dbf1ce41a240df8cfa1a043418b790dbe16e406f8b6c8e4b0d8c01d90348dbf02fc0e181a10cfa1a043418b790d4227d415384610cfe2dec339836306ae0d3c82381430b32293c2f384a905e61f2c3e686a50d361c943f282850c7e0c2c82741c38d0619f44d2868116f22f0400680bf03862a3406e80df16362db42ee85b9180e30ac63486911fee329c1638b3c838719fc33e868316f60d5c4d28bc1001a02fc1b18143149e0bcc35089f5208e16643408b79054e11840b9867306c20d741a786df0d361b3c39b87cd01e617ac2f3800f0a1a16cc0f3829115562c6c0e1902a8dbf19fc33e868316f60d5c4d28bc1001a02fc1b18143149e0bcc25486a113ea411c2cc80c102e6012433984f10dbe1f9409d863f0206180c24f8b7297831a0c33e836306c20d3c01d803d1782087c08c8aff151a01b402c89daa08f13dc5eec0c108412f0633f867d0d062dec2788357069e00ec01e803f1782)) (q (ReplayFast.packedGroup 6 0x5ec07d41af831206ba328c67f0ca118063408600836306240d841b3831206ca0d6c189035919c633e86708bff1a042ff45fd8d0217f22fdc6810bf5066e0c3819a8333061c0cc419f830e067a0b5c17702d519be33e866e8cdb19f4336466b8cfa19aa327c67f0c9d193633f864c8c9719fc32549d982fa276259ec3031f991ce60e283450e721c1e3e887068e7f0d142758fd10e7d1cd639a834496630d143a0873e965b056c049476b817e056c3b54a518a563bba1f2c04114a10f7e1b3842b165908a61f284ef07bd088e111834b0451297e2988a5e8e2b1fc438a4b2f830a3e3a596c47b1f312cae340867d013a2d842878b488fbb14c432a87dc964f14c429a8c7c8dcf19fc33e86e6963b0274341867f164e181c5af4b158caa0272579c52d0a62326a578c67f0cfa12642c8862886e33d4c1b84aeb83022baa546c683151a2bc428a851116892bc6341868116ba144c5a34ad9892a0e9a552cad90d0219f457985b715e12a5633f867d092618a23e3c7a90f8d06560c081948fbf1ea43ef4a938d022a4a546c6830d022a32549ca93154a2a542878a90960b310c2158c3895ff18dc135425b830a096a577c36706e12bae0ca86f38a063fe43794aa98d0219f404e8b770a222aa2574c4f10942030c24d4a45948a290433f8b1b148a181c58e4ae78d0619fc04e8b710c0e2cca569c52b1ef92b462b78acd8f4e1d1a3c7c4830cc21de43c387f88c2714c431b8f970c263eac3c7474586ce1d1479f4ac98cfe19f45ab8b590c0a2d4a526c67f0cfa29345208b310c0a2cba3d3c7c50f4d293633f867d149a2cb23eec6151e9a1f72563c1851ed52a4e341868115252abe5b08af10aca2d72555c6551535102630a8fad08112a96288851315d52a4e57d8a930a2a2ba2551c0bf02b603b2550c3671ea91e463c884088dff1bfc0d34a9b98b20d841a7835d06ae307c8108fb8951b2a8c552850f1539297e32a857094a71a0c3408af115de143c5734a5182b6025a3d2c7db0f49037e1ae834f0522037c58d4a4f994610746484a4d96ce181c5b447958f2a140a522c67f16362c5c3028b1894831834304826a947b2b0c3038ac8944b15b42b3809c943f1e3c7ae4a1183063e9a4eaca6313a927d60098237009a1ca22d2c5a50a15277e33d823d0a2615f24eec24b0171276e262867093b30ffc12980ba8af719ec2bd49d38b5e19324e2c67f056a16ac2fe414782f2051a4dcc24b04111f9617986408ec316447df474d89de0ef239bc51d004d1c8e275903d02b11c3e1aa835307fa017c05e46f184ca09a46f746bd854e118427586bd01e11b9e2c8862a84d73e8413546e397ae2f3c2f18bda8d9f0a940e346bf8b263d7a352c7b70d471e1c35f469b847e0fcc05143c98b16175a135c67d0cfe1a045be826b01390d8e01e901484d73ffc5a840898a120032040c089010202fc13542d9888e039a135c00d03e30d741ab818704e240ba0e1c173054e118407890410bd5054e3f581198f0e1b8a08ac58b0a1502267b18088813f027c5268a3d0216284204fc26b14fa040c59c408989e2022404f8089010219fc33e84f10b1a18ac283853d093a1044006409f883a127a044c0890cfe19f42c6862c81130d5c1b181450cfa13ec1b0834f0112022c59c809f017204644e98a7d02062ee4036822502a5027e33e808b16720d5c1b1814501120454604814317fe11ec04f8c0082870f541bc411580ce19f433f8b4305e612a459c859906da0274339809f022a324c31f847d08ee1f8c64286a507aa1d8459583eb0791045623f8baf025e2f9a04fc0c10b1e3d22045cbfb18c20b1c61940898cfe19f45298a4d147a182463040818b3219f41b1836106ae0d3c0a1814503e2010c040820905a61a8408a808b0386054c044809f149a28f4508810b17f5027e1ab836104120d3c16986a1022a0b6420e809e83870d5c1a782d306c6051404e867d03861a8c595856717661a6c60246a386ae0d8c0a2834f05a6070c33e809d17f6041c5ad856717661a6e0978bec838719f404e867f14a629145268a3d0ace070a045c357069e0b4c02186a1022a019c33f867d011602340a9869b14a628445268a3d0c12042c60441158cfe19f408a46a18cfe19f427884a1093a14e42ca862a8d370d5c1a782d30a7e0b640b8867f0cfa19cc5a18b3914fa12a4179864309660c6408187ed02ae0e9635186f085b319f41358bfa813f19f459c8a7d02062ffc600847b181102060f8804300ce0d5c1b18143028a1664278834f074a1a8429f853909420b641bc837b0102022c04681530d361b3c5d6809d0d0219fc33e867309ee0d8c1ae809f01f601344ee89df13b226e4287845d20511b3e33f867d15a6297c5658ffb1589027e0b8809d04661a0433f867d0ce6003c01280db16361b3c1f9804d014a2b4c56886bf05e63eec04f46cf813a1a0433f867d0ce627744ef89d90536143c22e90048d43010c27d83bc874b010c27d83bd0d0619fc2ae41f182861a0c33f8361069e07c402383a3073e0e9411286a10aba3132350c35706c6051404e867f0cfa1a845298543143d1a861b1811909f60d8405c809d0cfe19f4350854313be2c145b1804d00e22e92350c09d0cfa2b1c5578a5f1596159c0818c048d370274340867f0cfa19cc5288a53138a287c50c83f3047e150c35087e50d36) (ReplayFast.packedGroup 6 0xebc7d0849b15f22c84340867d160623c404e49138d0219f43718b03013a3e8406f88f18a1e2bb2348c67d0dc6244c34846e386ba0d3c56b85950b220a44348836b11e23242348c3bb1f420ebc2c8858d18a6142462a835d069e0a443488c21175230ac6148c23030a2b6a348c6810d221b8c6318c8318ea0a0c2f18adc8dc713ec2788c59023a0f845528b8d078a1b8a56dc5330bc600cc5c68f4695af294c56b90330b2f165c1bd4ad794a61a0c340867f181a108c228844715ee2b7456d8adf15ea3e8460a8ad6981b0dec5294af798a619fc52984f1084611442238c0d185a195457a83af1906126c23d8af6985b30b4653828318d52bd66298c0d06d61a0c27886550c0a31a41d781850936100c57a876d172130562878c9896cf00bc5b345978ba6111c2cb47e7805e1f9a606cc910caa324a5cdcc610caa31625c8c55f0a052a6e62c8c470caa408c54d4b559f1a101a3c3c6070f0d1bd637a8f45034d294e7d08a5296570ebc61e4a53875e294c61e40d587760352529ca5318a52c763d987f696170f0461c40d58d0619fc1b08357030e141c06a4a93839a06ba529c3af09f613c41ed8c3907822a4c5298c469527311c27d84f1075e0f6c5a38c3907820d5c1a78a93165615945858c6105aa2c72585c6810d062d744ba867f09ee13c429c855d1fbe142c1dd85950b223f142298b0b16aa166c2da8ca2971b289434186810cfa2bec2b18b0295272a4c5128a8c8bcb02a40d785e5171a30340de8c148bcb17945cd81bb172117960dc81c1185115e611f83f305e612a40b887eb0f6e190432185790afa179432c8344a0530abc2ff502786060822812c2470b094086196816aa03b15d479d8546a0370c9c80cc2ad0521405612280bca0130f041ca500788560dd2802c63f1fff400c7ed4ffd825a04a27fdc27d03613fe614181a69fe30c8c1694fed8482066a7e8c497018637ba5d2c1e917493f361a9835904e93f2617e824106c93f061e58fa90af53eee2c685af0c613ebe1418f3c9f5b178c2cf4fa788a6039a7d2c24d0b093e6612e819c9f2f0a0c64ac1a7036a32540ce4f9588560dca7c9c3f706f13dee0e781ae9ee73f243314b5b86d23d2c28187590eda0e545ad84049edf2d6c3da426d84da06727b5c3fd13b93d8e211837a93b718c4315832b13b53d7e319862905f619427aec2af0bf93d6e1e183949eab11bc2118dee9ea7148c28f82b90bf93d360dd8cb28913122427f4f3b8f421e2a6f7c595082d02ae055806499431d241ba41d183a2326e14381b0992b097479e4a1f872a1d6450f4c7d87f61612604c3f70b0930161cc8fb5080d30066008394980715d428c4b5988fa2d62317c245044118b631785050c5930063ad8f8b08092ffe1e0837497df1bbc1a24bed8f9e1fd25f4c6ef0e5d2f9e23184fe97c311942fe4bdb88de100a5ebc2651e792f3e1488bb9855a039a5d9c5c10a2a069a5d7c0a9004d2e960da819a971309f40da81b0833307340cc4b858f76140a3abc3c3072a1d5c1ba4b7d9eb610125bdc71f1e790b4616782d096f309b40e5819c96e7099c79e42d185a20d925b8c6170a152db6183814696d307240d74b67813601425b1c3c315412d7e12e825896b7108c1df837c96b30e647da87b496af1db437d4ad9860a194250ec26713eb10147c68f3c8fe30efc1bc47e781361a2c35780508fcb3dec0ca47db836a083c0d747d985ee08223e8c7850ff11f162f185a08f7b0dac00247bb8eda10123dac47d08051ea61e1837488130dac204413782e204da3d1c1851edd1e7e1f889f48d7b05cc35e47998cee401212bc36b04ad1e1e0c28f928ef7011456c41c38cf2070a3bcc6770fc91d063408a1c8bd719e42f545e98cf217a209dc171027504e60b881388cc319d433046638cea198a32ec6750cb9197e33a865e8bcf19e42f3463d8cee18f20c8c18103210dce1b38372832706040c9418f8302063a053c175014d028e0ba80a28aef19ec2bb457d8cf615f207ac17301e903c60b980f081e705cc079463f8cee18fa321c6770c8518ee33b863a8c8319dc320439586d20e521cbc369072d0e4e1b4839287230da41c8439986d20e622bcc67b0af11cc63a087308dcb1d0437247538f0e1de2399c7870ea51bbe3c386ee800b1ccc00247218e661c82366c7330d991b6e3bd86da8d971dec36546b18ef61ac2356c77b0d5914de3da85368ec71ed43b147178f6a1c5a3b9c7d10ee51d3e3e8874e8e5b1f9c39647778fe21dda3cbc7a90f791b263d486c88f271f143d146af8f8a1aba3c4c7db0f311aa63ed86a88f071f643dd47818fb21e5a29bc79f0a6d140e3c9850289d71e24275477f8f0613aa3bec78109d51cf63bf84ea8e771df427543458e7a0d1234bc73b0689001634b80048f1f19dc2588605094a1e3a202c36b080905560b7815482af05bc0ab415182de0542052c17501492d4e0c28f7284b3061412c41a78306069a0d2c18303490dd61b3837482b305bc0ac4a518a622942578c53d15e1277e1f789de93b719f44ed49d38cfe274a4eec17d13b91a6e0ba869a96a319ec8044b4f83023fc25a4c2b11f812d1e5128fa4817b05f405e40b782fa02da05ac17d016902ee0be80ba817305f405c414182f205020a2c1790289161e34185868b0b1a0c2c245838d06160a2c0c6830b012d0e33d8f3a81f7))) (q (q (ReplayFast.packedGroup 6 0x19fc34184f7133a2684373852d0a8b1e2c3d0854489ef1e1c0408c4d0a1e18dc3d8860518aa180c1ab834f05aa180c27884f7124b107424d47b18c0613c41ab834f18aa107416a849b15291e1e61e850f0c061a0433f84f10f0e126c5ba847b18851e1e33f8681134e14d41b4841d0f161e0c2ce8c548dcf020462640df9e761522046c1ab033502061d78c3d0776037c04088c314a60dec211837909f60ebc27883e1011a0efc5d6800d081a00cc6008c428d4306ec0d241f183c2009a040cc3903e20202214c1cd0335020621486a11f42020462383bb07062eb45ca8033151a314c0e685331822060450f46a1875e13ec27883da8853249406f425784d2064a0f8c3c118a5020634086830a3e311c1d78c3d0102095c3508aa50dce07c428680df0d0619fc5548a45155631842148f391f0e1ec42ae8fc50f0d2aae55286e703e21a0c340867f0cfa17642c9855d18c210a45a4878798aa310c340867f08f61e1c59a859b166d2916554808104ae1a8455286e703e21a0c340867f0cfa315455585d90b2615746308a41148a310c12a8787169210a23c3c6810cfe19f45878b110f0e2c4a555c6a10102095c55286e701162aa406f8361069e2aac0d5876b043d2aae350808104ae2a943738aa908523182554c08104ae1a8455286e7075e13c47c3849a954f06242854aa5830a1a0433f867d06ae0d3c15f82d505a6164431485d70bb211bc24b842304fa3e3c62146a186c20d741ab834f1f71095e04083af01be1a0433e84f106c20d5c1a785050a0e14e42ec8225044206ac16a8c610852126c7f986a083e30ebc06f86810cfa0d841ab834f0b163f542eb81f10a7208840d582d5154a10a46358257083a324a552c4f11533102c24d41f18b1607c252fcc4304ae30ca06acb5504b10206595808101aa294e2998c5281ab037c1b0834f01aa0eec5d6803318660614346847d17f6047411240818102318462185390b2a19f433f862b06ae0d3c314849705a51a361b4868c83e307c42854a4d836a3e622dfc36b06d231cc20e8c80885316fc21448c386c20d3c0c48220885310a45208aa88b7f1a0c340867f0b7e29043028b3b167e144454c45bf8cfe2b9c27b8511154e181c54b44f78d0219fc5ba86071669020630183af01be083c33e8361069e30f462c83690a6a16fc62a82250442314c0c48b9b013a13dc040803b001a2ba40508a53149a0df41df8a5f0f4e2a5428885b91e962c6c0d588c2952b1a0433e8b7714822d02529c60301421034301867d1886047423d808b167113de30184fb09ee13c461c83db083a0f0424d8453160a2b222dfc3af187a14d42df865518a526ae0c28c328b7f178c1d78c3d06d2037c340867d13563df43c687c70f1216fc28d827d036a0d841a781b104411ec6341867f0f6128965cd8c52935f19fc33e8b25169a181c5a5492d96fa0dd2492c361069e0882489c357069e1b9c57882d2921b165454a47df8e922bba06fc3af01bd18563ef86149213085c0d24907806a1a4a481c8bd118a159445548f19222158c48048eb830e142a3ddd0030e7916f65a886a50d35157e28f8c4681bf16f406f87bb04fa314c32a855f18aa294c1dd80808f7706cc62985bd01be16cc55540df81be0354285853918c1157e2de85b30abd16f606f80d50a1614e42de8c608f23061428145bd98b2294c06f80d50a1614a4340867d06c20d741ab834f0d7e175c2118fb9187a310c0c285bc8dc73e846234691971a1a0c340867d155d174e23d84028b7b0da423d87908abf037c06a850b0a7214a47d086810cfa311c2de8c83190a178c32a89af0abd16f606f80d50a1614e42948c6106d231642afc6810cfa178c32a85bf13561f1c7be40df98a6157c1d780df186600b47b38a25030a287c61e40df98a619fc3418505075e157406f81af06ae0eec1b08203039a40042e98599169206d40d9855f0a1200347b38c33030a3e8413e8a250d061a442b286e30f761e2c3c085bd0a2e311a2dec4fb09e2166c2de8b468f771a0c340867f1336166c4d046e3830a3cf44928f748d23061413e867d0d223cf44968f748d2309ac340867d09f613c42cd8b610b7b0f8406e809081bf0eec1d78c530abe289406f85910d2216f45d48c21184600cc0c28a1e8d2314cc5938c848b7b0ebc2de8c3c81bf1a0c1dd8a531f420ebc2e98c530abe2894340835d069e0a4406f85650ad21a443718c63184631d414185e3163d1b8e6298a530abe174c1d78fa10776037c512856906d216f45d48c21006606147a345bd86d20eec629855f144a060c281875d072a00cc5d640df944a027406f85610b7a1a466158c83176a060c1b4901e8b7b1a0433e85e3135626bc7be87c71ec616f22e9cc5514a6162c2c68c5307762e6c040459783063d2a2afc6830cfe14142ae8a530d0219f434881af0776157c1358b0301021b8c62a455f8abe1414629850918aa3f7c2c58b9a8abf294c34881b30abe174c1bd455f8b32294c34881b30b2e166433f86830a0a0eec52983af0d2206cc13e81af18a615742ca8b4918b23e8434186810cfe23ac57e8b01121a24242af85b50bc6140c3dd8c8891d73e8447885e30b3631d46448bb111d614cc0198b5a91e31a043418903120e2bec2af8f7d06f61f1c21185c08dc716642cd8b4915a91a4652986e30d22244c35f867d09e2) (ReplayFast.packedGroup 6 0x40c285010aba14ec75383950eaa1e0c2d0487990f2013446f47f18d9a1dba393c18518611b9e0be817b039a008a348c3f7048e161a341c3fb0b0d1a06231867f899209e233ec53509020e6232cc3691ec9195e7ae85c91f7d184e2e78f5c89cb11942ff44e389ba138c2728607062240122c7c0c508b603c228dc30b052a3f6a27fc2a10b36179a244c4cb0656175433643d5860a156c327436588da0aec07d436184a602f21aecfdf0ca10d5e228837c810302047e4434f81022f9a16ec08109110b4604082d0824f020409342db81023f8213cc08109fd09de040836484d70b6c1a382dc814309e41a88276811703dc4d340818142022c29e890d010219fc33e836106ba0d5c1a78c4306d609ac62c8fb90a3611bc31682bf05a601141d3858f18720f5462982251e822b1c7c4827d0366307a2c7c0a1011614f428d846f06ae0d3c33f867d0c5a0b4c02283a7077e2434621826b18b210ac496451b8102022c050853d121a310c4d5836b18a63d047c8426b8142022c29e8912813b10a40e68061004d022e62989ab0b1e0dac630808115e6140c3b686e70116027413585430aea0d5c1a7851b0cae0b542c5858f18c2020433e8361153608142038ac508de184a32bcc5518c2022c13580811529022e0408c4d0116146c512858b0fe23182045c0a10a36195c04580450a12403232bcc6118a6196432b8357069e289416a86830cfe0d8459d85650ac62b8c5948221044a0684033808f14f60a3c33f8681167e16cc58c829b050a056437787268b1f163c28d8c430b2628922c7c51b18c20204135858f0b16164c64786371915163e6218081189a146c2c7869093272aa454448c3820628ea37fc02f0d25146e040851b18991b8e5718ae50c0a2b82309c67d1482181c56545e58eda1efa28dc51b18a5157e58e857a8a37318428d855f0c0a1b8c04e455f98c2146c52086830cfe0d5c1a7826b0abe159416a8b3a8abf1a0c340867f06c20d3c2f282210abe2bf22f2c26b144a318428d8a410a5a1a0c340867f0cfa0d5c1a785d904fa0b545718b3b12b206ac2ba8521158e319a28dcc610d0219f41b0835d06ae0d3c16a851b0c6e09ac5128fb90bae06142f2808b0c26108c0c28c610a5a0284281876d0dc62b9c24a8a4e8abf15d42af4613814219fc1b58993092a310a2f2c6370cfe2564309451b86ae3184340867f06ba179462a85b118b2146c54d82708bcb31547c38a5e8b7f14645d2854689f707340d844f1836a0672050c0a109f602047d083bd09e21b9c341867f06c20d742df89a10dfe00ec0c3818911862b3c0f08ac900ca179456bc8c1117a150c45445bf978e30f437385bf18a513c633f867d09e20d5c1a780c1017e2b5a56fc4bf063a3f8a56ec31d0cc51e6e3d3879a8dc715d437145bf878a16fa56dc78d0f12300a52ec7ef0cc5296e0618497024527e64fc8a5d020e296a56bc2d3093a18b256ac40b09392b3e33f867d0a0e14243144ac98cfe19f41ab834f0a0e1424315811b05a526be28385090c52047c31549a7815200924d0c08109f63d5c1de40a18142318237fc0811eae061c80b46bf82761a6c34f86e081433e8405045e38af61ecc3e943c983061bfa050c081189a0f244d080a08a3715d458a440d837a06921e4c40d01421afc62383c9187a14d41b486810cfe18dc62c85e3134e1e347be87890f2e146c7d681b504ba067404086810cfe0d841ab82051822063456740a1988e0f2430184f1093630f4621847b014226ba206c40d0dc52abe0208b2c955711441484aa9966e04045254aa58d6601ea54ac63718991bce0c086f303252a3623e840694fb00e41cc4a539ec20e42522c7cf0ef926767be899b8e3a3cf24cbc5130321102632a840893173de40ca47f18c6e31523c3c60514f91a466308a2515fe31522dfc4fb0a5e13c41f08683006e1b8c2ba898a89ef14bc50f440d89f613c41ed8c3d0dce0f2461c868318a615d41e08b4487930f241b0834f09ee13ec27883db18a61a441108225031202047a08f430d061a042df8c7718da318c2ba818516ba3df41b783bd1f1610145b58f57081a31ca2dfcb0b01021a0c3408b5d0aea31321e4c3c918c2314c37384f70b7e1fc43c38c588fe31a0c340836106ba0d5c1a785750fe2265c4cd8f4b0f1a1e9c3c487c306f63f6428b8423041e06d42e081af0346307a3c3c591206115162d9866089ef13dc237850d0a1e14542a2867f0cfa0d5c1a787870c5a0b4c04084fb1fee0ef24c5c973143d1e1e1e48c608eb71f2c3f786608ce7051c09045458d060d841ae81870312078445e44f78dce143c341867f0b7e151427b85bf8a5e30f227bc50f187a0da427b87951efa1e2c3668f8b0f42151c17885bf09521d6a2dfcc3d06d2143c04e845d0ce613dc34687951efa140c01c86cd1f161d741c884bb0b7e1d6e2038c43083a31545f1859b019d13de1ae8357030a00041cb87550eb61e847c58547080e07a46098c65033e107413a43c98c0613dc04e86e70a5a1e1c3028637079226722dfc1710d1a0e4401983e920850f265228c550b7e1a0c4c58f7d1f1610741e48423149f100c62143c9813a1a0c340867d16ca16d41e48407149d291630184f10936268620e8c54933b0204341868109f613c45b7899915d2128460383bc8a8b26844ce85448f6305541d284ea8f0f)) (q (ReplayFast.packedGroup 6 0x1040ad80bf0ce5081e103835304151a46154819c843714cc8044201847e0fcc2bd41ff854e118407986dd014907f615582430356079a0fcc2a70bcd07de23f8406816b07fc0fc8276813b07dc0fe8276803f23fc00f81af13563fb4100401f843623fc00f8727030a3abc05a809d03660d841be88f70a030cac26585d50ce10d861e8868106f5027605a809d11fd02d60c289ab11fe073467c81c91b1e0d846a380b5013614021b0c3bb06c116fe18089d28a031d5440c4361935623fc3aa81851d5e073c755821b11aa3ab204ec21d0139086e47f801f1356086c0e481cf1f26161a10dc8ff035e091c100c8ff035e06c419389ab030a21a4100819c8333161c046c3ff004d007e4d588ff011a007c0cc821d152506660cc89ab011a23fc0e68ac90b7e06c20ccc9ab11fe023400f83610332086c5494199935623fc04681cd003e066410e81ae833326ac47f808d039a007c0c28fb903320824054897d00450d864d588ff1592023647f801f13561c9c1b081cf1ef6087410d808d0a42243c45a408d91fe26ac1b08f7b041e061467c89a31d5e3a942808573011a0ebc75383c115a22bba1b0c18519f2268c3a18eaf003e3a943c0869112ba0f04753804307660eac2c38361048e0252348c781030a33e44d187431d5e23fc00f8ea50d22200475383c112ca1e6c0d9496595962bba348c01f11fe26ac393821d0436027434888b590d209da348c8ff003e087404e8781030a3aac67c89a30e863abc75289ab075e3a9c1e08973116a14444bb82b50339027647f809d03561a42400c04302fe23dc04b833109a619bc33887db8a7a3f0a3c0c1851d563abc756857519f2268c3a1801f1d4a25744b283c10b063a9c1238253008602523a1c18510023ab41df8eaf003e3a9457787430e8e1e043d388ff135606143ed8eab039e3dec0cd819d10d206c410e824104011f6e47f850118061f6c7ec4801877e06147578cf911fe3a944d58501100215cc1fb89a315de1d1c3d3856f041e3dec5b48586934723fc00f81851d4a26ac39383830eaa3aac4898869134520060c28cf91d4a20041c187550a463aaa400c3bf030a3a9457787470eb220024d1c1cf1ef6243c0cd821d048209da400c3bf0002061428083af15891e6e47f828b0b7f26ac0c2809d033606740fc820185523ee204ec8ff135606140e481cb1f71026615481b0803f06146c78ea511fe26ac75783c7003e026404e820113ba10a405b420187f2257204ec8ff13561c9c0c2809d0f363aaa04ec8ff135606141c18cf91ed610a204cc8ff13561c9c0c2879b1d5602641c1809d19f1026639389ab11fe1e6c04c81851b1e3abc1e38aef0e861a9c3c087a10b7e0804214819b19f206d400e479b839e2b944ec85228b7f061475689ab1d5e140475585198aea16fa00fc18511fe007c67c89a31355007e40081851d4a146400f88ff135606141c18eab039e148c1dd808d87f6409200fc20f030a363c75783c711fe26ac0008aef0e861d1c35386b500fa007c10081f71d5a08943cd8ae6803f26ac47f808d11fe06c43488149036a007c07780e5000e02fc7f280648a3306146c78ea51d5e0f1c47f89ab15d23aac1c18aef0e861e0457681b50392072c60185191d5a15cc5658fb915e30a2c0d94aed835e23fa574c9ab1ef623fa400c1851b1e3a944008d4695cf0c9c0d84ae5839a3dec0ce842915c706c419382a90101200647f89ab030a200467c89a3839a009a400c8ff13560614007809b10320e0c75581cf12260d94400497d855a06c2404c97d10120f141e38efc90133c241e18f0289f70cc4269816a8333066415484fa9003026c4008819002e20224becda71b460f046d2490f839e0abc0d848ff830a060c74248f7921e23dc47f856d12e523de2b2856311ed243e4be89a30ace243a570c62d0c6616343284acf8aea151a54dc6370b452a5623d8c04949f067c158819a8bcb101c2f287c494830ebc7534691830a26ac0c18e850d220efc1a98eaf152a3ab40ff8a4115362b3c75383c1149d2b3e29d855d0756161a54dc185152a2a6c7564ac9839a21a254ac53f030a060c7428eaf06a626ac43481cf0eaa3aac2c188d58aea2592348c18503063a1434881b090db1d0c3c08c028d231d540c2869110da3ab23aac18503063a144d581cf1d56073467c87270ea921b60c289ab03063a140d9820f0f363aba434c19b05fa0672348c18503063a140d881851356060c74281ff14823aac2148cf90e4e06d4348875587063a941bc837b07ea1a02348ca950d2226ac0ff88690eaa2a6c00081850a022b22434c185135607fc0c18e85085233e4353801d0776067c6a382ff10d22354026886c959726ac0ff8001030a14043a3875915362b262ae853b158b0e547534a9b935607fc180819e952b06140c181b31d091a460c289ab03063a1452086910365297e0da81ac9483073c0d84691830a26ac0ff81831d0a10a467c8eab0d2229041c18a4f86f23a92520c69112b928961fa83e0935706040c28e5a934f133c33749a1899e19c2486c4c30992105a46fc4931bdd234681485c90a1521e612482f704ed1e6e0c28501036a073c7558fd90f36300a434c18504ba09bc1808eb1121a0efc0c289131d561a4443c88df0a1e21a402688d09227073c292490d830a3ac41df85e111be1a440e7819a91bf) (q (ReplayFast.packedGroup 6 0x2aa43278651029a04cc17582ef026204d45838ac30e5200448078a96829b25340bb8a7502f20c7451f809e826705341f9823f0e7e0d1409986d501e1053611f814c829f08fc23082a705e61af40a6c14f029a0d1435186d5164d1af617984a907e608fc23082a70e7e13ac0a586c10d3604bc35e46d386ba18e40bd89f302f228d40be89d102ee29d437184f906b605b41aa86d305460a6414f8a97162e2c1c58f8b651666027c1f985ad0ca217f455485b3164a12a422f8ade86bb18e44a6817714ea1b8c0bc83550cea19dc5c0809f155218641ae46d38c722d1454386d302f627cc0bc8a3502fa27440b6834514962c925a2c17714ea05e418e8315013e2d9458b4a8782f218e451a817714ea0d5417582f3160e2da45544a4b8daa1a8c22f8b548da705f44e8823b047e2a5c58f8b328c7305dc4f6863902021b4c524c45f15011e06279834d0e13172c338470796ca027a369c1770c7204040be89cb05ca27b41ad816d02f20d545258a57002208ec1518a49013e2d34542867b07e61e041858a6d16ca2a1c28886d30e52029c06286bb14d21f3c38385eb0d9e166480846d3854608ec008817702f20d541af8049009a04bc4fc80f5041a1b4c0c587090d9d1e06151823b00220d143c086a3168929264f682a302fa05dc08089cb04760044172816d09fa0d7c33a83110f020d1409786a3014e0fcc5244a4b82ee18e4080817d139627b4371816d02f20d545258b5906660a64153829f14da2a1c5348b1f150a0fcc5b2809f0cb616cc2e78a83096e19843fc8785148a2da62d586508cb705dc0bc810116ca027c0be89cb07e60b9427c835b02da27142ff8f5d148a2a24316850d0b32329431f87e90fd61ecc3c2865b04012d96279834d0b9a19c25acc639020205dc5ac830d061629945368b6183562d761af834d04412d6e51f865096b318e4080817d02ee272c27e835f16b208fc5244b598c720404525817d02ee272c17289ed02da1b7c1a286d10d462a045aac01307e22d2e07a8b45825e029a525c1770cf619e45428b1f150d29262c28a848c7305e41aa8639149619442d48a488f03004411d878101e929260bc835f09fa18e452589ed14920a9c2308b450b12291c5a3cc51188a15d46254b4582f2292433c83550ca216640bb8a09061e05f44e1816d09fa0d7c28685eb0b0a1f5c523823f16620b8c1708a1b1456403c2904a3f89e60d3430c81150ce118e60bb817914120c3c0be89c313da13f41738b45149218e42868b4b08c20a9c33b817906b605b41aa8b310fae17ac2cc859b04ea28aa31cc635054e118431c862d0cee05e40be89c309e605b427e835f069a1624523823f16621f5c51f85e90b6619c251fc17906be13f42c48a3e8c7319dc0bc817d138605dc50486e309e605b427e835f069a32745a3866d013e12fc31c850d0b12291c11f85751ee518e60bb8179141212fc33b817d138605b45a68a47047e0fcc598873f0fae18e42f54b4d89fa0d7c2c24b478cee05e40be89c302da13f42d98b470a1a17a43eb8b31169708dc11f8a1b1f4a291a5a3c6e302f213f41af8589192e28fe523850f147d2d1631a89ed167618b4371817902fa270c59f8ba31683004c51f4b3f82fa05ec0124b3b89e60d34338817702f617342e580ea96731df43b9842e965b13cc1a6866e965705f40bb89c7047e29da594c17702f229e40818a38918705dc0bc88c293c705dc0bc817b13c6040c4f546e38c0613cc1a6866f0dc52c9e34d812f01e12c865248101150d291608084a9151127b60bb817902f627b408089e8947b19e41538461148a17a2371c3550c06193c0be817702f213f404f8b11161e27443718b21046e08fc51e8fa516652c860bc8a3506aa180c3278b3709520bcc0bb8a75097e0c740bd89f302fa274433a816d16422c941f8845f0e7d2c860bb8a75097e05ec4f9817d13a219d427c816d05460a9c14f8a97166a2c1c58f8b3307e62be4286857b164a1edc22f8784963f13f41af8b1b8a3a1622371c3550c06193c0bb8179013e2c445878a35166e0bcc53a84bf063a05f44e8867509fa0d7c2c28b330aca08fc1f986e302f627cc0be89d102ee29d40b6835f069a08841128067162a2c5c0d58a9700220a8c0528b198d3e1a5a58ac29916272fbc0ac4b1182ee05e4306860713252c3e0bb81790c0a230e4618a7a961710ac2024b0585662c0e23580fa96032c045cc81bb171d2c060dc81c1184d2bfe22b84b509d52bf601480ba95f7018c0a34af9856a16b43004af7849602f257ac03500092bce20f827895db060c0024ae980722d62555c533006e2aaa573c5910a7218ca572c3f5074d2b5629c858d0c8a18c2568c3f70b0d2b2e0678ac5820e0962555c369078a3d921ccc75f0731294e269866c8ef7030c3bd84950a0a105a4e9c53d1ebd26ae1fa86811bdd268e295878a92fb1b2437c47a79e961e9c7ec497786d63e424b9c30f059a2fa40ab49659f16101a4aec2bf01a9243e0f6819091ff162c2ef48f786b605dc1a6817b01ca2aac07348d58a564072204c531081122d60bb817b017e0a3c0724819972e0e0c64348019f3e2bba3cdc2631ed90b660bb817b01820b62001c5ed0b61000600080030a6a294a06fc63701bd1e0636886de8eab12fc18e81568e870bcc31f40998562026236ec4c115a919ce23f84028417) (ReplayFast.packedGroup 6 0x2c9404f845f097e1dfa098c55b020903fe0a6817714ea03fc0be89d102f627cc082833906760bbc09a82eb02620bcc5618b07166e155c59985a70022063c54b85991691169e0be89d107e605ec4f981050a7e13e405387290d4611843db87530afa143457c418f958604142a88b0702fa27440bd89f3129a253c3938011152e1a4c0cb86fb031e142c2d38c168a4f08fc1f985268c770534513810515aa166429f817702f22cb404f85a902ee05e4500831d096605f44de89e309f20d6c0bd88c3161e129431d87e30fd21fbc3d986610b6617fc2868b51146e14745038a12944f041456a8599029a14fc27c835b02fa05dc0bc817b020e042c4dd89e1165a027c30684b1062216a450782e70c7a1f8c3f487ef0f6619842d985ff0a1a2d44505851d140e27da4ffc17702f2291c0808a8493af05dc0bc814d09e60d34336809f09f20d6c2ff89ed02fa05ec28e802b144e27fc008801713ad289e0bb8179142a040452b4993932613e41ad85ff02fa27440bd89f30a3a2a5c503c02b002227fe5d18ba10caa2e724c9c4fd06be17b42c34753829a1d4c59a4897829a05dc0bc899290cb13e421047879f06069a3c0cf850d861a123a9c17702f22c82371c14d02ee05e458b8a6b020628b2369c7830b451a6e08285390c6218cc0c4863f8a722dc230cc7310fd9174632a85c28af307640cd45418bda147a271c5ed0a410006000868c81bf14b406f4483841e024223cc2a708c23faa106c20d0c12181c545420d8f0e29d20a6c17702f204945fb410582ee05e40928bf7041a05e40a68105021605f40bb810713762d3450583f3047e19ec0bd89e10dc60d5423c8651141e12941738483013e0c44271845f1405138e0bb817b02f2278427c816d0e761cfc3f78299054e19844ff8a0d0b663d72241c179029a04140858177020e120c4fe83550ca2283c17384a5041a05f44dd8b4d14160fcc11f867b02f6278437184f302da13f41af834d0ce219bc27185910c621cf43bf853d20061a7c320854313f20ef41028049032e029c00889f6890704140bb814d0216041c0bc83550ca2283c17384a5041a05f44dd8b4d14160fcc11f867b02f62784279816d069a0a7c24186710b66138c3be873f0f9e0c2c27f89ff16ca2832271c17902ee05ec4f0845b08c2281c3c08a0c89070534082810b02ee05ec0bc810713c20a7c1aa8651141e0b9c252820d02fa26ec5a68a0b07e608fc33d8855021a1b8c393816d013e18b41888c9d193e0d1439f85410ac61d4c22d8b85143e120a23cc20d02f20534082810b02fa05dc08389bb169a282c1f9823f0cf605ec4f086e302da166423c8a0f094a0b9c31f87eb0f0a116c2308a07141a16b43c089fd013e0a7c27144798b5e0d54327820d02f20534082810b02fa05dc08389bb169a282c11f867b02f62784371816d09fa0d7c1a689fd05c20a7c23c809f15c20c4429e834516621a8c3fd86630aca27ec11280670d3601241de447982f205dc1aa864f0b1a214c176c6190a1508360a68105021605e40bb810710a613cc1a684ad096211e423b84af140e027c2e88a04820b05f40bb84fd06be0bb44e3810507e6161453b410589fa0d7c2c2814d13c60834594846102da05dc0bc82ed1402129c51386d3013e12c43c287b7020a05f44e388970e4e29dc3498579172208022bcc17702fa0bb44e3814d13c605e4500820d1652118451384a702da1b4c04f84b114ee1e1408288970dc61c9c1aa85790c9e2b8429486948af305dc0bc809f118618b42bc8575193d1b4e0a689e3041a2ca423082a7144e05dc0bc82ed1402041425388970dc61c9c279816d06aa13f41af834d0da61e143ea87eb0b0a19c453b85b30bce166432888c30ef2150434a46c18dae1b045a546d3829a05dc17684ad08f211dc2578a7314e205dc44a84f3069a1746338866f0ba21b4c29e850a8da713cc27e83db088a31c2106ca2702ee0bb40a681790da6219410684ad096229cc3c0809e944f05dc17688950dc605e41aa86750cee2e0404f8b5b14f521960bb82ed029a278c22f8a6e8da705dc0be89c70d7b0fc4537420d829a05dc0bc82ed1402129c0be89c713c605b43c284eb0fd61b0436b820d14ee2c7c52a8a6f04760a8c5aa420d829a05dc0bc82ed1402129c0be89c713c61b8c27c835b06aa15cc11f86bd0b32194430088c30ef2150c4fc820d14ce0a7c5aa8a6e841b05dc0be89c706b60d541068049014e004413d819714a908361aa835f041a065c29146bd82ee05e450083550e8629ec31cc5a90ca10bb60a6835505da194431c85a9165118e60bc814d02062d3451b8b470bc2147a176c14d02060bb44f186e30c5a05f40bc89bd167e2e8c19ac01314610bb60bc814d020613f41af82ed0b0a28da176c14d020613cc0bc834d0ce219bc2d98b3b16520bb42528a3b0c3218e2176c14d13c61184153817d02f2040c4de83f3047e19ec19a84b302da0d541af8a3d0e7e1e1428887d51426179c2cc865111862864176900f144d18e60bc886506aa129451d85a50ca10cd60be8179029a040c4de89e302ee0cd418e814b06320c5404f8a21145a2d345b28a3716520fcc0ff801116c2284a0a6c63909fa0d7c0a6858516650d7625f8adc829b05ec31c89f30da62cd423082a706ba05e451a817d13a205dc53a816d06aa0d7c11f83f3029e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c22f83f1041a1c2c0e381c503160b1405286bb0da203d4134827b13f90b160d0817702f20d7c1a68067042e089c4fd420d82f205f40bb89bb07e205ec4f0845f09e613f43518733014a0e1c033836d078e0f8c5024133829a03fc0ff835b09f218ec300850d020a14fc09982c502fa05e44f189bd146e083451842c586b613e407f863b0c0214340a681050a7e05f40bb817902f6042c4dd89e11416280c106c3f316a2117c009869c83ff05dc0bc8b29021628320fec0ff09f20d6c31d85fc826703fc27c835b02f204cc51c863b0e8104ce07f814d09f20d6c0bb817902162834513874081ff03fc099817902fa270c11b8a1b020a053451a823f0ab227fa099c17702f203fc0998067141205f44e1806d029e288a0d5c461054e1c920a7c35f069a089209ac1ab044d04ce0bc80ff146a05340bb8a09021221dc39381330c062cb404f860b0d2904ce0bd817901fe27a40be89c3168204cc0a7817901fe28d40bb8a09061e05f44e1810509f20d6c0b680a50d4604d40ff87530bfa07f44e28ad514562e04170834483ff05e40be80ff1386053c0bd81ff13d104d60bc817d01fe270c0a780a50d4605ec4f4813503fe1d4a09ac13302f203fc51a817714120c3c43a810502da07f4162834505c60b8450d8a2b0aa2083409a42c582f203fc43a814d020a05dc33a85a7170107f60bd817901fe27a414c829f145e28ac5b281348267053c0bc80ff146a05340bb8a09061e05f44e181fd09ae04cc162809f0676152c05286b709ce1fbc2a2454b82f605e44f4817d1682270a273c13302f203fc51a889705ce19dc0bb8a09061e05ec4f481050a7e13e41ad816d0d721a8c80183450c7a0a9c2cc85fd0ea50cee0bb817901fe28240be89c3020a13cc27e806700de290c1d783e0858b05e40bb80ff141205f44e184f3069a0cec52182c500da288c4d08b5d0cde164434d42c581fe05e444b81fd02ee135c51a82e70cee053c504830f02f627a40be89c302da0b1219dc17901fe225c0fe817709ae28d41738677029e2824187817b13d205f44e1816d00de0b1658a8a2f16ca1d4c15386970d3e2d0405241fd912e07f4099c60309e60d340bb8179029a225c07f8133146908362e2850a83fb05e407f8a3505ce19dc0bb8a09061e05ec4f4814d020a14fc27c835b02da19043f187ed0fde2cc414c82a7053e28bc3a98a2b16ca027c25f86610b6616b42fe414f82f203fc51a817714120c3c0bd89e902fa270c43a814d020a14fc27c816d09ce137c1f989ff0ab2152c2aa88971432053c32087ed16620a8c14c82a7142a28bc3a9851d11a1053e0a684f302ee05e41a686030267181c098c66f013d03fe0a680ff020205dc0be89cb13da053c10681330666041429f82c503fa291444b877902621faa0fec14d01fe27b4080814f041a04cc0bb8179061a29941858a6d02fa272c17281050a7e15544ff81fd0ab627e219cc1ab044107f61f9804d03e61c4c7e786a30f5e029c2be800f002214340fe8a56841b05dc0a680ff0202041433d867713fe1554544414f82fa05dc0a680ff0202272c08284f302f20d3411b823f13f227fc2a68557029e19bc33881f58b2218c20a7c17d02ee053407f8101139608fc4ff810502f208dc4fc8557112e18b41068c5c826705dc0a680ff020227b45248177029a03fc08089ed020a14fc0bc813305320a9c14f8a6d0ea629a45b2809f026a225c522862d16221de43f587e30fde053c25b8a830b9e275c32d89fe829f05f40bb814d01fe04044e5816d0f0a0fcc33089ff0b66275a09ac10509f20d544e285ab15ce1932099c17d02ee053407f810113960b944f6816d068a04c65258a8081ff0534082817d02ee05b40bc84fd06be05ec53a89f313a203fc098813503ea1d4c33c8461029e2b54596809f063a04cc19c8b32829f05ec4f981f50ea6118433c813501fe05f44e8817714ea25340a6810502da05e41aa833b1666053c0998b37063a19342d3c63f013d0cee0bb8a75129a053408284f302f20d3419d831d013e0cf633787610ce10cee0bd89f303ea1d4c2308135026203fc0be89d1020a05b427e835f06730ce42868586867319e429f87990bd62cdc3eb8557166208dc56141f5826a04c407f817d13a205ec4f9814d020a14fc27c835b02da2d140fa8b7f0c0214342938b330e822a5c0158011173d07d60a68b45026a04c407f817d13a205ec4f9817714ea041429f816d02f22b54596809f0cea07d4599823f02662cc426e87ed0c8616a459b41f582ee05e40a6810515aa2cb44c9809e826b05ec4f982a7053e1d4c58385ad02f627cc153875305321b8c1518a97067a253408284f906b60d543a086571666193409a8896826304141aa859902622cdc3268539129a13e4210818f8b2a142a098c18f0ea6166c583817b13e60a9c0be89d102622b0c02682370b3203fc0a681050a7e0d6c1aa827b031607d45928a4b0e25063e2cc817d13a204c45618237026a2ccc33b80ff02f627cc0a684f906b605b45a28741152e2c941518a4b068904c62cc817d13a213e41ad83550262225c0c7823b047e2a5c59987410ea6166c5918b06831f04c444b8105026a15645994135895219dc07f817d13a205ec4f9817714ea0534082853f09f20d6c0b68179029e0fcc3a98601168a14345a887b90f662cc414c86e316ca) (ReplayFast.packedGroup 6 0xe3c34a4a61817e385a52bc0c11bc1295605f8e1094a7030476d4a4b8cf619e428b4a49877e025a523c52b1d99167e33b86790b3d291606080bf1c7d290e0b88173018d28fe07a904101e528f63b68726947718641664a3986ce15341e1875f1fe928de3af821a946b1ac437d4a3384c6377a518cddb04d23ac22a3c1ed0a8d28be1348f128f0300c40c082690f0128b605f8e0c945707b45a74a278d861c62371c7830dc5288e1318d2e944309943934a1b96861ee60e2870d0f71286613282631bd12856359807894271c7c12c46f58dea282a507c52b0d29283624c83a69417098c0c94a0983721bd40c94a07855209c2502c0350d29280e70f852d1c2d04f60da813c920f0d9c4834a0184c61c9a4ffc36715e927f6770852b1dc527ee05f8dc493f306d47fc49f788de2cba4f9c74b0ede1ae24f6c0ef019927ae756852b1d5d27a673981bd1cad21b64368aee93c70a3c0d849d784c618b24e8c2c70a5a1712383c5450e0d272e2958ed6938f194431849c5848a09da4e1cebd132f14ac75f4547932e151a4dec4c3094126ae01c8d7493430e9c260849e933b0ad4300499b85ea09ca4c9cd930def14bc6cc4549832a15243c986f6929f3ebc468cf8d0809230e18f8276912f0eb413c47ed83a606c23f1c2f91fc91ebe6c987a78a66366a33fc3a715ca19fa3cfcd791afa0f046bb47799b2636441e08d9a8eaf14ac2988dbe8e831d046b982631b511be64cd86f88ea70cbc33747438dfa1c84392474184ca09a46b6473384ca1c921cbc47d072d1c9e37d871f0e4b064c0da8ffb1e791c4e0e980288e1710ac2e747078df6064a371c5e10b411b0601c80048d7b09947d746b986ea0efc5ed83a68d47124c4d583a68d3b09940c9469b867a1e52348c5351b411a3e23d853512ed19f613e86530bbd196e24f809e8caf0b1c23f80d48c8736842968d988c7f091c10f43958a5e0e5231ec0371eb518ee0b98b148c5b06144ce46138a561e9a2e7c36b170906ae0b981aa8a4f05d4293447982e611e22e4c1850d1d171e01b8b628b8b06047bb45a782de2b7a2c7c52b15b504ce18581328aa705cc51e455187d22bfa2a6c18515e9146e170851a8a970604569454583021a4a273c0370ead114622f879e826308cc098433d86ce2bb219dc2ab0d210cd614f858e81eb118407a41e589521d0a0f1c1e506b2078a0fcc46103f10cce0608f48860700e433e42c589521de2151c30315f509ee2348af8841b0cc452941ff88ca184a0fec46f0846105a0fac26504c635ca0e3c3c7042e1d120a7c28f03650536120821e826b08cc2bd413385c20a5434b41318ace15ea082c243064e04d207fc35906a609c207ac2a70bd1027e279817702f20d34082814d01ea027c07f866f0ce214e40fa40ff82ee05e40a680f5013e03fc098810b020e0414429863f165903d607a814d01fe04c4083817702f605e408589e1054e11840be89bb0cf2041429f816d0c1a12c41888133141e129417386410fd61fb43c28b3107e608dc0e38a0a826704c418880ff01ea0534083817702f605e408589e1054e05f44dd8679020a14fc0b685550ab6282c4fc82e30a4e143c501413181fe0534099810313c607f4082814d01fe04cc081817902fa26f40988a3701ea14fc0ff806700da053c51041ff82fa05e44de83f3047e029435187b716a2143c51841fd82fa05e419a89bc826305e407f814d0266040c25980f513c6118433c810509e605dc0b6834d03fa07fc3c287eb0aaa083409888c2841b07f429f81790ab2155450c8641118507fe07f814d0266040c0bc817d054626f2098c6030c0a04c20fec4a50aaa230a099c17702fa271c0a6810502f204cc5958237038f15644fc413381fe05dc0bc8a01094e05f44e380f5029a278c15384610cf205b4099809f096229bc00983f10d8213aa099c177112a0414279834d067903d607f814d020a14fc27c835b02fa05dc0b6817902f603d408184a7020e271c4f58a790266071c300874114de143435e8a771656117c33d8b510f6e292c3c2829909621c1c37141c7826603fc0a680f5020605dc0838a7909fa0d7c0e38b2b0a3a161a0e3c59901ea053407f8107020605dc53c85a911860bcc25381050a7e190c3f487b30fc61fbc0bc8ad5165a027c58784b1026605f44e384f906b6071c19986610b6617fc286851d0d7a15f453b41c78b3203d40a680ff020e040c0bb8a790b52230c17984a7020a14fc32187ed02f22b54596809f0cea04cc0b68b31038e0c5c37141c78cea05dc0b6835f069a2cc418d833914c104ce07f814d01ea040c0bb810714f205ec4f5810502f229540998ad5165a16a404f8b0f0b5a299c0628bf08267053407f80f5020e05ec0bb810313d605f44e38011047629e444a810509f20d6c0bc85fd0d7a04cc053804d13f2154c28585c90b8e03aa099c17702fa271c1ad84f90c021af4286817b13d6004435d874f038e29ba07ac0ff029a05f40bc81ff0c7607f409980f513c626f413d820d05470fc4518420d82fa05e44de8a13002208ec10680a484f705f40bc89bd02ee2804033806f146613cc27e83e308a20dea106c17d02f226f4509801106b613e4300850d0d761d3c51881c788be0e2207ac35b09f203fc31d86010a1a05340be817702f20d540bd810b137627844fb82a3047600440158a03173a)) (q (ReplayFast.packedGroup 6 0x2b941fd83fd07ea0dec7448e870a662a2453c83c10e421d744b88a1f12ea21bc40f825914fa3fd4252803305d61afa621c04b030e142414485cd188616c2625c5090a0e18a4192812d0096002c0c4818705f20b4c08880e701da0ab416d82910b9a03fc2d8479b801604b4004860304d61e6c09182f9188f0b5418f80ec8f37180c13581890a12012c60d850706460b5417a82f70b6211a43cd8e8f0aba0fec0af82788f3706247428509001604b420b8e8b06d6061c72a817f0a5a1e6c6eb4c4583123a140058009057e0b1c0948e0898870bd4138412d83123a140c38e55025a30f61318dd6825b06247428c3d1d16108c025800b0012141c6eb84050eca1dbc3618721019e096409682bf0252382416381071d2e3eec4904c3d883a012a3dac7b51f6a0e5a61cc4cb0c651e4e15f85090312141c31a86090c623a5a38cc1891a82061c72a8e8f040e07b446c438f898a105a1c6c00b0312061c23584690a4a03a428f82510556077a1bfc38d071d012e3c9818900963a140c38e551d26099460d80090a0e0dfc1a784c909820de448e83a71d0e3a242a3c3c11d210dfe0c4879306fe3a3402581871caa3a4c74282651836002c1bd8e87186630b413e8f3d0e323de43c185a10bc214940da8a0b1bad0dfe0c4854706f23a1c1b3804b1d0a061c72a8e9304ca306c3c9891b18660e041bf834f03123a140c38e5504ca24740bf80090a0e132c26684c1125622441d389211d120e343c587830b461f1430284a50b4d30ce48d891d06de247a2a3c189030e39547498e8504ca151c7bc87830b4202846eb891b0a2a095a2a3c1890a8e012c7428e931836002c38c8dd716e609f4616c0e901da11ac26882788f27061c05045478312012c60d8680809706240258e8d076a06242a383a91d11151e0c48e8f02fe0da429787951e961bf43c981891d1e061c72a83b71a82081c2a38b4983da234a2fac5331d21012e02584f507f63d4a025c18900963a1c1fa8378809706247498c2b0bea3a140c38e5504ca0fec1fe83f50a46012c48d8923123a0dbc48f85cb1256158c748404b836a0d9c0c481871caa3a4c742826502fe00242838b4904e60bfc18080650aba350474781ed032621644068f7900961a12615c3fb0a3d30a648088c70a86242a613c1890019308e10b8eae981b30346964a6b9e7a098c6b54181830229aa31dc3150c752a261b48a8894f30da453c4c2186ce1a4a360c3690d8117261b585c88a4f19ec29345a78cea169a60fc1891f852c860c481148f7b0e2c59046a38a7a1a8a0c1c1830f79305e29e8ecc94f714bc53d4c1583120d8a4d5c037135504c61f58130941b01145064c13805e3672608c2b304e530360178d6a980b098c6ee448f891e0e9a5adc19f16b6066a601c2f705a53006322862897f714ac6cc4bf783122fc629e8fde96c3062481f40038b16000a2b7c56f16c12fbe05f8e38959b3f645668aee97d303bc0754ae98a662ba25f3c6991f2d13c621584f096c33d145b081a497c7379c2958de4941b14f45064bdb9d3a14cc74d44f1975a10143b3876f1e8a1c842788fae978f1cac1664bb589e2096a5d8c171176113c612e825509e12ec60b980c8975b10ac4688f7e975302fc7074ba58a763ab25d1c4630bb52e860ce819f039602725cfc3fb173517660d985d90bb6132c3a94b9d8a4a2e6e1288584973302fc6e34b978a5635a2204c42b08112e5629d8114971f40e40ac4b8d8a5a3af25c2c47d1da52e0676285351d6d2dfe76285311d7d2ba621583c115d10f7e1e083de96ef11fc78f4b758caa183a590cb210a6a39325b8c037005e356a5b7c5330a6a3c5253ec47d14f92dae0198d3096d3132c3354b6588fa1dbc3af8f6f14f92d8e2998eae96c306d42914b5b84ba06d47c04b598a663b625aac0bf1c392d36155829096970cc43384b478052009412781e08f8f14c43e3456f8ae615ba5a2c5391fbd2d067e3810e960f19145838ad4967f0a0c0d44b3b817e385259bc5331bcd2cd605f8e449667127404f47f18fe21012513ca271e792cc676f85311db12cbe01c80351b652cb676385351dbd2cae76985311d992ca61638eee964314cc2988e3c8ec31dc42184185830a2c8232dc00b0ec10b5e1a6835505ae196a593cfe90bcd2c96265866e964714ac70c46f98df2282a590c7430f292c7e769858d1d9d29b653685d68a3314ac28c47c79efa1f1c2e84b178a7a0e9a373c0bf1c1102663738098962b02fc7024b11817e3862587c52d1de92b8e7d9815915270e943fd409995922a4c0e68429036206741208327013209da0e7cf7b039e0674571819a9537099c54d44f189e2069a040c09901012c1e3148aff864a19c257dc0371b2928160c18a0495f30b1c736418f8a7a063a57ac2671cf90f660c081bb07b12b9e19789a695c30efc2b74adf81823b5256ec0c11db109d617a827495b717a480983869553099c3164a978a563f62545c3b904f12a262998794950f00e47534a8594f63b2a523c52f148d28d651a8194950706043498a0087b33d4448443d187b20f4413c4a818696081253dc5331dd129e6299850294ef1c0c0d34a758a5e377a539c327043d29c62958e9094df0b1c7624a6d8bb60cac4d34a6b83da1f9a1cbc039072d29a61298251004d299e0608f0c873300e41e189ff073129961578600871f) (ReplayFast.packedGroup 6 0x16a5e0c1df0a452cce10283bb0405016e1698b32803f007c02d46ff803e1bfa3cdc01f0f3504b600f812c8e17007c385469b803e1a6a347c01f0d1d2a2600f8a88941f007c5074a79803e29e21ccc01f07312ece00f8f58920f007c48349ff803e27fa5c8c01f18411b0600f86c081bf007c06f4695803e1a522e3c01f0b8d2aae00f8aaa92ef007c4bb49a3803e268a309c01f0c25196600f865895a7007c56944f7803e13da2c7c01f0b1d173e00f85ce8d1b007c34648d5803e23523eec01f0fb92dde00f8b90943f007c50f4687803e1a1a342c01f0d091a2e00f868a963b007c7ce4795803e1e52563c01f1ef91e2e00f878a9543007c7a54503803e140a3c6c01f0f19001600f800494c7007c55049d5803e3dc24e7c3c706e91f9e00f87e6939305f40bb89c88d27007c34949c994c627544e78075139127560be817713a92b16169809e8003007c29a800094ef134c338499d88d22672513c16b068e3f924f0c349068e09c24e2c32901d113a625d8675047e158c7e544db89b638b45bb8f1689b7136c79184811c5d136e23e847b1c750e1e1b7838686830dbc1e5433789d20d0419b84db0faf158c2bd8b1d0cc500fe01f800c838b0714386c70d0fad26d6420800c850f0c9c4e2416d912a003202ec05d13b903761fe805f0779015e17f8270809f05cc0b8816f00ae013c05f80dd01a605044f0405b8dfe29da027c04f181e09f44da8c2e809f05cc0b8827d185e013c12e8f3d158a2f7a027c057030e2eac0b88175033e07a4006802d17be2ec402786af0d8d015e617816d04fa015c143828b00b6303c4daca2717bd016e0e6809d0335015e0b8817502de09f460c89b501a6035c5ef8a27181e061c0068b5b00ae016c4dd49b5958e30640b9817102de09f44da8bdf144e303c0c38b5b00ba015c5e089e0936b05cc0ba816f136a008c1948b4c958f09f41478c2f18322b1c5ef4ad58492409a563ca27181e2ec436286cb1e8a1c7c64a4a2784c6289a562c71f0d96032a513c17302e2289c06348c385fe051a3f0c31902ad1f1e15488c28f370dac34947118c8a14e456a862b098a12720f9c257169e3e1406785a3046a0bc40f9871105891e663e18f451e9e10ac1418bb31f2900ae05981db00551e4e56284068e333a8c70584811d3d183e1cd84a08bdf166c3cc437185c20dc220fc3ff0b0d0dc614e873485cb0d4c7f242b3864e091c13b428588c619fa096c38306e1012e15984f509de012c20e83f5083e0de4229804b083a0acc0c48e850f3604b42378e8b01aa375c203876f0e423cf418581871caa1d9436180cf05ca033414c8f79183230742d9828520921cd40df8e8d07f615020dfc1bf0325107e3cd81891d0a012c20e8e8b1bae04b423784070ede1c8479e827d0eca1b0c06683d381de0dfe00580e885671e6c096846f0096062460d800b02fe0acc263841d1bae3a2c20387650d86033407780e68567012c0c48c1b15e505fe23184c104f104b60c48c1b0a12002c0bf812d082e3a2c1b582b31d2a0f4c744841f0c1e17bc13c83f506f63a1c215898106fe25ba307c18907a63a2409685090016105c74582b31d0a002428380ed01ce0ab4148832b063e04ac3198e091d2e11f4163894c8bdf0624268816906fa362474383c3085625ba1e9c0090a0e0e9c572812d0312142400584171d160acc74a836b183605fc20f863504f213441e980ed01ce3a1c748827d055a10ac14887c7063e18cc74b441f883e012a2a3c32905210ace0c48509001604b420b8e8b06d6012c0c38e5502fe151c2eb85ed1d1a0acc7448e91075e0ec47478d4103da2352159c1890096142409685470bbe09f4742800b082e3a2c1b58507056618cc3148645057e3a3c2978ac68567012c284812d0a8e175c15981890016105c7458e85030e395474b847b132216ac61e89208a8f0acc0c48509001604b420b8e8b1836002428386530e3217bc31a8e890f263a5c307847b0a6a1f843ae8391077e0df42a38e868f27012c0c48c1b0c8a199c7478e9104f20fec1fa837b0a823a1c74683c10aea25d2307c47b0a6a183a2f7c4ed025a142402585ef0bb60cac0c4800b082e3a2c1b58e850e3209f43cd8f3d0e3a1e4c337479b83123a140c38c3d1ca91e4e0258189030e39543228e8f0a963a4238cc2b303121424096804b1836061c3c989570f363a5c333871904f217bc2d885db140f0bd45034719930e06241fa837b12d61c644bd4793856626440c48509001604b420b8e8b0096306c0048507030e0afc3188e97188a11ec35f8e890bde18d65728fef074d0ace096804b0312306c74285090016002428381870c6a0acc15f87930c62260474b8c45058e181c70489950256083426986bf0bde09e41fa837b12c625c438cc36f1d0d1afe2d885db05fe281a159c63503121424005812d082e3a2c0258c1b0012141c1598631129a3a5c23d86051d12256c57283a7083e3fba159c63503121e6c74b8c4b0a12141c3148325001604b420b8e8b00961afc159829105520abc2d842b3864a012c284800b030e03b407484d30e3216c417a82b304e11c660c48e9518360024283846d057609e42ff83fb07fa0dec2918e8710f210ac2ae80650e311afe31a81890f363a5c62585090a0e18a4742800b025a105c745804b183605fc00486671d22310c2ed85ef04f2))) (q (q (ReplayFast.packedGroup 6 0x68c0254b4d83122d32549c15515261982634c67b047a1cd25dfc4b9097e262250fc18704e127de005800904d60c845df49e18312024c04b824506420882241c9e1077e3acc0c38e6b009600246f589f7143e3b0c6368033006e00e46ab8d9f1c3a02a45d781b50dea31a4211815b09060202634c27d1545287e50f89e1006e0d846cf49f793ee367c01b8a1e93ef061c735804b1a1206e44f083bf07160d847618a1f007238740ad89f718c2083c2118080943f27841df8c67143d27de1b0800b0012056c04883f907b613b426489f693c33acc0c38e6b009600241bc8ec31de60f046f58263123a03fc4f08c6911f231c410b89331b3e068c1f28095116e0ac463a80a91fad31d670e8deb1aae0504097886e93c303fc0c4818713c20882638c1871cd6012c0c4832901ae0a4415588b7005231c2639c2ad06560a42638c1b91a1131b66338c5c98d724d41b7893098d3012c00488f9012e085c6cf4c678a663bca632c0a11239318e27a834e98c3002c0c480e7203603b262ec3690d293166284800b087e0df4261841686bf06e41af4c55830e06240f180f717a131460f188ac8207002c004894d020605b2626c8bd117e143c4594c41804a061c4268843106e14546738015100530de1248fd6986325e41b78968938b27140b54c2d9cea3a0c1338dd4984b256c2b688f2984311241064c1d9c02098c7854c1b830e0bdc10145598ab2081a2abc305030e155c1268204945f306c1318a2e983737d41328e0298170624120822097d72fac7024b85970a3b7a5f9ce1108f6384a0a9c15303c9015e0c3805697d734c40f68e1681ff061c07f4b8b99ea348c1418d0e960314340c48187009e2c0460581bd17152f9615285110bd12f6611f80a497a30fd413c4bcd82b6039a5e5c00b0a152efe09182f905a91d9e3b3840491a310ac4684bbb860e3f925dbcbb719be33ac1338cbe976f2edc68a826919892ede132826319912e866908ce704ca343a5c3c4c916f70fd41a74b5d937a105a57bc5951f7d2bce1db834e959b118c2294ac592660032040c1a51f3e0dd202dc05b01010a1e02d82868567016c159428580b60a1231ac05b0c6919fe02d867e82ff016c0bf47c780b61f1a54fc05b18592a7602d8ba09517016c54541cf80b6073a1e8c05b07a11a8e02d86a2912f016c44b4a9180b62bca1b0c05b06c1027602d809c816b016c05a487980b621e2340c05b0d010d3e02d834e85bb016c16e42d180b60b42542c05b1fdd09e602d827884ef016c13b47ed806e0012389c7ed01a61c4a53ec06115ed291e0cd85590a451a3623e868c93ef056c55189c981ce0ab407d492d8a661962489c539183d23de29e88df0926001c1d348b5948e2a12432c3c114c520661e083028e3714ac28146f98a5a140a344c6fd0f2917062c885da89fb14ac566439580660e5227cc3bf14c513ce018869286e7108c0be435f86ce0b5c0d2435b878a0d562998a7c869b01d453142d99f0a1b0c34242d78d261c0a0bec36b02f9089e7c58ac6838f3d3c3c6405b80b630c20becc53080505ee08786d90d15027e1318f8480b7016c16c809f186d05e63498b7a82ef098c37c409f80b603041ad817d02ee0d340bd81c7005a039c07280250846112413e8291013e089c5ec83670d26001438f87c90e963cf42e0837302f217844898818844f0d541a68041044d027e02d80c106ce071c0bd817701ce039413e82d70786102c04f82bf0846096c344871a85af00b420e82d7008a2f9463f8c5116e50b5e1aa834d044f102c56241e78846171a0e3c05b018205dc0bd81c70892039a0e3c1c700b603041ad8177069a05ec14880e4838f016c0608c2682f32edc1318bba822f06e4383405b90ca045c1b6805b017e23dc02d80bf1842016c45a811702f230940bd8177017e039c21180e504fa05f41af834d191a08840e38c1d179505e60bb817b017e0394073842304fa162c27e8179001200f4022850b0a720ef202dc2d709f205ec0bb805b17e6039202dc05b0012316202dc17d02f6009402d84f905ae16340bb835509fa0d7c1a6817b189a2fcc28380e705a6175431586450b09016e27c817d02ee016c048828f16b9016e27c805b05ae0d6c1af84e31fae313202dc35b09f20a3c1af81e7022e0db427e84f3069a089c1f189c9022e016c40ccb8707062f3202dc11710320d7c27c828f06b6079c16b836702ee05ec6268bf301ce016c211892d18aa0f1c5f5850713ee27ca27cc11706da13e40c48c58939327245df8bd1170e2f340de8a9f1522159c54e44f989f213cc1ad8177069a05ec229829101d52fce0058c1a822f045c05f8865001631624fbc25d04c606745f9854d177523de27c84f302ee05ec7d34117822e30da105c539022905e60bb81790242048c15f89f6822f05ec0bb80e70846039413e88f70312219462084f302f20d5427e84050ede1c8412d82bf18b2301c090820b008a045a62ccc4d05ad31560bb817b01ca039c13e842313e9314e002876e98a31a4c38f4c2185ae05dc0bc8355069a308416a8045024131367ef853d00b50b5e27982d698371f6c60d4c4b8b2223aa222c44506f5311609182d298872bbc002874a9837030460d4c3d8b2a23aa610c4f306aa0d3416a849b013d3076020809080b713cc1aa834d00b523ae29c88ea983713cc1aa834d017e) (ReplayFast.packedGroup 6 0x8921a1c5551522192a176c30506020c1c50b8125094e2aec1a384c519c50496182830106862b0409288c9068e0bb21a1c30506020d0c55e8125156a09e42348abf0a1e1372176c2ed0cdd13761828301156a0d0c55e83ef024a0d3c13c8ab908d612dc2da855313dd0e961a983470cde19242c2434386a6339a176c61705d90496180830505f62acc1838a1719b612ac55a817105be0d4c1a189cd09d6296418783a50ff6154426e8301060a0bec5598307142e336c2768ab50cea2b0454284c509962adc0928ab906de0ddc5fe455189da12ac18282fb06022acc1a8845d08ae2afc55c8ccb0982132c2d98abb1582183433043a585be0d4c37283a5027619940248067017113ae66d81710aa10d0e180830505f62acc1838a1719b62ad40b8835105be0fc467784eb13de117c1a18a590aa3131c26984d1099a2aec5608ab71572183433a83110aa21cc4166434389da12ac187834300de2adc5428ac10cea1ec21a1c1570dda40e434f873b06860292275c307060a0c0450b82fb15662ad41a88cef07e212ac0b883530fa229646538cf50dda13ac34f8abf17b2029455e823b0aaa2c6c54747d18956131c26984cd01ae2aec5608ab91562183433a831108ae1f446464cf587e213b4255817100de329c55b9039150a13245608ab90cea115c39d4cef89da33ae007801301f627ba66dc101020e29642638aba8ccb0c3c0ab44eb860a0c0455a8411060a0c041838a17074a336c33c817106a6117426ec4eb07de33aa208c3050602336c3328ab705f62acc1878307142e0404464835309ba129c55d84c3073609e423589ef156a0a9c0aa86eb0da203cc0078013139a02f402c800d0822126c30fc6210c3e142a66dc30505f60c04559830f060e285c080834709de336c2538abb07fa0fec1fa8ab5139a2af455b850f00de055c37687b30402158c5608ce38c3619ba66dc3e7060a0bec1808307142e19e40b88ca72072338a332ccdb06020c146778ab908c6199266dc301060a0bec559830f060e285c0808cda99df0c1417d830115660c3c1838a17020219e40b88155074a33bc2a88ab499df0c041828307142e0bec5598101061e0554375877308b20d1c2538abb0cca13b455a836f086216cc2da8ac10c3619b2332c30506020c1c50b84a7157609e418282fb06022acc1878307142e040426084c515722b042da8cef0cca1fe4377815499df0c1418083530ac633ae55e8ce78aaa1612672c5b50cc1336e0aa90390cf205c466d8ce38e76117455a4cdb87d22ad2665c5a90bf9329e559830f0202055253ec3fd14f9037601383b107760372648c46d057617f2646c5bb0cc10d0625a83409917172c5f04bd987e62f62642ce5d1d7a07b46a44a7f87ea29fa63bc5930882105a093c3f5024d06c610b8da080b706bc0d8819d03360c9c02d4615883209e226dc615158d0abe15782bb196e136a2f8c5bb11f5136e15c82af0576136c41f8c85056a0abc26d8915057617c40c382b91919136e64584db0be20ae415a82bb08d209e41fc83f70052148c2fb8c7712463244289891a9923062467a8ca7034623b22fbcc910bed322e00582af0576322c665827908ca03a2665c2af057632da664c23d046a2382660c8f912ea15944bf4cb78016039426680e898e331c441f45f78bee200a64ed03b02b1322e64e83fd05760ad415c802919160abc48a84db03120d641a48221102224740c4800911da02540d18071196d329e0c48359194b0d241104ca3908a005c4af4c9f9d42070472c4c9d85760ae426d83590692062411082af193e32740254c9f990a20fa64ecc710346005c47a4c8d80522eda26dc2b9057600a426d82b5057222b4645c5f118ef061c5db4c758016039226dc2b90576136c41b88b300260ff440544db85760abc00580e908d217c426d85fb05720aec1578c7504f220dc1ac8349099a22cc00781890012004c291880b18ee276226dc2bb055e0ae42348c7504f2003c41b818900120d441ac834909b613344598013101631dc05d44db916e09e4284800b0012141c1be85df1172199c26284d311660b541d388bb082e0dbc09584da98ff202c599c013116517e61318ce68be317c42fc82af05762ccc63ac00b04f213440724b3387ea17c24f4c3f515091e664f481b903823a622f8c18705760d441ac87990be22ccc41c45f7802a210a2f8c2bb0f3231fc40182b9106e0ad441e82af107e31d42f885f70312061c0c68379108600546458c8c993306ec6714c89830e32241418c9919d932260c4818719b6098c6604b8b830e32223cccc7f18ea17c42fb818705720ad41578379083a327449888b31922012c5c587990376337a64ecc9d002e004c4054c9d86f2012c67c8799830e32743cc8c9904c622bc0dd8cc68f3333846768ce719ca10ac3cc8766993b061c48a88ad17160a0c0dd8cec9933098c1418cca971706245c54c9783763302644cc8919bd32561638d0a992722dc459836f1171324600880171035323e2658628991306246444c8d830e337c73783831ce5322e676828319b5322667781bb1a1d321e455818d118d31fe63a85f900160abc15d835906920ff405d8c7f01d132164578017126131fe13c8189001231fa641c8d706de2362640c86b10e20dbc4374c7f899a31de110809698eb0ae415d802898e320dc0d1883a98db)) (q (ReplayFast.packedGroup 6 0xad615a85ab04e51fee18e866082a7054c09d47d789822bca3e3cf4f17fd1f161fd82788e5300cc62e470d875209e22fdc4190bf51b2e26184c7012d184e10b86128d8f163429c8c008d8b0d9c28146ab879a0de2354c417087f10fc13c46178c2e1f1220ac12f195d0a8e20a850a851b098c565427b81861ca20cbc54107f62a42065c71b078e3282064c3fb069d031e03c86a5186901e61b3817302e22f7c06486c90d962c7403c8bab006630ec1d78c4f15a6312203cc36707760ec46248c3b0a5e140a027c04f0e19015629a8a94809f1f1c61a842b18ae013c4f181b517be01544be8c0e80ab013c3e38c350856315c4f18bdf036a05cc0ba81cd17261f5c00c404f97be05cc60c804f1726015460781b902ea006435586c9124a290a027c055181e1f1c61a842b18ae108c1b5817302e2013c5ef8925018e1b2436586c3163a1c7c3b2802d185e0964203846f021a2fd405f8aa301d200345e180f70a0e142401b85df0c6a30ea02acc190f8e30d4211817302e205d41468bdf00f20a8c02a819d01960dbc4df802113c9032e02782a302e605c40ba816f019626cc4dd89c101a20fd454f40cb809e0a8c0b98171004201841fe80eb13ce02144ee405583d205cc0b8817504ba065c06580270d8e01843578055175501e6211804f0f8e30d45ef81870856315c0b981710af2066c0cf827b036a097406586c50d861fec359876506de01e45fa81f70b82316a03cc17502de02fc551800d178600b403c428d8f8e30d460c842302e605d45c9828d11d6066c0cf825d160a03ac4ef82ff17be230c7f286a907620edc02f815f06de2a8c1ee89b693bf05cc0b88175136627941fe824f06de02ec04289e691d72e4c3e38c3508460dac0b9817102ea05bc53e88eb136626ec4df836f13820fd426889cd88d609e2475c1e9167a018c5518bab0fce2f0a146c1870f8e30d42158c5706d605c40ba827d051a0a246178b5b03d202745d587e700aa2f0c357811d0d1600c45fa47fb830e1f1c61a836b0d8a1b247a78f4515de1fec5d588eb163925f60b98171124a064c4be80c6924b098c61748eb805a00c400680bf17e91fee0d2820f077e3da45e18909189d1aa60b981751486006c35486c48fe30d942ed47d78d561b245d847c78f8e0dea3e8c3b102811f1e211870d8e1a2f7a3ddcb7b06f11c360b981710fe2032227bc3bf09ed1b3e29a83c315290bb628a845d05da1c34367421d843a2bc23dcc4c1094102ae01d80aa8f6311fc2408ec683a700dc5c8405983a601623d6c2050766080a3c2c02f01362854343417b80620d9c0bd451b8292108c07642cb85c2095428d872d05950d1611a82e906891dfe17a87c68eef130c5e84769999a383c1c18e148eb713245e8473188d22e8a389cc5308090b6623e840700720dac629407f81823b5c530807f01823b5c1b58ead1bca29843898eeb04ce0ec46a8803105b11c4e0d780c11dae3ab46f28a611dde07dc163847f0ed21b6408784df876235420d7c00b17e101fe765847d080e1db453c8ee880b306bc389802707fa309c03f805909bd1ca624a83b10752011420c82790dea1334268877a8deb04ac09182f9028d1b961548291068e09ca368c7730fe91aee15782890bb51a961bc8b8706f519b629a8ef88c430d4c1ac82728c3f0f043ef8a788b43168430bc7830f15169625b8ce48b07094415582768afb0824475820286830fa41a041c58a2207145f2457793be005428987b88aa712fc03a856d15c5154615b81de8a9f04c403a8319193912c61f58fc087970fac2b381311f520f2a18bc4b1062e16dc3308bed0bd104ee25482f3027513ae18a84bd02b11386009829908be03ca26fc2450171137601c80311a95121601c84810a6a196223cc2830de90ae628f852305722f841bd4411863e21e2207c3f108be004c14f80c50e51080610086a517b10cfe35d869f0da21dfc19f80f2870b05c425487bb05890bb615085ea844b16a43004125860a0c04092822507f62af2112c12509ea0f9c18383050602285c0b883510cf6089455d84a707fa0fd44e68ab5156e12bc1768ab908ae0dbc3be874f19d60e12176c3050602089455d812507ea2adc2578ab507fa273417d8ab3060e285c08384a70cf613d427783e702e20d1c2078abf08ba143c3c2873b0f6e1ddc1008563158219bc301864705d9103e09284f506a216a4665834388921082176c48508021082112c125060a0c0417d8ab3044a2afc17686030c362b0418883e707fa0fd44e68ab5156e08fc28784bb0fad0bb61828301044a2afc09284ef07ce0d1c1fe83f5139a2ad455b823f08ba143c176864b0a7e0eac2be849b0f5a1004205877115720dbc25a842d0b6616d43368ac085db04942778925060a0c0446483a10b4908960928301060a23242d482250c9613bc1d5854f0936103c2854225860a0c04464861e824b0c0418288c9060e285c17d8ab306a20d4c09284d709be129c55d82ed15820c441128abf08d216a413c8ccb0c02130c2d9850d156e339c55e85631f661fdc3d985770a7e192c3108fc2844b0c1417d830115660bb45608311060e285c09284a7157605fc55c84e109ae0b7c1a98347082216d452c84c704f211ac4f78225157a15542c183430a1a180c3ad80f4844b2ad455c85b515660c442878479047e08cc4e68aad0106) (q (ReplayFast.packedGroup 6 0x332c1bd8309068a120c7618ed106ce237c76e84070ede1c8412d810900090d165df8a9302aa26244ad89ad0dd21bac22c872d0ee610bc203876f0e423cf417082cc853b04d4005829d01d90cde16e8dee8623097c13089ba85e7002c13e80ec8567229c44e84b7026a142400585070c06318407680e7111e09f4156846b063608f43158633199611bc45185b508b216943fa87cf0ee610bc7598187080e1dbc3908f3d0542179c1328e6a853b2ee411ec189157504d609a82f31fa6002c2d48469047a2974210423d88d21dda117c5550ca104d60c38fd305e60ad415785090bbe16cc00580090a0e180c1be81350c6613541d382fb063e0b4c07e80e708da09e411e8097045e27940b78bbf152625fc4888809063201d40aa90390dde0acc462829d0622155c47489df177a0d12188c29d12fe244403a8319030e25bc2d382611b0d0ace18f82770456061c208858311d225bc1748bd30922361a117c009012e141c18f8277074e0df40c3889f113a229c44d8891095a223c1178809063615b444584110b06093c44688a1100e0ba40ba807109d2097c6c3423d831200241438093044508be44d88a707ce08ac0c48009030e025c447831b0ada19843fb869f0f6608bc4038071014a361c0dc8d8c845f094c5788b43114104d61be81871fa60bcc15a85090bbe16cc00580090c06188c159830906960c9c04b813502da2274453889b1122223c25b86610ada1fdc3d9823d111608bc2d5807918dd08f61578189030e0784286851d0262228209ac2af0312061c5df823d1fae0784007850d0a3a25bc18887fb0fea1fdc3a787b3066e23e44af897507de04d219bc33711f623d422b83e9070d0c465df898912fe24444b689a500ea0f2a11ecbbf02de061c15a823d12b625fc49588c5122208bc03a8bc506e240e433280fd02022eec443423d82de19d43fd87ef06220cdc11e449184be1cd211ec8ed11561d8411e82351202155c463433780ea15b46cd4311928a247445b88f9045e0dc2159c2f30c46061c7e982b5055e14242ef85b30312180c248831102de2efc19b82b30cea0c743fd87f90fde1bbc0ac806704462ab44f2830704ee08ac3b08553128a0dc445b476191e60dc445542b38b6600240c3895b12fe24ac44388c5061e0b84183829d0b4e155c1598911012e277c03a8d808b4f25fc0b78189134a31a481c815900ce01d41118910866f0c441798fd3055e14242ef80090c060cdc4bf8887060e09dc2c1824312de244404b84d980ea366a19bcbbf0a12177c2d98a93063a1fec07e87f90dde0564033810517762ab2188c1871fa60bcc15a82af0a12177c2d9800b0012180c0b6889d114e214c44d8891062212dc183866104ee1fbc19b888b0b06090c127809712de223c40380711b350cde115867506220dc40ba8b01066e201c12988a089230bcc31185b30c06124226bc1550dd21cb4166449189222624453895b12fe25b425c830f02020dbc22b815508621dcc375449189ae169c248894109b222622d3c89d129213660808a928923002c0048457092205b444d831106de2854330449188ae2a4c3fd81010fea25143b9836f08610bce7e985090bbe16cc00585070c0618ac314831f01ce11b43bb84910236135c26c82f312d6261c452897b08ae0dbc50a87fa89b3214c43884d7190221ac3fd84571429046e08d8ae289af135c26c42f38922141c28486291fa6002c073846d0eee16cc30184a905e6136626c84b70976169c4b042f39fa6141c284862b0c52177c18f800b055e039c236877709520bcc0b884910cea16cc301876115260c743fd87f30ff2400c37781e50c8205642cc860101fa0b4c601835300ce14fc0c4818714e631f461485230aa601b40ef8021103d1d8644e889b0e762262248c5070a1218a47e9800b0bbe18ac18f80e708da1ddc2d98989114e26c44bf84b902de19dc24882d305f2221c254896d0e77115c1b783e90e75124633b877712fe124408d8279110e25b41f384a908ae0dbc39dc7610e752a4e5df831d152528be0c38a2f185925be66088f191e215b42b389a48b4f25bc44d897f08ae169a578c3f912be22644b6855311e9266e0c3899a95c70be416941038206041c080889e959f19ec33c89989597131c191811f02d52b062658afe957f068c2b38d8c957b18c4262862a87970dbc1e54abb863e0a4255cc331012d2ade659812f19a52ad603a8158956721ec640886b10ba21bc2b385131e4d2ac60368dba955b221c42e855310dd2a7e12685868e7b05d422b873c942f130413c49bf937e285c6e84385896a0fa433b838481eb03d423080f1a08203c20e3c3c70a62071c1ba47e584ca07b43f28b528d531aa42458278952b14ac5674a8f88d60092492c92504ce09946944a7d8d020dea52ec593082d296623f8b4103ed1a3601c868c9437144c50d433984860c9c19c4a4783b2291a521c645077904b61b3812c94470d9c34a4a17837207046ec4a158fea1dcc21849ef81d603a405f816a8e7b0fc439e49e78366078215ac30105692796495891d1122154c47649df990e063444688e911ae154e18c855293bb03bc63a49c184a207824dfccc7192e32fa4ddc6751ee50aee23682bb0bfd26de0dc81bb1a0126ce4be8c9f19ed25f60dc81bb1a3d249669f8a231abd23ae12a8d468b5719d41888a5d06e1) (ReplayFast.packedGroup 6 0x4c41c449d87fa127235dc189030e093c01081de893b0dec02b833107f602ac004809509f603f402b800906f60cc42d383fb0156025427d8fd10a12176c15784f50312061c30186bb004e12740f085ed0841127601382af06f613d400485070456076c12480ff0c021574032849d0b3205d423a84b90cee1afc0a984a903ca013480188d90dd3234c25a873c8d7f061c42c8c81190902ae0c485070442088c6058243015615742f346bb8a12169c2ed82af00ae0cc427a84ef00120254332c0fb13dd12e60c3898711ca12e44b546238a121aea30cc5151a01179e0c388b9115222dc25c88b28bc7062412382208b4f015c2778b4a8a9f06240c3854e8b4b0444318454f856e147601281e289af061c410880d103e206c25cc36f190912b62f185ea893b141c2ae882110262094416881f102a206c406881106de150c12a8f00892320140a9882c88eb24cc4ba8945123a19ec239c30b05950d1601380fa802b08fc0d18297002a286a188c28116310c3e0dc82008613090c110406f80de223c038880680df01d4037880e85eb277441b42b3855e06240c382b2811b0ffc1578189030e023439b89c0856714744e041f186de2b6a09ac189044501ce004809107f2025a02bc2b306f613d402b80730a12002c0c4850701da039c19582ad052217340f8841705ea18c409a870485eb0cac30e850700122b941f383f507f60ff4615824506222b3c004809705ea002c0958309131e228c18789788613002404b82f5001604ac18483451132226c4508807111e143c1b780711b5d0d161878945103e23e44ba895f021601b42878d7a861f0c3c479880f021601bc3cf430f82de0c6403a87230f3e11d42398db28613227c4b88963131a0c2447e42e19566215a0f8c073001603b40c4832b01ce0ab414885cd0566186c31381f105c10c26287854e85eb12e425a889a85c313d42778509001600240c383a9093a048435f842083e301cc313861b001603b40c4832b01ce0ab414885cd05c20acc02b84011fa20bd4188830910a6220c25c887f0312061c21787710f9613fc42f8b0501fe0ff461581f086130edc0a042f587ce0bd418484b902020c3c0aa86eb0ee610bc188c45908ae25a2184c17107ce228c452867908b212a459c84b507ea226a17ac171112a254c4ab84b90cf211642548b3885c301cc00581890b6603b463980e6848b062400482210446091404942df8312061c5a342b387de002c5dc80730656002c0c4829101ce199c4e6405780e6002c0c480ed01ce0cac15682910cce015c059c34504f1015e039800b01da062419580e7055a0a442e68057056602cc29242b3809606240c381e3117226dc66e81bd1cc505460c4818702a206f40e08d7e82a306240c38d850372362a059c189030e30ac0f1405780e6002c076832b016623ec02b815104230acc025415180120bd202bc073001603b4195818901ce0ab414880b311f617344c2889d0a12061c30183111292054407e810110e22eec4c380570d7e0c220a8c04b0632061c0a8891f04e20bfc05082df060221c42cc82cd130e18640f24151863219e40b782a105c20b34397872b0dde1cd410881508623261428481870c3a281c4c385b10613247c2cd8a191cd102ce0c480b304410bd605780908567308c6c740b38166090c013413585ea287a084c1db0afe148a039c2b30612262418e810900e62efc09a800b0312180c0258283126a039c156823d052225241a38311123e0b8426b80fd02023f94438431183120ab41488347143d0c26084807305662efc09a85090016062428381870c060fbc63080e7055a08f4148862b06120d1c1a5837b092212b464882b50c8a08142d285a7062223cc47682e109ae03f40808fe510b90c46188891711920b8c26b80fd02023f9442f431180960c4413088cd09ae03f40808fe510b10c4612f867502de0ba411683110e6a085c5c745a7830e39742158e608b4b2efc4ad88e912560ba426b80fd02023f9444344ad86f62efc2c185a5143e12b417084d701fa3f922d2c5830016002409085530202221c2da887e8b07256c2da89528aa7383c2158e1289f32f1c39a4491826a002c28483ef0312039c1568507047a18ac235863305ba0a441a3841d08230ed432843ef801603b2164c2c904c609946fe42c995ea374a039c109026a002c0c4818700e60b2421580ed01ce0ab411e83ef08221b942488e711e1e37cc13484ad925616d44934491801604d407681890822039c1568291068e141c284823d0c561944319846b076a0b72208c10900e60b24215841d1d510fbe28385090c5611b466543cb8b6a16e449f434d935a16ec49d407380e60b261bd8ea480e70acc4c4831d02122efc09a85090016062428381870c0601cc46f8c6101da039c47d82ad047a0a443198949068e0d2c23782c90f5a2362164c2e305923aa43978f9b0dde2ad21a2c00b068901ce0058073068b11ac07342f3806e3a9a039c2f3068a0acc47d8d8f00e60acc1a688fa868b0d1409a8a8718c20acc4c4831d177e180c03387550dde1fe433185090012141c04b809111f60fe42b282791306130c1298c090aaa18a21a2c00905e613e404b42f3826a3182084c13502123aca14ec36b0f361e42084c00b01da141c284829d0c6611bc31582f3056604d400581890c06039c156846b0522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12461a8865109a209e422a818706b2081415780290a4a16242af85e7092217dc5db45e7810a2bf22afc2af052622fc45688571182313456b85ee85cb005402b828909a20dfc154818706a20d6410282af0692142400485b1068a05ac311808500ca0b92144c351002a015c1448ff10abe2a442d3c5090a0e131c26986328abf015c1a882891fe20dfc28485070ca2188c4ed449180120194464885f115a248c4948811009a150c248428986fe0a2402b815f06b20d240c4815b043e19c400a82af0a3a0d640c481870b0a14844b78119005226cc2af451d801612c615580e885cb0d242848a7f077a19c454889d2802b0fec00a4225995a3d3465541c586a20d2428485070c5618a408f82d2828b061c608401587fa005208cc1871ccd00ae4d986e11cb206f473f401580ae005427a8119055e00ac28685090bfe177c19483f5044a14240c480090a0e18ac314811f15963fc404a8353044100ae02b801502320abc1bd84f507ce14240048507030e180c1fa814507720b9428e855d056a191432485fd0c0216cc2ef85230652035c1848277005625bc04a822b0962169c4188825038a207a2d3c5e71902169c0268d5c8bcf346c6b1809b1b61169e0c38c331902013449244b18962203228ec5090a0e156c31586290646047c601414587ea005408c82af00120514172806509761444605852312de3b8a288c5090a0e21e4124862b060a09da25dc187068e2a02172c3f5002a13bc02b800909720b9404a8a2685cb015c00a84b903120cb4172414587ea015c00a8119055e0dec27a8509030e081c26b8511028a0c2429180270bce17fc30085df09761afc06b804d0bee23a447088d70ac6347a0a2c05706f600541fa8511030e081c26b84ef00120254258804d0d7e12e40a2834702d512c64b788e911b2238446b88d3118e12dc11f8c8300e212c2288c511061225bc6a94511830e081c0c48523004e179c69d8cb30372350a25dc5090a0e12e40a2864705f218aa0e2c4bb038912e628485070226044431943cb92f214444ba411980ae005428485d702320f2c1a6851d1de60fd44b783090a420cb40c48c0b04462a8c25c85a71dca313420a89ad0ac626622d3c00900ca21bc40f895f12f225d446b804d0a1e359a1e5c189065240621a6c3cb069a26122d2c187130a25e44938c310592202228ec3f90a3a25bc2d282b70d75169628f855f093a3b8a2afc51f0a12175c2af411987fa04622afc8c5117e22e462685b51e6d14760c4832d0c5d046628e811887970f2c4c485b71269144e1948b4c861306241968308838b157c32e41198052005408c81c5093b10544cc851312d11056288851512cd071600a8029023217dc2908d008233148428485d7118a22fc40588b9106e313445985b50026348a00ac0570312002419885a70b660fec00a85cd0232105427d80d70c4616940e283bf07fa127207ac2a701e91ba60c481870bee1b8437483c119e234640dd8ce08dd306240c38d1d193233ca370c189030e33a44be8cf68b4b06240c3851d049e40b228ec189030e147c28e41c5838a00a42d284b8838b06240c38847109a212c422845907f2147c012880303c608fc41b8c410bee0a944db81c48b4b14841fc895f12f222dc00b8618882b0edc08c805716da02aa08cc5a7002a17346158118868b002c004834482330edc0c38119076a081a08cc3b707fa00541fd805706f606240c383f507520ed435f80d7004a078c2f38cc90bee04642d28189030e10544df45a5830e2fac6688c8311a504662d383fd076e0fec2d9800b0012180c07e8119068b186c30e81288597216446480c51071079640588b3115a20dc0098bb6802b169c02b84f50a12002c00485db055e005430d861d0b4a04a427d80e903ca015c198800b002a186c30e85a501d214240c385a70bb60ad415783fb09ea180c37082cb060a0d1413b42cb85960fd4437881f12ea25144998971123a05c411b867b020e11ca165c8e111962164466880d1192236c33d823f061605c408382ca8dc3015c198800b0012005430d861d0b4a04a427d85090b4e176c0c483bf012a08841a980ac8ccb204c12a881488eb207c0ba84748b4b14242d385db002a0c1c056c5a90821005602b8331002a02ac27d84b9015a050225cc18900120fd424ec09505cb0b9411040ab8a12141c08985a4802b14242d385db07f6015c3018015015512460c481871a8a34f40dc8cb483cb02bc07d4015893a06d4157837b09ea0f9c00483f507fa148c01386010b320054664806509ae1afc25c8677095207943f490030d3e124402680a701f617da248c8d90dd2235a00ac1b50a460cc400481871816081c04a8ab3009213ec07e81530922267c4bd896b127a242c2b38014893b06d4157833109ea13bc004850707ea15741fe8c0b0cc902ae28485a70bb60abc1fd8057066213d427780090a0e127405583f50aba0ff460588790ccb025401386648157141c004849d0c4e2b9428485a70bb60abc1fd85b300ae0cc41bd84f509de180c1fa83fd0156025427d89ef01fa0b44115811900ca0d16124834482330dec1f38187040e1afc26b8171097219dc254811911b2235c46984b50e7504660c38c85009a04646a544b9830e081c25c897a8233013409d86e102321a7c3f580a3058a0f0c2a18974893b0fd424e4705901a) (ReplayFast.packedGroup 6 0x20e409b8207135e191409c40c581e6047c00a8465017a031409b89af0b5204e615780250c0204e42ab8c370a4504e6012818711a623243828bb6826f005426683310e11047e00a82af099a061c15a8271135e0d1c38440c5899a119413c83e7055e00940ba80c51236245442f881106fe0a6402680f5970607e2062c2af01fa009407a80c510d6013440d40c5899a119413c83f507f60ba414f83e702ea0b8422f80c50026013467c804b191221bc43d82810506172c2748886818b0ba407e8805104a207c062867b1bb6199408f8823094e12bc7de813881eb0ba414f80250312061c09b82e10276005c009880b100a077c062822b01e904ee0c38cf91956098c654413785d20a7c0c4893110d6206c062823701eb2e9c6ed8d2b050204da079c025017a14240c4818703b604ec150838503c609441a882b10a1a15f40e180f312d2210c498886b1036246c02680c51bb603d469540f3817a076c09d82a1004a0e141588189030e078c286850904a20d442be81c301e62134414887f044a249c11b840e81e702f4012860301fa076c09d82a1070a0a4c1588189030e078c286850904a20d442be81c305c205d433c845d05920bb440182a5107a08dc2398841023e212418b8851068a03cc2cd884e85db004c4028811018a376c02580f5850603d2170c83f1026218448a80c508a10b260258cf908ba19e40ba82a7100620cc1f881f8854f0a0c51f41c3804a061c47188d30596232441c8705197e331413281c2854300940ba8187117e22bc45988371016215c33c82a700260fc40fc8559115107e60c482ef046e01340538cad062232c209dc1db004a061c0da85f70a4a04ec0fc82250a2a21ac40d804d0ab2234a112c187105221fc026855911c507e601281b50a4a17dc68041db804a02f428f81f10a7e076c0c48025030e147c0f188af116620dc4058c4d117a2d443db86d509c107c60c48025030e147c0f1820703e222cc41b88a91016313442b8013009a32ca0f8c51f004a076e2fb81c5893a340209dc189030e0892098c411069d03ce4278153106503c60c4832d044102f6071801481170b2478286f11cdd015e15380f103f1005602b851d0262142405e81c5002a09e4258800b05c2176c06b84fb0b6611540c481870276022c423884d0542210c07983850a4a20dc4df851503b61e64131826715223a020edc1870bf22e2a079c843001e009416f80850a1a21141f481f08117015c0988603017a071400a829f0662142413c84b100160b842ed80d709f616cc22a8335070a003c012808b05be076c07980850282143428f82770daa16141d287d50a7e17a417643858312061c7eb81e304a2147a19ac5b30312061c0148525066a25a44598385137e17dc062886b0e1e3f9219ac25d0a1206240c38335002e26fc5db8385018a16c45dd887e866b22fc45c83850026202c04288b706de12d421887750ee21b5c3e5833509fe215c5dd88c0870b0a7c0c38bb701e6166436a87d503f104ee02b851d0a1202f40e2801504f212c400582e10bb6035c2d984550312061c09d8927107a246c153837f01e61b543ea85e90a1a145416f8c5086ff003c00b8013115a20441278fd685db26144bc896910fe0e144d442e188da17340744131838a015c0ad801502620dec1f142a5906620e4026880282eb05d40b98802849700241258241012904c602b815b002a071413c846b0261079610b804a826304c409dc187014200540e28a90826300540e28a910016015c28e80e9031202f419882910b9a28341be81870b4a079428f82df03c604c417285f7082a0bb2098c1890016015c28e80e9017a0cc414885cd03ca147c0c382df03c600540e2827906fa28342d282230b6603f422a8afd016e092c02f804907760d14170837f054a10542f482ed0f9a1f4c6518fb10f6604ec4cf813112150dfe4568ad7145d07960c480bd002a061c0f2825103be16141dd80b90049079600580570a3a03a40c480bd06620a442e68015030e1494014858113b20dfc0f2451d802a071413c851d08d23f4a28ec057002a071413c80bd096312b4005846b01d112b60c48546864711a413c41c580ae142428384c709a6169c314832305f6057c16940bd838a02f400a805708d612460af8278838b02f41a8801500ae3fc42d380f904f102f61578359002a002c0e280e905520aac1448029077602f41c384598bee202c5998836870f14940c38bb7124e22b430c891a86ff0a240c385f705da2edc493851512350bb61bd81871a322e8461942e58a4a00a40c38837115a22cc626880b00262e82144c5090c8a16c20e2c359002a16140e2835100ae0a2432880ab1fc90a2600584b1038a0d44157834900ae142414482a90bb63f9453b84b885130abc2908599030e0d441ac8205051200a4172849d19920abc149837f08b20bb42f5898312ce25d442587d3002e0fa43a8838688b3116422e896086ff0df44c28969109a30c400b8d1885db0dfc4af891d11ae328c0c682ec86ff0a4c2f587d30f661d441ac834903120fac098822111ea23ec41d8017070d0b961578293106e22dc45488bf117a31341f5823908c212b41ac83490312159c11088aa8513005402b84d1152107161a8801500ae0a2426882e5038a2a4432842e585120dfc154851d002a015c17284908abf212c41c8543109d)) (q (ReplayFast.packedGroup 6 0x84072423f831222dc29081a307963a82117c1e500de06240c3824f0c4222dc03181a3031a3962112c3ff13b2094c2c382d1055e07742924203845e2252098c0ab002a04c40b58203044a01bc1ff834e845f01d44a24225801202ac04b8d8f0262002405580971b360894117888f11de09544768d7502023f9c42e422f830e36746c08265047608bc2b58c648477002c004836b06d236543518d92845f012c0c38d810c5a1e2c0d18f79141635aa112c1870ffe23cc4a2856b1b3a17146c0420382620024055809700c2080c1128241047e366c117823b11f224cc12a804b123a068c15888b68483002405580971b1d08fe0988203044a0024055809700c2061c6cd822f0476226c49982551aea2474080827305fe21ba11dcacf047622844cc88e1127224040b784bd062a0a6c171822d162508ee0c3856711de095405088ec845f254447985671289089600480ab012e00541578c8b040b25bc6cd420381560054098816b00de07ee1fe834e83f30284031416b802a142428384c1187104c60b580150262132c0ba896f05f608ba098c16b015600541a7818707fa0fec4b783250e120b4c615813106a60d444f3416b801202ac04b80150016141c0b583a703f2285c1fe806f1b3507e623380e482d700240558097002a108c6cd806f07fa05ac0ba834e82d7002404b837903b6366c0c38e6705f60b4c1a4899b00c6099479685c71e65018e476891d00ea2242030c16b00c2018a0f8c893126601d447741db9012084447c41c5916e01d444541538312061c0f18c37055e147a031c01508c6018a062c06f197102b624e8c4c80c700543ad80c50a1a018c18285570156062400481870126088c037815312de361c6c68da7015a12ec1028ad906b2092427182911b860a0c4098939061e22ba056c0ab03120024049822300de018c2ab815312de369c0c38d87018a14340b580490a7e19146e08265014202b20a9c0c500c6155c00a84cb0a3e156c25d8708818b06240c381c5018a02ac0a88027026505463ad8014829b0d7432f88a30b6e224a062c063060a155c0b58049030e202c0a68241018a08120a6c8bd07e608fc055888b0c0622ac03680a30d6e1fbc81c814d0c3a186c45888bb0966042c3f0414d92060d7446240c580c6155c45e880b0156222c0b58049002a062429f81fb0c8a03144558c0b04460d240338601189a16f2062c8bd101601b42de8027018a3132031c17504f20fec0314133831200240498223005604cc0a88cb880c705d413c816b009202ac00a8509031200242838603151612ec03183f5012605340ed82af0e1218ac288896f1806009c29180fd0056180446088570b32054a0edc3f50312061c6158111038b09242a781e0823714242838629023618aa09cc01508ce00942328138822304c408841c3887609e2098c0270a4200240488133026222ac45e8567116d05ae0c382070ab605d40b54131893a04c20bac0150a12141c2608c8e82d703cc0c38207076a09e209dc35901f504e61448189030e147c0f182e508b20712037c06f1136207c03688f8826f225440a806d11e504ce03781e511f100ae0c48187005504c60a88cba8223148c0138189030e044424e89b31cfd044629180090122222c40588ab189a2ac2079c463002902ae00a84cd18c602ac00a84cd017b0ff413c40ab802a036405540ad902216f449140ab815a02f417f81871fca02842d780aa817b02b40798307002a13341a78411002a002428380ad0262044c14284cd01e60d3c25c8331022202f42d480fd060e00940ba8189030e180c1fd83f518562b3c1bc81e3057a09dc11584750dd222bc4568473116104c60568bbb01e702b405580150a12141c0a087e30fae18c2064c3b704f102b60568015099a2bca062c189030e0abc23280c4815b03240798025002a13340c4818708c609e405683b503e20abc062cbc10c0102b600a84cd08c609e406480f3018a07a405680250a120624283818701ea07c415785a903be148c27285cb0c52047e1d486dc8193005426680c881e702b400a84cd00120d2c0b580f3048e02541fb834e81e702b41a98ff1002a13341a580c503d2142428380f303e21c2431c862a81e7005428380f502621572062c0ad002a133407980c5069605ac5bd824a81e702b401288d310b21c1408f80f31152234c0c380a1198616b429288e30a2a2ada08fc2cb198503d600a85070c8a03242ae40c5818a009400a84cd0a1206242838187040e03d42be8c1b068e0d4432481df0c56047c64583870bee31fa08fc0150e120a22062c0ad004a05d405e8015099a14240c481870c0620fc42188031066031441c82070a7e03d441e829505d6047c2be8c1b06a2192442081df109e0c2c41b8677058a08ec7ff411f84560924120824d106e31c42bb884a81eb061c17e80ff04050316421880307e220cc0128175009a031407988370bee0a5c07a40f38312061c15880ff03bd03164018833009a08dc42183f1004a05d441e813b0bee20dc0628fd706920d44157816b1fe2213403388410cf2028c34f8132818b0d4c7f888eb108102b601280bd002a13340c4818701e60abc2328279023e031441f8803106620f414a82eb026e07a4026813b0bee20dc15981df03c6090c42583530a1a20ec1898527015a157a09bc0c501e6047c00a8465030e) (ReplayFast.packedGroup 6 0x1ecc5a188f48147054427780a2809300543ad80ab002a002402480a3099605ac4f080da81eb0c8412240db8312088c10240a380c2029c0558189001209e41fe80270a46024c0998223115501263e28061004202ac00a80090a0e13bc25584c1099605d40b5811b0cfe1b1c8128585111e23e4488834b0456094c18e82d3101e03f41f681570dda1a7c0518049148501d6190863e80c3054403a80a7002a018413c84c1099605d401086c7001202ac10780970b5214942c080ad1b2d018600480ab041e054404b80750406029c010806109de03d41fd83fd0a460de40138133115222dc45e80ff0ef2159c44b8d2680eb029c055807504f20fd4025813903ca083c03781c507fe06ec2918ee280eb012c09c81e5041e008403080ab002a132426084cb02d61b1c0e281a3037207c468280db111a01d446b40db80de04c46a9818d00c602c43bf40a7804202ac00a84230012141c053820f01b613bc26484c10996025c33f86c7116a2e6c4b78d9b06f23b342738ebe81b7029c10780ab002a108c00580090a0e09e4039811f01b61a8c33f846f093205346cd8561047636541138402829b002c00486a30422005421181e51c323b6401a85c88273079408c40db84f20fd406d40ff83da366206dc0ab014e09e400a802100c203d408f842302720de4119867b0ae6083c13c80730312061c20e83fd159a01bc2a080c703c6153c3bc800f004a078444d881f17b2036c07f83190d3e24cc48e829505d21a5a09cc8b5041e01cc44688d700ea159c20e85cf1b71047e05580a704f21c341078073144a0fec1fe814d12e9029e01080ab002a002c00485070272029c351867f091a09e408f83fb1201047e00485070cfe047c3bb88f8823f15cc13c888f0312061c1df83fd06f2203c03784530a82078c007802517b2036c35b88ef207213aa053c0ab0272223c03088c700420054301816f09de12ac26484c1099623e43638911063a2e6c480896f04720fac33187f70d3e1ecc2bd850d0312061c0f1800f023605d4277802114860124053880f049e017c0f08349023d05be09c80ab04f20ff40398a2511f2053603783790ef104e6055850903120024283822304860514110832f064205ac3198279015e1ddc049411f8156005400580090982053208dc17505f605aa010c0150a12141c01085010236047c0bf8628823f046c08f83590692008415682ab0272062411080ab002a0024340809715f90536622816a8273047c1a8865102360d640c483490442008415682ab002a14040b781ff00c202ac01185550a420534264813904f105360048091030e01bc4b78133029a361c6e082651159046e08f835903120d24110802105560d4400a81ff0156046c32883fd0aaa0fd4088411b8156047c1a48015004213d41a885010a120024283811b0c560b4c52d8420823f005401085010312047c1a581dd0521047e0f585070a12008413b831f0c561944319816b064e00540ff80ab023e3f940a38499031200240c3855500be0ee428f809103c20f84088411f80160024090811f02fd056625f815883d706240108347052200540eec43d068505be00a85090312141c0c3862105521b943bf82730baa0c0431541458312061c1218ca503bd04c60f68ee8817b23d4482850f1201008600a8b87015600540c480090042088c1228093064205ac0fd402180c202ac0048187012e04c407e8021017a0514463888f11f223bc407816f062a12f41f6823702ae1bb481c869f0146013442e8c7503ba23b417482950e6a2f545e482651779051605e8021026203f400480ab012e01843018211040607d40fc82cf18ea051448e8891122a2324408816f062a12f411683ed0fc21bb481c869f014607ac0258bc504fe1cd20fcc009012e080c0fa80fd001604840fc81dd01c907e648b891d112207e446441dd85fe051205ec0ab002a07740b5800b01ca119c05e41f9897a0b8c4b941dd815604c401080fd00160b3c0fc8293055e0774112814501c9077600480ab012e00840c38d8103f20abc0108131001202ac04b806103ea231c44788f911de07744828c8705d212f433c82b70c7620ea0fac1f504210896055806111da247444889151192249c0b78315097a08b433c87e10dda40e438b873505e224a410c861d0ada24aa0fcc021026203f400480ab012e01840c4899b05a2093c129814d03f2367410182651246247448a8abf1159080e0c38d8083f3231c44788f911de23b4455890102de0c5425e829505d231a481c8156829b061c6c18211190e23b2010c131141a0024055809700420de40ed4021815607c40c3802104aa07e2010c0ab03e201bc0988009012e0184010888f11f223cc18a822503ba080c0a68293052a266c03141dd80c2231c115823504720b44455890113b2077420f422591f228341e383c506f23ada101c8c7030e0ba40fc414d8156223c25e816f002a180c4dd89111582187431385cb121623f448288f50cee12941f4845d0e7d008605581f1026201840f2831304060084446822d029a31b4445414d80c202ac446806f002a180c12782d105260abc15b82b1114620d4031867902e6118417487350dbe1fbc3e7814d114e2b0430e85b309fe2292010c1e5015607c403781310012025c0308189030e01d446b8225045e0b44157823f0042147c0f140218016))) (q (q (ReplayFast.packedGroup 6 0x127c1bd82fd065e0cd40c3839b06420b4c44b82b5062207ac10381ed19050c8600a837b05fa061c20d80a1067e30ca15ac015030e0b4c44b831103d6081c5a441c391f223ec1b788f4831b0cd4190801504d6062414281c306f60da41b5894d13020cbc7548e8508563acc1b3804d002a14240c389950bae177c305860704fa26441ea82b511b624840c683c886cf0cd42838009074e18d4267836686d70cd4142836a86e70cc44d3436b86420dac706436783860cd42838009074e0054284866b08d229b20e1c3350012141c5728321002a09ac0c4837306d2050c0e1836686e7141c0048335074e108c14283bf064238341b58fa31d510dae23f8ea886d30cd41428321002a09ac71082fd1dfe11fc4a642858a12002c0048507050a105a1b3cb690422088c1aec91111fa18344794345802a26f21a1c94512fe181c4bd433f94620cba19ac321002a09ac19783351d4e0cfc1a2834312990d1623d84811c450d0e19783351d4e0cfc1908535068638345438ea906e60624742801506f603cc17e434388f61204709433f86420054284800b030e107420b8ddb01420cfc51889210c1a182449589290996192c1da8614867f0c8400a826b129a245c24082691c4d0cd600a84a30942316420e8337066a3a9a19bc1870142005413582fd0116245a19ac3210a6a06247068e85150e03ca197c1871cb50cb6005846b087227140734321802a3ad218cc38310021032188cead1652385a06dc6c7099e036a187c04d0d290b8602688d48547175c53285de84b30b1c12c4289879e0a22124c09109a20f6a121ce8b042e3652104c3ff0129076e2768420825f10fc19b86a916ba0dda044c9c901d90136188837b06d20134187408381064082026c1db01120df40ed808904861dec1d88141009a23dc1d7836b06ce0a8c20e826b0c96106438684ab05c2052c103819d049208241a882fd128e252c4338959128604bc0b886770952115c1f485fd0efa16cc3b9842c85fb0cb4752412f86ce219c4ac891912aa166c71b8d65025e37f2170c36711ba216c46788e7020e182471d42a384860e84170800b0545052e7e6814a85c30e8c1d883af0689052e17e8208809b076c12183a908320b8402685050182105a026c3b1075e02240ed824311ee07a41b38c85033e0ea43bd841905c210740a58a4f1f9a192c1358141074e001c0218a5d017217f463e851f009a0c820a5c3671a9101360a5804d06310c861b3882f066a209c2a18f2486330d9c442887d10ee150c3048f2a8297219c026881681130ec41cf8343075e0f5c26884cf09da12ac19f839d0736076c1b5836706fe1bd40a08321011235846d68df91c5e04bc42a888910e621dc0a5810b10ce0c64301838705f619441ae85a9065d0d761b5836707490c66097885510ee042c433888906d60d9c791865506320d72044c1db07360e7c1bf8088864305041b583671e42358c6fd8e35083a237c097864b064222121bfc33f06d60d9c1bf8eb8874b10cc3688660870f04bc43988890c520d742c8858d065e16ec7ae886286ff002c1ce84130a150d76097836906d621544448877110a052c3c740898112105a1a2c367001a061c64282070ff90d0e19f836b06ce1c3420c8eb8867f076c1bd4335904e2074287882a84eb067c5278274865f21cc44485b51101076e1d481da865b29bc70741db88c609e422181db04850c6617d864e8623118c18c831108861c32190cf2f1e5218dc79643198d4a090a18bc2490fb10c56604837886230c441b48367088e3ada189c441086e0322188c31106d60da41b383791e2d0c461b5836906ce3c5c26487ba8387112c0e1430f86ce3ada0c7c015031d04960928650860b00545f842ff802a3f7a178c53b0756285c33f42ef802a2bda121c36704850bb62ca827905ba110c20b42eb8a5e3172174c16b078e1f7a172c1ed1a990b86243827885a70eac13c40ff9a4a03fc6c042d18392072c13b42cf8392072c54e826f04ed0b2e29485d70dc61e2a164c42b0f510b1601a8a2283f70da40fd42bd806e0f0c0e342b78a6a352a158c42b0d8a1db433940a78856029a152c42b13e50a8633b86790b390a7e0f68d528533119c50b429591560032149c041012d0a261eb827884e71f0c3b3425188fe25da127c25716ae1012126c7ab152d092e3f68a88844300c4110424386d63ae2120c369006e2a0a117c283045d08e60dd8239141508fe3448a0a847714bc34642398a8a1bea11bc03918b908ce1b4869314f108be3c38bd684570a0c504422786d214bc3ca42258f26033a110c1ed176507fe3608b6483f700dc34941f98a4a2e7c28f41f5973a147a0f8c4d1138907ae6988d47058e35620eec609147619020edc68106f105ce0b9833e838f0d9c62141c58452076a0cbc367038d032e1b380ca81b714e406d417586ce2b1a0b7c53116e905ae1b3871a82b30c740ac415787f6339a0a8c4691995053605f8bcc823f130c307411b809e30fa03cc079186903ce1b3869a81b7163458340ab817e039a053c36b0e25028e0cb85410bda13bc5ce407588ca09e2030c4cd069d01261318d86802b03cc00a4021831201d200ac049014e008400a83fb142e09e426581750d8e16042d4852480930544024806700c2029c05580150312180c05182790996088c455888f120225bc488835d0fee) (ReplayFast.packedGroup 6 0x256c18d84b7010a205411884d100ce16cc4a083f10026029435b81730fde1dc4330842f080211c424f894c82a3005413580af00d21424005815702da29b4073846d051205420b6c00b03122f3a0abc01504d602bc00580690a120c9c03980e705e2105c4a6846b00d20a241964151868a2d7419a41458012025c1938244815f012c00a826b015e132c4ad806900ce002c00484cd02da056437787f9099206c44798245069625140a2856312a20c9c497831d09822534255818d05061984302815712ad051600a826b036223cc05784c9099a0914193892f0692132c4ad800b001205b418e84c1095601a403381510ff21bbc0ac40af802a09ac0d888f300d21d4c4ad8c6304f22dec4a2821107fe02bc4a881450ac622c4291802a842300541358b7b128a06c4479875312b601a4033800b0012024c40a8167061203642f18029116226d44a880110ac60804286802a836306c4034820f01c6118c0f241b1841e01a400a826b0362210423380d903cb002404b8073099209e20d8c01504d624bc1078069031a002c07780e5196e059c5928c6304f206c40f284a1050625340f88449065907c62418ed083cb0054135895b041e01a40c481b10942253438c8c250aca25141fb8950836300241e783fd012904de00a8111823e0a12081c18d002a384c1638ede82031424398406980d204040058103170e0402081c1f101cd02b6196893680db02b4680406980d213ec284810109a2036406b85df2042040c0c6804b1aea3874141836b11dd01a60268103020200540368135009635d470f811107f20f3470c8e0f0a62085c447880f0a0601a45c84111802a387c025826b0012141c178846b0c6a386410b835c80db00541358101068a01b44a68135020635d4196813702220fe40f2406d826a04041a28103077e0054284800b036207941fc806d16ba108c7088e1f0a6a0ccc17e8ca10d8901b608083451aea0cb444f88fd00da208a0d8c04b02020d1408883371aea0cb410b88fc82170cb447e4103831a040400a826b04aa06c41a2821105a6253416383f503ca134408188751fce0c8408541e584f20f74233837a836309540c6810105320bc40d882c7139a00546d0810103121344111833703ca0e6c44741b18202095414c82f1009600541358189129a088c479824308fe06c477a42438312090c76c42f18986273214cc0150012141c277849f15c90956080846b02222f42085c9171122042c4904211831a0054135818715f239b472f848112990446284800b121904060c68015030e044414c82f104aa2be416382110742226c080886f1fce2474190c2631bd9095617882550532005419084a3065a25c2190c0151c3e061c702818d04d614240058321123a16fc1a18443071d0c861318dc485e3044400a82f105fa0a640c683211aea0f0c7084321802a0b1c76983c31b410bc612a844d06f9095614c8111031a005412a8321058e3b4c1788da08643095414c81111aea3844178c3c5066d095600a8299094225c4196801505321284108897102220634284800b082e387c00a800b00121834304897f12f612242df8ac504aa2472108c97105320444108810b065a0da444d4299853204440c68015026a23e419b81e506ce368214cc50700120e9c0888211002a0bc414c89cd06fa131417e8135066e0cfc2b681c285e3044400a8189075a0fec1d5837905fa088c1788187040e04444638337078e03fa178c187040e044419b83c70ace03fc47041118422005413580090a0e061c4a28111074e04d447982f106fe27341d683ab06ee0c821bfc01504d6251408880090a0e0e9c09a88f3001613142638c2509b205b21bbc1e906fa061c1d683fd07560ddc26b42f18012061c14c846705e20eb41fe8207102a23341bbc07101fd044609a8111002a1284262800b001209ac1c3837702d9044600a83870422061c1cf846706fe132c2448279026a19ac33785cb06920d2c61583fb07fa279c088437f802a09ac0058009070e05b40c4822306fd054600a826b129a198c7d986050b6616dc4ab815112a50e7e00a826b0016142420b8334870f005413583a1129a084419683698a12002c06c841684230054135800b001208441b4839f026a0e1c4a2816d184a0e844a68ef51d9a120470c43a1802a131c250438784220e1c19b439f802a002c27d80e7073b12240724387831a0054025839d058e3b4c6d081b1070d0da6108818d002a002c0a480e701ca0da4244813506fe0cdc1cd82c7073b38446ba81e5070d0e6e02580151c3e06c408588fc870f0f1447c437f802a09ac1bbc94511e6309426c436b83ca38621b4c0150f710d9e1638d74866f063400a8e19058e3bd219ac94d065b00541698bf31c3d0b4e3d880151709084600a80090a0e08444d0800b074e127c26380e6856b25bc0378cbc8423141c00483a7090e1c342838009074e121c19641eb98d624ca0c6c2d30422063400a811f056a063400a82d3041e0cbc24f8335028609ac004809503d60ff44a08945129209e41b7841b066d0cbe00486ca85a7005413582d3066a061c1d883af040e233472d8ead03da351a190c20711990b4e15a82d3065e0c8219fc98906de25b2197c18d03d6131c122832707dd0c8600a82b505a60df40e182fc85a7005408f818c856b063400a84c10816127a0f5c015031a)) (q (ReplayFast.packedGroup 6 0x13042eb816d069a02f2057c011002a002c004812302560c1c16a40ad815a02bc05982790022002c0048cb7063e04ac26080aa817b02440f840b3815e02b40088463015502be0ae8010815b00440568165139902b600a83470c9e0044005800908d609e405780ad024102be00a83470c9e00440058009063e03b42608123015b0eec0a340a580de0812047c5a9011d018e0368063023202561318de6809301246b8409180da00440048507091d023e008801500160024326830705f604840948073898e0c8a036c01100da01cc047809507ea09e4232837b0121023e5c3806d002201cc055815f02260024283808f15ca0c8a047c073002205341bd822880e72e1c036846d07ea09e4039808f05f20256008800b0012057c2618122811f004400a800b02be311c039406d970e01b427684f500220dec0478091829a0f8a02bc5251a02061c67c8cdd00ae06ec0254057917222fc41b88ad118a05dc13285b500ad023e235806c810713d41ac80f915f901b6008806d02be2f42036c0110016002403680690242049c095406d810601cc13c83f707f2147c047802701f601b2047c38518aa0b7a041c75b0105021e1a5835305a9020e284800b01da08f44f485d68103013450840738022002c00484c309a204aa036c45900521494036401391ea20ec009880e80d300541a4835105a9004603480730106021c1df8091041e012c008801506c20bf40478423010206d40dc80270149023e04a806900e6020c047801515ce142400580e718c2175c2368bd0812b004400a806901060d8417e8073010e023c1df820f0096002c26480ed064e0ce42f180270a46029418c8094810701a40568083015d02b600a80af009601a40c6800b0012141c0b480ed089e110c26089a103e20a0c05640a58022063400a80a4815f01cc0348009015e091c2f180f106920c9c04983ff083e09e42348525001602f2057c07300d2002c00480b3028a09140498349015e02f635d80e4815f01a40808011015e0cda059c0690202004419b8073061202be057804b012206ec2918094815f22f44628563116d0256008818d002a38541638ee680e70044034800900e6025404b8151066e04044b74095802201a400a80b3012a02bc24f88fd065a02f40a182fc817b01a40598095002a02bc24f88fd065a0a2422a80910022040c1df80730096063405e88fb0e8a0204233846504fe06ec0dc883b054e241205ec0150a12108c21584690a3e02f45368ee4815f02540598069065e0f5c0854095802202cc05783370aca15840838094812300440c68015030e024204ac01500d2047c04a84cf07ae0cb44ca409587ea0054005818704f22a4423580a1012a039c1b9892a820f0efc211804d0022040c03480150f1a140c7a7876d08060cb40a1837505f902ce02683bf015e004403480150a12002c08382fd026e2d74211846306ea07947a78c21066e02cc2b0878c816701341ba8749015e2ddc48840af802a02cc0578111009a004400a80b3015e041c17e83bf00e62404034850900162d74211846306ea07947a78c21066e26942b4878c820f01a400a85090016050c1e8843516b902be059807300d202bc03980b300d20054284849f131a0cb41448107134a269c335832b0e61041e00880150c1a387c08387d110f502ce039801100d2002404b897502a20cdc08088f0815f0cbc1eb832d13190256008818d002a061c50c809195f23812039c0b302ae0024034809504a6025c057809104f201cc2848101083e175c292800b0a2603a407c86ba816702cc03480af012201cc0ab827908d600542848a6d00d2021413c800b01d212b4289835900460e34568415780d202bc048834e816701a40578091069e02ca048c07300d20054284800b001213b40a8809701220794129841f14da0fbc0b6834901ce1aec292415182d201a2039c06900e605a40348323015f00241fb820880e7004419b82b300d2019c0c680150a12002c004809700e611a454281e504f20a245ae832f0096040c1f7827d02160c34109811b065a265444f88bb080e19d40ac876f20721c841b88f3c814b3254666401180d2002c05780a5002205140764011802a09ac00881510cd6256c057894902ae160c2dd82af095a24ba0abc011002a054433580a504d6251403481671de6256c61285630bc625420a8c06902d202bc052815107dd004605280af00d21424004801102a2177c2698669048a025a0a8c069010705a40a240118b66005413580a5128a02bc03480670a12002c0c48009030e04044ad85df028a0ca406b89b502a2020c19c85e3102a22c401189510022158c67b8ce9037608020a8c01504d601a4052810112b602bc4a48945096a019c4798c2506363ecc3fb876306822502080c015001219bc3a98ab8814b02bc03480150a1202940a885df15ce133c4d3833100e6040413c4151802a09ac0578949014a24bc0ab895b0b7605440348469051207c20abc4cf0cd5054600a826b014a254c0a88841015e252449785b900d207c4235828882a302bc1e940a5802a09ac057894900d2063400581890012061c0a8808f010a0ca44798815134e035c118895b136a19d418d80a505222d3415782a91162008c4a98583122e00440d5826119d9029600a826b015e2524004800b02a2035c4da845b00d2023c4798329134e) (q (ReplayFast.packedGroup 6 0x29ec3ca86fd083a371470d8b4f17d6030420c83b705d9025e0048fbe8123108c2e9408f83761e5437e8a0b1b99023614189d71b91022e0268692811301343ca87211c1a0a0c70d8e0d16e63712043c5951c25020e2978e1680eb09944a740738802163438882bf175901c62f6858b0bb6108c2e7406f80122d12036c04d01bd00a601480f7084101a613189f480cb013414181790d26097438189f90339018e07d80e880c301341e4405f8012142a02ec4c50c4a128202bc04d0309012e02681b9047d00fe026862c805701342d04025809a0b5c0d4402180122e5200ac009007d004e026852f158d0046004820a801716541de841d083214f431a89d2801300841fd802107fa0054025806d00220624557822312de004c004802502a6148a004c189044601b40058009030e00940f1802b08b2202c45b829500e232f2009c06d031200445578223002a25bc0258013004a341200ac02109de0054337833100ad004e0c4806d00222abc111896f1b3601b40c48011155e088c4b7818700ba003c0f1804b004200541bc8c2b055e077c1a9806500260ee41d6864f1dea3afc76683c30685004e0098139002a141c02f855d0b52193202fcd530262026c40640138312088c009405d809611640258029031201b40088aaf044601740ae8057056901760c48223004213bc03680150cde25bc68240578096004400a800b073a02aa025c02100ae0ff4013806d0012012c04984ef002200540058187076a0ea41db82070dea126c205841d01da0284082806f040603fc3a088c880af012c0108011001600241d483b70dea008402b84ef002a2a6202bc04b004213d400580888097008427a80570276015c06c80d70a121fc4008815b01ae036402b8189030e15440ae821f002a0834025805d00be3bcc0308c2302720a0c68281b9115d018648885f111dd017e036805f00410176036802100be061c65e8dc31b0e369c0dc8283115d015e03680d906fa00440ae80d702b60084284818900ae177c02e821f00c20d3415d808d12de148c0da804b00c636c46d3828303d5018e036837d030e018c73d8dfb08f23c0a031c06d03d6070c1418c2280c301b40108ef300bf0fec4b7405d8a12177c010806d03120fec111896f00ba0aec1a68ef280bb04240104057804213bc00a866e80430044005802100c201a402b80ed01ee124202bc06d00e6017c09a80210022002c00480d700ae0d1c1a5831f0242051c02e896f0776161202ec02101ae015c1568069030e0d1c138806d00be04d4030837d01ee09e404881c500c6017c6cd40578012002c01080d7002201d409080610a1201cc0c482ad0522175c036805f026a01a407b827909aa122c0ed85ed00ae017454f80a480af01a4010801100da01cc06b8009001601d4090805f026a015c1a98147016201bc534820480af018428480730312008415682910bae004403480f704f201b406b84d50916076c2f68009001601d409080910a0e015c0c3827703c2066409f80b680eb018428480730312008415682910bae01b402f813506fa01a407b82790122071400880d709aa122c2378187057e01943bf81db0bda07840cc896f00c6012406a8db880e7008415680690022002c00480f701ae09e4262812b0246019416d406980c20084008800b08d609e40af808880c3017c036802108ce09e426584c1099a00540058011001204ac4fb806100de048c17c8065028e0eec2c2820480c30084233827900be1304266800b0022002409580690246019405d80b90d76037202fc02100da004400a800b0012017c2338279099a130414989f70255017e010806d0022002c004805f00c211b413c816302560a4c2628c6100da14240a285de80c3017c010806d00221424005800900e6176c2eb82ad0ed6056c1f28aaf098a04841438279027e03dc030407380da0044004807500e6058404b407380ea0c9c0394075804201cc15684ad02d901ce551801080bf017c036802100220054284815b07ca31844fb85d7098a2732010c08300e6008402fc08f064500860c3818901060abc010807300ca077c012801100160024043846500ea02e413c84cd00be048a043c0830022022c056815f1521019600a80868043020c1918073011e02bc014807300da019401089d908b20312032c0af012200a40398057002a0024283852301660b541a982f905ee02ec03280b78aba1d32059c02900e601b41a5831f017604cc17a408f80da00440b180f5052501ce0058011001201cc095849108d2020a039c08300e6023a03ac4c100e902be0af8010815b0abc0058469015a09e42108c770bf902b6008846904f2122c2104083815e02b40718509002a0ca4008815f010619bc2eb4083802202b405780e302b6015c03680150a12083428984ad026a0d6415485b10a4a00a4041858712de00aa057c0ad0022002c0af834f01d102b6008801500160024047812302560be416a831f01c9023e0bf808b81560042041c187014201b41be88ad1926022a030c06d002202dc80a829280af005405680570cde134c26280ae80af015c0598011001601840af89cd01d1015e05980ad011e004413e80bd05560ab4154806102be056c13c84550052020c22c8056817b14240c4829101c6175a059c0ad011e02cc1a785090016175c0b680ec816702b4057808f0a12) (ReplayFast.packedGroup 6 0x8bc1d78d251aa214f408e8d570856032c6a9422f843e08bc02283af046200bc6cc853d023a367c09f816b1b3508c650683bf041a298c21580450a7a04745aa800c845f08346ba802f075e385c0888e18843f0834110821f04570114111c0bf001908863528ea4836306c44e9421f9aea34c409087031c322cfc08c8e1c841b0ec40148d390062022c1d78e65026e399a0d5c6c5027f1db43a4842b0d7100a61d88028813f05240754029813e04fc0d58029013e010c1068d46842314ac6a9420d8a7a04746ab82a505061c8479e82631a59081620e8eb0813f027c018853d023a08140058ea91dba082e1318209850604aa102c00b1bc1027e01481ab00620314364853d00860cf4152811d013e3aca101c3af1dd9027e04f8dea8403047475941f18eda2c2a0f1cd9702a235aa0f0c1511bcd06e629b8696827b0f1c0a340518ede2c2a014c53d0052077c6c7811d0116367c38f828314d500a60d580510a7a04740ef80291a8e32bc6ab81b901c60782014c1ab00a214f408e81df02421c0c02f858d0052078a028c53d023a077c1d78051027a04fe6a6800b8b2a002a09ec3af03d616542c68ea91dae04fc76d400b87520ebc24981f1000e002a028c051014e355a028c121067a033437d876f0d5e2c2c77681ed121e04f402841f18926107446f834f0996274a0f5c53d00bd07967548edd0d7a3b6a0a9cea91dba2cfc76c402983ca054c01482651d5d07966828d09167e33e20f1cd071b3a054c77841ab8d4a06aa0f0c7031ff1077e01880351a49076e29580bc838b164404b41ab8a7a04740d5853d05fe0ecc7608ea51d863af41328283132e00fa0d5cebf03560ebc0888ebc822b04546c841c3806a045a0d8c671068e0c944e341ab8062352209fc265027d054e0dc8153121106660198658831b0e0c30f417d8a6605f20c4c0c1011105fe06082ec82fb0f040be40878b16021a0b4c42b0b8d021e2f685d88107286402b40138026021c7088e0502d238142c880970105021e04380131c2238140b4c7bd0301021e0098e11010e1a9470e8e0502d2020e0418e0c82d3381403784010aa638346e28e1b143a2e241274083810605fa043ce131c22004c7028087083a020c0b44087810e025a0c3c265030b038c393409180aa02cc1df876d01220df20c0ce0d02ff05dc6e2417d94c63d5432c4179817a1bf405d871d0e6505de131805682db00dc1874169817a1bf405d871d1c361ccc706416183a61b1202ec3c100a9004e704816100ba38440b680131c0a1ef40b481bb01723de470681450d3a372a0b4c68f1c8d004e0098e1102ee38142c88097010605a20bbc05d1c2905ce016830e82db004c02e8e151c0a162c02f852902d306ec70681451b890586709805d002610740b485930892030420c841702c212820b4c41d0026017406085930892106420b82a30c4a017a0b0c4c5054501c61c183c110d9017602e8e11002601c40b4415b8116284a038c591012e020c70280710d4a383c6e280bb0e3a02e47bc80b11c36383470c825702b62f5a038c591012e38146e2808301761c74038827d02c238320b4c68f1c3d0596294830e80bb004c7098e05083a164c02f8e1b1b8a1124060826900b9058e01b86ce82c3098c79e415f867a28da0a9c08b0e05017620b805d02a5056e1e081a300d105660f6810882af01a4058404d809a185a0a9c04d059505460268238829b01343834147809a184a0a2c04d047d04fe0268220827701341254139809a274209bc04d0e3504d602687848267013426d412b809a05e2093c04d0df1048e02684f2803f013400f4121809a1bfa004c0092015047e004903e823b00247e1411980121f6a08bc04d07b104560268a04822701340c04111809a283a085c04d155104260268bb2820f01343c04105809a1532081c04d13450406026854a81f7013456940f9809a163a07ac04d0b2d03c602687dc81db00241b140e780123fca071c04d0a89037e0268aec81bb002460340d98012047206bc04d0d0d03560268684819b013434540c5809a2c7205ec04d0f2902ee0268ac6817301343c540b7809a2a82059c04d0a0502c6026878c800b013400240af809a1f9a055c04d15d502960048114811f00247fb408d809a1e8a044c0091ead0036004800c80d31e942b740139c120134708801300d2394c70385351c5202240478e448113394c7148e110a6a0224720847b12ed0226026850d1ca6384429a841d1c9e09940448dcd00561e54554829b0d9a033423082a6811301340dc86f280d3004c70280891c221a943478e2b1c760a0c21580691b9d02260098e05011a38440528535011102960268e2b1ca20a0c6e787bd155102360268e11083a390c7118535011901d6215817c8027004c70e4029809a045a009ce051c22029401486a5015602bc03a852f00261c7435e870b1c4101d67198e25085601d2057ce371c9602b6215852f0b9d02ae00486a51fbe14a402684010f1a154c70787c71c3100a6200806f0d4a02ac1dd80af015a08bc0da8028815b38dc0568d36815f0eec3528e211a6602b601980a68157013405580af19ad02ae0dc80ab045e0eec05640ab8156389a057cccf05060994316853319a902ae66680ab1c1902b60268e2719ae34dc0dc803305ae3fe2052c0a51c2502ae132822a814b3844004804d15ee))))) (q (q (q (ReplayFast.packedGroup 6 0x13c76481a7009e01a40018151041a030c102817d1dc50836014820d002503a622489ed01d108360d3804f00d2092a0d3c04f00d205442ca81a7092e0ccc75d420580660a6a0d3c151009e081403480030052004c01c80d50d86378c131820901823aec2228f85034d0546116804f82a2013c1434151840a000c0338029018e0862027c04f040a01ec0a8404f809e295c0278029041a00a413c820500720542102c205005209140618013150e092612a8ea6840b09240148245052a000c0738205002509260db8002840b06ec6ed81230df6095c1024245809e3aa2116c04f00d23b520f2c0c11d51069e0448d6683230fd4124404f83ca069c0018067005208b412282790072013c0c8424b80720cf43af821b1dc509160f281a700d20b6459d422d834e079416c8a2c83cb09140f281a78526069c151800300ce00a40278219832200e414c41a785220a4c01482a6832306ec0a6808b04be098437d87030f3a29e40c886a1034e08b414082190e2a092a153c00d005a05446ef42a380d20a4c0148ec9001a00b414e85331dc50a6e0448d4e85330364009429580d23aaa149c00300523a9c0448d4700662d8c0c180bc852301a40148ec8845f1d7410d420b88fa070a034c22f041601a4014829104f200e419e875f04362b72148c20b00d200a416c8278845f01a4014822f04f302fc009422f841600a4117803905de090e45a830e845f090c105422788fa00e432c421596c61c2a105c20b00d200a4106c0c11d8d082e122806903cb00a40f28a551da2047429480b901761b0c38e8f8b041a377a0f8cb910e3d0796014824503ca28cc039406980d2000c08dc0410019041e23786c680d300a40098069023600a40018107007205f419e82ef044e3ba2083cddf02ae10740838ece823701a4014811b00263adc01c82331d7d01a6034802900263b1c01c82331db107860da8bae80d300a400982d900d200a4009800300520784014830f0a52047410541e18062055a0dbc0891a8d055e0448d4a80d300a4009824508fa00e40348ea500ea08ec10085391d5901a61bc83bf16c61962001c0290006004c05f806882ab00bc6a54069805201a43d78117861e01ee016800c80d30a4c13c80290006004c034807b02aa00dc2e384231fa23b5408b8ed882ab3b246ef815302a101ee034829304f2000c0aa803707860af40fd85c701ae115c38184270d6601ec10b81e11dc501ee350807a82ab00a4001801300d23b24766811702a700b411140698052000c0098279052605540a98157006e0f0c2e380d708463f4476e811d0a5201a20abc0290006004c7688ec708923f420a9c5b302ae07ec2e3870308463f440a9415785222cfc76641558a1a06dc0ab803707860af40fd85c7067a035c3818425084e089c359807b042e3bcc2c880971dd101ee1af8f3f00fa01ec140815507e208ba0abced1023a14a460b8217078e055a0dbc42b03e20a0c30187030e3e1f247fc8f3f1f5e3dfc2e181b7042a098433a82cd018e1cac1b84293852609e40fd8703052a1a9401b80051d86164404b82271d790a5659f8224852700a40f242918e021c745198fae850f00a46ef42859d4e00dc1758eac84f309146c78271806e09565b1830e84a71e0c05c424f916a05b2122c0291d4d011e45a80bc8007011c060800283c711f401c81c3878224b2001c0290006070c1228d8f0072078a122c029008e000c0e18039048a093c76a815114ad093e01c80050ebe0d6c0f08039000a1d7c1ad8ee2848b011c0018029048a070a125ca4b0e6909167578039000a1d7c1ad811714cd070e75381c31b6a06ec6b787af028908f63af85330c79000e02380c1008e00a411e82450006365401c80050ebe11f403a8227048e370c32d8dbc848f0f041aa42458006364a039c8d11f5d000e01a80050ebe000c0398b590c7901ce1e18035000a1d7c039400380063b1a11ec029047a090e35282d91d7108f611e86a51b5508f601a808b000a035438f876f0d861a9478b8efd041a37da097c41902fd046e1778595088a107420c82b9025e15fc18a4047823600a407e80468417377c1058ed0808f1064006817f076e011a034c0691db108963528ebe83cb1a9475b411b823636540f2802902363b1c7548b591471046e0f280290236364c112823d0b2208e211ec03901e508966c9803908fa01d46cf411b83ca00d44ff875f044a046c01481c2844b00a40f2803513fe1d7c001811b878601ce23e83928007000c483860302363a9c765816b182e090c48387c90e3e1c0c01a842b00ea11dc1124003920e1c7c07e85391d4e000c08e823c800701cc2c687110c8a3b4415f8b5f000508fe23e839880d3085c03442398a52017a0f2c02904722cbc0f280291d8e0bac76b41e5805208e429c8b2f05fe04740f24239805208fc11c8d930052264c11b41c39d92070c766423f80521a9411f4243823a3b4211fc035000a1d7c75b835b1d7d08e61dd8238847b3a9c76886bd1d9d08e601480fd008e00320f2c08b0e3e0792118c58d0e2108961418b3f1ff23dfc7d785c3036e16aa106c263044900a60c78029041a398210fc383043d00a61158029041a063c709421f837a03e2106c3b1043e0364106422f87121d3c375420d841a381410f80d9041a0ebc6e28e0d1c2e2fac13181951ef22c8c05c421f843e) (ReplayFast.packedGroup 6 0x1d47678001008606bc0d8c5950a7a124c1d383d7036106be35281af1d62038c0bb8de8835f015473e410380aa39da071ca51064101d620e80018d4a01d4754807501c60cbc0008ed902063b1c5ac825e820706bc76d8265075e0ec476b82e51316040a03ac0e3000201d475281f112260ebc75982151d4d07c67578ea513d607c47538a2d150e082a0f8c53d183e1c2c7594075837a038c12880751d7e07c475b40758002095413c891304d601d459b8dde80eb000412a82791226098c0f98533007211f403a41f38a7e180c768842b051210143b286c31ef21e0c0f942898a72180c12d426b816e02cc3ac876d072e2c2c768425b963e2a9a12ac8b5016e1d6412a8397052109560bb89fa84a306f41288ebf075e0ec475e8c8502063de4602819484a3038c000853d183e06f41d7825117c60ec4108826300fe14ac6a9829f0062065437d86b100a5094629e8c1f02ee1c2c6f54211842229842958b10842302cc3b68b0b16a9081e29c858d0c8a2af454840e381c63aa4071832f16c23b64763853305a9038e0718207011209540198d46840f038c5b08ea681c7038c5b08eb706363afc0f8c533063d038e5b0800101c607c408d81c5002600e423e81c300eb01d477941f181c600040e2805516c23b446ef8263147a2c2a071c05516c20a4c45a81770166022417880e2826f123409b413993963b62099c2111aa10406681852b1a0903c670c852b1c2d00060788001063903c60008e6081570ca414840018d4a06f4055832904b606f405582eb01e202ac0de81f1064a000458840f19d8a02ac0f8832704f102ae1d881bd01560cc41d7833301e2094470640f183e206f405583af06660cc40788d311aa635246a882891aae04e408040f1837a02ac1d78333040e0cc413582b11c1e321475e8ebf05fa11fc56187e501e2127c7608ec30982162c09942b1837a07c405583af0666081c198826b05620cd470c8ee9026211fc1638ac30fca127c778844f098a0a3c47f433583e206f405583af066605e403f8101820205dc7c589fb1bd219cc23f858b084604ca199c53106410ac61998e1905623bca199c3331c2e0a24776433383da02f437e819504c627ec1448dea81573bd46ac8eb5075e29447778ded03da02aa198c0bf03e10cbe02a8e78865b2dbc753432b8a623ad2194c20d1655024e57080928157098c05541f18d4a07c475c81f11d8a2d8475b847b1bba3974752811b00260bf4143871f0db6043c0448d4883e32d8408d8013065239847638de11dbe3aa401c81f1050d0ca608d8b6100260154175c32708fe0c9401c82eb0386379a175c2eb0e3e0a1c53c8eae864f3b4c0f18ef4864b2cac6ef81771d4d096e6ee81771d4904ce05d871d058e096c33e8132864700c45c8431d96620c72190cb0f1dd10c7e0bb8ddc863b37840bb8ea883eb13d42f981f481f7030407d431b8d4a06f602a8e5c80e306f40384319858e048c50943138182047a064c0c308320c4c52e848b01910c56017829c80030f0423d8000833311ec0cc430d8ea617720d4c02f03510be61c180f8851311fc1638408848f0f0424241fd878e298a0e9c04509321bd202ac0551ccd03ee2248a5c80f7164c32c81fd14c5015607d80551cbe14cc03d80c3002600e40e9407b9cbe01ec027422f8186004c113c039009d074e11780b28353026c55280d680ab398417c8e5501f6397c29983c1048e39941448e6b044e360401b821703a6219438187ab084606a42b8827d0ca601542ef85911cd9089e07d8e5f0a660f04113830c848f03ec1238e5e861b2c5407d8e5f0a6602243948d3885f30be4730830d1cda244c735828981f6397c1448033077634e2186c0fb1cbe0f7c735828f00ab03ec72f847b07823e8c21180551556360202ac3c11546004c01c805485130f0414442f981f6397c7328e61048f0f040b5875d072a091c69c8e05162a0372144c42b14c503ee73383af01f504de0218289162d03ee1d88d391cca04dc0458123005a2c5461380fa84e70a3c04340fb875e396c72a8e6700520be41868dd11cda399407d8e69083a398413983091cd509ce141842b04e6174207dc63704ce03ec3cb85a2861b0ebc1868e611cc600a47368e6502ea04f47c58d81023e07dc58a430d875e37440148e6d1cca05d43cb8a9b083a39a2184c0a3060f07e42f9842085f70f1c80342f99cda14c473341c7878e00d40e342f7878e085c18c42f582ee330a178c0331a590bb629a8d0a85d700e43cd42df806632ba16dcde105af098c0c242d582ee3782169c7430f810136133804c803f007c526812a85970b1c52c42bb8a6614bc788423192ba08c215cc72117cd08b601c822c856f02dc36c810e856b0adc6ac42b380660baa157c66d1d9d07560ea819a855b08dc00942ab99be331412b8d148553037c05e42a780620c3a151c02f1a610a6e6ef82671d9d0a66017830e852b29d46ff4081842e14c40404293916a0a460bb8dde850f098c12c42618e3a02ea12fc17714ad093e08280bc8497098c01a82c702b50916141803f80c2293401f4209841229347fc422d841a0c3a10cc19d15aa067a106c5330a6a3bd2102c5351df5017e2c9805e83bb00cc01b8d24834f0e2c127418b894a07720a8c03916d5000e0c58002828f14d42998ea280d30f140a3404f845e29e2001c0690052)) (q (ReplayFast.packedGroup 6 0x2cac06d406b809e005c00a80ed005e01ac043c3b11a9901ae04382f5020601ac2f6802103f101ae01780b30e921ab403583b11a9d040e01780b30e920ec46a982fb1aad03b61878087808a021c01783b101d903fe77d852d1dd903b66ac852d075e3542043c2db000a14a415280a51df614b41014083802a013c00b8083010e036e187802f1a9603f452a80dc80d707041c1801d00d62bba043cbf7009d020e04185290c06166412d4083810600bc50684990a522c8406d84df0a560ec46a94083941a14a424c804515ca03f41b68b2101b60f8c1d884d10236074c10889ca809f021c02780831b3a364c0bc85351b420bbc4c94087802a021c00b804f01da01e6132803701fa0db40b081fb0212053409585350e3e01e411a82970b8e2d4c21182e306163f4408640ed802a021c00b804f010600dc06180ed03f60abc36240ed82fa3bc2043c04f0106005404380ff005e352c0768016810f020c767404f802e013c0418d9d1b26061c019808f1a49013e00b808f010e00540418017009e099407e836d020600dc0fd8109029a04ac38f8235052e2d4c18582e300f205b429a810d98be13e2081cd4b005e03fe5c88a20809f180c13280fd06da03fc02789131a963b1c768802f014d013e301826501fa0db402780ff806e07ec084814d02561c7c3df8235052e2d4c171830b00f20b34395859f0e69013e1328d4b009e3b2a043c087002a020c1dd8ecf1dd607ec0b58ef0810f005404180871db63b3c77c8d55055e0f0c0cc40879a0e040c4898edb1d9e05a477b4083802e09ec04183af1b32005400b8087021a0ebc0418d9d04ca190c6d08637076203fc2a44083875e043c132808309be00bc0c24083821e005c04383b1002a0994027810d1ab2020c696410f875e3bac08783b11aa9043e01781ed14320422086c0450a7a12641d783b1021a36746ca8d991a4a03fc13287e5024a065415f86fd0c620a942c88d9e821b0ebc1d8810d1dae353476d82e516ce099451a410d875e0ec450683bf020609940868d51005e06a4095814d041e09f452f410d808a0ebc1d8853d0c06044c087816b027e045a081cd5502263baa043c3af0762341c65c8d03195e0994027c02f02b1005e0438e0d010e363c04380150206005c753841d1d52078c4ff874b0301005e043810319f23abc00a89070df600d41b683c7038e08a409680a1009e08cc7838df104d2095c0da80170a4a0d944f8404f806a013c7854103810e040c75480351d5e063c195830e820700544ff81031d5d021e0438d75010e00540868d93135605be0278d9a821b021c055c3af0762366c6cc81df0221021e086841d021a005404380aa82632cb436240ab802604143af8035026205bc05582d71bd905be769824b1bbd04c6082874b026205bc0c0ced9047e0b2429480a51de505be082823c826304c4766410d802a021c086801282af0ca4187413b920e2802098c035061e14a42998ec7183e029c7684087810e107409880151c3609943938095812a2e42098c087002a1074086411b9bce354c13181310211045e6ac811d1aad043e77481131aa5040e3a5890705f60ebc05e816b0a523bb460f80e2810f021c00a409587620a8a043c103010e06041d780f0810f04340438095120e1c7c12c8bf71de90436483871f0df628643924087806a0f1c096810d010e37841258bf71dbd021e483871f020a1d2c01a82fb17ee021c1318de304e637aa043c12b04b209f477380871df5043601a8a190309040e666803505ae330a055c3c30605025e240810e802b0c6c3528ea50d4a00546c84057883a3b0200ac0150d4a015c5c0816d1d6d020e13182d31535015e04186a5002a37741d98ec504c62e3402b40838d4a00546a48b7f053101ee75781111d59014e2968b96802b088400a8e5d00f6360472f813b1ccd005600a86a51b22014c6c883af1d7a265c1278ba880f71aac53e8378802b0c6c00a86a51b22014e6ee82411d6d00563528d91002a35240178bf7030e3b02023c001008e014c0c78eaf1d4e08bc02380430002014c0c781b71d5e3a9c299803300f5014e0298001012e030c1c580130086164c5e58529008e02aa029c0471d4e011c02980758762351a029c001012e030c0238053071601d400940538106010c0008593012e2f2c06180471d4e2e946ed8e0d03da00c406686af00a5025e0008043008e022404b8d4700662dbc03dc07b1d5d025e023811f1d4d020e0238e5a80f70f0403d40478086011c02a80010b26025c000818f116a10740414047808600042c98047179614a402a8103021a0004061801302ee379c1238dde821b000402380c30206004c77a82271da5040e02180010b26011c5e5852900aa0ec40818177054e34b2081c0c30301011e08f8329022d010e000804705de010c0818001071622d406182ac82070004023859500860e2c08d8013047208da03ac03900e902ae059875d1d6a2064757407587160cb4511404780020304021838b023608b400940438002010c1778043075e3a9c3528043075e02ac081404380860304000404380ea010c3528103008e1bf47658ddf1456055a021c5990002010c0d8800101c6047c0d78ead0d4a02dc7d580b301863ad47528eb31d5e383431b8655172205bc0868610835f1a940de80c304ca038c05e872102ee37b412c8dc480eb) (ReplayFast.packedGroup 6 0x44c0368c0c822735640178da080db0ebc089802f1aa201b46a94113827e3662087cc131aa9017602e810f1a5a00c408d410f84ce0c4c06c8113021e04fc6ac80311c3d04fe29682531535017677c8de900ba3552037c12d004b008400280d501161d2c361871f02ae009477c8ec51bda356477a8b7304ce04fc0378da0827f03647c28e1e804b022c38f80050e9604fc0938141029234b46ee8de7004a35aa0a4c08b0e3e2dcc1d780050e963ba46cc8d5100de3af20a0c3af1bca099c08f825914c104fe002874b1de23b046f48d5500ba3674012c02500df00644e7405d823e036452982cb1c350086352802100ba01bc1828d471d5a0acc753406f80ba00846a3806f027700bc01881379b1e04c606c8e0c820b1ca4753406f80ea0c3a02ec02100ba0c1403740a5820a3642037c12d0485017620e802100de01740528d491a9a13c46ab8d53043e028c6a740a580ba04c40188e0f1c2613c40528e19043e028c70a4131806200bc02e8131026e13c409a4137806200bc09a80d91b3e366c10f80a31b2d04d60748d90826303646ca406f80420194037830e814b3bec6f582cb1c3901be29480a501fd01766a88ed71dde37941658e1701c6036418a8d98804301bc0108539083a351c7528ea90262029c100402180de351c20e806f1d6a3a947548131014e3acc757805d004104c60198a4080df01bc098406b8a520294035413182620c3c0328529014a0ebc0354131875e04b604d812581b2027a08dc0d91b89045e6f685351bbd044e6a68edf1d520c64709410f8622385c6a88a591ddd04166ca8d8f020a367a011c19b10d226e4011410d848a3b42084c09d0335040e1418102820b0ae41524103805e007a077cebd0a5e3ada076ceb91d6e1a3407440699d7a3afc6c880691d7503a606c8e0e81bb13b409b40db89e2384a06bcb590a6613c477940cb9d8e13c476840b79b2a13c46cf40ab8272015427889ea81433b344848d92809301246c7409f89ba0544708409b83ba05546c94095833e067410c83170251020629f80e280db02040da819b03d201b2041c03313a901de173818a80a300d402840479f6e0a5201ac0350545010e0238008803b010c00440018002002200dc0c101d10066211827d01aa1a9c06686b5013600641b7801d0036068c077809f00ed006613e802f01aa1a9c04d81a9026a068c0a48be9003101e63528d9080d70814768406383fa3b3202aceed0a563bca00ac2ed19f9002600a800900a9014e6a585331aa5005e0298d508013002400b8d8e8013005c00483af05e60922024c1611d4d002600b8285002e012407e8a2d00110166187802f1a8d013e15d8ea6809301240098017002a013c1624049802e00541d78048809f2d8c753404993d602cc4838094802f013c00a80170092016460a81dd02dd0166027838b002a005c009803902dd013e00b804f075e364a027c049083a005c0418bfb1b35005e00a80170092013c1c580590026107401b823300f23bc202cc24f05de083200bc0150092013c00b80c3184e00b45c880b3075e0bbc5954017802a0db400b80590092013c1da83af0452003c0d080630026041405e85291656307c20e8013061e241c38f86fb0a7e17ec0358f3318f631e4798826516a62f5c0df825903260b0c1608297037101ae009830f01aa1b0c483871f0df604143e083c70a62071c1dd80a108320504035826516a62f5c150819503262c3451482c305820a5c11a851502e21ce2035cf351c02307416e828d1611013e00a8049009e030c0048c27005a090a027c04f002622d4127404f809e02cc05e81050129013e078813b17c501260358d95002a005c027806b00b201243d380b70eb2366c04781dd0435020e0bc8d9c80930e2c00980830716004c23e8039038625dc6dd86911226370c0558dc1009208c2055c2650bc9020e01c86f7061d01ae00a804f00d62d640b0406b834e00dc00283c30e96401c01b8233061e08344898ef2809f01ac027822b1b2501ae0278d93015635d2028c1df1ae9013e027805101ba03f41d88a5480a3013c1dd804f0762004c01a8242809f005402783af1d8e0ebc0aa8050809f013c11581530485013e00a804f00c601441d78ec680a30014187805100d60ebc595406b8a52307c1d78ed080c700d41d78012809f013c0ef82a2809f0c3c16b8be2802f013c6c78015009e018c00b806b00de032a035c015002e013c15d8160802f018c20e8016804300847534017809e2904031804f002e01ac00a40759d6a14b4756406b80d62c8429480d7010600bc03a40d7861e023c5b8406b93d63aa418789eb02063a9a031c06300d6013c00a80cb96de0582031c06b00c6005c00a81e71fa101ae00b8063009e09ec7534063809e09c40278a41009e3aa40278ead00d6005400b804f019603f475a8eaf032e0ba4211842b07063acc5168eab051e07440fa8062819734346888d130196076c21586fd1a2e278c0da82aa80d7013c00a8ea91d5a3a9c75780cb08560464759404f802e01ac02787a7061e023c0ee404f80d635ac035804f1b36035c0bb404f809e01ac5fb8d9281af14c43ab83af1b6d01ae027841d00d5020e0b28b2080d70054027806b071607ec0418131006e035c7a782c9061e14a429a80a51df5020e01b80cd0eb20f0c7fa852905fd01ae00b808300d6))) (q (q (ReplayFast.packedGroup 6 0xec0548047002e1e940b3820f0125005e012809d002e09bc0cf402b80420eec00d803f009e028c0158ec300ca00dc01c8134805700ac02480370072036c05b404982be0194779403f807e00841dd80ef005603b4034403f80420eec01588b50092008401f83bb116a011c1078063016100fe01083bb005622d401f8d011dc63b540f1815f00de00dc6cb403f8776014401f8d991a060bdc774403f82c200fc65c4051877601441dd868d011e01bc66640519dae014467f404f9d4a3abc0af8a87006e04da023c0a9007606447b4403f8706087c15e8d9a8057107400d40218042002c753402180163a94015802100163aba015c00b1a8d00460908217002100960eb826c8037006c01283b10015009601283b100350096012801b80c20eec01f8ea70536377c0238ec7116a3b3c00d810b0b9e00ac13e8283084617842e08ed0808f018401f8ea705360eec20c801b076e05fa01fc6a500c2015c1dd803f116a011c75c8d91017a00dc0c1404982c23654346808f1ae9011e030805707760124023803f116a02ec05e81610d9236546ce868d030625dc133808d1aea00b423780cf057e02fc7fe4047808e37740b08d6a807f015c03083bb007e03bc6c88037055100fe03083bb116a015c0248061017a058401f828301be367c06489aa809301841dd8ea5009e012202bc06100d6015c0548a8f0841015e03083bb00da01ac45a8057011200fc05e828301be00e41838b5480af01841dd806b116a02f406c805701be00e403a405780ae33fa036c061077601ac754804f0d1a04c2035c18900c1018e7a281e1034901860058ea71a8e00cc124405f9a9200c4707405d9c3a00c46ab40598062029a02bc0b30eda2a34666405180e23b6200fce11006634d200dcecf1da63b2c31b852d0da602e200bc277013a0752008c3c70499002e35280110036007c294805100160ebc50180170062017c03280fe80a3006c00f805100a60ebc08c80aa80a70ebc0714051803e006c1d789c2803f006c008801f00a603cc1898050804f291c01340538036007c0088e0f0626045200fc01b0022005400f853d075e014c01680510752037438680f7151e0d3c01181b500c202cc13e80eb010a0e9c23789771a9a048c709405381e635241538e0e803f006c0088015003e014c0168051075e017402b80311a9a35640ba847f12c9015e2cc83af004e00340638e131c2a34c45fc8e1709e2386405e80b1007e1a643c487a5050209fc02c81b50346066c4348023152e3f740688a4880a70044079801f9bba35247078eb905fa3b1423f82b68037004402980630036007c45a401b916a027c06286c9067a1f043b780650a7e0ed402b806b1bbe352c70880cb00360a6c7c2406b867a1dbc0af8e19151a2d6202bc0c50d92022c38f8b2d00d6045c15a82af04ce101c2d18b7302b63e14140807680a7004404f80f300a5006e10382bf1522006c0bd40539bba352475b805300ae01b475e8083021611bc14180fb1d8501b67078ddd05de0bf476280f50db2025a029ce0f1d6e1a3475c402f98ce3b42008c22b005e22d40178011003f0bbc194401181fa018c06c809b00ca02fc00880d71da10046031809b019a1ad404587030022352c6c9801f04fa028476681a303fa0f1c28d807c8023018c04d833d0f821dbc29f815f00a60ca43d78b591bce004400f8ef104ce101c2d1828100ee056a031ceb70a663afa017c22b005d01662ba81a501f20b8428b8213070207bc593402f817a036404d8004804f07642bc88691372009a00dc667020d006604f80e70135005600c8cf90032005400d86a519f6002c67e82df02be341200dccaf003600bc67e8119028634240818cb8805f32bc00d8cff05be3414299802f1a120a0c00f8cb901b207fc666402f838a0d5c27b8d02803733fc67d84f11a121644682802103d633f200ac019195e005400d82df006233f466683af083a030c02c401b9986035404586c30e061c7c104841d1a12341c1338b7304fa006a00ac019195e018c00a82df005e33f40a18cb8802b0064657806319fe330c68582cb199a08ac00a809119f9018e67f8cc31a160b2c6668063005e036465c406399fe33ec68580d91972058c67e83af1a06020414e40218066057a00cc6a500320084012c3af1a8e04ec03d402180323a9c6a38ea50066057c757401980420094031806d001614f408c8095020a0064016802f01490066082800501161dbc381871f041237ac7618edd1b3e2dcc00c840480db00840128063031e14f4036811d020a00c407441059a9235342788d5681d3063c07480db81b2036c70e40959d823bdc2788eda80eb019c09a806f80de036470b821f1c2901be06c8e1880db035404586c30e06082408c8ef71bd6355c13380d91f0a3872031c06f0136022c381871f00c62ed40954063813601b475b8d4b1b260064031406d8466366c75f806d1aa501be0108125000a1d7c06c806f00ea37746ef821b1bcd01d606a86c304ce01d47088f851a9501d6045871f16e609f413387030412035436180050ede02541198074812b38747c28d5680eb3864546801b1db101be002875f1d823b3c10d8ef080db00642e34059808a125404a814b118609d40944025804a3ad46a3806d075e01d4756812700b2048c09b406d865a0412012c021004a01bc1d7805d021e) (ReplayFast.packedGroup 5 0xb645aa401f885600fc1c580bf014e02b400f83bb1c91008e0608001039a10a456480231fba034c0d6404993c606d40a7820f0182000404c8c1f122604640e78049009a013c681823b19f9013e16c8c171d960be4764404d8182000404c8119039e02fc7088e151c32012e0c68ccc8093030400081cf01822b7c67f8ed715ba3b1c1c183c109f900ae060802a806f00dc143404785b23a22004c0090099011600481aa808700240a24041801205d201fc0090f6900f600489768077002405d403980120e4201bc00904c100ce00480bc805f00c400b402d801202c2012c0090e15008600480b8803b00240b9401b801202ca00cc009046d005e004830e801f005c7434009801200fc00d800f003200cc62583b5025e1a941dd809f005e3adc0538ec68037003c00c803318960ed409786a5077600fc004809f0a6600bc75f80a716b1003e01983b5003204bc00080250035001602f8004801300fc0048529003200840078c1f0039003e2fa8e888013088c352800b008a002401d802d00662f6c007802f014e00e2007c00b008a002401d8c4b006500260198529039e016c0e48009051600dc007400980b607240e7803d006602fc294800901ca057405a800f85a2067c18086830ab9002601e8009001e2c0a01ec03d0396326a01ec223007a293c0f48041001636246a080af001100fe1d780328077051c7444039987a3a2a019c033116a038c01c818f039e0002019c0330d4a270a01cc8b501c6009c5388e8e8067038c4fe8039006622d411581390a5222d460f83b101e2015402c8132807300241c18033116a009c74581191d2a10ac5be8f948067063c45a402996f20b3c0844027801600a2004c009004b008400c400980360094004803301320402012c033004a006c0808143004e270a019c3af004b006c01285331a0a1a9404c8032806f0cec14580b4806714cc0218ebe804b009400d402b81320002013c09900850096012809919f9009635280431d6d006e74885330a563a241d78e8e802b006c1c58025002a006c1c5800b061e00e40478012804b004400d80b91ef200946f0830f0096282c0198afb19fe06d45d78d4c804b006c1c58025025a0c3a012c01b0d1a0084347808f1c3d008600580030635006e0058533041a000c733401980a60ca200bc00b1cba000c762401580320c3a008c31b0017005c1d8800b075e005a005c00b0d4a005475280171d56351c7568eaf0022363c08f8111006228b200ac0270029005e3528021077600940158017116a043200bc01b0146005a012c02b1d4d005e0158eb7004222d4015801b1d923b347658575027a087c6c98cfd0162)) (q (ReplayFast.packedGroup 4 0xcc05f80048003005c00380c10002073c03c821d00522a744ce80190d4a00241478bdd09da10f42e0830c803303040008029029e00240d980e106c20df2004c007018200040e783b100320b6478e8f191dfa37dc0048f1a8033001c0608001039e02fc5cc8e311c422fbc0048e36802f1a9400b83b10032019c05f89ab022100660038eb6802f02fc01a8110800f030400081cf002e0ec40038b3b01820ebc0118001039e0ebc1b680bf1c2e1da401680210f121e8428c8e18800f030400080170762001c00c801f0056010400d80210e3a1e8412c825d033e07a454a83231aa500ae06080170762001c00f8001039e3b546f182cb1a9d007e003802b03c9006600b83af00fd001e00380bf1c3e005c00383b1005e356200bc007002e007c00c8ed2803f030400f8ec7002e00ae23f803c803f006400bc0c1000202fc7088099017e33340608001039e2cec05f80071c3e2c441c183c1007e2bbc23d87470eb200e2003c02b0092007c01880071da200940184007876214f405f8007008a017400b40318182007c05f8e13002e00c40438ec6803f030400f80bf0032384a01fc18d018200040e782271489007e0608001039e02fc00f803f15d2385400f803f15d202fc025403f803e01240f180c10002073c05f8b35031a336200fc049003e) (q (ReplayFast.packedGroup 3 0x140008e8a800b1a940028001000e011c0008005000e0ec40178d40800b001c002800905b23a9a004c0050022000c00380151bbe00dc769400580160c6c0028025000e009c01d80091f1607dc75a400981820ebc013803b1f1600240fb8dec801300cc3908043050e06ec77d83091dcd001e00280bf0182001c0058e0d1b8a2c5400983af04c601cc5aa804303760c2459d400780021b9a002cba90002001472e8ea50002003c6ee82630cad00160058e868003001c35280c11d7200041d780070d4a00145d440018d4a00040038ebc80031a94000800701823ae2000c00700020892002c2d91d6d000600086a5000e) (ReplayFast.packedGroup 1 0xe800d000a02fc0608e13000a03046f0800501823aa4000800b000a0304730800100761c7400280c100060a1c76f40018182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32427 : (runProg 6 (evenMask 217) (s32427,get4 s32427 0) p32427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h66 h67 h74 h75 h85 h89 h98 h100 h114 h115 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u102 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u114 114)
  have u106 := (R (R (R u98 (R (R Z1762 u66 66) u97 97) 98) u100 100) u114 114)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u102 Z2385 102) 106) 112)
  have good : Claims4 f s32427 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3973,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1140,Z5062,Z1140,Z1140⟩,⟨Z2083,Z6324,Z2083,Z2083⟩,⟨Z3104,(R Z7269 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z330,Z4179,Z330,Z330⟩,⟨Z1371,(R Z5272 u100 100),Z1371,Z1371⟩,⟨Z2315,Z6620,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7554,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z621,Z4406,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5584,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u49 Z2501 49),(R (R Z6823 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3503,(R Z7700 u89 89),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4674,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,Z5951,Z1826,Z1826⟩,⟨(R Z2887 u119 119),(R (R Z7083 u21 21) u85 85),(R Z2887 u119 119),(R Z2887 u119 119)⟩,Z3760⟩⟩,⟨⟨⟨Z184,Z4026,Z184,Z184⟩,⟨(R (R Z1196 u85 85) u119 119),Z5104,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),(R Z6408 u89 89),(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨Z3139,(R Z7435 u89 89),Z3139,Z3139⟩⟩,⟨⟨Z375,Z4238,Z375,Z375⟩,⟨(R u32 Z1426 32),(R Z5381 u100 100),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2345 u110 110),(R Z6700 u119 119),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3337,(R Z7619 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z665,Z4450,Z665,Z665⟩,⟨(R u96 Z1600 96),Z5704,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2676 u114 114) u115 115),Z6871,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3561,(R Z7778 u119 119),Z3561,Z3561⟩⟩,⟨⟨Z936,Z4715,Z936,Z936⟩,⟨(R u102 Z1905 102),Z6022,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R Z7117 u21 21) u85 85),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4078,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1229 96),(R Z5156 u100 100),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2227,(R (R Z6466 u21 21) u85 85),Z2227,Z2227⟩,⟨Z3182,Z7472,Z3182,Z3182⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4306,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1472,Z5442,Z1472,Z1472⟩,⟨(R u112 Z2428 112),(R Z6751 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R (R Z7657 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4514 u100 100),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1639 32),Z5751,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2736,(R (R Z6959 u21 21) u85 85),Z2736,Z2736⟩,Z3620⟩,⟨⟨Z1005,Z4760,Z1005,Z1005⟩,⟨Z1989,Z6120,Z1989,Z1989⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7167 u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3849⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4142,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1312,Z5224,Z1312,Z1312⟩,⟨(R u48 Z2261 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R (R Z7505 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u75 Z554 75),Z4354,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1520 32),Z5537,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2463 48),Z6797,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3455,(R (R Z7673 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨Z764,(R Z4566 u100 100),Z764,Z764⟩,⟨(R u96 Z1656 96),Z5836,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2791,Z7002,Z2791,Z2791⟩,Z3680⟩,⟨⟨Z1037,Z4904,Z1037,Z1037⟩,⟨(R Z2027 u119 119),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3052,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3052,Z3052⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3985,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u85 85),Z5068,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6348,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3115,(R (R Z7411 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z340,Z4187,Z340,Z340⟩,⟨(R u75 Z1396 75),Z5305,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2333,Z6632,Z2333,Z2333⟩,⟨Z3320,(R (R Z7570 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z632,Z4413,Z632,Z632⟩,⟨Z1572,Z5627,Z1572,Z1572⟩,⟨(R u113 Z2519 113),(R (R Z6827 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3512,(R (R Z7708 u89 89) u119 119),Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4690,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1844 u34 34),(R Z5964 u74 74),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2892,(R (R Z7095 u21 21) u85 85),Z2892,Z2892⟩,Z3764⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4038,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5119,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2201,Z6428,Z2201,Z2201⟩,⟨Z3152,(R Z7442 u89 89),Z3152,Z3152⟩⟩,⟨⟨Z380,Z4254,Z380,Z380⟩,⟨(R u96 Z1440 96),Z5411,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2364 48),(R Z6714 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z669,Z4462,Z669,Z669⟩,⟨(R u96 Z1604 96),Z5730,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2681,(R Z6903 u74 74),Z2681,Z2681⟩,⟨Z3579,(R Z7787 u119 119),Z3579,Z3579⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4722,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z6052,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u106 Z2984 106),(R Z7125 u89 89),(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z3823⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,⟨(R u96 Z1238 96),Z5184,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u75 Z2231 75),(R (R Z6473 u21 21) u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3193,(R Z7479 u119 119),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),Z4318,(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨(R Z1488 u21 21),Z5501,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2432 112),(R Z6761 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3417,(R (R Z7661 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z724,Z4530,Z724,Z724⟩,⟨(R u96 Z1644 96),(R Z5767 u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2759 u38 38) u50 50),(R (R Z6973 u21 21) u85 85),(R (R Z2759 u38 38) u50 50),(R (R Z2759 u38 38) u50 50)⟩,Z3649⟩,⟨⟨Z1016,(R Z4774 u100 100),Z1016,Z1016⟩,⟨Z1999,(R Z6127 u89 89),Z1999,Z1999⟩,⟨Z3029,(R Z7195 u74 74),Z3029,Z3029⟩,Z3856⟩⟩,⟨⟨⟨Z302,(R Z4149 u100 100),Z302,Z302⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6528 u89 89),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3256,(R (R Z7509 u21 21) u85 85),Z3256,Z3256⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4366,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1530 32),(R Z5547 u100 100),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2469 48),(R Z6802 u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3462,(R (R (R Z7678 u21 21) u85 85) u119 119),Z3462,Z3462⟩⟩,⟨⟨(R u75 Z768 75),(R Z4578 u100 100),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5856,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2802,(R Z7033 u119 119),Z2802,Z2802⟩,Z3701⟩,⟨⟨Z1095,Z4916,Z1095,Z1095⟩,⟨(R u48 Z2035 48),(R Z6212 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3077,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3077,Z3077⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z158,Z3998,Z158,Z158⟩,⟨Z1154,Z5072,Z1154,Z1154⟩,⟨(R u106 Z2116 106),(R (R Z6356 u21 21) u85 85),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3127 u57 57),(R (R Z7426 u21 21) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4202,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1408 u89 89),(R Z5330 u100 100),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2337,Z6648,Z2337,Z2337⟩,⟨Z3324,(R (R (R Z7574 u21 21) u85 85) u119 119),Z3324,Z3324⟩⟩,⟨⟨Z647,Z4418,Z647,Z647⟩,⟨(R u32 Z1576 32),Z5645,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2646,(R Z6834 u89 89),Z2646,Z2646⟩,⟨Z3531,(R (R Z7723 u89 89) u119 119),Z3531,Z3531⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4702,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R Z1892 u38 38),Z5980,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2930 113),(R (R Z7109 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4046,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1209 32),(R Z5138 u100 100),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2214 u11 11),(R (R (R Z6450 u21 21) u85 85) u89 89),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3156,Z7455,Z3156,Z3156⟩⟩,⟨⟨Z391,Z4270,Z391,Z391⟩,⟨(R u96 Z1450 96),Z5431,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2404 48),(R Z6720 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3378,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z677,(R Z4474 u100 100),Z677,Z677⟩,⟨(R u96 Z1608 96),Z5742,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2692 49),(R (R Z6934 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3596,(R Z7804 u119 119),Z3596,Z3596⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4730,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6080,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R Z2994 u114 114),(R Z7141 u119 119),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),Z4118,(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,⟨(R u96 Z1245 96),Z5191,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u75 Z2235 75),(R (R (R Z6478 u21 21) u85 85) u119 119),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3210 u110 110),Z7487,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u75 Z539 75),(R Z4329 u100 100),(R u75 Z539 75),(R u75 Z539 75)⟩,⟨Z1508,Z5507,Z1508,Z1508⟩,⟨(R u112 Z2436 112),Z6784,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,(R (R Z7665 u21 21) u85 85),Z3434,Z3434⟩⟩,⟨⟨(R Z745 u11 11),Z4538,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1648 96),(R Z5788 u100 100),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2769,(R (R Z6977 u21 21) u85 85),Z2769,Z2769⟩,Z3656⟩,⟨⟨Z1024,Z4854,Z1024,Z1024⟩,⟨Z2010,(R Z6154 u119 119),Z2010,Z2010⟩,⟨Z3037,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3037,Z3037⟩,Z3861⟩⟩,⟨⟨⟨Z310,Z4166,Z310,Z310⟩,⟨(R (R Z1354 u74 74) u89 89),Z5260,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2301,Z6602,Z2301,Z2301⟩,⟨(R Z3262 u119 119),(R Z7515 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z588 u11 11),Z4375,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1534 32),Z5563,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2475 112),Z6809,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3467,(R (R (R Z7682 u21 21) u85 85) u119 119),Z3467,Z3467⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4630,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5864,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z2813 u51 51),(R (R Z7049 u74 74) u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3716⟩,⟨⟨(R Z1116 u21 21),Z4983,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2048 48),(R Z6230 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3082,(R (R Z7240 u74 74) u89 89),Z3082,Z3082⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z4009 u100 100),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1172 u21 21),Z5091,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R (R Z6401 u21 21) u85 85),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3133,(R (R (R Z7430 u21 21) u85 85) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z353,(R Z4214 u100 100),Z353,Z353⟩,⟨(R u32 Z1419 32),Z5371,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2341,Z6672,Z2341,Z2341⟩,⟨Z3328,(R Z7582 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z652,Z4427,Z652,Z652⟩,⟨(R u32 Z1580 32),Z5661,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6850,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3553,Z7770,Z3553,Z3553⟩⟩,⟨⟨(R Z931 u114 114),Z4710,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1897,Z6005,Z1897,Z1897⟩,⟨Z2946,(R (R Z7113 u21 21) u85 85),Z2946,Z2946⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4062,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1216 32),Z5145,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u75 Z2219 75),(R (R Z6460 u21 21) u85 85),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3175,Z7459,Z3175,Z3175⟩⟩,⟨⟨Z403,Z4290,Z403,Z403⟩,⟨(R u96 Z1457 96),Z5437,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2408 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,(R (R Z7653 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z694,Z4498,Z694,Z694⟩,⟨(R u32 Z1632 32),Z5746,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2712 113),(R (R Z6947 u21 21) u85 85),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3616⟩,⟨⟨Z992,Z4750,Z992,Z992⟩,⟨(R u102 Z1966 102),Z6112,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3009,(R Z7154 u119 119),Z3009,Z3009⟩,Z3832⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4130,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5209,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2248 48),(R (R Z6488 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3226,(R Z7497 u119 119),Z3226,Z3226⟩⟩,⟨⟨(R u75 Z545 75),Z4346,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R Z1516 u85 85),Z5524,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2458 48),Z6791,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3445,(R (R (R Z7669 u21 21) u85 85) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R Z749 u11 11),Z4547,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1652 96),Z5827,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u102 Z2776 102),(R (R Z6981 u21 21) u85 85),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3665⟩,⟨⟨Z1031,(R Z4867 u100 100),Z1031,Z1031⟩,⟨Z2021,Z6162,Z2021,Z2021⟩,⟨(R Z3047 u115 115),(R Z7221 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3866⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4173,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5265,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2310,(R Z6613 u119 119),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7532,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z601 75),Z4390,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1548 96),Z5580,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3493,(R (R Z7686 u21 21) u85 85),Z3493,Z3493⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4638,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z5870,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,⟨Z2864,Z7074,Z2864,Z2864⟩,Z3739⟩,⟨⟨Z1134,Z5058,Z1134,Z1134⟩,⟨(R u112 Z2065 112),(R (R Z6303 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3094,(R Z7258 u74 74),Z3094,Z3094⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3974,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1142 u85 85),(R Z5063 u100 100),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2105 u9 9) u42 42),Z6328,(R (R Z2105 u9 9) u42 42),(R (R Z2105 u9 9) u42 42)⟩,⟨Z3105,(R Z7284 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z334,Z4182,Z334,Z334⟩,⟨Z1375,Z5298,Z1375,Z1375⟩,⟨Z2316,Z6624,Z2316,Z2316⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7558,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z622,Z4409,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6824 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3505,(R (R Z7701 u89 89) u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4678,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z5955,Z1828,Z1828⟩,⟨(R Z2888 u119 119),(R Z7084 u89 89),(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4030,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5110,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2189,Z6420,Z2189,Z2189⟩,⟨Z3141,(R Z7437 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z377,Z4242,Z377,Z377⟩,⟨(R u32 Z1430 32),Z5393,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2346 u110 110),Z6704,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3339,(R Z7629 u119 119),Z3339,Z3339⟩⟩,⟨⟨Z666,Z4454,Z666,Z666⟩,⟨(R u96 Z1601 96),Z5706,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),Z6872,(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3564,Z7781,Z3564,Z3564⟩⟩,⟨⟨Z941,Z4717,Z941,Z941⟩,⟨(R u102 Z1906 102),Z6026,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R Z7119 u89 89),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4082 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1232 96),Z5167,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2228 75),(R (R Z6468 u21 21) u85 85),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3184,Z7473,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z450 65),Z4309,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,Z5459,Z1478,Z1478⟩,⟨(R u112 Z2429 112),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3412,(R (R Z7658 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4515 u100 100),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1640 32),Z5752,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2749,Z6965,Z2749,Z2749⟩,Z3642⟩,⟨⟨Z1008,Z4763,Z1008,Z1008⟩,⟨Z1990,(R (R Z6121 u21 21) u85 85),Z1990,Z1990⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7168 u119 119),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3852⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4143,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1315,(R Z5225 u100 100),Z1315,Z1315⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6504 u89 89),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3235,(R (R Z7506 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨(R u75 Z557 75),Z4358,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1521 32),Z5540,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2466 48),Z6798,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3456,(R (R (R Z7674 u21 21) u85 85) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z765,(R Z4570 u100 100),Z765,Z765⟩,⟨(R u96 Z1657 96),Z5837,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2795,(R Z7005 u119 119),Z2795,Z2795⟩,Z3684⟩,⟨⟨Z1038,Z4910,Z1038,Z1038⟩,⟨(R Z2028 u119 119),(R (R (R Z6188 u21 21) u74 74) u85 85),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3054,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3054,Z3054⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1146 u85 85),Z5069,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u106 Z2110 106),Z6349,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3120,(R Z7419 u119 119),Z3120,Z3120⟩⟩,⟨⟨Z341,Z4190,Z341,Z341⟩,⟨(R u75 Z1403 75),Z5306,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2334,Z6636,Z2334,Z2334⟩,⟨Z3321,(R (R Z7571 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z634,Z4414,Z634,Z634⟩,⟨(R u32 Z1573 32),Z5628,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R Z6828 u21 21) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3514,(R Z7709 u89 89),Z3514,Z3514⟩⟩,⟨⟨Z883,Z4693,Z883,Z883⟩,⟨Z1871,Z5973,Z1871,Z1871⟩,⟨(R u113 Z2921 113),Z7101,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4039,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1201,Z5122,Z1201,Z1201⟩,⟨Z2203,Z6444,Z2203,Z2203⟩,⟨Z3153,(R Z7443 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z382,Z4258,Z382,Z382⟩,⟨(R u96 Z1444 96),Z5414,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2401,Z6717,Z2401,Z2401⟩,⟨Z3355,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3355,Z3355⟩⟩,⟨⟨Z670,Z4466,Z670,Z670⟩,⟨(R u96 Z1605 96),Z5731,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2682 49),(R Z6904 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3589,Z7790,Z3589,Z3589⟩⟩,⟨⟨Z967,Z4725,Z967,Z967⟩,⟨(R u102 Z1953 102),(R (R Z6053 u21 21) u85 85),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2985,Z7137,Z2985,Z2985⟩,Z3824⟩⟩,⟨⟨⟨Z249,Z4106,Z249,Z249⟩,⟨(R u96 Z1241 96),Z5185,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2232,(R (R Z6474 u21 21) u85 85),Z2232,Z2232⟩,⟨(R Z3205 u110 110),Z7480,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z482 u9 9) u42 42),Z4322,(R (R Z482 u9 9) u42 42),(R (R Z482 u9 9) u42 42)⟩,⟨Z1489,Z5502,Z1489,Z1489⟩,⟨(R u112 Z2433 112),(R Z6762 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3418,(R (R Z7662 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z738,Z4531,Z738,Z738⟩,⟨(R u96 Z1645 96),(R Z5781 u100 100),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u102 Z2763 102),(R (R Z6974 u21 21) u85 85),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3651⟩,⟨⟨Z1017,Z4779,Z1017,Z1017⟩,⟨Z2002,Z6142,Z2002,Z2002⟩,⟨Z3031,(R Z7199 u74 74),Z3031,Z3031⟩,Z3858⟩⟩,⟨⟨⟨Z304,(R Z4150 u100 100),Z304,Z304⟩,⟨Z1329,Z5247,Z1329,Z1329⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6532 u89 89),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R Z3258 u119 119),(R (R Z7510 u21 21) u85 85),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4369,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1531 32),(R Z5548 u100 100),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2471 48),Z6803,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3463,(R (R Z7679 u21 21) u85 85),Z3463,Z3463⟩⟩,⟨⟨Z774,(R Z4582 u100 100),Z774,Z774⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5857,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2803,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2803,Z2803⟩,Z3703⟩,⟨⟨Z1112,Z4926,Z1112,Z1112⟩,⟨(R u48 Z2038 48),(R (R Z6218 u74 74) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3078,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3078,Z3078⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨Z159,Z4002,Z159,Z159⟩,⟨Z1155,Z5077,Z1155,Z1155⟩,⟨(R u106 Z2119 106),(R Z6360 u89 89),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3130 u57 57),(R (R Z7427 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z4206,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1413,Z5336,Z1413,Z1413⟩,⟨Z2338,Z6652,Z2338,Z2338⟩,⟨Z3325,(R (R Z7575 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z648,Z4419,Z648,Z648⟩,⟨(R u32 Z1577 32),Z5646,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2647,(R (R Z6835 u89 89) u119 119),Z2647,Z2647⟩,⟨Z3533,(R Z7724 u89 89),Z3533,Z3533⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4703,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R Z1893 u38 38),(R (R Z5981 u21 21) u85 85),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2933 113),(R (R Z7110 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4050,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1210 32),Z5140,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2215 u11 11),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3157,Z7456,Z3157,Z3157⟩⟩,⟨⟨Z398,(R Z4274 u100 100),Z398,Z398⟩,⟨(R u96 Z1451 96),Z5432,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2405 48),Z6725,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z678,Z4482,Z678,Z678⟩,⟨(R u32 Z1628 32),Z5743,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u49 Z2693 49),(R Z6935 u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3613,(R Z7812 u119 119),Z3613,Z3613⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4733,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u102 Z1960 102),(R Z6088 u119 119),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2999,Z7145,Z2999,Z2999⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4122,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨(R u96 Z1247 96),Z5192,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2236,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2236,Z2236⟩,⟨Z3211,Z7488,Z3211,Z3211⟩⟩,⟨⟨(R u75 Z541 75),(R Z4330 u100 100),(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5508,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2437 112),Z6787,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,(R (R Z7666 u21 21) u85 85),Z3436,Z3436⟩⟩,⟨⟨(R Z746 u11 11),Z4542,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1649 96),Z5823,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u102 Z2770 102),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3658⟩,⟨⟨Z1025,Z4858,Z1025,Z1025⟩,⟨Z2014,(R Z6155 u119 119),Z2014,Z2014⟩,⟨Z3041,(R Z7206 u74 74),Z3041,Z3041⟩,Z3862⟩⟩,⟨⟨⟨Z314,Z4167,Z314,Z314⟩,⟨(R Z1355 u89 89),Z5262,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2302,Z6604,Z2302,Z2302⟩,⟨Z3264,(R Z7516 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z590 u11 11),Z4378,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1535 32),Z5565,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2476 112),Z6810,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3488,(R (R (R Z7683 u21 21) u85 85) u119 119),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4633,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5865,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2840,(R Z7050 u74 74),Z2840,Z2840⟩,Z3719⟩,⟨⟨(R Z1119 u21 21),Z5007,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2050 48),Z6294,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,(R (R Z7241 u74 74) u89 89),Z3086,Z3086⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z4010 u100 100),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1180,Z5097,Z1180,Z1180⟩,⟨(R u106 Z2165 106),(R (R Z6402 u21 21) u85 85),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3134,(R (R Z7431 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z354,Z4222,Z354,Z354⟩,⟨(R u32 Z1420 32),Z5372,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2342 u110 110),(R Z6676 u119 119),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3331,Z7597,Z3331,Z3331⟩⟩,⟨⟨Z654,(R Z4430 u100 100),Z654,Z654⟩,⟨(R u32 Z1581 32),(R Z5671 u100 100),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6852 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3555,Z7773,Z3555,Z3555⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4711,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u102 Z1899 102),Z6008,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2959,(R (R (R Z7114 u21 21) u85 85) u119 119),Z2959,Z2959⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4066,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1218 32),Z5146,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2223,(R (R Z6461 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3179,Z7460,Z3179,Z3179⟩⟩,⟨⟨Z404,Z4294,Z404,Z404⟩,⟨(R u96 Z1458 96),Z5438,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2409 48),Z6742,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R (R Z7654 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z695,Z4502,Z695,Z695⟩,⟨(R u32 Z1633 32),Z5748,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2713 113),Z6953,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3617⟩,⟨⟨Z993,Z4751,Z993,Z993⟩,⟨(R u102 (R u98 Z1969 98) 102),Z6114,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z3018,(R Z7159 u119 119),Z3018,Z3018⟩,Z3842⟩⟩,⟨⟨⟨Z281,Z4131,Z281,Z281⟩,⟨(R (R Z1280 u9 9) u57 57),Z5211,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2249 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3228,(R (R (R Z7501 u21 21) u85 85) u89 89),Z3228,Z3228⟩⟩,⟨⟨(R u75 Z548 75),Z4350,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5528,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2460 48),Z6793,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3447,(R (R Z7670 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R u75 Z761 75),Z4550,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1653 96),Z5831,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u102 Z2780 102),(R Z6984 u89 89),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3666⟩,⟨⟨Z1034,Z4900,Z1034,Z1034⟩,⟨(R Z2024 u119 119),Z6164,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z3049 u115 115),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3868⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4174,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1359 u74 74),Z5266,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2312,(R Z6615 u119 119),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7535 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z617 u74 74),Z4398,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1549 96),Z5581,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2484 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3495,(R (R Z7687 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4642,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z5871,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,⟨Z2865,Z7076,Z2865,Z2865⟩,Z3756⟩,⟨⟨Z1137,Z5059,Z1137,Z1137⟩,⟨(R u112 (R u102 Z2070 102) 112),(R (R Z6304 u21 21) u85 85),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨Z3099,(R (R Z7261 u74 74) u119 119),Z3099,Z3099⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3978,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z1143 u85 85),Z5065,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R Z2107 u9 9) u42 42) u57 57),(R Z6336 u119 119),(R (R (R Z2107 u9 9) u42 42) u57 57),(R (R (R Z2107 u9 9) u42 42) u57 57)⟩,⟨Z3108,(R (R Z7399 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z335,Z4183,Z335,Z335⟩,⟨(R Z1385 u11 11),Z5303,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2318,Z6628,Z2318,Z2318⟩,⟨Z3317,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z627,Z4410,Z627,Z627⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2515 113),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z7702 u89 89),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4682,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1840 u34 34),Z5956,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2890 u119 119),Z7089,(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3762⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4034,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5114,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2191,Z6422,Z2191,Z2191⟩,⟨Z3145,(R Z7439 u89 89),Z3145,Z3145⟩⟩,⟨⟨Z378,Z4246,Z378,Z378⟩,⟨(R u32 Z1431 32),Z5394,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2351 48),Z6710,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z667,Z4455,Z667,Z667⟩,⟨(R u96 Z1602 96),(R Z5712 u100 100),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R Z6889 u21 21) u85 85),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3572,Z7782,Z3572,Z3572⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4718,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u102 Z1907 102),Z6032,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u106 Z2978 106),(R Z7120 u89 89),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4090,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1235 96),Z5171,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2229,(R (R Z6470 u21 21) u85 85),Z2229,Z2229⟩,⟨Z3189,Z7477,Z3189,Z3189⟩⟩,⟨⟨Z471,Z4310,Z471,Z471⟩,⟨Z1482,Z5463,Z1482,Z1482⟩,⟨(R u112 Z2430 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3413,(R (R Z7659 u21 21) u85 85),Z3413,Z3413⟩⟩,⟨⟨(R Z721 u110 110),Z4522,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1642 32),(R Z5764 u100 100),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2755 u38 38) u50 50),Z6966,(R (R Z2755 u38 38) u50 50),(R (R Z2755 u38 38) u50 50)⟩,Z3644⟩,⟨⟨Z1014,Z4767,Z1014,Z1014⟩,⟨Z1993,(R (R Z6123 u21 21) u85 85),Z1993,Z1993⟩,⟨Z3026,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3026,Z3026⟩,Z3854⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4146,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1316,Z5230,Z1316,Z1316⟩,⟨(R u112 Z2274 112),(R Z6508 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3236,(R (R Z7507 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4362,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1522 32),Z5541,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2467 48),Z6799,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3458,(R (R Z7676 u21 21) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z766,(R Z4573 u100 100),Z766,Z766⟩,⟨(R u96 Z1658 96),Z5853,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2796,Z7006,Z2796,Z2796⟩,Z3697⟩,⟨⟨Z1039,(R Z4911 u100 100),Z1039,Z1039⟩,⟨(R Z2029 u119 119),(R Z6202 u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3067,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3067,Z3067⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3990,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1147,Z5070,Z1147,Z1147⟩,⟨(R u106 Z2113 106),Z6352,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3121,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z342,Z4194,Z342,Z342⟩,⟨(R u75 Z1405 75),Z5309,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2335,(R Z6638 u119 119),Z2335,Z2335⟩,⟨Z3322,(R (R Z7572 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z638,Z4415,Z638,Z638⟩,⟨(R u32 Z1574 32),Z5629,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2628,(R Z6832 u89 89),Z2628,Z2628⟩,⟨Z3515,(R Z7712 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z894,Z4694,Z894,Z894⟩,⟨Z1885,Z5976,Z1885,Z1885⟩,⟨(R u113 Z2924 113),(R Z7103 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3767⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,⟨(R u32 Z1203 32),Z5127,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2210,Z6448,Z2210,Z2210⟩,⟨Z3154,Z7453,Z3154,Z3154⟩⟩,⟨⟨Z383,Z4262,Z383,Z383⟩,⟨(R u96 Z1445 96),Z5418,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2402 48),Z6718,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3357,Z3357⟩⟩,⟨⟨Z671,Z4467,Z671,Z671⟩,⟨(R u96 Z1606 96),Z5738,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2686 49),(R (R (R Z6905 u21 21) u74 74) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3591,(R Z7791 u119 119),Z3591,Z3591⟩⟩,⟨⟨(R Z984 u115 115),Z4726,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u102 Z1954 102),(R (R Z6056 u21 21) u85 85),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u106 Z2988 106),Z7138,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z3826⟩⟩,⟨⟨⟨Z261,Z4110,Z261,Z261⟩,⟨(R u96 Z1242 96),Z5186,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u75 Z2233 75),(R (R Z6476 u21 21) u85 85),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3207 u110 110),(R Z7485 u119 119),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),Z4326,(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R Z1490 u21 21),Z5505,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2434 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3420,(R (R (R Z7663 u21 21) u85 85) u119 119),Z3420,Z3420⟩⟩,⟨⟨Z739,Z4534,Z739,Z739⟩,⟨(R u96 Z1646 96),(R Z5782 u100 100),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2764,(R (R Z6975 u21 21) u85 85),Z2764,Z2764⟩,Z3653⟩,⟨⟨Z1018,Z4800,Z1018,Z1018⟩,⟨Z2004,Z6146,Z2004,Z2004⟩,⟨Z3032,(R Z7200 u74 74),Z3032,Z3032⟩,Z3859⟩⟩,⟨⟨⟨Z308,Z4157,Z308,Z308⟩,⟨Z1348,Z5253,Z1348,Z1348⟩,⟨(R u112 Z2287 112),Z6572,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R (R Z7511 u21 21) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4370,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1532 32),(R Z5550 u100 100),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2473 112),Z6804,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3464,(R (R Z7680 u21 21) u85 85),Z3464,Z3464⟩⟩,⟨⟨Z777,(R Z4586 u100 100),Z777,Z777⟩,⟨Z1765,Z5859,Z1765,Z1765⟩,⟨Z2807,(R (R Z7042 u74 74) u89 89),Z2807,Z2807⟩,Z3704⟩,⟨⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R u48 Z2039 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3080,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3080,Z3080⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨Z160,Z4006,Z160,Z160⟩,⟨Z1165,Z5083,Z1165,Z1165⟩,⟨Z2128,Z6380,Z2128,Z2128⟩,⟨(R Z3131 u57 57),(R (R Z7428 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4210,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z5337,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2339,Z6668,Z2339,Z2339⟩,⟨Z3326,(R (R Z7576 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z650,Z4422,Z650,Z650⟩,⟨(R u32 Z1578 32),Z5649,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2648,(R Z6836 u89 89),Z2648,Z2648⟩,⟨Z3536,(R (R Z7729 u89 89) u119 119),Z3536,Z3536⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4706,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R Z1894 u38 38),(R (R Z5984 u21 21) u85 85),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2936 113),(R (R Z7111 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1212 32),Z5143,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2217,(R (R Z6457 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3158,(R Z7457 u119 119),Z3158,Z3158⟩⟩,⟨⟨Z400,Z4281,Z400,Z400⟩,⟨(R u96 Z1452 96),(R Z5433 u100 100),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2406 48),Z6726,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z679,Z4490,Z679,Z679⟩,⟨(R u32 Z1629 32),Z5744,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2698 49),(R Z6942 u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3614,Z7816,Z3614,Z3614⟩⟩,⟨⟨Z989,Z4734,Z989,Z989⟩,⟨(R u102 (R u98 Z1962 98) 102),Z6096,(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨Z3005,Z7146,Z3005,Z3005⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u38 38),Z4123,(R (R Z273 u2 2) u38 38),(R (R Z273 u2 2) u38 38)⟩,⟨Z1255,Z5197,Z1255,Z1255⟩,⟨Z2242,(R (R Z6484 u21 21) u85 85),Z2242,Z2242⟩,⟨Z3222,(R (R Z7489 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u75 Z542 75),Z4337,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5520,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2453,(R Z6789 u119 119),Z2453,Z2453⟩,⟨Z3437,(R (R Z7667 u21 21) u85 85),Z3437,Z3437⟩⟩,⟨⟨(R Z747 u11 11),Z4543,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1650 96),Z5824,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u102 Z2774 102),(R (R Z6979 u21 21) u85 85),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3661⟩,⟨⟨Z1027,(R Z4860 u100 100),Z1027,Z1027⟩,⟨Z2016,Z6159,Z2016,Z2016⟩,⟨Z3044,(R Z7210 u74 74),Z3044,Z3044⟩,Z3863⟩⟩,⟨⟨⟨Z320,Z4170,Z320,Z320⟩,⟨(R (R Z1356 u74 74) u89 89),Z5263,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2304,Z6608,Z2304,Z2304⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7517 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z591,(R Z4382 u100 100),Z591,Z591⟩,⟨(R u96 Z1546 96),Z5577,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),Z6812,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3489,(R (R (R Z7684 u21 21) u85 85) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4634,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5866,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2841,(R (R Z7070 u21 21) u85 85),Z2841,Z2841⟩,Z3724⟩,⟨⟨Z1121,Z5053,Z1121,Z1121⟩,⟨(R u112 (R u102 Z2058 102) 112),(R (R Z6301 u21 21) u85 85),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z3087,(R (R Z7243 u74 74) u89 89),Z3087,Z3087⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z4011 u100 100),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1191,Z5100,Z1191,Z1191⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z6403 u21 21) u85 85),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3135,(R (R Z7432 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨Z356,Z4230,Z356,Z356⟩,⟨(R u32 Z1424 32),(R Z5374 u100 100),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2343 u110 110),Z6686,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3333,(R Z7601 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z659,Z4438,Z659,Z659⟩,⟨(R u32 Z1582 32),Z5700,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2672,Z6857,Z2672,Z2672⟩,⟨Z3559,Z7774,Z3559,Z3559⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4713,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u102 Z1900 102),(R Z6014 u119 119),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R Z7115 u21 21) u85 85),(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4070,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1219 32),Z5147,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2225 75),(R (R Z6464 u21 21) u85 85),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3180,Z7467,Z3180,Z3180⟩⟩,⟨⟨Z405,Z4298,Z405,Z405⟩,⟨Z1463,Z5439,Z1463,Z1463⟩,⟨(R u48 Z2410 48),(R Z6744 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R (R Z7655 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z697,Z4506,Z697,Z697⟩,⟨(R u32 Z1636 32),Z5749,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2724 113),Z6954,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3618⟩,⟨⟨Z999,Z4757,Z999,Z999⟩,⟨(R (R u102 Z1974 102) u110 110),Z6115,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7163 u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3847⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨(R u48 Z2259 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3232,(R (R Z7503 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u75 Z550 75),Z4351,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5529,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2461 48),(R (R Z6794 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,(R (R Z7671 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u75 Z762 75),(R Z4557 u100 100),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1654 96),Z5832,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R Z2782 u114 114),(R (R Z6988 u89 89) u119 119),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3668⟩,⟨⟨Z1035,Z4902,Z1035,Z1035⟩,⟨Z2025,Z6168,Z2025,Z2025⟩,⟨(R Z3050 u115 115),(R (R (R Z7229 u21 21) u74 74) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3869⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4175,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1360,Z5267,Z1360,Z1360⟩,⟨Z2313,(R Z6616 u119 119),Z2313,Z2313⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7536,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z618,Z4402,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5582,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2485 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3496,(R Z7697 u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4645,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5872,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2866,(R Z7078 u119 119),Z2866,Z2866⟩,Z3758⟩,⟨⟨Z1138,Z5060,Z1138,Z1138⟩,⟨(R u112 (R u102 Z2071 102) 112),Z6315,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z3101,(R Z7262 u74 74),Z3101,Z3101⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u85 85),Z5067,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R Z2108 u9 9) u42 42) u57 57),Z6344,(R (R (R Z2108 u9 9) u42 42) u57 57),(R (R (R Z2108 u9 9) u42 42) u57 57)⟩,⟨Z3109,Z7409,Z3109,Z3109⟩⟩,⟨⟨Z336,Z4186,Z336,Z336⟩,⟨(R u75 Z1394 75),Z5304,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2332,Z6630,Z2332,Z2332⟩,⟨Z3319,(R (R Z7569 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z628,Z4411,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5603,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2517 113),(R (R Z6826 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3510,(R Z7706 u89 89),Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4686,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1843,Z5958,Z1843,Z1843⟩,⟨(R Z2891 u119 119),(R Z7091 u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4035,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z1199 u119 119),Z5116,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2200,Z6425,Z2200,Z2200⟩,⟨Z3147,(R Z7441 u89 89),Z3147,Z3147⟩⟩,⟨⟨Z379,Z4250,Z379,Z379⟩,⟨(R u32 Z1432 32),Z5410,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2352 48),Z6712,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3351,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z668,Z4458,Z668,Z668⟩,⟨(R u96 Z1603 96),Z5728,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2679 u100 100) u115 115),(R Z6897 u119 119),(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,⟨Z3578,(R Z7783 u119 119),Z3578,Z3578⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4721,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1923 u97 97),(R Z6035 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2979,(R (R Z7124 u89 89) u119 119),Z2979,Z2979⟩,Z3821⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4098,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1236 96),Z5183,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u75 Z2230 75),(R (R Z6472 u21 21) u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3191,Z7478,Z3191,Z3191⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4314,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1485,Z5487,Z1485,Z1485⟩,⟨(R u112 Z2431 112),(R Z6758 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3415,(R (R Z7660 u21 21) u85 85),Z3415,Z3415⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4523,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1643 96),(R Z5765 u100 100),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2757 u38 38) u50 50),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z2757 u38 38) u50 50),(R (R Z2757 u38 38) u50 50)⟩,Z3645⟩,⟨⟨Z1015,Z4773,Z1015,Z1015⟩,⟨Z1996,(R (R Z6124 u21 21) u85 85),Z1996,Z1996⟩,⟨Z3028,(R Z7193 u74 74),Z3028,Z3028⟩,Z3855⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,⟨Z1317,Z5236,Z1317,Z1317⟩,⟨(R u112 Z2275 112),(R Z6512 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3249,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3249,Z3249⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4363,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1523 32),(R Z5543 u100 100),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2468 48),Z6800,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3460,(R (R Z7677 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u75 Z767 75),(R Z4574 u100 100),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2797,Z7025,Z2797,Z2797⟩,Z3699⟩,⟨⟨Z1040,Z4913,Z1040,Z1040⟩,⟨Z2030,(R Z6208 u74 74),Z2030,Z2030⟩,⟨Z3075,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z3075,Z3075⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z141,Z3994,Z141,Z141⟩,⟨Z1148,Z5071,Z1148,Z1148⟩,⟨(R u106 Z2115 106),(R (R Z6353 u21 21) u85 85),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3126 u57 57),(R (R Z7425 u21 21) u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z346,Z4198,Z346,Z346⟩,⟨(R u75 Z1406 75),Z5314,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2336,Z6644,Z2336,Z2336⟩,⟨Z3323,(R (R Z7573 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R Z643 u9 9),Z4417,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1575 32),Z5644,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2645,(R Z6833 u89 89),Z2645,Z2645⟩,⟨Z3528,(R Z7715 u89 89),Z3528,Z3528⟩⟩,⟨⟨(R Z905 u50 50),Z4698,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1886,Z5977,Z1886,Z1886⟩,⟨(R u113 Z2927 113),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4043,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1206 32),Z5133,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2212 u11 11),(R (R (R Z6449 u21 21) u85 85) u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3155,Z7454,Z3155,Z3155⟩⟩,⟨⟨Z386,Z4266,Z386,Z386⟩,⟨(R u96 Z1446 96),Z5430,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2403 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3375,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z676,Z4470,Z676,Z676⟩,⟨(R u96 Z1607 96),Z5741,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 Z2687 49),(R Z6914 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3595,(R Z7793 u119 119),Z3595,Z3595⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4727,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6076,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u106 Z2991 106),Z7139,(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z3827⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4114,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1244 96),Z5189,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u75 Z2234 75),(R (R (R Z6477 u21 21) u85 85) u119 119),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3208 u110 110),Z7486,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),Z4327,(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨Z1502,Z5506,Z1502,Z1502⟩,⟨(R u112 Z2435 112),(R Z6782 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,(R (R Z7664 u21 21) u85 85),Z3433,Z3433⟩⟩,⟨⟨Z740,Z4535,Z740,Z740⟩,⟨(R u96 Z1647 96),(R Z5785 u100 100),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u102 Z2768 102),(R (R Z6976 u21 21) u85 85),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3654⟩,⟨⟨Z1019,(R Z4816 u100 100),Z1019,Z1019⟩,⟨Z2007,Z6148,Z2007,Z2007⟩,⟨Z3035,(R Z7201 u74 74),Z3035,Z3035⟩,Z3860⟩⟩,⟨⟨⟨Z309,Z4158,Z309,Z309⟩,⟨Z1351,(R Z5258 u100 100),Z1351,Z1351⟩,⟨Z2295,(R Z6585 u119 119),Z2295,Z2295⟩,⟨(R Z3261 u119 119),(R Z7513 u89 89),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z565,Z4374,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5562,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2474 112),(R Z6807 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3465,(R (R Z7681 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4626,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z5863,Z1770,Z1770⟩,⟨(R Z2810 u51 51),(R Z7045 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3706⟩,⟨⟨Z1115,Z4953,Z1115,Z1115⟩,⟨(R u48 Z2047 48),(R Z6224 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3081,(R (R Z7239 u74 74) u89 89),Z3081,Z3081⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z161,Z4007,Z161,Z161⟩,⟨Z1167,Z5089,Z1167,Z1167⟩,⟨(R Z2135 u97 97),Z6390,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3132,(R (R Z7429 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R Z352 u67 67),Z4211,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1418 32),Z5368,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2340,Z6670,Z2340,Z2340⟩,⟨Z3327,(R (R Z7577 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨Z651,Z4426,Z651,Z651⟩,⟨(R u32 Z1579 32),Z5658,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6837 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3540,Z7769,Z3540,Z3540⟩⟩,⟨⟨Z920,Z4709,Z920,Z920⟩,⟨(R Z1896 u38 38),Z6002,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2942 u89 89),(R (R Z7112 u21 21) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),Z5144,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2218,(R (R Z6458 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3163,Z7458,Z3163,Z3163⟩⟩,⟨⟨Z401,Z4282,Z401,Z401⟩,⟨(R u96 Z1456 96),Z5435,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2407 48),Z6735,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R (R Z7652 u21 21) u85 85),Z3392,Z3392⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨(R u32 Z1630 32),Z5745,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2705 u21 21),Z6943,(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3615,(R Z7838 u119 119),Z3615,Z3615⟩⟩,⟨⟨Z990,Z4743,Z990,Z990⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6102 u74 74),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z3006,Z7151,Z3006,Z3006⟩,Z3831⟩⟩,⟨⟨⟨Z276,Z4126,Z276,Z276⟩,⟨(R (R Z1278 u9 9) u57 57),Z5203,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2247 48),(R (R Z6485 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3225,(R Z7490 u89 89),Z3225,Z3225⟩⟩,⟨⟨(R u75 Z544 75),Z4338,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R Z1515 u89 89),(R Z5522 u100 100),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2456 48),Z6790,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3439,(R (R Z7668 u21 21) u85 85),Z3439,Z3439⟩⟩,⟨⟨Z748,Z4546,Z748,Z748⟩,⟨(R u96 Z1651 96),Z5826,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2775,(R (R Z6980 u21 21) u85 85),Z2775,Z2775⟩,Z3663⟩,⟨⟨Z1029,(R Z4863 u100 100),Z1029,Z1029⟩,⟨Z2018,Z6160,Z2018,Z2018⟩,⟨(R Z3046 u115 115),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3864⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4171,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5264,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2308,Z6612,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7531,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z600 75),Z4389,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1547 96),Z5579,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2482 112),(R Z6814 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3491,(R (R Z7685 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4637,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u115 115),Z5867,(R (R (R Z1812 u97 97) u100 100) u115 115),(R (R (R Z1812 u97 97) u100 100) u115 115)⟩,⟨Z2861,Z7073,Z2861,Z2861⟩,Z3733⟩,⟨⟨Z1133,Z5057,Z1133,Z1133⟩,⟨(R u112 Z2064 112),(R (R Z6302 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3093,(R Z7257 u74 74),Z3093,Z3093⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4018,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1195 u85 85),Z5101,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u106 (R u98 Z2176 98) 106),(R (R Z6404 u21 21) u85 85),(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨Z3137,(R (R Z7433 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z357,Z4234,Z357,Z357⟩,⟨(R u32 Z1425 32),(R Z5378 u100 100),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2344 u110 110),(R Z6698 u119 119),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3335,(R Z7608 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z660,Z4446,Z660,Z660⟩,⟨(R u96 Z1599 96),Z5702,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z6870 u119 119),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3560,Z7775,Z3560,Z3560⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4714,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u102 Z1901 102),Z6018,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7116 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1221 32),(R Z5152 u100 100),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2226,(R (R Z6465 u21 21) u85 85),Z2226,Z2226⟩,⟨Z3181,Z7468,Z3181,Z3181⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4302,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1466,Z5440,Z1466,Z1466⟩,⟨(R u48 Z2411 48),(R Z6750 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R (R (R Z7656 u21 21) u85 85) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨(R u32 Z1638 32),Z5750,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2734,Z6956,Z2734,Z2734⟩,Z3619⟩,⟨⟨Z1002,(R Z4758 u100 100),Z1002,Z1002⟩,⟨Z1977,Z6118,Z1977,Z1977⟩,⟨(R (R Z3021 u51 51) u57 57),Z7166,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3848⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4138,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1309,Z5221,Z1309,Z1309⟩,⟨(R u48 Z2260 48),(R (R Z6491 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3233,(R (R Z7504 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u75 Z551 75),Z4353,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1519,Z5530,Z1519,Z1519⟩,⟨(R u48 Z2462 48),(R Z6795 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,(R (R Z7672 u21 21) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u75 Z763 75),(R Z4558 u100 100),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1655 96),Z5833,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2789,(R Z6989 u89 89),Z2789,Z2789⟩,Z3670⟩,⟨⟨Z1036,Z4903,Z1036,Z1036⟩,⟨(R Z2026 u119 119),(R (R (R Z6185 u21 21) u74 74) u85 85),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R Z3051 u115 115),(R (R (R Z7230 u21 21) u74 74) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3870⟩⟩,⟨⟨⟨Z329,Z4178,Z329,Z329⟩,⟨Z1362,(R Z5269 u100 100),Z1362,Z1362⟩,⟨Z2314,Z6618,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7553 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z620,Z4405,Z620,Z620⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6822 u21 21) u85 85),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3500,(R Z7698 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z830,Z4646,Z830,Z830⟩,⟨Z1824,Z5943,Z1824,Z1824⟩,⟨Z2885,Z7082,Z2885,Z2885⟩,Z3759⟩,⟨⟨Z1139,Z5061,Z1139,Z1139⟩,⟨(R u112 Z2076 112),Z6320,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3103,(R Z7267 u74 74),Z3103,Z3103⟩,Z3931⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32427 ok32427)
