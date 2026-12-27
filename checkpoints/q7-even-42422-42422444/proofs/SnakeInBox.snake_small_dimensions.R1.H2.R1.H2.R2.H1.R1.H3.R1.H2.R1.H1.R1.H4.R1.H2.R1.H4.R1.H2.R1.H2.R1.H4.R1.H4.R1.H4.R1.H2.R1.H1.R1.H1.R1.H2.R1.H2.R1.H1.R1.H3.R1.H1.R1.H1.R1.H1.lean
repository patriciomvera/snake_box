import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20145 : Store4 := (node (node (node (node (node (node (lf 17314627588) (lf 8781289765007005958152) (lf 17314627588) (lf 17314627588)) (node (lf 105015642742935) (lf 7231925400095752077334) (lf 105015642742935) (lf 105015642742935)) (lf 67626072694811) (lf 3539273)) (node (node (lf 116560313417874) (lf 115458251046926) (lf 116560313417874) (lf 116560313417874)) (node (lf 17114325151) (lf 8560235090792355086362) (lf 17114325151) (lf 17114325151)) (lf 1810641) (lf 3473789)) (node (node (lf 1351717) (lf 115461874925636) (lf 1351717) (lf 1351717)) (node (lf 1486237360156401730) (lf 8707773027779420438578) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 139104664330421) (lf 8855148809891132719132)) (node (node (lf 7449468943) (lf 7231871352502177021966) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157712302146) (lf 127557442535506) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3547567) (lf 9371900844932887904296))) (node (node (node (lf 109961364504713) (lf 7748371176069194350600) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416524441) (lf 9224263832052555104278) (lf 12416524441) (lf 12416524441)) (lf 8191345281055680184474) (lf 3490133)) (node (node (lf 1261056277933662230) (lf 129752439291926) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 46734412161093) (lf 91270471270436) (lf 46734412161093) (lf 46734412161093)) (lf 16175145161) (lf 8855139796094808195088)) (node (node (lf 161631296618535) (lf 129755928952906) (lf 161631296618535) (lf 161631296618535)) (node (lf 990906280989769924) (lf 8560181070686570725444) (lf 990906280989769924) (lf 990906280989769924)) (lf 1702429936701104218) (lf 9298059818845317169180)) (node (node (lf 11879702701) (lf 8781532962685419290638) (lf 11879702701) (lf 11879702701)) (lf 134705007206611) (lf 3277083) (lf 7896161322331974303790))) (node (node (node (lf 783713206245908618) (lf 9002893888271801679880) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 855787295844221082) (lf 9003083047152732979222) (lf 855787295844221082) (lf 855787295844221082)) (lf 16980353237) (lf 3309923)) (node (node (lf 120407060603019) (lf 1261594) (lf 120407060603019) (lf 120407060603019)) (node (lf 1468216364308684866) (lf 97867675353126) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 138554573168844) (lf 8855337954478412857360)) (node (node (lf 128104447402149) (lf 130857722298476) (lf 128104447402149) (lf 128104447402149)) (node (lf 122609439695047) (lf 9224444001326417690692) (lf 122609439695047) (lf 122609439695047)) (lf 139105067245805) (lf 7379481342685233922078)) (node (node (lf 102816485367955) (lf 8560235084195285319694) (lf 102816485367955) (lf 102816485367955)) (lf 119311441748119) (lf 3260711) (lf 9298122893429356281928))) (node (node (node (lf 1269907) (lf 8781695088973470040072) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 8781451904489196240922) (lf 1564735) (lf 1564735)) (lf 17114587355) (lf 3539313)) (node (node (lf 10551960982613777399830) (lf 130853024677926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 119310502125705) (lf 134151559610406) (lf 119310502125705) (lf 119310502125705)) (lf 17114718415) (lf 7379517368183718068248)) (node (node (lf 19998818348) (lf 9002686725987477143566) (lf 19998818348) (lf 19998818348)) (node (lf 7583965257) (lf 9224444002425929318470) (lf 7583965257) (lf 7583965257)) (lf 140203706269886) (lf 7822239234749645635624)) (node (node (lf 16443154611) (lf 137448483930126) (lf 16443154611) (lf 16443154611)) (lf 5973385241) (lf 3359035) (lf 97865662087176)))) (node (node (node (node (lf 4630585349) (lf 8707538817509052563464) (lf 4630585349) (lf 4630585349)) (node (lf 855785096552431766) (lf 8781451902290172985366) (lf 855785096552431766) (lf 855785096552431766)) (lf 138003542139091) (lf 3342667)) (node (node (lf 47832447000599) (lf 134149948997646) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 9224317877447106904090) (lf 1564861) (lf 1564861)) (lf 1958121) (lf 3383707)) (node (node (lf 1315079681447624741) (lf 1605700) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113263389532298) (lf 9224281861844227407922) (lf 113263389532298) (lf 113263389532298)) (lf 138554908508340) (lf 7895963154052764991516)) (node (node (lf 105015105872015) (lf 7231925395697705566222) (lf 105015105872015) (lf 105015105872015)) (node (lf 117661972979858) (lf 9224444009022999085138) (lf 117661972979858) (lf 117661972979858)) (lf 3244303) (lf 9298239969427482083368))) (node (node (node (lf 10403045515) (lf 7748380183268449107976) (lf 10403045515) (lf 10403045515)) (node (lf 8254890043) (lf 8781559988681230073878) (lf 8254890043) (lf 8254890043)) (lf 9224371956382669815962) (lf 3473751)) (node (node (lf 12416393367) (lf 137449020801046) (lf 12416393367) (lf 12416393367)) (node (lf 11953868503918762827842) (lf 8781532974780047196196) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 136905372803273) (lf 7600815242275805528080)) (node (node (lf 100067236446375) (lf 137452510462026) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535523139655) (lf 7748542345840383574084) (lf 44535523139655) (lf 44535523139655)) (lf 140204713140443) (lf 8855401011470265925660)) (node (node (lf 11879686313) (lf 7748524301755060109326) (lf 11879686313) (lf 11879686313)) (lf 16443416787) (lf 3359007) (lf 9298239972726016966702))) (node (node (node (lf 927837191354310794) (lf 108860778528776) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1126004372998078618) (lf 7748371185964799000602) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980353181) (lf 3178861)) (node (node (lf 120409073868947) (lf 107763145932836) (lf 120409073868947) (lf 120409073868947)) (node (lf 14430101703) (lf 8781532975879558823974) (lf 14430101703) (lf 14430101703)) (lf 1957999) (lf 9298113855443775946768)) (node (node (lf 101716168319113) (lf 134156391448686) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532717199) (lf 8707773038774536716358) (lf 131405532717199) (lf 131405532717199)) (lf 1139548161054703804) (lf 7600959365160463040542)) (node (node (lf 102266662445202) (lf 115458251046926) (lf 102266662445202) (lf 102266662445202)) (lf 118211661586583) (lf 3162411) (lf 9298239990318203011150))) (node (node (node (lf 12013723795) (lf 8781713103371979554824) (lf 12013723795) (lf 12013723795)) (node (lf 4228243487) (lf 7453367395972985421850) (lf 4228243487) (lf 4228243487)) (lf 14967038111) (lf 3252619)) (node (node (lf 105014032031887) (lf 107764085456946) (lf 105014032031887) (lf 105014032031887)) (node (lf 119310502109321) (lf 8560172053591711318066) (lf 119310502109321) (lf 119310502109321)) (lf 13577312605488510795824) (lf 7822320290746845429784)) (node (node (lf 7315234853) (lf 6567734522651896659982) (lf 7315234853) (lf 7315234853)) (node (lf 14027448521) (lf 9224317903835385970762) (lf 14027448521) (lf 14027448521)) (lf 3219847) (lf 7600959370658021179432)) (node (node (lf 16443154597) (lf 7748326147769501958166) (lf 16443154597) (lf 16443154597)) (lf 16711885015) (lf 3547567) (lf 115457848393736)))) (node (node (node (node (lf 22541666230281) (lf 9224047651573859532808) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825541145) (lf 8781532967083465801750) (lf 3825541145) (lf 3825541145)) (lf 122610245066907) (lf 3227987)) (node (node (lf 118208171548823) (lf 90170020102166) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548465) (lf 130852219371546) (lf 1548465) (lf 1548465)) (lf 1958055) (lf 5756068777307456864272)) (node (node (lf 99517413531813) (lf 127556637229126) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710789) (lf 9002956961756329164850) (lf 59928551710789) (lf 59928551710789)) (lf 136905641238745) (lf 7822203199355556839452)) (node (node (lf 1071961176731410574) (lf 8560090969007209201678) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135158341) (lf 134156391448686) (lf 64327135158341) (lf 64327135158341)) (lf 3490065) (lf 7896161321232462676012))) (node (node (node (lf 1171471) (lf 7748434226463977652232) (lf 1171471) (lf 1171471)) (node (lf 8254873627) (lf 8560235088593331830806) (lf 8254873627) (lf 8254873627)) (lf 8389369941) (lf 3408225)) (node (node (lf 1269787) (lf 107762474844186) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 8781559996377811468324) (lf 117111747322053) (lf 117111747322053)) (lf 1941613) (lf 7600833256674315042832)) (node (node (lf 22542605918217) (lf 134154512400466) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 9224281871739832057924) (lf 43435743043599) (lf 43435743043599)) (lf 139654890217658) (lf 9372080982320913285148)) (node (node (lf 16174686377) (lf 9002902898769591320590) (lf 16174686377) (lf 16174686377)) (lf 16443416773) (lf 3178789) (lf 9298239977124063477814))) (node (node (node (lf 1225023082331250696) (lf 8781559980984648679432) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 12685107381) (lf 7748380193164053757978) (lf 12685107381) (lf 12685107381)) (lf 6376054863) (lf 3285391)) (node (node (lf 8043618172539944263818) (lf 127554355527716) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 40136939708425) (lf 108862791794726) (lf 40136939708425) (lf 40136939708425)) (lf 69826438094895) (lf 6715317487938654404632)) (node (node (lf 6789194545579406164104) (lf 2048122) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092566125265038) (lf 9224281872839343685702) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2089087) (lf 8855392005370522796062)) (node (node (lf 64324987412517) (lf 127552879132686) (lf 64324987412517) (lf 64324987412517)) (lf 972895731106496662) (lf 3309867) (lf 9298239993616737894484))) (node (node (node (lf 14161436819) (lf 82472901722126) (lf 14161436819) (lf 14161436819)) (node (lf 12819325103) (lf 107762474844186) (lf 12819325103) (lf 12819325103)) (lf 778333) (lf 3187075)) (node (node (lf 122606218043535) (lf 127555295051826) (lf 122606218043535) (lf 122606218043535)) (node (lf 7969930299079227113608) (lf 7453376416366379712562) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192107217) (lf 7822347312344609701912)) (node (node (lf 129754184655012) (lf 8559982882616152113166) (lf 129754184655012) (lf 129754184655012)) (node (lf 16174948557) (lf 8781713139655863271498) (lf 16174948557) (lf 16174948557)) (lf 3285391) (lf 7822347321140702724136)) (node (node (lf 30239992635415) (lf 84672461881366) (lf 30239992635415) (lf 30239992635415)) (lf 14564368537) (lf 3293509) (lf 134149546344456)))) (node (node (node (node (lf 9740205152083120300036) (lf 8781343808202534502408) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16711622839) (lf 7748524306153106620438) (lf 16711622839) (lf 16711622839)) (lf 120410684874907) (lf 3375445)) (node (node (lf 963870386017198226) (lf 108861718052886) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 581699) (lf 7231871364596804927524) (lf 581699) (lf 581699)) (lf 62129453998121) (lf 7895891089861657165840)) (node (node (lf 12081004709) (lf 1622086) (lf 12081004709) (lf 12081004709)) (node (lf 130305886871749) (lf 9224434984231558283314) (lf 130305886871749) (lf 130305886871749)) (lf 1121530463204868280) (lf 7600959364060951412764)) (node (node (lf 7583703087) (lf 9224173755661961019406) (lf 7583703087) (lf 7583703087)) (lf 119311307530437) (lf 3424537) (lf 8855337970971087274030))) (node (node (node (lf 43433863667727) (lf 9224173752363426136072) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015911276699) (lf 9224317875248083648534) (lf 105015911276699) (lf 105015911276699)) (lf 14832853197) (lf 3162467)) (node (node (lf 87421711769739) (lf 127553684439066) (lf 87421711769739) (lf 87421711769739)) (node (lf 14228717765) (lf 130852890460196) (lf 14228717765) (lf 14228717765)) (lf 1639371844329504812) (lf 9297978747454954586128)) (node (node (lf 89464347826477860678582280) (lf 130857453863016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644900102929432590) (lf 8781695121958818873412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727732084845) (lf 7822176178857304195102)) (node (node (lf 168228903354419) (lf 8560199055398266290190) (lf 168228903354419) (lf 168228903354419)) (lf 47834326425623) (lf 3326245) (lf 9371873840927309676616))) (node (node (node (lf 114358941237384) (lf 8707809033486695284744) (lf 114358941237384) (lf 114358941237384)) (node (lf 12685058205) (lf 7305712378589747757082) (lf 12685058205) (lf 12685058205)) (lf 6375989279) (lf 3441009)) (node (node (lf 14832345243) (lf 108862791794726) (lf 14832345243) (lf 14832345243)) (node (lf 114912455614661) (lf 8781596026274342125606) (lf 114912455614661) (lf 114912455614661)) (lf 1648386740299874350) (lf 7600770210677578252312)) (node (node (lf 8560118009301034123400) (lf 7748308128972945932302) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7583965263) (lf 8781695123058330501190) (lf 7583965263) (lf 7583965263)) (lf 140204578824415) (lf 7379481348182792060968)) (node (node (lf 12416622771) (lf 9224434964440348983310) (lf 12416622771) (lf 12416622771)) (lf 5973401685) (lf 3277107) (lf 78074452492296))) (node (node (node (lf 14295670941) (lf 97866064740366) (lf 14295670941) (lf 14295670941)) (node (lf 12819292319) (lf 8560181047596826542106) (lf 12819292319) (lf 12819292319)) (lf 1827037) (lf 3375485)) (node (node (lf 999886538786652302) (lf 1458226) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560262142083443753096) (lf 108863597101106) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1085498367650955440) (lf 8855401009271242670104)) (node (node (lf 3288719399) (lf 9224065669270903930894) (lf 3288719399) (lf 3288719399)) (node (lf 16174948497) (lf 9224444004624952574026) (lf 16174948497) (lf 16174948497)) (lf 3350935) (lf 9371873823335123632168)) (node (node (lf 101717107859607) (lf 90170020102166) (lf 101717107859607) (lf 101717107859607)) (lf 1794139) (lf 3227975) (lf 7231763262812585050120))))) (node (node (node (node (node (lf 1204363) (lf 9002650693891923230728) (lf 1204363) (lf 1204363)) (node (lf 855785096552530086) (lf 7453286328980669349910) (lf 855785096552530086) (lf 855785096552530086)) (lf 67626072629275) (lf 3195211)) (node (node (lf 116560313417880) (lf 127552879132686) (lf 116560313417880) (lf 116560313417880)) (node (lf 9371806279240076607646) (lf 8707809043382299934746) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1777873) (lf 3506557)) (node (node (lf 24741763391493) (lf 127556503011396) (lf 24741763391493) (lf 24741763391493)) (node (lf 1486237360290619458) (lf 8781560004074392862770) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 138555110105300) (lf 7379454319987958022172)) (node (node (lf 61026049777679) (lf 8781397854696597929998) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157846519874) (lf 129756465823826) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3178761) (lf 8855401018067335692328))) (node (node (node (lf 109962438246537) (lf 8560027915313891016712) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622825) (lf 7748542320551616135190) (lf 16711622825) (lf 16711622825)) (lf 9224371956933029675162) (lf 3539285)) (node (node (lf 10330573028832560988168) (lf 130851950936086) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 42336097181701) (lf 97867541135396) (lf 42336097181701) (lf 42336097181701)) (lf 16712016073) (lf 9297861653864642740240)) (node (node (lf 161631833489447) (lf 130855440597066) (lf 161631833489447) (lf 161631833489447)) (node (lf 1062970472298815690) (lf 8781541999571487998020) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1702429936701104186) (lf 7822347314543632957468)) (node (node (lf 11879702697) (lf 107761669537806) (lf 11879702697) (lf 11879702697)) (lf 14832804051) (lf 3293467) (lf 8855392014166615818286))) (node (node (node (lf 927828394321764490) (lf 8707754990291166740488) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1126004373065261234) (lf 130851950936086) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 14832803997) (lf 3342691)) (node (node (lf 120409073885339) (lf 137449289236506) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468220762355195970) (lf 7305793449980110340134) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 138554573168812) (lf 9298059812248247402512)) (node (node (lf 97318121824393) (lf 134156257230956) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813078204559) (lf 137452107808836) (lf 113813078204559) (lf 113813078204559)) (lf 139105067245757) (lf 7379517371482252951582)) (node (node (lf 837769598330101906) (lf 8707809036785230168078) (lf 837769598330101906) (lf 837769598330101906)) (lf 119311441649815) (lf 3309863) (lf 9298239987019668127816))) (node (node (node (lf 1466515) (lf 9003056017858387312648) (lf 1466515) (lf 1466515)) (node (lf 4228309039) (lf 97866870046746) (lf 4228309039) (lf 4228309039)) (lf 14967070879) (lf 3178869)) (node (node (lf 10551960982613777367054) (lf 134151559610406) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 137450094542886) (lf 128107132035269) (lf 128107132035269)) (lf 1144046262788145326) (lf 7600878297068635340824)) (node (node (lf 19998916652) (lf 82472901722126) (lf 19998916652) (lf 19998916652)) (node (lf 5436416017) (lf 8707809069770579001418) (lf 5436416017) (lf 5436416017)) (lf 3162371) (lf 8855256902879259574312)) (node (node (lf 12416622757) (lf 6567734527049943171094) (lf 12416622757) (lf 12416622757)) (lf 5973286937) (lf 3350935) (lf 107761266884616)))) (node (node (node (node (lf 4630814725) (lf 8781325793804024987656) (lf 4630814725) (lf 4630814725)) (node (lf 855784546461073558) (lf 97866601611286) (lf 855784546461073558) (lf 855784546461073558)) (lf 121510733439131) (lf 3359055)) (node (node (lf 47832447049751) (lf 1163278) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564857) (lf 127553684439066) (lf 1564857) (lf 1564857)) (lf 1908935) (lf 3408255)) (node (node (lf 1315075283132653572) (lf 137452107808836) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 119860459298954) (lf 8560235103986494619698) (lf 119860459298954) (lf 119860459298954)) (lf 1135043461982617780) (lf 9297915703657241051164)) (node (node (lf 131404458745999) (lf 7305712371992677990414) (lf 131404458745999) (lf 131404458745999)) (node (lf 119860996235410) (lf 129757942218856) (lf 119860996235410) (lf 119860996235410)) (lf 3293455) (lf 9372026945722454507560))) (node (node (node (lf 13624270987) (lf 7231925392399170682888) (lf 13624270987) (lf 13624270987)) (node (lf 3959840795) (lf 9002920917566147346454) (lf 3959840795) (lf 3959840795)) (lf 6241869909) (lf 3391835)) (node (node (lf 12416393353) (lf 90170288537626) (lf 12416393353) (lf 12416393353)) (node (lf 11953832472922519257092) (lf 107763145932836) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 132506789159081) (lf 7895963147455695224848)) (node (node (lf 1384489) (lf 127557442535506) (lf 1384489) (lf 1384489)) (node (lf 61028331806795) (lf 8560199085085080240196) (lf 61028331806795) (lf 61028331806795)) (lf 139105067032763) (lf 9298122869240100470812)) (node (node (lf 11879686289) (lf 8560181040999756775438) (lf 11879686289) (lf 11879686289)) (lf 14564368581) (lf 3473695) (lf 9298086854736732602422))) (node (node (node (lf 1187857) (lf 9224263824355973709832) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 90170288537626) (lf 8389107771) (lf 8389107771)) (lf 1826911) (lf 3244397)) (node (node (lf 120409073868939) (lf 108862657576996) (lf 120409073868939) (lf 120409073868939)) (node (lf 117661570236615) (lf 9002893904764476096550) (lf 117661570236615) (lf 117661570236615)) (lf 69826572574799) (lf 9298122862643030704144)) (node (node (lf 128105521160357) (lf 1949806) (lf 128105521160357) (lf 128105521160357)) (node (lf 122609439662223) (lf 8781560015069509140550) (lf 122609439662223) (lf 122609439662223)) (lf 1139548161054572732) (lf 7822320294045380313118)) (node (node (lf 102266796662930) (lf 9224317870850037137422) (lf 102266796662930) (lf 102266796662930)) (lf 122609976533143) (lf 3195179) (lf 8855401042256591503444))) (node (node (node (lf 14161207443) (lf 130851011411976) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 7748515301152875118618) (lf 8523341871) (lf 8523341871)) (lf 17114587343) (lf 3375481)) (node (node (lf 122606218076303) (lf 108863597101106) (lf 122606218076303) (lf 122606218076303)) (node (lf 128106595131529) (lf 8781532982476628590642) (lf 128106595131529) (lf 128106595131529)) (lf 13577312605488242360368) (lf 7896107267041817853976)) (node (node (lf 130304007577765) (lf 7231817309306648477710) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948559) (lf 8781695125257353756746) (lf 16174948559) (lf 16174948559)) (lf 3227907) (lf 7896107275837910876200)) (node (node (lf 1499191) (lf 8559982887014198624278) (lf 1499191) (lf 1499191)) (lf 14564384921) (lf 3178821) (lf 127552476479496)))) (node (node (node (node (lf 40133852274697) (lf 6567734519353361776648) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639157) (lf 107762206408726) (lf 12416639157) (lf 12416639157)) (lf 138003676356811) (lf 3277139)) (node (node (lf 118209782210711) (lf 91269531746326) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515697) (lf 9224443978236673507354) (lf 1515697) (lf 1515697)) (lf 1630375) (lf 7379382255796850196496)) (node (node (lf 98967590600869) (lf 129755660517446) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912724082885) (lf 115460666966066) (lf 114912724082885) (lf 114912724082885)) (lf 136905574121656) (lf 9297942725255005323292)) (node (node (lf 1071961176664227982) (lf 8707664921597154050062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262711230546) (lf 137454926381166) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3522833) (lf 8043618181331607306286))) (node (node (node (lf 25840603766799) (lf 8560090965708674318344) (lf 25840603766799) (lf 25840603766799)) (node (lf 94905178124558541550665754) (lf 8707809041183276679190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6241820701) (lf 3440993)) (node (node (lf 50031738740763) (lf 108861986488346) (lf 50031738740763) (lf 50031738740763)) (node (lf 116561924391109) (lf 111061680865316) (lf 116561924391109) (lf 116561924391109)) (lf 62129722466349) (lf 8043555114444149587984)) (node (node (lf 57727112241189) (lf 1720402) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556239) (lf 8781596042767016542276) (lf 61028197556239) (lf 61028197556239)) (lf 138555311210682) (lf 6420223629252828135454)) (node (node (lf 16174686353) (lf 108861181181966) (lf 16174686353) (lf 16174686353)) (lf 9003002018649834406084) (lf 3195173) (lf 7822347338732888768584))) (node (node (node (lf 97316511015049) (lf 9002920909869565952008) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107373) (lf 8781397861293667696666) (lf 12685107373) (lf 12685107373)) (lf 8523604055) (lf 3342703)) (node (node (lf 8043618171440365453450) (lf 1343524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 9224263840848648126502) (lf 57729259986953) (lf 57729259986953)) (lf 1648386740367253582) (lf 7822122132363240767512)) (node (node (lf 8560118009301034123428) (lf 6567716508253387145230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712209) (lf 8707809067571555745862) (lf 1712209) (lf 1712209)) (lf 1720444884831944766) (lf 9298122870339612098590)) (node (node (lf 64325255864357) (lf 9224416950041839468558) (lf 64325255864357) (lf 64325255864357)) (lf 999917878962077846) (lf 3326251) (lf 9298239994716249522262))) (node (node (node (lf 12147990675) (lf 84671925010446) (lf 12147990675) (lf 12147990675)) (node (lf 12819325087) (lf 9224254827052323602458) (lf 12819325087) (lf 12819325087)) (lf 778329) (lf 3219847)) (node (node (lf 122608365592727) (lf 129754318340146) (lf 122608365592727) (lf 122608365592727)) (node (lf 8560226109437932765320) (lf 7748524321546269409330) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192107185) (lf 8855364980474223640600)) (node (node (lf 129754989985965) (lf 8781343811501069385742) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027432081) (lf 9224434997425697816650) (lf 14027432081) (lf 14027432081)) (lf 3293443) (lf 7896134297435675148328)) (node (node (lf 93694038668630720082395158) (lf 9224065673668950442006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16711885001) (lf 3342661) (lf 1114120)))) (node (node (node (node (lf 9740205152083657170948) (lf 84671522357256) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416622761) (lf 8707754997987748134934) (lf 12416622761) (lf 12416622761)) (lf 138003407855771) (lf 3391829)) (node (node (lf 963870386419859607) (lf 111060741341206) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 614467) (lf 7305658340891777351716) (lf 614467) (lf 614467)) (lf 1621357445551554600) (lf 9297843639466133225488)) (node (node (lf 1368103) (lf 137452242026566) (lf 1368103) (lf 1368103)) (node (lf 130306960629963) (lf 130853829984306) (lf 130306960629963) (lf 130306960629963)) (lf 2056315) (lf 7822320292945868685340)) (node (node (lf 3288670225) (lf 7305793436785970806798) (lf 3288670225) (lf 3288670225)) (lf 134704738771155) (lf 3490073) (lf 9298059828740921819182))) (node (node (node (lf 1216014783430656015) (lf 7453367386077380771848) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 138001528610995) (lf 8781695096670051434518) (lf 138001528610995) (lf 138001528610995)) (lf 16980353243) (lf 3195235)) (node (node (lf 102815008792731) (lf 129752707727386) (lf 102815008792731) (lf 102815008792731)) (node (lf 14228750533) (lf 7231925408891845099558) (lf 14228750533) (lf 14228750533)) (lf 1639378441399271468) (lf 7600959357463881646096)) (node (node (lf 97318121824421) (lf 134155988795496) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858300615) (lf 9224416979728653418564) (lf 114912858300615) (lf 114912858300615)) (lf 14020088513050675347548) (lf 7895963155152276619294)) (node (node (lf 168229171789875) (lf 8707773007988211138574) (lf 168229171789875) (lf 168229171789875)) (lf 12617996333166656897046) (lf 3162407) (lf 7896161336625625464904))) (node (node (node (lf 114361021636750) (lf 8781596009781667708936) (lf 114361021636750) (lf 114361021636750)) (node (lf 16980091061) (lf 7748434236359582302234) (lf 16980091061) (lf 16980091061)) (lf 8523603999) (lf 3457393)) (node (node (lf 120958896808090) (lf 111061815083046) (lf 120958896808090) (lf 120958896808090)) (node (lf 119310502125765) (lf 9002956955159259398182) (lf 119310502125765) (lf 119310502125765)) (lf 17114734831) (lf 9297870665461944008728)) (node (node (lf 8560118009301034107016) (lf 8559964868217642598414) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5436465169) (lf 129755660517446) (lf 5436465169) (lf 5436465169)) (lf 140204578824383) (lf 7822203205952626606120)) (node (node (lf 12685058227) (lf 130851414065166) (lf 12685058227) (lf 12685058227)) (lf 5973401673) (lf 3309875) (lf 82472499068936))) (node (node (node (lf 98966516727954) (lf 107761669537806) (lf 98966516727954) (lf 98966516727954)) (node (lf 17114325175) (lf 8781541976481743814682) (lf 17114325175) (lf 17114325175)) (lf 1827033) (lf 3391869)) (node (node (lf 999903581552459926) (lf 137450899849266) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 9224263847445717893170) (lf 1663051) (lf 1663051)) (lf 2007157) (lf 9298239960631389061144)) (node (node (lf 4228243495) (lf 7231862345302922264590) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 134153975529546) (lf 1728595) (lf 1728595)) (lf 3449251) (lf 7896161319033439420456)) (node (node (lf 105015642841255) (lf 6567788570245471715350) (lf 105015642841255) (lf 105015642841255)) (lf 67626341195859) (lf 3293511) (lf 7305550239107557474312))))) (node (node (node (node (node (lf 1196170) (lf 9224011622776840503304) (lf 1196170) (lf 1196170)) (node (lf 855785096552530070) (lf 7748434234160559046678) (lf 855785096552530070) (lf 855785096552530070)) (lf 104576584825608357357895706) (lf 3244363)) (node (node (lf 1237015) (lf 129751902421006) (lf 1237015) (lf 1237015)) (node (lf 466993) (lf 8781596019677272358938) (lf 466993) (lf 466993)) (lf 122060556402896) (lf 3539325)) (node (node (lf 29139809902597) (lf 130855037943876) (lf 29139809902597) (lf 29139809902597)) (node (lf 120410416455883) (lf 9002920932959310135346) (lf 120410416455883) (lf 120410416455883)) (lf 138555110105268) (lf 7600815248872875294748)) (node (node (lf 97318524477583) (lf 91268994875406) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410953375891) (lf 9224435001823744327762) (lf 120410953375891) (lf 120410953375891)) (lf 3293449) (lf 9298122875837170237480))) (node (node (node (lf 109962438312073) (lf 90169080578056) (lf 109962438312073) (lf 109962438312073)) (node (lf 16711622809) (lf 8560199059796312801302) (lf 16711622809) (lf 16711622809)) (lf 9224371956933029609626) (lf 3359063)) (node (node (lf 1261056277933662216) (lf 134150485868566) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 46734143692805) (lf 7305793448880598712356) (lf 46734143692805) (lf 46734143692805)) (lf 16712016041) (lf 7379409277394614468624)) (node (node (lf 161631833538599) (lf 134153975529546) (lf 161631833538599) (lf 161631833538599)) (node (lf 1062970472298815684) (lf 108864805060676) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1702428837122097210) (lf 8855364982673246896156)) (node (node (lf 11879702673) (lf 9224254820455253835790) (lf 11879702673) (lf 11879702673)) (lf 134704470319301) (lf 3326235) (lf 9298113871936450363438))) (node (node (node (lf 927837190414786698) (lf 8781541966586139164680) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1126004373065261210) (lf 137449020801046) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980353229) (lf 3178857)) (node (node (lf 102815008776331) (lf 91270471270436) (lf 102815008776331) (lf 102815008776331)) (node (lf 1468220762757849154) (lf 7453367402570055188518) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 131957301805228) (lf 9298086833846011674640)) (node (node (lf 101716168335497) (lf 1933420) (lf 101716168335497) (lf 101716168335497)) (node (lf 131406606491851) (lf 7748542346939895201862) (lf 131406606491851) (lf 131406606491851)) (lf 139105067180253) (lf 7600878300367170224158)) (node (node (lf 102266796671155) (lf 8781596013080202592270) (lf 102266796671155) (lf 102266796671155)) (lf 122609976631495) (lf 3326247) (lf 9372026963314640552008))) (node (node (node (lf 1728659) (lf 127552476479496) (lf 1728659) (lf 1728659)) (node (lf 4228309023) (lf 9224173762259030786074) (lf 4228309023) (lf 4228309023)) (lf 14967038159) (lf 3277173)) (node (node (lf 87421577519247) (lf 1359910) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912455598217) (lf 7305793456577180106802) (lf 114912455598217) (lf 114912455598217)) (lf 1974385) (lf 9297978751853001097240)) (node (node (lf 19998916654) (lf 9224047654872394416142) (lf 19998916654) (lf 19998916654)) (node (lf 7583965201) (lf 8781596046065551425610) (lf 7583965201) (lf 7583965201)) (lf 3187075) (lf 9297978760649094119464)) (node (node (lf 12685058213) (lf 7231817313704694988822) (lf 12685058213) (lf 12685058213)) (lf 14564384981) (lf 3375425) (lf 108860778528776)))) (node (node (node (node (lf 1122313) (lf 9002686722688942260232) (lf 1122313) (lf 1122313)) (node (lf 3825655849) (lf 9224173760060007530518) (lf 3825655849) (lf 3825655849)) (lf 122610245066955) (lf 3457359)) (node (node (lf 1252047979033067543) (lf 137448483930126) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1564849) (lf 129752707727386) (lf 1564849) (lf 1564849)) (lf 1908903) (lf 3506559)) (node (node (lf 1315079681179164676) (lf 111063962566726) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 119860593516682) (lf 8707809056576439468082) (lf 119860593516682) (lf 119860593516682)) (lf 2039929) (lf 9371702679952213475356)) (node (node (lf 1071961176731410598) (lf 7453286324582622838798) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 119861130453138) (lf 134155988795496) (lf 119861130453138) (lf 119861130453138)) (lf 3440913) (lf 9372080988917983051816))) (node (node (node (lf 13624369291) (lf 7305712368694143107080) (lf 13624369291) (lf 13624369291)) (node (lf 8254873651) (lf 111060741341206) (lf 8254873651) (lf 8254873651)) (lf 6241869901) (lf 3318163)) (node (node (lf 14563877001) (lf 91269800181786) (lf 14563877001) (lf 14563877001)) (node (lf 11953868501719538221060) (lf 9224254832549881741348) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 136904835670185) (lf 8855193839290336739344)) (node (node (lf 26940786663461) (lf 129756465823826) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232104534087) (lf 8781560013969997512772) (lf 52232104534087) (lf 52232104534087)) (lf 140204578660539) (lf 9298239962830412316700)) (node (node (lf 16174686381) (lf 8707754993589701623822) (lf 16174686381) (lf 16174686381)) (lf 16443449557) (lf 3490079) (lf 8855392018564662329398))) (node (node (node (lf 1225023082331250702) (lf 7748542312855034740744) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 8389107757) (lf 6567788572444494970906) (lf 8389107757) (lf 8389107757)) (lf 6376087639) (lf 3211631)) (node (node (lf 6862900449933387776138) (lf 111061680865316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646665) (lf 107763280150566) (lf 1646665) (lf 1646665)) (lf 69826572574767) (lf 9298239956233342550032)) (node (node (lf 128104447385737) (lf 137454926381166) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 9002920943954426413126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1139548160517701820) (lf 8855337962174994251806)) (node (node (lf 1482805) (lf 8781695092272004923406) (lf 1482805) (lf 1482805)) (lf 999917878962176198) (lf 3244331) (lf 9298122900026426048596))) (node (node (node (lf 12013756563) (lf 9224470989938833129480) (lf 12013756563) (lf 12013756563)) (node (lf 8523341855) (lf 8560172040397571784730) (lf 8523341855) (lf 8523341855)) (lf 14966972575) (lf 3424633)) (node (node (lf 122608365592731) (lf 111062620389426) (lf 122608365592731) (lf 122608365592731)) (node (lf 128107132035209) (lf 107764085456946) (lf 128107132035209) (lf 128107132035209)) (lf 13577312604388730732592) (lf 8855337958876459368472)) (node (node (lf 130304812884133) (lf 7305604285601620901902) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 127556905664586) (lf 14027448465) (lf 14027448465)) (lf 3252619) (lf 8855337967672552390696)) (node (node (lf 31339772796967) (lf 8781343815899115896854) (lf 31339772796967) (lf 31339772796967)) (lf 14564368585) (lf 3195205) (lf 129751499767816)))) (node (node (node (node (lf 40134926016521) (lf 7305604282303086018568) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639145) (lf 9224254824853300346902) (lf 12416639145) (lf 12416639145)) (lf 138003676356763) (lf 3293523)) (node (node (lf 819742003801809042) (lf 97866601611286) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 104466222612656) (lf 134150754304026) (lf 104466222612656) (lf 104466222612656)) (lf 130857454583974) (lf 7600743184681767469072)) (node (node (lf 11544101029) (lf 130855172161606) (lf 11544101029) (lf 11544101029)) (node (lf 130306155323595) (lf 9224317890641246437426) (lf 130306155323595) (lf 130306155323595)) (lf 136905573990584) (lf 8855256896282189807644)) (node (node (lf 1450033) (lf 8781451897892126474254) (lf 1450033) (lf 1450033)) (lf 12544308438262509879364) (lf 3277079) (lf 7600959373956556062766))) (node (node (node (lf 43432789811215) (lf 8707664918298619166728) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001394393267) (lf 8781596017478249103382) (lf 138001394393267) (lf 138001394393267)) (lf 8389369885) (lf 3473761)) (node (node (lf 1270064576834273307) (lf 111061009776666) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 116561924391109) (lf 8781596025174830497828) (lf 116561924391109) (lf 116561924391109)) (lf 1639378441600868428) (lf 7379481334988652527632)) (node (node (lf 57727112241161) (lf 137453047332946) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197523471) (lf 115461874925636) (lf 61028197523471) (lf 61028197523471)) (lf 139654822838458) (lf 7379454321087469649950)) (node (node (lf 1466419) (lf 9224263827654508593166) (lf 1466419) (lf 1466419)) (lf 1761367) (lf 3227941) (lf 8855365006862502707272))) (node (node (node (lf 114908697059465) (lf 111059801817096) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091067) (lf 91269800181786) (lf 16980091067) (lf 16980091067)) (lf 6376054815) (lf 3375473)) (node (node (lf 8043618172539877081226) (lf 97867675353126) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 57729259970569) (lf 7748542329347709157414) (lf 57729259970569) (lf 57729259970569)) (lf 1648386740367253550) (lf 8855139800492854706200)) (node (node (lf 8560081976655523119240) (lf 7231799294908138962958) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436465229) (lf 8781596043866528170054) (lf 5436465229) (lf 5436465229)) (lf 14093884496544365527102) (lf 9298239963929923944478)) (node (node (lf 64325524299813) (lf 8781713106670514438158) (lf 64325524299813) (lf 64325524299813)) (lf 999917328870719638) (lf 3195187) (lf 9372081014206750490710))) (node (node (node (lf 12147990681) (lf 90169483231246) (lf 12147990681) (lf 12147990681)) (node (lf 17114325179) (lf 7453376403172240179226) (lf 17114325179) (lf 17114325179)) (lf 761945) (lf 3244411)) (node (node (lf 122608365592719) (lf 130853829984306) (lf 122608365592719) (lf 122608365592719)) (node (lf 8560262138234951729288) (lf 8707755013380910923826) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057856689) (lf 7896161310237346398232)) (node (node (lf 129754989961380) (lf 9002704740385986658318) (lf 129754989961380) (lf 129754989961380)) (node (lf 16174948553) (lf 9003083075740035301450) (lf 16174948553) (lf 16174948553)) (lf 3318163) (lf 8855364989270316662824)) (node (node (lf 101717107957927) (lf 7231862349700968775702) (lf 101717107957927) (lf 101717107957927)) (lf 16711884953) (lf 3162439) (lf 137448081276936)))) (node (node (node (node (lf 110512261243017) (lf 7231862342004387381256) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622745) (lf 8781541974282720559126) (lf 12416622745) (lf 12416622745)) (lf 138003407790235) (lf 3424597)) (node (node (lf 963870386419851410) (lf 115458787917846) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 680003) (lf 7453232293481722200100) (lf 680003) (lf 680003)) (lf 1621361843598065704) (lf 7379400270195359711248)) (node (node (lf 30239724216359) (lf 115462277578826) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323589) (lf 9224443991430813040690) (lf 130306155323589) (lf 130306155323589)) (lf 68727731871803) (lf 7896107269240841109532)) (node (node (lf 7583703081) (lf 7453367389375915655182) (lf 7583703081) (lf 7583703081)) (lf 14564368595) (lf 3522841) (lf 9371846805035894243374))) (node (node (node (lf 1216014783430770703) (lf 8560172030501967134728) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001528610971) (lf 127553416003606) (lf 138001528610971) (lf 138001528610971)) (lf 14832853149) (lf 3228003)) (node (node (lf 102814874558611) (lf 130852219371546) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 7305712385186817523750) (lf 1630279) (lf 1630279)) (lf 139104396091597) (lf 7822320286348798918672)) (node (node (lf 101716168335525) (lf 1900648) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967755) (lf 129755526299716) (lf 131405666967755) (lf 131405666967755)) (lf 14020088513050138345532) (lf 8855193846986918133790)) (node (node (lf 168229171806259) (lf 8781559984283183562766) (lf 168229171806259) (lf 168229171806259)) (lf 12617996333166656798742) (lf 3211559) (lf 9298113886230101524552))) (node (node (node (lf 114361021636744) (lf 115457848393736) (lf 114361021636744) (lf 114361021636744)) (node (lf 12684992669) (lf 8560090975604278968346) (lf 12684992669) (lf 12684992669)) (lf 14967070935) (lf 3482023)) (node (node (lf 1302559) (lf 115459861659686) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 115459861659686) (lf 110514274869385) (lf 110514274869385)) (lf 16175194319) (lf 8855193843688383250456)) (node (node (lf 3959808045) (lf 8707538820807587446798) (lf 3959808045) (lf 3959808045)) (node (lf 5436448841) (lf 9224434995226674561094) (lf 5436448841) (lf 5436448841)) (lf 140204578693311) (lf 9297942731852075089960)) (node (node (lf 12148170917) (lf 134149948997646) (lf 12148170917) (lf 12148170917)) (lf 8120901719) (lf 3326259) (lf 84671522357256))) (node (node (node (lf 116558702772370) (lf 108861181181966) (lf 116558702772370) (lf 116558702772370)) (node (lf 12819226783) (lf 108861986488346) (lf 12819226783) (lf 12819226783)) (lf 1827025) (lf 3416479)) (node (node (lf 999903581552459918) (lf 108864805060676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 50033081294923) (lf 7748542335944778924082) (lf 50033081294923) (lf 50033081294923)) (lf 68727329169461) (lf 6715326497336932417564)) (node (node (lf 3154436111) (lf 8781388847497343172622) (lf 3154436111) (lf 3154436111)) (node (lf 50033618231379) (lf 137452510462026) (lf 50033618231379) (lf 50033618231379)) (lf 3482023) (lf 8855392010868080934952)) (node (node (lf 105015642841239) (lf 7231871356900223533078) (lf 105015642841239) (lf 105015642841239)) (lf 67626072694859) (lf 3342663) (lf 7453124191697502322696))))) (node (node (node (node (node (lf 2483101701) (lf 6567716504954852261896) (lf 2483101701) (lf 2483101701)) (node (lf 828762948696850582) (lf 8707664925995200561174) (lf 828762948696850582) (lf 828762948696850582)) (lf 121510733439179) (lf 3293515)) (node (node (lf 47830836387863) (lf 130851414065166) (lf 47830836387863) (lf 47830836387863)) (node (lf 1441185969646010416) (lf 115459056353306) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 2900034) (lf 3359103)) (node (node (lf 29140078338053) (lf 134153572876356) (lf 29140078338053) (lf 29140078338053)) (node (lf 119860593524939) (lf 111062620389426) (lf 119860593524939) (lf 119860593524939)) (lf 136355885252788) (lf 7822176177757792567324)) (node (node (lf 131403519221903) (lf 9224119712466432475150) (lf 131403519221903) (lf 131403519221903)) (node (lf 119861130461395) (lf 130855977467986) (lf 119861130461395) (lf 119861130461395)) (lf 3211535) (lf 9371909852132142661672))) (node (node (node (lf 900812294652559497) (lf 6567788562548890320904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1531963) (lf 8707773012386257649686) (lf 1531963) (lf 1531963)) (lf 9224362949183415074970) (lf 3424599)) (node (node (lf 10268893321) (lf 1228822) (lf 10268893321) (lf 10268893321)) (node (lf 46734412128261) (lf 7748515306650433257508) (lf 46734412128261) (lf 46734412128261)) (lf 15638012073) (lf 7379454313390888255504)) (node (node (lf 12282306727) (lf 1654858) (lf 12282306727) (lf 12282306727)) (node (lf 1695823) (lf 9224263857341322543172) (lf 1695823) (lf 1695823)) (lf 1702429936633724986) (lf 8855392004271011168284)) (node (node (lf 16174686383) (lf 7453376396575170412558) (lf 16174686383) (lf 16174686383)) (lf 14295916741) (lf 3490077) (lf 9298122879135705120814))) (node (node (node (lf 927837191354318991) (lf 9002902895471056437256) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1126003273486450842) (lf 7231862351899992031258) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 14832738461) (lf 3211625)) (node (node (lf 120409073901723) (lf 97867541135396) (lf 120409073901723) (lf 120409073901723)) (node (lf 118211393167559) (lf 7748515307749944885286) (lf 118211393167559) (lf 118211393167559)) (lf 138554371571884) (lf 8855391997673941401616)) (node (node (lf 97318121808009) (lf 137454792163436) (lf 97318121808009) (lf 97318121808009)) (node (lf 122609439694991) (lf 8560199086184591867974) (lf 122609439694991) (lf 122609439694991)) (lf 139105067180221) (lf 9297978755151535980574)) (node (node (lf 100067639189650) (lf 9002956941965119864846) (lf 100067639189650) (lf 100067639189650)) (lf 122609976631447) (lf 3522857) (lf 8855392031758801862734))) (node (node (node (lf 10403111059) (lf 9224416946743304585224) (lf 10403111059) (lf 10403111059)) (node (lf 8523341879) (lf 7305793443383040573466) (lf 8523341879) (lf 8523341879)) (lf 17114587351) (lf 3309941)) (node (node (lf 105014032031895) (lf 137450094542886) (lf 105014032031895) (lf 105014032031895)) (node (lf 128107668906181) (lf 7453367409167124955186) (lf 128107668906181) (lf 128107668906181)) (lf 62129856946281) (lf 7600959361861928157208)) (node (node (lf 1417261) (lf 6125012664882062114830) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 115462277578826) (lf 14027448525) (lf 14027448525)) (lf 3195139) (lf 9371765736944066543656)) (node (node (lf 16443220149) (lf 7305604289999667413014) (lf 16443220149) (lf 16443220149)) (lf 14564384969) (lf 3473729) (lf 111059801817096)))) (node (node (node (node (lf 40133315338245) (lf 82472499068936) (lf 40133315338245) (lf 40133315338245)) (node (lf 3825655833) (lf 7453367393773962166294) (lf 3825655833) (lf 3825655833)) (lf 138003676356819) (lf 3195219)) (node (node (lf 1252047979033116695) (lf 84672461881366) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1548473) (lf 9224434971037418749978) (lf 1548473) (lf 1548473)) (lf 1958087) (lf 3539327)) (node (node (lf 1315079681447600132) (lf 115462009143366) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1679437) (lf 8781596032871411892274) (lf 1679437) (lf 1679437)) (lf 1693419988130136120) (lf 7600842270470639566876)) (node (node (lf 1071953480082833550) (lf 7748434229762512535566) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 134156257230956) (lf 1744981) (lf 1744981)) (lf 3457297) (lf 7896044227642150830124))) (node (node (node (lf 111061010333835) (lf 7453286321284087955464) (lf 111061010333835) (lf 111061010333835)) (node (lf 67623924949019) (lf 9224281846451064619030) (lf 67623924949019) (lf 67623924949019)) (lf 6241820749) (lf 3375457)) (node (node (lf 972878684850667656) (lf 97866870046746) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953868503918561476612) (lf 108862657576996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1117024664621220008) (lf 9297915697060171284496)) (node (node (lf 31338833174565) (lf 130855977467986) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 111063828348996) (lf 61028197556295) (lf 61028197556295)) (lf 139654890217690) (lf 9372026939125384740892)) (node (node (lf 11879653521) (lf 8781541969884674048014) (lf 11879653521) (lf 11879653521)) (lf 14832804037) (lf 3522847) (lf 9298113876334496874550))) (node (node (node (lf 10035389090457605750792) (lf 8560199052099731406856) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8389107741) (lf 7231871359099246788634) (lf 8389107741) (lf 8389107741)) (lf 6376087631) (lf 3244399)) (node (node (lf 8043618172539944263826) (lf 115459727441956) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 57729259987013) (lf 8781541983078813581350) (lf 57729259987013) (lf 57729259987013)) (lf 62129856700463) (lf 5829873772398985314328)) (node (node (lf 128104984289417) (lf 137455329034356) (lf 128104984289417) (lf 128104984289417)) (node (lf 8191291231262545068174) (lf 111063962566726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1139544861982818492) (lf 7896161313535881281566)) (node (node (lf 64325524299827) (lf 9003056021156922195982) (lf 64325524299827) (lf 64325524299827)) (lf 999917878962176150) (lf 3260715) (lf 9371909876321398472788))) (node (node (node (lf 14161240211) (lf 137448081276936) (lf 14161240211) (lf 14161240211)) (node (lf 12819325111) (lf 8781532969282489057306) (lf 12819325111) (lf 12819325111)) (lf 17114587295) (lf 3449251)) (node (node (lf 105014031999119) (lf 115460666966066) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560262142083443769540) (lf 9224254840246463135794) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192107241) (lf 9298059816646293913624)) (node (node (lf 103365905588388) (lf 7748326143371455447054) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027432137) (lf 9224416983027188301898) (lf 14027432137) (lf 14027432137)) (lf 3260675) (lf 9298059825442386935848)) (node (node (lf 34638307680295) (lf 9002704744784033169430) (lf 34638307680295) (lf 34638307680295)) (lf 16711885013) (lf 3227973) (lf 130851011411976)))) (node (node (node (node (lf 40134926082057) (lf 8559982879317617229832) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639129) (lf 7453376400973216923670) (lf 12416639129) (lf 12416639129)) (lf 138003407855819) (lf 3342675)) (node (node (lf 963857191877664914) (lf 107762206408726) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 565315) (lf 137449289236506) (lf 565315) (lf 565315)) (lf 1908841) (lf 7822104113566684741648)) (node (node (lf 12080971941) (lf 134153707094086) (lf 12080971941) (lf 12080971941)) (node (lf 121509793849541) (lf 8707908135768241799218) (lf 121509793849541) (lf 121509793849541)) (lf 136904768684216) (lf 9297978754052024352796)) (node (node (lf 3288719401) (lf 97866064740366) (lf 3288719401) (lf 3288719401)) (lf 12544308438262711230532) (lf 3293463) (lf 7822320302841473335342))) (node (node (node (lf 43433863553039) (lf 97865662087176) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001394393243) (lf 115458787917846) (lf 138001394393243) (lf 138001394393243)) (lf 14832853205) (lf 3514795)) (node (node (lf 1270064576834289691) (lf 115459056353306) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 13691846853) (lf 115459727441956) (lf 13691846853) (lf 13691846853)) (lf 1639378441600868396) (lf 9297942718657935556624)) (node (node (lf 57727112224777) (lf 129757942218856) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 9224317900536851087428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2072701) (lf 7600815249972386922526)) (node (node (lf 32439284441139) (lf 7748542316153569624078) (lf 32439284441139) (lf 32439284441139)) (lf 48934106587207) (lf 3309861) (lf 9298086864632337252424))) (node (node (node (lf 114910844559497) (lf 8560235080896750436360) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685058221) (lf 7231925402294775332890) (lf 12685058221) (lf 12685058221)) (lf 8523604047) (lf 3408241)) (node (node (lf 156136825651229) (lf 107763280150566) (lf 156136825651229) (lf 156136825651229)) (node (lf 99135754527527676485877768) (lf 111061815083046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1648379043718479918) (lf 7379409281792660979736)) (node (node (lf 8560118005452542083208) (lf 7453160223793056235534) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436465225) (lf 9224317901636362715206) (lf 5436465225) (lf 5436465225)) (lf 1720444884026638398) (lf 6715398561528040243240)) (node (node (lf 101716973740197) (lf 129751902421006) (lf 101716973740197) (lf 101716973740197)) (lf 1777753) (lf 3227955) (lf 9372081028500401651824))) (node (node (node (lf 14295670937) (lf 91268994875406) (lf 14295670937) (lf 14295670937)) (node (lf 12819292335) (lf 7748524308352129875994) (lf 12819292335) (lf 12819292335)) (lf 1585318752055656528) (lf 3277179)) (node (node (lf 855771350710796430) (lf 134152364916786) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8560262142083443769480) (lf 8781541989675883348018) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1085498367919587504) (lf 9298113859841822457880)) (node (node (lf 1433647) (lf 84671925010446) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 130855440597066) (lf 14027399313) (lf 14027399313)) (lf 3326211) (lf 9298086847040151207976)) (node (node (lf 101717107957911) (lf 7748371183765775745046) (lf 101717107957911) (lf 101717107957911)) (lf 9150562459341049888920) (lf 3211591) (lf 6567680476157833232392)))) (node (node (node (node (lf 92369178460297) (lf 7305649318299359805448) (lf 92369178460297) (lf 92369178460297)) (node (lf 16711622837) (lf 108861718052886) (lf 16711622837) (lf 16711622837)) (lf 9224371956933029675210) (lf 3473749)) (node (node (lf 1253401) (lf 127553416003606) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 7748380198661611896868) (lf 1613893) (lf 1613893)) (lf 16712081641) (lf 7822122127965194256400)) (node (node (lf 1324087980348211239) (lf 127556905664586) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 130306960629957) (lf 7453376426261984362564) (lf 130306960629957) (lf 130306960629957)) (lf 69827243499579) (lf 8855337961075482624028)) (node (node (lf 7583703057) (lf 8560172033800502018062) (lf 7583703057) (lf 7583703057)) (lf 121510330785989) (lf 3244315) (lf 9298086850338686091310))) (node (node (node (lf 87420906365067) (lf 8781532959386884407304) (lf 87420906365067) (lf 87420906365067)) (node (lf 138001260109979) (lf 9224434968838395494422) (lf 138001260109979) (lf 138001260109979)) (lf 14832804045) (lf 3260771)) (node (node (lf 102814874558603) (lf 134150754304026) (lf 102814874558603) (lf 102814874558603)) (node (lf 47834058006599) (lf 7748434242956652068902) (lf 47834058006599) (lf 47834058006599)) (lf 139104127393965) (lf 7896107262643771342864)) (node (node (lf 92919941079177) (lf 137454523727976) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858267791) (lf 130855037943876) (lf 114912858267791) (lf 114912858267791)) (lf 14020088509751603462204) (lf 9297915704756752678942)) (node (node (lf 102816619602099) (lf 111060204470286) (lf 102816619602099) (lf 102816619602099)) (lf 119311441748167) (lf 3227943) (lf 8855401035659521736776))) (node (node (node (lf 1237139) (lf 9224317867551502254088) (lf 1237139) (lf 1237139)) (node (lf 16980091053) (lf 8707664928194223816730) (lf 16980091053) (lf 16980091053)) (lf 14967070927) (lf 3506545)) (node (node (lf 17044242358287) (lf 129753513033766) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614601) (lf 130853024677926) (lf 114912455614601) (lf 114912455614601)) (lf 16175194287) (lf 9297915701458217795608)) (node (node (lf 163831125229612) (lf 8781325797102559870990) (lf 163831125229612) (lf 163831125229612)) (node (lf 7583965261) (lf 130855172161606) (lf 7583965261) (lf 7583965261)) (lf 140204511576254) (lf 9371729708147047514152)) (node (node (lf 134702322573477) (lf 9224470993237368012814) (lf 134702322573477) (lf 134702322573477)) (lf 5973385289) (lf 3359031) (lf 91268592222216))) (node (node (node (lf 116560313385106) (lf 111060204470286) (lf 116560313385106) (lf 116560313385106)) (node (lf 17114325167) (lf 9224263834251578359834) (lf 17114325167) (lf 17114325167)) (lf 1810649) (lf 3441021)) (node (node (lf 999903581552427150) (lf 111063828348996) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1486230763086635074) (lf 8560199075189475590194) (lf 1486230763086635074) (lf 1486230763086635074)) (lf 1675407238955171892) (lf 7822131141761518780444)) (node (node (lf 7449468967) (lf 6567788565847425204238) (lf 7449468967) (lf 7449468967)) (node (lf 1522263958689046594) (lf 8707908153360427843666) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3514795) (lf 9298113868637915480104)) (node (node (lf 100617327796375) (lf 91269531746326) (lf 100617327796375) (lf 100617327796375)) (lf 50033349713947) (lf 3490121) (lf 8707502788712033533960))))))
set_option maxRecDepth 524288 in
private def p20145 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ae33e862a8c8f194433245a18ca21682322c6690c95190633986468c6b19c433146338ce21912243c641090d11de31a84768c6318cc23b45778c6211da000c5770001159e2b3800086ff0a741bf4383853a0e0a162c29905890d861b08c96986309746184cb9837a17640b14c1f87f214d2601c1bd02ca176660f85d89743019c0728c3c8c9f00a46014193890e2e84327418f831e0a340c94cb7976616ca65ac29918a132ce09981d10211162e316858a996307ac11381ca8b1319a406f8589007918a6306865d0c5132be20c830c8cef194433b4cad85320b142e5cbb30b9517de33985f705830a641604cab85320b1426b8bc38cea17e231ec539090e1494608863c975b0a645e146758cd2193a2f6cb970bd9149e2938bad0ce932a60928573800215cc2e14ca7890e00042b98640994b07fc04e4bcd85322f32271c17709c5304e2938c130705328e03380e5013932860338004993b05fc64e4c9f85320b1400085f70ce6159a2b8c5710705327614c8c3a993707c45ec4c0381ca0122326c6730c992f0e6018124977f0c3c1804ba5852e2e922dec673039616f45df4bb5827e04523dcc29b17851e562438bb5058113363ca87b9099a1ed25e5c29b1795326610880a4992f067424c84ec992b06ac02d4c9388c21582648c4670799323e5cc815e85eb07f40e5827301290bce179848305e932361b784390909322e1bb805a991306642744c878a023216220854a990706ac0b9416f852a075c0b74c8180e20e3229ec24f0a7931fe2378c7d8502158263dc47908fa0c8a63cc3e708ca31de1b484848c5f11dc31780e298eb12fc15d458f80ca0ea41c540a188ee163c050464382f6179a300cbf3024517a632184868b27164c2f4860098e7197c2c8c6370b21169e1d882b881af10d406b85a70a7d31c616e82b68b4f1a0c31b85a697530d0c18645af80d62ea22c0c5810b5d31be118816298db07a40b7468985ba0082310c0710009166633785988aff15fc31045df8d12177a2cdc6370b3531ae0cc84ec98d300ac00240d7849e035a633c065071118be2d4862e8b1f166433786328afb15f42c74c658caa16a634485a898c708bc5ec4c61827e045a62fc5eb055915be2b7800098bb029c02f809898b70ec415d4c5985d60ada62bc2af18ab311c0864c538b02164a628cbb5090d2f760f481188c7318e424342ff890e2f7417f4c4f80521d5a32dc57d0cb5171e2c085c6989b00b40024c4b977617d2624c19f06ca13b233dc67d0cf5311e2db85f18c5a17c2622c3f9076a0e322cec5810b39310e15585eb890e17ac3388638988308fc03681ca987f0a6c17f4c3d80520352309c3830002184c328856e8b0719c42c14c3b97e6049261cc06f186f00a40024c3582ce1d02235c46b0909030621e80c101b5031613980c501f902fe0be88d6817b02fc05e80048c3711dc30d83969747096406d40d1834205ca067c0d10006033a1a7c36908be1d241a78485060a1d9e1f682ba8eaf01840024749886e10e415d4741890e2e8c0b0466d89ce135a1a7c369069e12122f2c5e5006e00d43a045e58e9200cc3ca42878bca0a1a1a7c2db069d15ee2bd866c84d71d9c13587568c3718c433e861a9867110c06d4c31888e036a2f2c5e50d0f1a243434c2f860a1082616c3f30a2d167e334859e985708ec0fd81ca85f312b428c41118352095c088816e82b7122c17c415182b612340a84c2984ae06a414a4c2783c60462612c4450a9d308e0f1813d022d30862d08c1f8ca2173a60ec1dd03910fc61f880ae983709c412240f784e603da2c3c5870ce6180a60cc5b50c21305e33485888bc31a242f045e789d60a1c32d865d0bcd30561d3838a98271844608c6690ce918963448624981f1954305c6890c1517262e486498ce219222b2cbc502c112d62b28649096930365f981208c7718ec24345958ca216522fdc62d0bf52f565ea8302981730140b2456b8ad60002604c17d02c9301e19384e28ba700ac03180048af315e42e94c058ba215d600085738aea15ca5e5c303179605922e2c5790b89300e2e282c50af217f2302c29d0c0930061e4809c97ff0a641988bce97fb15a40924605858a0e0c2e6c5f70ce6183a2dac6690c09158e2b180008adb1734085856d0b692fee14e839117d916e62bc85b887030a741c04bf98b62172230ac62d0c292fde328861297eb05fc0b04bf3890e16f4339863a97e3017c0024bef863213025f6c3810ae3184c2b8863e97d70a741c181bd0c2a18b42ed4be980be02725f3c13302452f662438bd9037915a62de85690baa06f25f2cb970ba92f8e0dc85d50ad216f4091463f8c7e121a2d8c6710b612f865ef8bd9090d2f7e0e881ba978f0a6c5e34bdd974218125edc48703762f6631f8bd78ca217625eac0010c0a19a42b54bd3974a058a5e8c3a705750c0614d8300979f2f0c1814bcd890e0cbc320860706052f2e2e886078c5a181a5e4c29b06222f1e5e18300978b172c2b485bd02412f0e5d686049783072c5dfc1eb02492ef65d98602977719c42f54bb980d200125dbc10d000216c43388562976b18ec5d9c6730bed2ec62438ba302c92ebe33485cc975b15b45d5c63d090d2ea61e4838c974f15b42e68b94974b121c5d1c5cd174319a431e4b9f82fe2e765ca8b9b824a2e662e58b978ce616f25cac17f02c9) (ReplayFast.packedGroup 6 0x7c6458daa9c1f383c70a8333066a2bc270acb0306622bda709c28108de03f2708c38f00fd383e4ca898b065e2632706c4790649157e230852d0abd37fe22e8dfe9c17078c0a4c149022d382616a82aa9c0f0dd427c4e05827e380e08a8257022d380620b838c9bff0f9c6464dfd86660c0a6fdc439064137e618b82db090903fe10a8df6812709e4049846901fd161e19983030b0e00f26fbc1a904a60a520a0c141022918161dc86049beb096c25e8c87057537ce26184c504b611142a54df1898e130c1b884f89bdf0f946f6c465090937ae20b830a9bd30c4461f4de784e6118c06380fa9bcb100c1814bcf85362f3a3a0c1f10e81378e1f4851685f3088c17c4de186320c226efc25f097e15326eec4a109be13e2062c4690189092621c843f0715091e12382890491172e2e582c09bb70c3c193830882bf33740af419383261362333c2af0be2199a6ecc5dd0375375e0058c550559375609581169a1309b42aa46fd8c76190468446d18dfa021c3684dd3826a04826e8c23102c9373e0f881b89b9b0b341604dcb8af2058a693cd2702152f2e2018231179537262018bc69b8f0ffc1c04dc580160aaa6e1c2cd055937061c882ac9b7f18fc5eb81b89b7b17ac1544dbb8536121a6dcc29d0ae136de0158048994b01a46524db59a0e00f26d9c077012d36c618787b88f2b0c9c3ca4daf845a2f626d6c32f0f7136ae09f80249a2f345c25d4da9826604826d3c5f9058136960f581cd038d35660958d589b4700b43ab4da181be00f26cfc2cf0f2936762fd82c09b37060c0904d9982fe04826cbc67b0aed30ee0bf8c3a9b2b0ff41c14d938722312e15785f1052e121a3a0c573024517de61f85f70c0516360bf8740814b16342cc80a48197032c002447798960b02142c4770c6215f42cc804f050a029202cc05b00b206bc012425981b6096403f4d91886e109260ec0631839363e12e81729b1b139c68b84b89b1701ac1c44d89883601bc1c544b385362eac5d785b50cea12ca5cec1c9038e089c0f58b9c9b0f012402181a5834a01726c2c48b121d360e2458ac29b030ffc1804d7f865e30fa089c12b022535f608a811702ce07341054d7b81d206240244d7982fe3032259c4b302c135de18882af06020e3c1fc838a986b05f461a4d7385362eac2da8d729aeb00dc0274d7397a20c3c1808d7187f230560328c149adf0ed46b6c38f071135ae0ee8d2a9ad30aec1c784fe9acf0b444884d65876a0e3c1c34d63883601bc1c64cdd82ce33726b0c0fb0091357e12b81a1052934b629a8531087634b2692c1671a4a04526aec39109fd356e0b08167022a04ac0904c35986a04ac14d8c0c986b0a6c61a81149ab3073408b4d0d824604ac6864d57829a045a686cd0d022d3556053807e9aa707ac0914d5180c62812307c2d1102d15ae2b58665061e183c15b8bb31991353e14385549a9b16d41804d4b8536121c67088bc9a93086c0ac4d4785362eac24385b50c2a30fc1bf8327076a0b2a6a2c1df038d350e6708d418ba2176c65e4a5380c2294a69fc30f057534f61da82c4896730fc25984d69a7701c40e54c038456300a329c5790ca534e62498a9e9a6f0fe41c683b519fd34d624988dc9a670bac15c4d318a6614c413d8c929a5f14d429782550a9d34b612d854e8433086428a4d2b80e20722694c3310ce5349e67d85b68417058c2ec81ba840f082c14582068ce719cc1604d2582563032691c0b300790e8e03283a30715348624489049a3f102420784849a3b0bec0174d1b80ca0e2a68cc5330a9e0a242b04d178c9218e268ac3a50575344e1988d118bf60b12687c29b194d34360e681b88f731ee461f4c1998320e02685c5fb05853426273849a99870ffc6614d078b161742682c31111ad340e16e82b8821704c40854d018302058267fc32f058933f661f84cf097133ee003857499f30c9c06e804899ef0fe41814bbd977a0c0a67ac17d02492e6e5cd81608c1b183423b4cf38c76121c5d982a58c2a0dfc2ba82a50585307e1138c1e98a3314416142ff85360c4417f4cf187f20e0a677c2cd19db0e3c15c4ceb826230320e2c1cd044e0712674c17d02c1339e16782c299cb029c0124c2584b63092671c2d30585338630a860707fe0c041c08cdf861e0e3c15d4cdd8256045266dc2cd0935336616a88149827304c2434cd7866230fc5de82c499a708d40e44237846e334a66ac16717b9334e11e829499a30fd403f4ccf83ca0462666c1691989332e0e681ba99930b341614cc783c230a2662c1370217001c0854cc386063064332456b87fe199460c83008ac715ac2b18baf0b62058c0878669844e19a2660c06903fe072a65fc22b197132f61158cbb8376058c657c1cd02ce0462650c25302e532661c8837e992f029c03e4c29847e01b40e44c138c2a0dfa33ec029194119ce61f8671859a0c3c15b466f87fe08ac18181bd0bba1822334c1cd039119961ff83828cc70cc4162465d89d2194632d84768c970a74609416f84ae05ba31bc02d195d18b61f08c9885eb01a417a45ff843630a2154c29705510abe14b82ae855b0a5c15642ab852e0aaa161c29905850c0e14d83028bc718dc2ff45ad8c6e16b2000c5e3000117762f185dc8b4b178c2d245a38c5a168a2cbc62d0b2d161631685848c1b197430646278cde189a30ec66f0c39)) (q (ReplayFast.packedGroup 6 0x18402f89e69def018453e4ec797ae19dc0dd8ec70a493ba61ff829717da3ba45e34ef588020ffc5a84cc3865e330a779c40116a13bc62a08e2f0a6237c41f7c28d19250526282814907dd2f8e0e6812b17c5294e7288a529ddf0854101482580122092776c16709893b562a08ed51c5d3bae2a0850887df0fbc28b4ee9854e329a773c2970012329a6cac6151b29037e06f80b69dcb06040b24e91839a3a442834ee382621802757c1f1045a3aba762c22d1d8932fe1fe8bfa95bb07c456e4ac182d232fa55cce5115823b8c529cac114a6124c2478ab915422e7c34744b78c9212da692c06300be282a560cee7052e124c7728d2500c62b02773c48f1dca018c58d4ee59dae294a76dc05f1459294e5298eda9dbf018402f89f09dbb01840318a6294a70a5c247849314a634940308a5494a7017c0318a531dbe3b72771c06315451a3e02f89f88b03155c07185810d1d3b8602f806314193b7e0308ed114c1391e1a18e471c2d15960f4856517b93b7603089ec9d9b184476686168acb045c0b3812b0ac9356e0bf8d5a9db701845254ed988060c026eacdd502453b465f98ed09a4b05fc692858c9daf0a5c7674ed58a5e3b4e13a85609da307c46df8d590245378e10f8de29d9f2eac2f48ecd975e177465e4ecb859a0b2a764c9f103e22952763c537039a14225cfc22b03e22e7a654c1f1195130166028b949d57018c7554d9b8266366a762cc051811310e00482d518853b0e0318b0e8b93172425c4ec182d205821d0c4851a3e0e841c34d9b8ae6366a75fc34b067e121274dce9b037917be2f782ae9d7b2fcc67a4ebb86662f3a75cc41d06153ade1ff8bc89d6b08ac5ca4eb38456326a758c17d17f93abe0bf8bfc9d5b05a47464a0180c62802753c0631d4d3aae030805f13c535460328d509d530cc45de86629d4f019457e4ae780c62b9a27fc53709fd392e0308a4e99f305dc67c4bdf87721992528c06500c229422ecc16904563a342ec8bde854b0c4414c8487178e0a941be8e4a9d4b08b40b24dcf80ca373a515c05f145527ae02f806113d53a8e1c88dc69d43002c4664e9f8bf63a126a8c05f1aa1373e030805f13d134f623680fa99170c9c69e4a0180be28022e6ce850b9a0dfa342c401045e18f2330c01f191600922cec59d0d09171e14c848680970b3402541398272171c3304be59b9e2f947454e9d80c6018452d41138226048a74dc0b70b46176a74cc5db03753a5e0f88cf49c530a640058e289d2b0a646534e93883a0c32025c04b00450e6e1cd83869957060419a8caa9d23143424e4e8f853215d25e9c16904562f4a577ca7304562bba745c1331d1515c614c83b90ae139862ea8e610bb51e561678794996b32d46a64e8d8456058a679c3b9053233ca745c1f10245397e2fe86171cbd208e16788229b8b11e4240834c88ef0b3c23b8dc49d130b4472d4e8788022fb26a6c3b905891e5614c879484fb09f407d45ef9a9a17ba742c3b9058539865d98e6098330ffc60c8300809b013424d45eb852e17aa741c00b18bf0a5c62f4e41843a0fac05745eb8bd63902740c12b021939fe29c85249cfb08c42924e7b996e0b0273cc26f052939de29582550a9537b61868e311bd939d611689649ce708ac5f04e7183fe10a2737c17f1b5139b603881c69cd708c45ca4e69886e10fc1854e6787fe0c0a732c1eb0851398e03583c1073a0e22730c6151cbf0b1472ec32719e20c3272dc477055939660328e009caf105c6f58e559bde0c326a9cd53038d394e1ff8bc69b9f07446e74e518016393a2f6c5ed055938a671485e89c9f0a5c6534e4d87723142725c2970622121c2f882a905fe0afc1524e4987fa2fb26ebc133059e375a723cdff061939161c88c1287e301ec1f88080973b05fc5ce4c13853a304a621c297188537760d38ddc9b5704fc6d54df985b237e206bc24f01ad315e14b8c56809b067c0264e3d833238f2714c2990001388610a8e2089d30c64714415786ca13a20aac15705260552713c02b1c4d14f621a853c85f30fcc17c4e4380e20e222afc2750abd377e2228dde9c83002416a82ac9c7f0c646384dc5859e3712214c069038d01361b2804d18e613a2213c42908f2109a275c19909d538f626784ea8afb26ac4e6832f137101462be8050814b0294027453f886a14fa328c3650ca2312271dc349061913a60cf84e88cbb067c1b2865c9a13053408a44d58c9a1352318c45b1a11189e31886270775314614c82cf18a138e60c084d69c6f10f406d4e3583560172719c319061536d66da81649c630c2c1b3830c9c5f150429944dd89ba0dac27c4df5898a37d42634e2d8bae18440dd8381039a0e3c0404e2b80da072410981ca82b711ec23e815b059503fe137811901fe045a16dc2db057137be1b38249071a37bc1c54e299bc2117c1854bed853a2fb26e6cdcd056d2fae1dc81f117d5389e1a180429c4b14e468b4e2383ba045a64ac401070505d600f802506ee32520b8c171052205d2710c213022d0f560cf836509d50f461ea847b07a1387e1f383cc806700cc13480e2854b17ec1524e1d80e2387c0e580f781ee09cc07e83c71c39387e0388279012603f470ec4630719386e20083809c3305b40b58294990f096c6434e1780560d0c1844c7598ea142a70ac34906110dfe1dc837e9b5736ac10e81169b57) (q (ReplayFast.packedGroup 6 0x243f94f8183ba072407f81c6904b002c4124f7f83ba39c27b5c06303bd3c8e116820a97870cd45e14c8b8c9e322c6514db1866236c415d4d298bf6181c6944e7b81ba0ed404e4ba980562ea273cc2511cf1395622f83670909159e14e85669c830f2c1a082ca99b306140944509805a106472a40bd8a12018c0e480bd0101172e68083350b9506fe0df8d30998b045c012807705712e8e110815894f30b4c73d8cc48d130adc15c83671e5d051e15880a70d12051c1b9805b1e5e0f2c53c44479862111c5d1811894f3029c78c802101e2015479748238082208c024460f94f20b3c3074a7999b229e271ec0a71bb7009400f837705dd365e1da8d6d055935161978d9d1b75315616a813718a90aae2fd85f10582376c155440b88160e8a639ca2d07922d3a12cc25900f911be720807c8893105c1c5421d990208746f64255850211ba05ec255089202f406d4c0f80ce313240fc3571e45028621980a082730d8400a84990271160622d803909a216021f1ce3d007209a440f433986b2133c71e8c0f067108ee11d853504f6072a071c26508b2038a009c013041e0f8c05140d181a20684144819087ab0f546398f6a83bf077c6a2453f8752319a127c24f0a7d30b621a8d970a7912ae0d884ab1c0d12a61ef82a10c350bc62548c2c85cf0b9c15c415b85e20d2c0ad435b86b600d47be462786fa11343134f7d88b218ba237c46f01f5032e06480ca9ef710fc1b784849ef30dcc71a4f2388a23c8a7b5c3651ed53dde465851982d2244a17cc50905f1055628c815502b206a45ee4f7584a209c414a4e339e42045a292c3fd178d13f65eb8bf70cee06ec1c084fd0a490d3e6f08e33069e3cfa411c36d1e49207e63280e2903b207c411881c9ee711a41e64c4788d202541e845739e5e0ae2087c131000e15ca07ec00b021e311c15640f981f203f27b8c44f1edf0d5417e83369edb3db447d822b11853db6118822d115d3dae0cf804e9bff01941d38dfe8127106c620809318513da622f815a9ecf000c053807b04ba2cda7b2c0e5012d3d8e23184691901135627384d50c753c6602f8f18828b050c0a282949ec30b8c15b4f5f874a37fa2b6c56d02c53d76147821b166d3d6e1f283cc9eb30ff45e742a9859e0aa26ffcdff07113d5e00180449eab094414a4e8980123a222f7c3910bdd3d4e16c8313056d10de01582cb086e0c327a8c319057533b66768c129c7700ac71d4f4f8cea2ebc19a81811c720584776c4e51dd903ae01480eb1b0d3d36700841700060c3261fc331187d37961978de49e9704ac5e2c17d178a33a2602c29d194d16f6602817f0ace089c2de4e15805638527a4c18118153d1e0368c369e8b04cc0844573853204862b981209e871d743bb80390e7d3cde79b8c089e83002c0864f3f86320ada664c3b519913cf619785f69e7705f46064f3999d23cde5cc8cf49e6b0cc41604f33866a0b1234bc0170d2d3cc60be81209e5f0eac1d784849e5b088c795c1a902b1075e09e81d7022d3c8609381c682a3018c0e5828d04e20bd478d80a702a1051e0a38f21004d37de08b8df70231153e6408ded07ca11941e945498a92153c20484411bd93ca62b08c9308ce3202793c2bb05dd3c960d7805c9de70f94220848481f309e404c80f894eb026407d462b8c5629d47798b448c5718ac5ab840314ed18ae1ff83fd14fd10162bb862b08090b5e15f82d69e470afc19c40b9817203f278bc37306413c56137820886f30de478b427784ee080a0efc1df1e293bbe13c8eee9b1f06a46c74f2183560452049c1bf00e232046f68079019e034c01480929b3f0a646cf4e79842639e2708c29d0ae917262798df28b0b17240b0401b8b0a17c400d8e11055930ce0538174966f01ec619807e936f25bc4db8403139529a65348b31966e0ffc2008b30966f2cdc2018b2894d329cc53583fd14d139a60fd81ff01f537b6038838a843b39a46f6406983ea01a410e8428838701a40e1421d83ee087404a41c383ee07640e14d3d808234f40224f1f86f213e278ec06303853c6e0ff81289e33029c04b4f178366016a78ac0ff03913c4e284850307e63c4610f851689df13bc12fc4c50982097c6424e559caa0c2a6f6c3e51bd910de21b83e51e1f11742424dff9bfe0ae2668ccd10a0d14861fe85209e1b38c4235830c9bff0aec6ff838a98ab31541554f0b99e607c4766802d00560a5c75e88729e1307a408b4f0786863a4a739c29b1ce51a1614e86848c270a743094ddd86ea3772723c02b1c8d36ae1498daa98af002c62b4e3d86b238f275cc02d1d713a4e0168e929d6705f46544e11813e3842679ccf31d663c1624989189d670a5c7678eb29e07123c49c4eb39c9e002c14b8eb311892f8e08c8be302293c060d4825f02e5094e12982409daf15042974ecd8d1e0012751cecd1d4502be057847f01b5261e5cf8986955f0cbc160468f955e1a3c76f4bc38cda2f0c160468f8d1e2abc692468f955e394476b868e95730a341204aaf99e62abc55c8ef69d0307347404aaf99e62aba77fc1e9022e12942834efd80c62c1a557cefd1c9e002c55c8ed7155d3bf655c8ef89df715042634ef980c62be26eac06114fd34360f88d0c8baf05fc0af45d5839a06dc6ea415f991e07340dd85d50bae2e5c5d7815f0241323e08b81190256059c647812093cf) (ReplayFast.packedGroup 6 0x31fc2988ed70192362c6f34089837e34c41378202810f09c46af40118a821304775807304ae140c10f84b109f6146c28b82251bc63c4c241847b07ae09340cb82750112169c13f8f4d1d2630c404380110222055c2648561051a31b2008cc310256009c00880a5002e028c108830504aa11441ab820d06b61b3212ac72504aa1f221adc451041a1cb43d48433006e0a12182c7290fa60956316859d0a79084636387270fa21f2c3e3836304a9028e00b821109320d8442b8817106620f432f8cf30b36028a052c12b004e0c141b180a50da61bdc37a86f104ab114461640a586c6029437d86f907de1bca052c01509322192008cc3100220c1437486ef0dd61bb423a86e6810f06ac02d829500560a0402440119862021c24f8011092231f2043cc31093e004414082551c26080c53a401180221af43dd87b30f7a1e5c3a58435010d004621980110d821efc3da87990e9a021e134808706b5004600886b50d761a941ac826900721afc22880870c5d00460ce8211002217941b280a4893f1a7438f87190e3a1c8438d847586ca0fbe228839482af136c0ab86a70ede1dac3b68769086a0fba0abc475093e0d8c1278c2d0d02196c0ab878308a21dd223ac6ab0d5211d435744db8e0a1c0c38387090e1611441ab820c893f1dfc3c287770f1210cc1f7c4510cb90c1634c86910d2a1a4c23a869a84eb15047898eeb0a06087c28b84c104ea14cc182827f8b4e09fa13ac24d0a82140c775821f0a2e11ec13a84e10ac1030e0618c30849b15042988ed70a063bac10f8517090611fc78984c100e60fbc146824d083a10862d383208273067c09c43f588421dec3b0873901160fd2210c4210aa61a2c346867b0b5a0de43c287650e7e3d0c3bb808b01c510863c3878d0ef21e2c38683d906b230b21fac7810e721d6c2c0877087df3bac1f4c073072f095c636439587b208321bcc4310a750836218820c85e30a34126427f88fe120c1904261835a13e2126c1e104a508362bb867b0a7507ce23c84391da9079e04583e28383083408e826303e5065e13f8d5e8273083408e8138819315042988ed70872118c0638420813710e4787408983c23baa03eced71c5e15747aa40738a82130c281849f00e615042818f111dd501ce77d81e71dae3bac2a0853104a209341bd84c306e20c3c281821f039a12c427d851b07ae0fd41f983e900fa000c0e080c90d1e01cc55c82b9072a1324279849109be39e414a826104e6026c024837903d200840a983ef0112065c3188619072d01f62a085031df6079c76b853109860dc41fa843900fa09620f3cefb0a82130c1b885031dd6087c178843903cd0fbe40789f9147a284c0048c5485e33bec2a084c306e2087c717825104ea0a5427a84f31daa11ec7ab407d882a030c24283f500f9079e23084850a220bc42ad84f303ce0a52178c3ef09f109362a084c30a06127c126853309b614c2126c5410a06130c24f8225049a0ed46338eeb04a2150428184c3093e087c258851b05e20a3413a823d04e6137476b85171c6e09bc1da809b0abe28da178ceeb03c209442a085030986127c10f829509e60bc412080c9018601f22afc3d707e602221cac43908be30ba044c3950116022436c86d70d9e11d436d43958da2157c22a80870dc21b8c1ca86e48abf1d143a1874708eb11441cac35718590bc628b847b1da909362a084c30a063bac10f81e7049a0f5c1788ed71c5e09d414a84f50a2d0bc6126847508e60f5c7758efb0a82130c1b88503096213ec28d8439090a1184231845d05e21f343a787cf0a7619e43438f9685e30dc41eb8439090a104c22e847509f6146c1ef82f10a7619fc30e8395053e0c82178c21f05e21f02126cf9d1dd607a40f081e71df6150426183710a06087c25884fb0a363e7c21c84850a220fd41f983e90b4e136c298855f1572132424884f309be38dc6ba829504c209cc0cb824d0c6310cc218872a849b18641c941978f421f343a787cf0ef61bd43c88197049a116c1088d4e8c3318642bf86870d0614ec3a986310fa92ae655c84f88abf10e420e832089b71504261855f09b63bc27cfceeb03ce15042618503043e3b5c7178275052a13cc2b04f9d88f6150426185031dd6087c24f85169a17342c2e34bbd865e2ef467f4f9b88ba0f4c23f842488df11bc1c44f25882e0c1a6f0c8b3122e23ac48985d911951d9e18c87671e7d348e1998d231bf913a618c8de109d23c927bcc1811d4912d631c84e709693c9615d82b706d23cba5e1c18117850dde7bc8f2506ee0ada7a7c34106763cbc3448df90575369e19a8f3f06320b347a78da69ebf029c010427d808609f4022466d80063d7a329c1811a02194c3364f578ab2145c14984f88b0309a42c04d758362054a3afc197002235d2229c45108a61de2112c3f5044a145a135c26b04ce098c3af44a986ba10bc2544a7599463d5c53a46979f361a5c35e4f9b802a00443744f99924205a44664f9784da154a7cac33f05b20b2a6e6c30f1b993e4e18984849f230e941c54f2d83d22f747848f2d0a0d076e0ed8cd29f1f00ac72b4f8d878a3e2e1cf84849f13105c2c74f879e5214ba7c2c36906ee010a688c487066a34426cbc2cf1b2e339a79bc0a7012939960e68e649c3f017c62e80a7188e387c15c425d8392071c11381eb1e6d030612e80c09f07)))) (q (q (ReplayFast.packedGroup 6 0x3dd2182c9d916ba0cc45b9412182fa0482178ccd3038e07d414a42d782ae0a540ec81f7038d0ac6718830b06361212156c48b11a10a6e09a8d9885330d1424242859a0e00ea13fc0070fc109d613a8b1508062bf213ac3ff08022c22139c29b19f636ea135c28d040909a614e85e884cf05a479142558af23ab2129c3ff1d75093e6d48b970acd093603089e484830184533422582d2194a111c1f1159908461878c18810701fc04180611861032610880c9130108460be81811591083e237808082b7101c242413982720ac40ad420d80c63e020f9c2cf055235bc16141e7826e001c086415b88fa056a051c3d9014505460fe815083b70eb466841c1853234420aac22302a906ce1a1843681d711f4075419d9bea04620cdc06f0a1102f61d880bc832f019c7b2419580160ab20abc06303b504e61f68f7a823b10ec73b411180ce025a07bc29b17a903d62f485791a01016621480770129010e6348059004100d60018049008603d401a81a481eb000c7c28d8681c721d40b4888481af05fc4ea40c982fe2682061c075012901ce2278072814b229c0f888f8814710ac31340a183663c7a03ec169119d01ce7b7842d0c19013e57c83b9162500de0d1818c806b0dcc15b4013882a1212008c07300223bac0d683968023150477580110912004c299853119260a341f4403388ce3b4a009c0110912028c00980159dae119c76a4013814615042818eeb043e01cc12b84c100221444050807d010e03d424684890112128c24584a50026125c25884fb0a36026c22e852d01860d4c1e683d306f636241c28085002a00cc0ab8037086600d4048804f0726188c30f8c530cb6038c36687a90ebe1bea027c3e107be1bba01ac047006900de3de87d10f5e1b2409c87a4806b13ec2198035033a029432f857f07260f7c3cd80370d8500d63aa87c30d9a1ea4134803507be3df2019c085096210d429e86790cfe1a042d485df0c3a196c02780e301920e4c23983df0d821e64019874c81931f1c3a887ad01921b1a027c085096202441398295032a13b412981b5009e1e8c0e087ac809f0e4c1f083df0dd9005604284fb01ae024413980f7052a00c40ca804f0e4a1cb4397871f0d421c9c36a845707be00542188284809f13b432a865f0cae1a1c2c8867b009e0de40888156809f1a7c34b804e82231cc438b826708ae132c2aa40d789f6011c06b811102ae1a8c39680370e25044629d837908e21c9c391871107c61bfa06bc6790d0216a432d80d701c7067427640d78e4a1c5438086a1019300d407140a38a82140c775821f00e6095c26080110a22028403e808701ea1224064811108fa0c5476a80c30a82130428180110a22028403e8eeb043e01cc12b80f50912028c023848d091612c427d80d71296239448c888b03060cd438741118a82130408880110142140c28884850826128c21041118a82130428180110a22028424284a31dae157421085410982140c0088511014201f4775807304ae3a4c0f0824081eb0dcc0d58e3500b6121414a8d33064203d46db40c99dd61504281821f00e6021c008848d0912022425184c10a22028403e84a5002612c40ab8111090a112c064411189621504260850300221444050807d1dd601cc25280130946087c24684890112021c0ab848b092e0d4c23e83151daa028c296804702221f4c3d487b10eaa1f5c04585808223067408e84ed0cbe178c0888037899e00dc1ea898303d204c44be41578f6e1eac3cf86c502721f22064c0110a82140c25184c10a22028403e84a50026125c06487c30d9a1f4c3e887a907be0d5c00a819b006e0b5c2c9804e819315047758503043e004424684890112128c24584c10a22028403e84a50026125c258811d0b4e032208ec6c30d961ae435b82bf023a133c56740c9833a029432f85e30caa182c1ac80c902231e943d3879b07b2005416b40c986b2133c01b833705f60c82052c35909d9028624481f280fb0d9c72a846b1dad004e2a085030022144424b84c11dd601cc12b821f096213ec28d807d0916122424684a3011207cc06485311dae021c061809b08ba0d4c1b983d3010a02940488273052a065400981110efe1e343b787650e161b7c1ef820f0eee115c050411186f2093c38340138cfe1a042cc865b09da1db436e86ad00261d8a064c4970962146c63f819708ce324424283d31b120d4c1b980851862029605284710192195c33d853b0eee116439f40c9819211643548c490ee9032639e8c6b0e65029605287050ed21aa43ba87710eee10d41ef8650814b032405287890eba0f8c39f40c98e721d6c1f1877c814b0de4106867907be16a439a875900661a9a03ec0110a82140c25185410a06004428884c100e63bac10f848903e6029418a8e93090a104c03e82f11c5d02962a08eeb0a06087c008848d0912022424b8073096213ec28d80a301920d4c052819702ae1dcc39d876b0ef61e1422c811082af055c22884550e6d055e0ab83950eee1e243b7875d1e860afc19c41578ec21ce43ad877103ce1df2052c0c906a602940088489014615047758503043e123404484c100e612c427d851b0a62021c061826b02ae114c1fa41578ee61e1c3b5877b0f0a115c088c3df0419032600884890b4e150426081f30641029600884890a8213040f98ed508fa1082051c5410982) (q (ReplayFast.packedGroup 6 0x3cd402646b5917a124445645f79bfe22c21e0c58f0d6a14fa10fc3a9002107462468a55116a12242458a4b043e2a4453e832f0bee2a540e887b90782206a35ec43d0ba11aee19784810d732f3c2fd8d368d6f0e542f1421f915622c4714848b1165086628a8219043e071a28fc3b90a3d17de1d885a705760b3418785f68d6b0ed41fc8bbc8d5f0cbc356cd71179d1aae11681068d53344c2e346a797ee0ba2083c5e30b2215e4083816288ef0cbc23b46a5988a2f3a351c69319fd1a8619783028d3f08b42be444b97da0e3c225469d865e3d6234dc1eb0b39112e240860708951a6600385908d2f05fc259c32f09651a560bf810e8d272ecc234469182d21a366e585e28d1710f474c4687865e32d2341c2cd19d91a062bc85e28cff089c5e042a78a4a16441538e488cf70fd42be46799cde10f42e1466d82661582218c17f0af90a5e14b843083cf0a5c0f34661852e349a083c297020d048614b81208cbf0a5c675465d852e2fca1b0c29706c103d614b80f4896b0a5c25a463d852e18f2293c2970a4d135614b84d48cb70a5c60545bd852e16f232bc2971951194e14b8c9a8ca30a5c759464b852e3b3a31fc2971da118ee14b8d9a8c730a5c5e94631852e3b12316c29718c518a614b8e248bd30a5c68b45ad852e1d022b7c2970add15d614b8638890f0a5c5d54481852e121a234c2970c7510f614b857480030a5c0004425852e2f621f3c297026635e20a9ce6f17322fd205cc06317723cdc62e80b907ce3dca05cc15301710f1e2928cdf1c910f061878c5881733cdc62e846901710ad62d68071074e30547218f9b07820f1c2128481049210f415a8c9705ed16b60388bd1074e30541248e43078a10920e8c2970bd216e409880070b5a04340f581cd03a23b740e38a628c4f0a5c2f485b90262001c2d68da50219188e02f8d548a3f36542e34193852e05fc5d88bcf0a3e064a310c3f90b5d187e1888c3e8c3b0a5c5f04339889e0ce230cc3b518b9184609985de8107020c08c460d83d22f741d88c748c133a7c2e34601852e17a431c8e830b7218cc1c78e911e8100760f48bdd0b4e007404145ed852e389429c830f1ad1179617585a68bc70a5c2f4414798e2051c68141af85ba06ba1e5c1350bbd020e1d88083057508560f585de82a73d7c0a98ce4835f3d7c67283cb02a706bc10a81528797001462e8f37079602e22efc2970c0116b614b8ee284f33c640538bf118ba09e400f8203007e0a4c33045a98cda18822d2c2971875167614b8dbe8b37077407f4599852e36ba07fce6d01fe34aa2c9c297176d085e7368d2b04de082410a82170049164614b8ca68b1b0f242498c5d1e3209e470582028b030a5c2c642e9852e18fa172c2e905c915fe0c0857d852e2ec22bbc123059e17b2192c32506460e941cc8f0d1a5d0b5616982d511f915a62b481228acf15f42b38b6b06622d622b3c33506662d1a2b1c1f114590ef61ed83bc8ac30a5c606448383e2284a19fc46509060cfc1e943bd88a20afc40f86290779157e0bf8b768abb0a5c5ed455b82d223ca2aac3fd0806296a07cc0f9012d154e14b8f488a9b1534116822b151d153658c823114bd152614b8d8d0ce21bf227ec29709fa18fa2a1c2971d790cf641488570266208214cc307067a0a6229ec3f91d8d0dd61ba8f3e8a7700ac27444f79e7e13da296c06b1801140e1f683e71c850e7e0018e0086170e7c0ad8485061611cc29644758a0e11d4281452d80060e3228dc39902b500d65d48463006914466ef854d04b60462284c9cb0a72271a27ccdf9059513d627a822b04622bea27aca59045a29fa23ac25b0a99095e12b8172858f37fc5a24035806a31a214ec3e51f150a5e14b8dff05390ace27a83c5077e11d419d82c71f1a0aca27ac3c5077e11d47a9815b060d01f603e892c89e701b4626429d853a24ca276c1a919410a5e14b890889bf0e9c68144dd89162d12019cd2f0066346226dc4671a5d0f0e7a9802b17520d0c70b8e470366117420e83c31a06069225ec52f006614ca251c2c9060d0b961728484893f11d41cf8f2518ee0ada24cc48f0065069613e805d034a0a346b04475862e3e4a06fc2311ba2308406f43a388120e8a239c45d08ca0c1a238c31d05ca0ada237ce1708722ea21e1c3431c820c4c1e182ca88d70ffc22bce5319be2fb21e1c3c30909114e1c083fd071e112e5df82ba8877121468f83c707190d6e304835a886f171c19a8d9c884308c42104435810604621cac5c50af20e52218c1690ac510ae16e85a6885300243ed44218802192a203c0090fb109460e58251038d056e206815a86370c6c18a848487eb2bbc118822d14ad0fbe46480070fc504f609d813d05290fae25e8c2487d3150c28243e38bf218441f0ce8519de0dfa083c10717b50f7e08a811707af059c0e68f22879f2aec6e9882a821305a408443678b4a02da190c3670641079e0998f3a80af079c65b8ce280430084012805702a5086e0bf8904832b0ed46b681948173029c7af8025035e00fc0a9828b043602e403d43cd80e2152412d8cd2817b078405e4397876a328a1cacc09196233d20a1c14319b10e4e19a8cad1dc90e16016806f1cad0de61dc808e86c7398c71e426783a2099a06ac02d083a03521b0c3111b790d6e2f98d7681370fac04d4357890611f41e743458436) (ReplayFast.packedGroup 6 0x1a545b244718912189c41f41378746398c02a813688830e8c09b42d7865e1ae41e6405580aa0bb47af4053918210fc01388c100a6301447682d7042209fa16bcc05001623a4029c0271182195c602800705ae11c42448053088208443f740538912001c029810310a1014e02982eb11360ee4676447185ae001c00580271182195c17a83ff0882122423845718772284a238c83f00a615c450842f5801623fa16bc027118211c424580070b26053e00588fc8207040c2974053814e0bd416b814f00a6007a32dc00b1201057609981070ac215d42ef81b702ba16c47a24595811a16541744657911619462c8803782fa00da31dc00b11d1186e31a85748c27197409245d987fe2f322e9c0631625171e35386648b6f0cbc73345a980be284a2c9c2111091137634784dc849f04842fd824e8aef0e6409b424f849e35bc67343c18782122441f44a9838e072c0e68227021a2fe40b240f787923c62059c65b016603da196cbc7179e11a45f68355065a2ecc21784a905860edc30d4441865e11041e644f98c0e0f3201bc0370ac1126630e8b74842331641088d32805f00bc002447189162432237cb2318b22112220c6071ccd0f9e30385c6878734a4240439583d639ea1c3c43d0243170c090433d98e2084468141218266048210dc11b02620cf2108c38f042104860918da50b25009e01388d2821f105c0018deb061a086c18b838718f20ae205fc07d0d01009e1ca810f017e009c20e8e931d720f9c49940278882009c09083c31161110605f8027116d048605f800b02420e547498eb9083a0f9c22088811d263ae420e83e702fa195c44e44419d7210742798e9311de0f9e0378dee872b009c4604121981e0e540058027017e22dc0358120872b02fc1ca8067083a3a4c75c8def110202fc1ca8067083a3a4c75c8def00160f9c247848b125618ec49743e7817e0e54033841d1d263ae46f7890e872b009c05f88b7082e16bc459432583e2169214ec1690cc1043e0308c68817f234c6d180bf0056043c5f8829d115e223c0f88591020b167408285de853b174c05f404385d6029c62c83130085093e09985771cca375a05fc3251d7202fc18c829d111502fe1928e93064e13cc016824f11f2164408d800b10f602fc5f8889703e20ee45d64325821e2302127c10f064a093c6d188b3072a0f9c003888f0fba122c21588b917ca22fa1f3c88f0ca221ca1cac8b3023602142c8800709163b7c1ca424f9b460c9408783e710e6093c7a98007115e1f7403182dd0086340c03b825c849f05f4127848b11710f9e08788b2872b06bc3ee43259b46043c72888b082a70b84646410f804e234a052c17d0af9009e0878027064a00ac2748bf111f225140528ac0804f043c01583950ba6009c4748901082e395c71d806b120a2e7c44b4027821e0e54013800b0056054c49943cd8ba2170c0bf867f17290e56087802b004e0c941ca88e904562fc444b81f1077239840de4395821e00ac76643258ba6043a0a9c4171bd6054c186410f872a043c21f8878821f0c94728802707ce05f408783cc887f08ac08343e782fa19b44814395872a222a1cdc43d0b6d0e56192802704d20e5415e811b092a0e6c49943cd82fa0af408d8495127a36a42df8baf1d821fcc4a2831908e23cfc3b38f27075e3cbc20982988787105c60a439b8b521102192c88b04d205f4013810f0fe6316418c829d8ab22512134ce511211086e189843f0632105c10d80030649011620b807109323e44022421b882e3e4470084db0539040e081858082a70c3c1938c4b1aca327a090ce0108920ed41c78c9f18960c9c1878f24808b0f3411d8f86806f040c34040279232011424580270242385c187821b02a6123c01b80011c2217cc2e18e6f120a38243f740379c22170c01b8d991271086e5d4841308de0d0c70b83c309f1048601389190916123c0228121000e1fac1f387ee824338442e1821b026639bc0908886843700dc0908d991399054e00583ee806f04c43f540279232122c2478045023602c401b802b1c2e0d0c2378ba907f2104c013848505c20b2c1da83c302a6184c005821b04d1054e30980e38016240a01bc919091e0e6c7a98e3f006e17640718153110d1766099817d1b5216fc5d78ec10a5e250201bcd031c7e0b74245848f126e24e4215893b006e1764478403780c600da1cdc9190916123c022811b0736032448182699b521714134439b9232002c360839b11151b06245893c8ab305a4340452f82fe15821cac063072a09a2270c1331c22164c2e181cd1aa50c6e0f581c6812308ac2184045863624ca01bc04300ee2e72013c34305be0dcc1658e2704fa011404880ef006e009a1d0c61d12610e7e0bf865e873704cc090431b92320b2618d8f251bd60b241cf431b9f12123c0198003073500ce7008033078a0efc18d439b80ca395a1a0c41707360c3471882c906820e821cdc3bf0735127e0328f8e8883110420b8c811bda0f9424f84990ab234ba220c4171bda01c412484411e4a13842974499882e32046f683e5063211cc24f40338892380420b83c50066110429984990a5d1a063408ce88d7f2a142478a768c6729842478a588bef1544603458385a6351221dc8ab1ca217da09bc06b087501367658e82803312042fd85750c6616c42c18007026e0b4c66680191a8a))) (q (ReplayFast.packedGroup 6 0x188626f80711a3a0012304c59b09bd029611880a4815701c40558077038e3c5469545e59426002c4fc45bb8b7623a22c4c1810b1102060408bdc8bb7235c2e8c04d11a5149e65c816717c5137e26f85271bfe16342b58d0e8b8f177c6ac859c8b87343c2e0cf8311ad149e26f852701ef124c07b45bd82fa08ac5fe816503d6174429685a304f3037431080b681ef0f2407b8c5d1dde09e2293cdff02ba343a26fc52712c6137c2938493130a18fc43c408180ca02040024407880e21ea26fc5bd09be149c68785bf90ea002c43d45bd8a4e343c2a1c875000e1f62293c527114d10a621488968a4f149c61a85428b7700243f045438a8603022c3c82700122aea060c49311a9020603283a90b1e07a406080808a8714fc0f885428aef1fd4004890a8ad71fcc00489088a7f124c472452791a6343c24785271a1e001c26f87ef06661ab2293c4d711a51446116843089f3170c2e88d5a89ef01dc270c1171e5604621f6c06b07920e341f683888953045c6c7811888e3078c08b41a3879216bc7218d9101ee068a12dc0710d6d064e199819283eb0f2429f41bf83ea07ec107829504b606fa222c4d10a4d0fbe0c0858687db0e3c1fc8bcf0aea0c9c5dd8dc305950e9661981148733176c2e88387845a32ea019c48f00650c2e1cc830a80e70d54039421b8202086a1a2c31904bd0bc61108f5c82a33dfc0a842c79c0e13da127c4450a21083e61582f082730fb409c41a388ba3da200ec01d1e11065618c84c682bb20941f7415780be3cda086c1a306890136080804c8037002400d408984260222081c1ff1c3d016602f805881c7267c1998b3881b7197c026808f0d1e2aac030846b1181023e55b804d8cc2057406d804d011e11c206dc063009b0434026800b00a737fc484404d9d2a013406d8053001623a447584df04fd014e0718053009a123c33c88f481c7013447540db874a0136029804d010a038c049838702ae0e8c08180db0cca0e9c26f820e8207002c6ff88fc81c7014c0478387121e123c081892e80a7014c4788053058e0654127800701c6244426f87ea849f16f46ff84f8832b002c2de84e0809b023c6a8804d11f104866ff88e8809b04340268053049e227c6ff889700160b3c09085fb0be20654673424f821a01346ff84a91212002c12744a980a639446ff8902874b023c477410d811e24ca026c08f1aa2013448c848f12950136026813311f2040c086411f8b5e10241e48f950aed04360bf84a903d6047c2dd85bf0b622ebc08686691729013602982c71222014c44f80530cae0f241c4838f0b5e10247318dff12063afc02642c780a624ac047c08f09ba0e942b582c7011e195c00181f10adf0ffc1158c030cde33e474d456b858e023c26e83ff0d1e112c0318aec89f32c842478b38874b13e40ae83a489f30e940478053087e27aa1d2c08f058e0e942358eaa858f0b1c04780270ad63b6c0f88e8b0b822f5c0de822b09b90b1e163808e85eb0ee43418608811f195c0478215989e10fc460408f91f20bd40478215004e13e4099856f124e12042ef861503d62f7c62088c08adf009c2b780071232171c08185e48b8f195c7a3833d118115be486848f0206248a27cc0530cae009c27c83b9123e3d1c2e344f99222123c081893885eb009c17a83c19a1e23b217ac21500a6195c0138387123e15bc5fb82f517be0f0217ac5bd070e014c270408f811e18ec687865b011f085432b84f90cda0ee417a8c41047e07ac5f385c30b2e185404780dd19e230f217ac21505ea19b41dc85c78b8e2302336c4f9070e002c47e86658016040c247890485eb009c17a838709f3014c071859089c33c0c488421589f223e433088a709c2001c3f9813300a60af41bd811b042a02e2330c0531279197e01389268cb7009c47645938016225a2b5c053004e247a27ccc0509f2246400380530ad6227c099852f091e228a2b5c053023615ac09985930a5e179624787ee8b27046c0d7456b835e1faa27ccc0509af002c4844499891e2c0a1e0cc371181041621f84dc80df07c4082405380a6137421f806f00a60f04238c06511dd0f3626b830f1dd90f06031805280df01bc02983cd078211c426e83b90ad511c6692805287830f34029806f09ba0e941dc868f07fe2ef424483c0879b014c2458ef88783018c57543a58d1e2802037c06f00a6009c1d2848909ba08ac24c8b9f0c3a28aa1d2c053058f009c77e406f88e2009c03782c7074a37fc2c943a59a660e945b342c780a611c4037802700ca38a4594406f88e2009c037848b058d01be23883c100a6122401383cd00d601bc460848b16962e7c50b4471891211c401388550abe197a26ec061118111c601380530bca1a3c59743c180a6009c1e08ea6879b137459443c1804e014c1e08591000e018c41743c18bca014c347802715cd0b5e0038c04832f0ed4053819680a7014c61b865680a71644029802711820f346ff80271182014c2c883cd000e002c27c865b10760f044208e7310560b5c238465b8cae164400580271182014c1e68137112e196c4748b9f1a41196e2c8800b004e230402983cd11fe13e416b8d2089f3122c47e43cd800e196c245890f079a1fa4699891d11de0ec47398930879b1224330884d10b60cbc1e684f90bf63732330cc59061e247449784f989f235fa2c9c489109a) (q (ReplayFast.packedGroup 6 0x123c010801516ca2bf4249809115a90086017833d004100be24781390c9600842498015005e10fc55a402f8122005454f80151ce610ac56d4021891e008401781a302b623d4249848b07fe2fec47888d511ee05fc0fa88f302fe02c42be8581044e3db40b38ef083eb0c442738cd50b09068e2458021005e056c24988f1118e0ffc5fd8bed1ca60a8446a88f7026618020adc02102730054477402f95da00860178ee9004200bc249822b07fe00c45f6848709022f3c5e3857d084a10bc2cf861506aa098c11180b707061164078c3d90c5d00be325801501e22cd2010c15b004202c4347802e804304e40108989092630d455d415b8272008400a898f002a124c61a8abe8273192c01040f78c7e2562010c0211dd203c600a8e51156d025e56e8a36804300540108b310926025c4c48ebb01c7123c57540979556268c078848f0916025c11780f7016e3d642f1833301c600e42e28da9159103de2cf848681e3005459a40979d762d02010c0971dd2123c00a8021009a124c56482531301025e00a8097011e34e204bce51002a124c563804d154d00865548aa704a625ea00ac01500420f2407b8e43012e0d0c70b80f102720b2a04bc097124d03c601083c9002a0d0c5d483411c2d025e04b80f702b6166c21d4097804203dc1e48e4319020bec2458097002a02c415a8d9101e2068a07bc0f7023f37fc2b58590812f005401083c9059201ac1c4838f012e047c59781f5009a2acc18484df071a102462f82cd0596398c75f41f585920cec04bc015004201ac1e48389023e025c0fa8367061210342cd85ba86cf07d42e8802109260fb4192c00b118907d604b8015004201ac1e48389023e124c245848f0bb607d4184859b15d62ba40bf865d079d0c262cd830883eb00841e4801500d6124c1c4811f012e176c2cd8aba812f0054010806b07920e2408f838d07f2124c6b1848f036a07d4184809701ba0d9c19283bf081a104600487dc877f08ac05b85a10b9e2e544a54325802a00841e4848f00d6358c249838d07f20e2408f81f5036a0c2404b80dd064a0d9e1b38a71045602dc2d085cf172a2cfa1b3ca4f0bc608ac1b341f5836a07d400a802100d60f241c4811f0926358c21d83bf01ee0574206c3ed004103de07b8020877f0efc1e2c04d15550efe54c8e731595025e010806b07920e24249848b0a5a025c71084f6864b0054010806b07920e2408f84930b820fb2184c58d004107d60fa802085c3341446f40219bfe008448482b39ca2234a010c59b004109f61c78c5e84f306941b9827c84b708b411589f28043123c010408597c6059c5cd402191f200845218015187202120adcc3900290216010849313e202444ff4021892600540108c3915222b7c040c22b0ca500ce3258a6e8043005461c8021092600cc04280150102043e0328c6880670c941648ae114aa2b5c739864b154100862498015187200cc0108081010b2e7c7578a9681032b8c52a8ad7045e1a7c2018445179d00ce4728b9f009a02045254021802a00ac1a18ba90612103413e837302b60efc16582e1034900562088021010a00541e28977091e02144ed8021010a0054035849307923804019897f09462662065c5791cd500ce0108085002a01ac1e48e0113c208bc21282e903d6168413c852c802b0054042848f006625cc00a8085006625a400a8493010a00cc4b38ec90b4900560428997010a0054052c48f110d00560428493002a258c7578984802b02144b18085092600544c34085810a008406582b3021e124c12d848f0149128e118843086830b2c206815281970d04042c493010a005401080cb057a128c1e2851b149a18cc2a9c5e30b8a15e46ad451b80420f142478a91042e2a5a251c03313e10f1620c85ae868323e41e28341091e124c2de822b15be2e9477243c5802a123c24980a5810a0f144fd80a514190f1611589ff0862290a1a0c0b10926005424780c90cf5021600a849311f200cc47281f11eda3ac2019c19b00410056010801500ca105c7008033094500560108417091e032c1a080031c02112400a84bd0a02045c78081188043021401089be84bb137c2c84085810a0f14065802116fa05f434f859b160d02162088021057a02146398d63116a0f1458385bd145902161e280cb010a01c40ee825c810b123c04283c500422c1c5bb85630b49137e00487e68823166c065440b9f061642065cdff01950f16010833b89262b5a12dc2b31ea601ac2d7851b0711043e0878e008197032c0c1c5bf0b21032e065825b0306124c46241839ca2060a10ec419005a08720c1c49306761642065c48f01962a8c0658e5111d1032e46984930196060c4ed8b93167e002c31888e08307019424980cb0306278428888768397178c2bc8c6e8307060c1e2800b03950f160c1849303960cee01b88d68307060c0658c4d152e0b7e115857e842f178c2bc8f7883070084466802110fe00842498b770042178c2e28217030636a42458b6c842f008446d41cb845a154a065c0650196105c2248e01078a12f4779833b060e0ea401940cb80421644055cea111fd00866b9860909be343c31084930916102c038815d01563204721841101960e7424281c91c560b7c03b80208157057420583b5077e0f141e484850bca01c416f821703b2008404f80ab1bda032c0e581eb0b29) (ReplayFast.packedGroup 6 0x2fbc1ba80b6881317cc2fe8d968123024446943e9878e2232048c09111150f9e24888f4844b145c1f440918b22135c112809107c712046948926844b164426b8091091a12441f1894b127a08944a243e39b4e252a1c5c38d071612f41c784fe87b30ee45164225866a08921a7c02d069d0e6e19886a50d510e5640187ff04ce2012142c33503020a1468043518b1e0ea429e41bd8b422f5c0de426189220d4210bc21704c106f65fb822f080232541ca81bc8123124c04888ea86ff0e6c66640918926024443e42b381ea12445a5426189222452048c261092612444868915030203d40488f7684c3124c43e849311960acc249826106fe0194487437f8d1e23f2130c2b300060d3c249851904c10ace249849105650ae618c8eb8856700140168915030215f411588b2843f05a4450410f816a019447c810f016a30e421d843f002a232a087c4910566043c05a8c39057210ec4698e730c72252410f894085731aec05a42b385720acc05a832b802a23aa159c491021e0ae405a82b30876120430388f51bca23ea15cc8d3016a0acc21f843a856730e405a410f821e249a132c0e50199043e08780b5892602d211ac0070fcd03c600387e8816b24cc48c80b500c603c205ac491016906567388e811e3502d607888d3016a31a42468195186e230424085fb0c0e185411a83b91d0a0dfc5ef82cd071e0ae41ec4235945a16dc5214195985633041138235090215f40ca81771e3605143f9410582d212ea078c0f1020a23ba078c10511d603c4082868f15da0bd4692410581e204144694261890e2ebc7468ef6842b05a42f440f1842a03c44774215892203c447580f1042a30dc46085d9163508560788c6911d9072e30e8924832b001c70840f1842a234a05bc19504c22fba05ac93309260acc03180b511a60acc34780b7087e23a205ac49101e202d40e580b71d0e12041c7860705760c3c76c8b4e81e302d40e588d3056602dc21f805f01e2147c44a40f188022c0c50183b90c0a0f8c2108baf09a2374205bc4dd056502d60e582b3000600c41f38b6115f62d4426e8ef5045612042b785a30c0e185405b80b51cce0e0c1c0845504ca10cc195808b01e10f9e0e588d305661374204843f161216dc19786031766353477041cb8566018c15981cb0d1e24220e5c95107ce234c29d84190ab6072c4574419856614ec0b8895107ce234c48c822d048e017c1e8840d0f1e05a44a2440d8772229a1f3c0610565038e5b480e316290ace49982b307cd102621f8b1c87cf124c6278c69118212441f38b4308122c921f3c3e712321026493869d12950f9e1f38b511dea112a1f3c92907fe0f9a075c45f01d50fb6734804687cf2f345c943d996da314459743cf879e1e643ce84cb09990f3e0bb84cd09a2133c3e241a5868600ac1e681a4879707c41e543cd85ba340c7a981b280d701ac63443c9845e291a1e2ce0d06a10efe1978bca87130b3c13e42d180120b4413ec46917660b0c1da827d07110d0620c838b071a0f941e984650c6d06be16881ae848b07fc6528d3b076a0d020a8c1ff1ce2066c70e809500ee11240ff8e711a7609440ec815104890e561ca80b686cf181c67b8ba086ab0cd464f434b85a210da1a0c22707250c0e19786a3076a32041fc83e70605040e0ff80a7020631746238f5a867b03741da8ca483470cd40d1400f8582003c01d433b86322f42134c4e704d10c262ba8539096d0b2635e81628557178c1168dd885431af46374269866a38e2131c00309d1094e18c8d148447120430a83b91cba32d20f9c4810bf617c40f941af855612020d1cd4d0b1217e2055c1a304d2038c34c804d05f606d405583c710dd068e13982fb036a02ac24987de81c70054467827301c5063e61b888081c70bec0da80ab002a1fa2060c18f11da008600a818f0042094c47740218182063c0108015034606bc071868f1d39038e2438469175e2e5c6ad80e2835f068c060818f000a088c0148c3510f1068e01088c100c200840c788c10182122c46388f103ce30dc43c40c18182063e49380ab815606bc0a380ab04a606bc24780150346046c0108097031e313c5f1816717363ce40bf89c4831f005415e86bf031e27a20d7c263034602ac164848b023600840d782a08593068c01082a1189e0054245808f05920ab60f885e30b8a0ab2164c9f71462079c4ac42ad99ea16644e542a1802a22da0d1c1a304c7094c05541af80ce06ba129c2dd057231c41c7830f1a8d068e00a8d34815702ac29f81a3186a088c52980050052222a111c0211181068e05581a31ca20ab20d1c1a3004214fc111825311a61aac627888c84a7292c35588c28447079c46941a38ba214fa083c17d0d3d02ae29f80ab0346041c2458902820f041c6278c35134507d60be815e820f313c0fa822d020e234a0facaad03ce26920d1c0ab0a7e056c1e2408583e202120c7c1f102fe02120adcc350c7e268c33e8a128157008453840918666121c07a87b90cea0f32017c22d0d1900860108b07015600bc04882dd05720e3c60983b505963e541a58f2e812300840ad802f002a123c0c7804d0bc615e42ee8cbd0121063e08d818f0162109c1238b7d045e10042af879282b7008421f84930c962a72055c0ab004223b2055c0210bc616442bc85dd197a02aa09cc1f10a4d024675a8ab0805f))))) (q (q (q (ReplayFast.packedGroup 6 0x13c671434791d60d1617a889486370d1418d82f514890c2e1d38b14849f0e4c08b40f78962046c041818f041a093c185834701ee192c607896e868f2224342863f068321c460788728617083443c424f86162664607864b12f1073e08d84b10106063c12781cf0962040c0158bf106fe0d0447782878c7e22720f7ce6b14b5073e258810300562fc41bf83410916046c0418347039e23dc48b822d0bae22945f583f91c7625220e7c4b1020600ac5f8837f068212042fd8615079a0f8420481798b8e07bc0f682e90cee2f5c29c822d0c7a148c0dd85d702be0fec2ab81cf02f20a1a204c02b17e22252201ca091cd6278a1e6c4b1020600ac5f8837f0682122c1e683ef8c7e22621e6c48b11d50d1e258810306820d1a1d3cafb05ea28321a0c06303ba0d02127c27f111a21e42448887045a175a041c01d049e020a1c9c2f109c10dfe0a682eb19890d96579863f14310d561168138868f11a41748bb317ee0d141f088a8868b288431f8afa868312a41f843138c962a2213ac64b1185063e258818f04ea072418d831301ee313c19ec64b0c7e27a2189c98f189e121c608831286372c5431f8a3884eb063c25881c9067a0d04627831b090e30441e38b05116a14e413a8e7c868306941e3863f12ad0cf625881c906160c96627848105ca18fc4f98ce1145d0c2e4cc863f12c9063e258805f03920c2c0c7867d126a121c6088313063f192c45b431396222bf452d82310aaa39fa0c7c98f1396271c116863d031e26da185c4b103920b8433e830b06260c6e1e383178c9622d2189c3c711d90c2e33e82e7890e0ba42408baf17ae0b9465e88c285cb2c246708a6485c322341e3887e834b0f1c4c64035879a00d4627802b17e206920e4c06303ba046408b84ed0391020e5ee8f09010606a45d142c783ba046408b84e103520a3c0b942b5856a0adc15d83af05c90ad618b831305ca15ca13fc06303ba388c095831b0bbd09b613288d2849f0ec42d38f0918b607a4256824f0a1509960be868119ba1582129c1671e95038e00a80e2834b3d4c0d24245853e0b8211ac27f118d03c607888ce843b08d446641a780ce09920d0c4111161067e19288d6832b00542a74183820637da0b2c0291af502ae08080aa810707a404141519b56001a0a5c0b5153d043e087800680430bec0104103829611c205ac0b5000d038621c842300c2313420f4035868e00d206fc45d1e31031e11683fd09f902ce18f83af057502c62478f51068a122c16380b705223212048cf770b01010e02f804280e30c4c18b80699e5e0b9c2424059863213bc15d4057873a0962028c1f10c25001e00388d2808b005443e4007800e060c6ff8102800f1244003403b94e231445454007881a024408180df008a02c4049805103fe01640cd8d3b076a08e401d81ff1a76089c03882511ce2015c754866319ae0fe42fa85f9061e37b42d88baf190e05940b1817702ce05a478d8195098e0514003886880af12345b58d0b059e37fc59640518206024402280df081a01c4034842100e21aec516403b83020cd465583931e66089c2fc8d2b182e2ebc33a81cd007600f476084d906ca067c22d826d01c2109c2d5805700a101a60388015068101660ff8d3b1902031c65240458122040c70e80df081a01c402288c100d208741228e5100b101a62068045118202440818e1d01be01c461580b302a212340ff8cc1194a01a412883b51bfe0a541f783f90a56055c129800b081206540d081a709860dfa129cea9165905460388420816701c46158f29066a0cf402c800b01660d541da8e43071e396c167848d144901660388059076a390c1d3830a80b306041c98f330bf2305c2da8d231135011604881031c3a037c2068071008a01640a888a280b338741228e511426094c10f80f4808b01c400a8c2b082e112470080451e520e3c1f28535076a01641e982270b2611cc1c9830f1896284210ec421194a0ed415a821d001632941da807103fe094469d848d080610262d985b9176610243318b6a88430e6c514440398360652185c6bb141d037e2068e2901be1034048810306160ed47218c8107f2100c19a83a7179e2cba185c0df020610340e0830a88072ddc038839a861724144918d711d5108765968b4108063aa206fc40d1c520244081821d081a0244081830b076a390c21080df085d10861d38a7081bf06041da8c8107f201c470080df12a10c2e210830b085f37fc482430b866a060479985f9182e2ebc6d08ec1061510860388c2b082e01147948535044e0e4c482430b94e22a34129c25306320aec12f837506150fbe02c8dec856b024424682b48167060419980b3066606041f78c1f1b6901660ff8058881b040c1f1c0151231040e72881031211068e16a890282073c142c881a3020627247828591034610bc081c43307c6124415e809100c6040c43f840d0d46221a0d1c93311163c142c8843303460c6479f82bb059a0e3c2e6849104c60af404881031b4e228a0d1c491012213cc4a588c10346108221bc2270d2110ce00387f2867b060419a8cc1044e36d419e8392885f0f0c5b3442b890218544f08e1b12ed109e0c08cab007600f426c8c4908b609b463280e086ff1aa40e08b6b10a20dfc5b84421838212040c083350bc60ed42c58579007a340406e8ca5043d1066315844a816f) (q (ReplayFast.packedGroup 6 0x8ca071c0a511a6038c0cc892d03a70a743f4419983321a643f641c382ee322a0d2cf770216210a0ccc1690bc616e408585e30af205a43f282f50fea31bc0e8867d0fb5038e46980e300c605e20c7cf770d0226b2071c0a501c6234a082c5590a1204120a3c4810c0e063c18287b881e3051c5a440e38aea16c40b4855901c6042c0bf87fb09661ff2071c5e30af215d431a85b1092e05a42ac810b1006201418486290bda3b041af819903aa074c32140a591a6122c0528035034a0b74681838f1e9e0b2c1da8c1300fa07d2052c0a50182122c46981c301c601f410d80f10ada08b447741c38916029406081c311a507de40286ab0fed0296052807d091e160449741f58d022202052c8d300c6178c2bc80a5186e123c0e488c117ea11ac7cc41c99a96248a052c5e30af202943288884814b05a42ac8bf50149070e0d28c4f11821204235821d1c2106960c3818b910a079c49b41878aea16c40b4855902161f620bcc6b70c4e1ffa079c5251b022a3a06fc20d00b6037c5ab8af306aa286206fc20d0316313c20c81a4815337245c4407181c201c418c8f3f0576128412f407180b6083403884890152037c57e8a2316d23abc5b240df81be28d458783551711037e27c832f0bf6181c33940a9815223b4494822d0bae248a054c0a901be08b428f85d71145037e4a68687115102a6054851f141213e43038186815328343438b1c80e3083424480a900e22d5c5798a191d5e2d52054ca1715e22d447578b4a80e323ac0e1891a80b701c402d80e101660c643b38f3f0576067412f816b1c0e0dd414c82f7090a118c06f405b80e202a402d81790cfa046c07981e503c6073407088ef062608b419e820b02ce0f7c5f185c903d6056414a80ef02ad05e603880a900b619f40bc88b50c9623b20bcc0710152016c33e8179078e09d20bcc67d09020f1c172405b839205e413280e10236263c4e0822d090e2ebc163846902c619040b38115033a04642e48df30256352418e805b09ca336c7af41c98392077e13289be839330d41f441c387fa0e64303861508a5069618b8af0831706940c58265134d069613289a8831709941e389b4827309944c540a980e2077408c80a903ba382c5f88f671c3207f405dc2391e3902a60ee811b00be093c27081f70152070c03d80bb012903ce08c805f17e219f47b3824e81af0c747b04071841a01c406b848901e604e433e8935031608b42eb892e831b10f46a0418b961e2bf452d817f077d04e6244813902f208b42eb8b65186a27120bccb69186a272a079c071041a035c24480f302f219f40c5822d0bae22f46a18922831723d427c860711da061e1fe86a082f304e411685d703ea221a09cce0f027213e42fd860705820b3415b830f1afe23b209cc995186a2c0a079c0f30cfa04e40bc8f6d0bad05e65498d4316f104e658e82e509f103ce4468c35125101c6081805f01c20c6479f805900e20aec0ce825f08e6386425580f31b66045a070c3b117ba169c7848c5b03d218346ef82f881af0834487848900be246c475822d01ae19f431583990c0e18541c0838f05760c3c223818f1c5a2e9c5a540d7845a07d443e40838106083404c80d701c203dc31f8a3281ef0bd445040e1961a0bd450340d7943618fc57a40838106083402f8c6901c2035c11681f513ad01c603882b705760b8c79740d784ca2762041c20d0132020c07b808301ae04e41e3814785ea289a09cca1b06aa2bd207bc0f70cfa05e40c3408381060d1a06bcb0d06aa28ca062c9c3135a26ec28f895c81330264062831918b602c2062c099018a123c01a8139068e0384116815f03ea035a09cc11b01320314245803500be2fc40a3802d0a9a093c0e6855d01c1031603181df0162072204cc099091604e410680c50316123c627818d050e0c6a0c6cc4f0236030418582e70006073408c811709c205ac1bb828b031a34f20c5c1a503160d54132898e834b062c1aa82650349062e0c5822d03ea21c20c5c26512a5031610680c5189e062a09cc09903920d1c07b8c4f0a9a0d240bc813914650d2658083c716190d1e51f863f1631063e1fe83008133122c02f8bf1028e123c0c780990cfa046c12781dd039a0c2c19ec2ab06372c3c2518a5a8617046c12781dd039a0b9e15588f10902121c2348baf172e07bc6708e6b160507be409829b14c1026608d809903de073c163c22d020e10c44e241ef839e08b40fa822d078e10c44de41cf88d209945cb87f7132a0a6c4c8418f8236122c0a3805f018a19f412781dd03170b9c1898b14818b0994446409980be077408b84e1044207dc0e18095018a02620c3cb0d0c962a0a0bcc3c7062e2c0207bc0f704ca270a07bc3c704ca26ea070c2651325020e5c28b731632350c1328a8f0cfa2762027c11b096209b44698083031e073c07b811b0962020c634806100562fc4163804f067a18fc325817913dd013e163804f041a31a40308e0b00562fc401a85e30af203840c381ef1d85061e2f18579030e0bd4201418795ee39ac52c40e19c7638541a480e108c636dc0bb818b030e0a54701812b0ac10b1e1068c6900c200ac5f88035061618fc32589f2809f046c2588083058e00ac5f880350636013c1438347045a175c31f817914810d1e71d83f9045a18f448b8beb1149013e2348bb3068e0d944188b0b140a) (ReplayFast.packedGroup 6 0x13c74a80370a85000600c88d3000224d435588ee80ab2c3c1cf88308003000449383c708960ffc62788c28003234c0548c5b061e178c00080548153006446980a9125223b411681ca81530f1c328888c809f2d841cf884a8033013c02180bd11a602cc00c83191e7e0aec12f807d80fa029605b8e070522152a03ec76706320aec059829907f20e3c29d8bed00f90066027806311a6006405285e300fa30dc2bc88b7126a39ac49740a5814a178c2bc8f4703922304735846b1251029605281e705c10296328888280330064499407d9102079c4954019809e234c08d85e30b8a01f415e82f5127a2f9c0f588a7124e02e400c87f280fb123c48c405590fe14944464001806e0002027c043009e0c6415d838f017a316402c80b10a760d3c469805500fa02946d3842a814b020c098886a80ab316414f80550bc6212c23780cb1029013e469804f0912029403184870b6a02fc03e8c59186e0c3c0e880c501522d9205fc4870b6a01f462c830f017e03166bf891c817f2d941e189c4814b018c17482f517ee02941758c591a660c3c1c780bf186e07441088e1b125102fe24385b5010604ac67280bf1afe226a05fca290786257a052c2d70fde1f9c34e87f48107178c2e2852f1e62221a027c04f1b0901f603e81310fd101f6297892e809f01f42448d33071e122c0318083186e013a041c48b1236243443e8193122901f6469848b09121f94098852f12290156098856102fa21f2027c62b17d9010e0218101009e020a021c0bf00fa010c02a80a511a604b40c5802b17e203dc48940bf91a60154021807d017e31a40308f6d0d2102fe2f185b90ab205a444186111e8a1a440db887880fb010c02a80a511a6018c03e8c69031501f60318c6900fa15640798133138101f60318c6902d215642f1857901e604cc4d589d318de25c40168c0f0446256a021c07d05d6169c02a8043018a02fc05288d3125a04bc63480610a9a23cc30e894280fb031402a80a511a6038c42c85750b6201f2071c5750b62069417a80e3020a00ac5f886991011041634c87fe81c700dc60240c5817e015405288d30ab215d432480c505d6316469980430b4e0c3c1c780e30212041463480611eda0e8447741098ab20bd40848c6900c22fb44548401111d04264a9896504ce2582071c1f518d201846f040c582d2178c2dc810b10ba05a42ac85e308d216e45d9810b018a169c166818710923a140158bf1101d03160cc82f5018a00ac5f88807101a099c40840c5872a1fda05fc055014a234c03180c501c631a405f89c280fb01f408540e3817a038c0e940c580c603140848c69008604be0c782f512ba087c3404109818a018c6348178818b02f406280e385d63164699830f075605a403185750c9212e407984e50256086425740c580c631a40c3405591a6015406280e3021104b658686ab170904264a386ab11e5038e0b485750bc615642d885c501c62f9c7a28691036e03c443c40e38ab21a4407180f1989e3db2071c9d3045a2642062c055014a234c084892d11a6029402a81091242234c052805501e204242f185c500c6046c49b81e717ce07ac0628c37128e038c45d40c593b202e40624109817a04240798133125504260b480630bc615642bc80f3026604b40978911028e3b04348858102f604220a3cb6f137231bc61b88b4821305a449f8c6f1eb208a41948109186e22e2084c9cf0bce0c22078c0f100aa029446981090aea16c40a38169021620c4355885e8213015405281090762169c62d836f05ee11fc1f98474821303c402a80a511a605c42f185790aea16c40b48559021607dc0cc810918de07144278853196620ba0e2c6910a3e08b4403867d1025042641c886d1966219a078c055014a234c0788109028f2dfc42c8b5300322d8a084c21b01e715d42ef85b10d2207ac0e2810881e302f40b881690aea178c2d885c5021603cc427843701e103ce0b485750b62042c17486770bc615e42e28ec10d222fd40bb822701e2218c4338861061214e47ac84e50bee1482078cbe71e8a07ac0e68f1c80ab015449680f10902181c1748bf700aa34cc1c78c59061e051c62781d101e6386c5b9414780aa03c462c830f014a051a02ac05501e20bac2d38c59061e234c0b485e30aea15e432481d5020a313c0e88ead18de2c520eac05501e2234c1748bf70bc615e4699838f03aa313c0e88ead1b8e386c58441d591a6015407882eb0b4e029424b8c59061e15640fe82f51a660ebc63d83230d12107c1a983730d2207547af8e7483fb05a42ba86490972120430385e30af207f43dc8ec106720c020fecaf116a2099c5a641f59362262c13389b48333211c4168267109503c6469805501e22e0c469805501e205c616b87ec81e315d42d88169021620dc355886e80ab02f402a40e38802115a02ac0e318b234cc1d78c7b00d20dcc1a9841f05d61a24187817100c606d405288d303ea015461b81d101e206645b18dc9170906663488231126903c60cc821101e107d60718c591a660ebc63d806906e60d4c20f82eb0d120c3c0da80a511a6075403e85750d02192408289c283ab316418781710332051e2f181470af226ec7cc8ce883333164187800d092e05a42ac85e30d2208542ba85810af2092c3248161097205ec27583d50caa1ac4359860b0bc2113c28e83370422))) (q (ReplayFast.packedGroup 6 0x46200dc01b1265009e00487e88037006c02880271a1e06d401080090bc615e42e2848f1ab621aa013c01b004e01440008c4f036a008432581a10b21014600d807300e201442478f0b1b46178c2bc88a31d6a223a028c073003601c4000807b00a2385c5d4834307f2104c0a982cb06ae06cc1da809b086a0e0c0e686170bba120c0dc40518002046c24780c900a101ee03d8e1700563c1c5d48343082609e203dc59108d210a42038b971d2d01ce00d8071091600040da80c100e6283c59583cb107501460288a1280e3006c02f807100e631a42478c4d1296222c16f88c080e706d4060825c80e3000447f801b00be0004634848f189a29c459f82df13450166178815880630b3c05e8c50803701cc1f7811b00b2006c00e80730002017c0188071169e30d4174864b1dce2f5c4d9884900f607342ce81bb03d6023c53e407180be31a4038407b80be382c053811900f601fc0b68e19166e110c1d983e501ce044204bce19022901ce00d8059036a046c039809703c618fc132864b0132028c6cf8c51064e0ed451b89c9150e328c13b864e8147192c132863f1502270433e8a308133178c2ee864b04ca18fc0e6868f037606e411381eb114e222c04c88c0812f12c408b81190256059c5e284690aea18fc32585df0ac214bc5d98641177607ac0f68177012e367c1678c5108a2127424d83dd06b2322432a86590c1618942bd8337077602fc2874073800201cc2f1863f04ca192c2ee81cd000206e40dd8a130b52268c53881eb011f089c04c4073822e0464095816700e5007678481e90a82004428283ad0292055200dc01b003a2f7478481a903d2016431f864b13ce076c0b9828f0449006e00e80591e1204ac5ee816703d213ec0478bc50bbe11a42ba84810c7e1584325852f03d607b45d98641177605dc76f80971b3e0b3c628849d00360ed42868507071e0aa4051885d18ba28da051c3b70a1e19ac3058f7117d9025e4e88a3d19162a2a047cf0902562f740b3800100e72f144d185df08d218fc2b0864b03d62ecc5098177191629c200ec01d123100c60008b24803b02dc04780b9011e00c402c801d016e13240398575177611a45d98b6717022e0c1888d9f19ce2f2415483290c7e028a039c5751776121c2da84691766025c6cf82cf19ce0edc03980bd171e02fe5fd839105fa0aa205ec36106fa2f22039cb7b07222fec03982a8812f2e2c5c68b6d1bd20e4472282bf06c1023e05b808f012e24ca047c01d016e121c2da808f13922d9c30f8b82811f132404740b780022422013c001010d007602c801d004e02e449e8d9f12960cbc4934027800202f405b8b34803b009c00e40b98c7e192c634868f1b9d016602c8f0903d202e402c8f0917ba07a42528f010a0902f659f8b2f0d2e2cf205cc541094a141202cc48900b102ce684814d1865025e785864b04ca0d02047c4870c7e09942da89d7137e27746f483911c8a0ef41b0408784ca268a042c10304e2060c08680870229016602c808f010a02cc5c3811b017a24740158bf1012e3272059c0b90d1e175c113822b017a31a405940bd865e343c27c85fb0c0e0b041518d7e810b000459a8001016e2cfc000817f0bae089c11580a9065e021427c8a7106ce284a05cc64b05d218fc2e38bf7148607ac5c88a91072e326205bc00100562fc42b88e5f0b8a17746868a12816722d4059863f113502ce5d083f917f62492054c00111fd026601481a701ca030a013c001004e00d6132864b12ed009e20e8eb9005a3a4c71883c4803b077c2f18c350b8a15e46ad89da800337fc00e85d10001007605980a90236000400e820d016e009c01a848f0132073a013c20d004e02a447540b3816602dc05c80a9041a009c05f80bd091e2be205fc0c1189e2bcc2358a58817b02cc05b80b9015208346278469172e02f42358b0f16160a6c41840bd83de297205cc0a9041a009c5788aff018220bc09a852f093102de05480270916083447540b3816e083405980c10152123c0e740b7891602ce054820d004e2bc461a898a81630eac16d40a9811e313c052c64b118102667a780991a060b7415a83af0596104c26d40999ea63d4418c8f2f08260c1a047c265111501f632588b280e309944d9405988d2178c5cb85791ab62452013c001009a234c106802711de0834013805900e200ac5f88223141501c6106802700b20d1433e8b0700d311ac53140439ab627b2013c059189e00040268043004e292c047846b1565010e02c804300562fc402dc64b0c7e27c2021c317063e350c460401d8086007202cc059111500761d8801d1e590166000804d04d901561328878809f0a240f281828087169c2538f08806f04e4325826512d900066ff80008033035c03440018236010c25880b30002038404c805b00e2006401b83190ece14ec1a78f3f0576067412f824706ea029417b84850532382c23084631c32081c6ee8282806f010c00084b10132016c01b8287003223ba01bc043000212c404c805b0032037c01b863f05d2178c1328bd70af2013c1c38324809f255c1e38964806f120413282f51406254c67089e31d5630da00cc20d0003234c02180b300020c6479f82bb18b6097c03e800100860c6462d80b1003214ec469805918b200dc49a80550a2224ba01bc037009e08b416b861d0fe1013e11a8c04806f) (q (ReplayFast.packedGroup 6 0x4132802e80ab0cc41998b2280a307c42b4403380662cda027c1e305e2045a013c20d004d00de01b8590805f101c74a4027805e23bc0178027009e31a4325863f1b9d013e017801b009e0ab44ac81071471013e017802700362fc401685e30af222047b68c08805700ac00481ae806f00243f2402f816e00bc013868f18d207a4028888a805f00bc038802f004e00dc00d80010bc617140278c690c7e192c126404f809e285474b89a4809f041c2cc81f112a900de01780270036000402f8c6917e200b41fa82e90afa05f44d281bd12d500be01380370d1e009c634801b1e1600bc4388107115100be3478027005e31a400d800117e2029c016804f1c8a0ed407c847908f60ecc12c404f8d1e0ba402789df037a25d2027c107129d00be013802f006f1a3c6348054805f009c3478c6905f6000417485e3090209943258bd70af217c4203888907222fec7228dc1055e113421683db06ba0e1c2024027804e3dac01b88ef004e2f740b3802f0036013c01bc08300e6009c784812b17ba059c08d8bc5006e0ff402c868f179200bc03d8e0b018223c443c88f311d638647748e4d0bbe22bc44a81eb01d23cda03dcf0903d21384110807f071e23c42f587e080b300dc0138bdd02ce000401788e8806f006c47d80271e1204ac5ee8167178a01cc00d807b0c9600dc060893f111a246c4618e4d010a314201bc02700f61a3c784812b17ba059c5e28073035207a400d8001023613842bb805905160a3c11085ad048601fc1c780370bd624fa01bc805006e204203dc0271e1204ac0418bdd02ce2f1400d8001134a01ec04d84fb0659026e00d8001189e29a203dc01b000201ec4d240738106009c0f48d5702063c240958bdd02ce00045e2807307fa00bc2dd809b1792029443c88f3005238642b280e90145029615088ae8137009c0f48d5700022f740b38073005e16ec784812b178a26241508c4f14ad01ce00d802703d2355c00080728107009c784812b17ba059c04d8bc5005e26342f1857918de020a051c1771045026e00d8928813308b4047c2e90bc62f5c2bc8cba8107313c45a404f96d2006c58a864b186a02644e54043891229ba013c20d004e013c47b801b11de23b465f88fa804f013c01389310036020a013c04f0086023c5b3890f0182009c6874099989e2a22047c01b0722023c7248ee7123603043fa408f80362434494822d0862123c4914043808624c400d8043009e020e49282a7129d010e027801b01060994325863f090e2ebc45b89351102227401b8ea5008605dc49587950c9d020e00d80010722020c7248c351d46393c31f8e45118615dc4468085832e22a2041c01b125208b42cc81070c9618fc240815f03d621fc45a889b0bf6070a03dc00100362c9c0608c4f0aee063453940738aee1642027c001120e01c400d800111fe2404063890a80870394014804f010a090c0248041051a09bc1b6815700b900de5d0802901ca069c06c841f08ba3c640754033815e0fc200ec2cf1e79006e00d859b003600741c280651f1e005401b80330036019400e8e01076a0e147c7804318a2178c13285790bba264465e89708087006c00e8065070a3e3c00085e304ca15e42ee8989197a25aa019c01b003a0e140328f8f002a00dc081801b003a105c2c7806508920e7428a8e01091212f41da8f8f08d22ecc16182c5059a0c9c79280830256045c1f584ae803b006c00e85e30af211a45cb81dd1cda07ac6b5822700f5007600d8015003a23ac00e801b002a00cc61a864b116630e40224033803600545a7801d803a00cc476801d0066006c244804300ca178c2bc88f118a207cc6cf83b5061e0c441938c67071a0e7468f88f309e2131426081670a52138c0b04043803a01c4019c01b091202946b183b50066010c6288c3518722742021c01b1ac600cc1da8c51003612241328c39137100ce000815b0151007600e801b002a11a42f18b970af200cc6ad8af6806700542f1857908d22e5c132864b0c7e00cc6ad89af0cfa2872019c55314f5007600d801d0066010c6b183b5002a11a46288bb3058a30e42b3404388d2178c5cb85791ab622f432588f48067006c03280010065007600d8065002a00042348bb30066010c6b183b5058a007461c8e0e803b006c20d806505a20ba43238469172e099400e808f071607342ea8d57191e01cc0bf867d1001010e00d806505a2178c2bc8469172e356c47a8469172e178c2bc8d5b04ca192c0218972806700cc04c863f11da1aec575409984ca026435d89a10cfa284204cc1df0cfa283a047c553129101ce31f85531015010e2348b970bc615e46ad801b0c9618fc40c8137008500ce2f1857908d22e5c6ad803315d500761d48efe8037083400d88ef00e600740ee8c1d044e1a3c047401d803a01cc00d80550d1e31a40608ee70fc100c66d180c0803b083400d88eb00620264039801b023611a42f18b970af2356c04d801d090217c447888f7017e367a04dc48911e900c604c80730d1e006c018809b15ea3adc61b8a58813701cc00d82a511e500c604d88eb01460cc44c980311321028e6cf82ff162d026e2f1857908d22e5c61a8d5b0912265204cc09900e61a3c634801b11d9026600d805480e709fc039408f8bc615e42e281c703d601ee0b18167022501ce00d807180022bb2028c11704a6) (ReplayFast.packedGroup 6 0x1234020868f1b050096030805f006e07c4000801700821a3c24580830c5a299a00bc05f006e07c432e8125024612040958177006e01041dc805f03e21a3c00185fb0b2e0b0c6a68379011a0b3419380dd0072027c00b8049004a1fe202fc0410d1e018c02f8aec80cb00dc17a804080bf010402e805500c623542498ef880bb0bd401b404180ca01042e9805d00be10fc528404180be01040a5405f8ba600dc0408001000a01845358e511491017605a804180061d5c18f85d2806f017c453403185260a3c0b98c26805b001444940299f02067a00dc2fb036a03043ef40198296005454d40138026123405788e4802702bc472806100260e147498eb9062a02d42498031184631a411b80d508da0982009c4930026043c08d8067006e0064630813f092230dc0ba80751116006c1fc802d17fe249a00cc013021e308c009810f00ce05b401882950082124400c816506da00a2020c013021e00c402e8029092200663498018806f004c08780310081006603380130236043c016888b003200dc018816700da0ed46b18487175e006420585711a022cca036c013021e05b400c8c4f014600dc1da809d01ce04f40c8812880cf004c08780190b222ed42b5403182d60252016c02d0926006400980311b46170c46d402d91b2004c087806d0032026c11e808901260464055802d1b12124403c801a805b026c11e80890282308c14682890a26046400c8bb505e601845a7802d01aa019c06980ed07a201d403c83f70561024e04d808900c201b400c80930157106c0554093847a14cc29a8093050230f444540ab87f2107458f8b4d17f62d12049c167097e3ae41594089984600442a081e9075a123428b850480db313c687801300da043c04d8491047a00644458089027e31840ba807500360fe45e7833316bd02267c188fc80db006447e8089061e01b405a890f01260504488409386f602d45da8c430fc9022677d891700da02d44878bb507221f940a085eb122101b60098d89091a043c1c78911176a17ac3f2401980260ae400c810f00da000446d8089012602ac46c40938112004c00c810f0572000446d806d157a0304139882681130064469406d8002004c00c810f0572236c62780c4803337fc00c800511c9006624880188083308c11b40298052062402040198926026c11e8061186e222c00c8469090e0f0c32685b5122a0ccc6fe83f90a6a15440c084d88033018461b806109260ae44458b770bc615e46808167022a049c5a78b6703820ed405e83d8802701b400c8013092230ac04980970169006602a8093047e307405a88d7012608fc60e80b5198e238c2798089185231040e688dd003214dc30d8d5c803314cc2988019098209ec0d6816e8113024c11f8c1d016a331c187805511c6235c05a819f09e6236c61481cd047e02241fc85330a6e23741c886671ab9022605a819f11ba17bc46b4019898e130c1b88dfa802730a46208213047e01b403d80890a8a004c24a8019082a0322009cc29188208fc03d80890a8a084c03680b1018e004c24280c98a6a08ec00d8c7f08ce082403a8110818f0b6418e82b6818b0f0c43b40c380aa2af2009c749002502fe0a88007027e31845da849101a2095c1358128817b0274073809b9846386404d40bb80aa21dc10680068173355c1eb8d08815f00142e840a983f602ea04bc1d7091a02a404b409b81360452051c1f90145025609d811480cf019c11b82950402039c04a80cd00ea0462056cad90d1e2b22054c13b1c3204f42a38df0814b04fc71140a38402386204dc13d1c32333a043cc231c320462042c0011429020e0028aa5009a2c9a03fc00b119501f60cf859080f7015424888e480e3019435d405580aa394405b405b816e394400288cb016e015e7148055800a234a027c1d90529011647a87e10b0623c2021c12b0a9101060748040807f068c3f1403785860b142b382cf19c61fe402a883a806b0734155402f911631a449340278d1632bc164401b8a6a31fc0674005804e166c01b8027002a00040028ae5003600040138015164e192c0838a671872266a002c001000a00dc4744005800200dc01a802f1c16009c31f8265008630e4002864b13c90016032803f0009010e000899d0c96056c4b54037806e23e201fc11b08d22ecc01f81eb0406177c077812b1e323324672403f98ba055c1da803f05860b347af403b815a015a01bc037004e0054325803b187229f201dc265008a009a01bc027007600dc61c805a806f00dc01dc02f004e029c0218c3900ae0054000864b0aa6013c71e812b0bbe07ac30c803a80af019423f8056803f04547018c83003d013e24488bc80870e94095814d04ca177c0f58c5d076a31444e840378c7e09944384035804e0194634819b006900be000802f15da00bc01b832b004d00de01787e100e6009a017c001008618fc50980010236009c01b801b0086178c2ee802f00ca19f402783f519961382021c04300e2009a021c027005e19f400a807d0002009c00a802f006e19f4032864b0c1e068413e4037800200dc021863f1425010e01b802f0036000433e83f50002192c2188042806f01ec0138015006e000432581a11d2901ee013802f0cfa01c600a80710c7e287c039c06505a101c631f880e805f0004017808680b3005450f402f805e009c00a8036805f)))) (q (q (ReplayFast.packedGroup 6 0x1e46a80038922000c014802b0039000e02a802b0016237c015800711a637fc0018062800f166c003802b0052015c01f4029800e1234014402b891a001a014c01516be0224002800b002a0242003c00707c5008e142804b0b95005e02288ec800f37fc484893d000e005c00ec06b00aa235200bc007059e008c00b88f51786007443c804111d9005e003810f053e006400b806c800f008c0038059124d001e011804100aa0b3c05d8bc311c2001c03980a50fdd0076188801c8047024c2cd80930046002c47985910032024c14f80179f0604fc00b4023800a237c005c027092237fc014800b11fe008c482402980160cec484402387c60c0c011402780aa2392005c02711a6002c03740278b36008e01180150052009c040802b000a0264569402b8052009c6ff801500560154561402b8052005403f8590804f043c00a802911d6008c0148015004e13d40474027802a008c0148027027e00ac6be4027803219f44458037002a008c6ff8029004e085c2bb403780520054011802b845a246a014c053006e00ac00c810f0052102a01bc02b006e234c00280230132239a015c01500b623541f3810f004600ac5da81670bc61a342bc8d0101e2222a015c7e102423e0c1a5888b00560f0201bc0550202043c01b8101021e235201bc02311ce08b430e88e306a20ba2017c22d0c3a238c00c8073055607343ef83a90c45008e6ff8023041a008c0098015006e00e4023813f18c200a401d8ddb00ee00ba023c0230026011c0028066808f008c01fc00511a900e6011848d0912001400a88d900d6235201bc40b007e008c01c8013006e29c43258aec806f00dc04b403f810a008a01cc023000a12440098a4f0b36020a011c8d3009a01f40878037004612447944023821e00dc003849f091a0054248804f0522061401c80230256012409385ff028a06c40e681e11a76131426182f307460c3c190811d1bda0e3c01f83cf120a315c4694039893e02840d584c500723c5a011c013021e00dc003804f030a3c6c03c812905260a44248849f091a0054030802302ba011c19381951b8a117c1a6836b06420cfc2628c6702ce0e3c01981cd002a0194046890311a2017407e408d802a0b5404688d314f223f2046c0fd1d12232a032c0150fd61f9403687e280c3005428182ef08fa0da41f6403f807e01743f5881d0fde1f9c23b87e480bb0b546b3404f8922043c01b805d00ca0184027406b80ae005424a4057811a015c03540939c52234a035c08d0032024c46980950b2201ac04e4095891a236c04a85910126234c0468019013b02cc7c140958126234c046848d0032343c7c1867d029a02e401d8ce511ce0bb422040939ca2023605b8dff0119003e19a8181001d023624688d6810b001446b402f9a36319c20783d2803306d400c810f005e047c018c03118c22ed405f8257051a08140a1402f8032124400c848d036a00641f1810f00de00bc484894b0d5e0cec493402f9f0624f44a58bb5059e059c07a8d45005d01be74a83e2805b06140c482948033239401680190b2100b601688e5000a234c0378e9480eb37fc0cf40678c9622b200cc005002a01fc000814f003101661888066805b01640028893005a12444514059836a043c02a8892805b016401680411b4621c40c0857d0382096c1da8e58805b00b444d407191b6127c473402d805a0214248805900e20b3c6a2894a80e300b4248848d00b201c451d402d805a01d2042c08d00ea0014042408d9bfe01642488071142101d603a8e51112101d60da810f00ea02166ff89fc80eb01d402686ab010900a6246813f1bfe005a00cc01506f600a400c4089802a2362041c64b1575020600a80c280bf002c12a805e80f33d8c07d4075800227d2014c0011549000e001802880db000c1c44033800600ca017c003005d019e00181f280cb000c0df406380060a5a030c00304a1017e001835a80bb000c1074051800638ca024c0031e41010e00183f08083000c63440398006092201bc003185500d6001839b10ed009600288da802f00541b14003800600dc47240038926009400b89110006005c01a804106f600dc56980b500be192c6ea400380f6005c5af8003006e005c020837b016a2b42001c0390006005c0208b5b04c6004c5a7846b14f9000e02f82e917ae121c33a8039008607340dd8227096200e40018d2d0a6214dc2808d3f0969000e273807b002e000c2a88c7f09aa134c0bb8327009206044d94039806e005c020805f0d1e0dec56180b50c96090201ac01700821a3c592807b0072014402e804106f602d400b8b5f00be00d4021405d802e244a028c263002e24341e380408087046408b8167008500e600b88d9006f000402f803703e20014020868f06f600e406d8061155a18b4523403980821a3c012803900be00dc0f88133009a2cec030862d14d900e602f803703e20094020868f007201343088b3b00c229b41178050807300dc002804100be1a3c1bd80db00c22ab41e48050802f017401c8065002d017603280410d1e00dc001849104462cfc3438b2e8073010401c80370772000c6dc8cb507f20ffc193830d11b500e6020868f00ca392a012c48b004a123446c804100ba1234020868f00f600e401b83b9004a0dec056806700c62b12033c041007200dc001822280c7330c7254039804a) (q (ReplayFast.packedGroup 4 0x3409f849318c22ed403d81cd02ce007c445818900321a6c094401f9232008c4a5401d81360a24611801503ba3dfc00e4011841a00442058013827e029c00f40118062102a007c00f1d1d0026004808511a50026469800905d22f5c2438baf004a004465e802a8023001410688d48013234c002802711ce0024009820d005a019c0098a4d07fe2fb45fd838f002100264698005048a237c469802d090e19142da8baf0f720834002802902ce2f7447183911c8a00246c9402982c233f403d88e080130d840048028804f234c013802d8006001446e402791a6009c01284810c2a00b44698027004a368c2438baf000a0e444718bdd02ce31bc456402d9c3600ae0028da3115900a615f8918804f000c00282a711b900860168128803b021c054803280230044471401b863201dc15d40198006006405a8026803301544728007106e23e400ac003014a02d2004c0210012006c2c3400b8952010a003c1dd00a1000e02a80030b22001c0808074800f234c0028003002a001c46d88d90006002c01a4007833600142cd80290c96001a005c0550006002c46f8dff0032001c001801d033e018c46240198006007400a88d711b223140178019000601c433e805f118100a600188ac803b007400c80030cfa22b4325801d803a0774003401d81fe) (ReplayFast.packedGroup 3 0x22d2007cdad0ce22aba006c0030bc617742bc84810b1617ec05a800b001a060419a81c11a0200f41da816701ba04645da8be9039a06e4007808b0fb5003600180b500f6192c0068da307862dda006c11b0d69001e00180070169002e005800d189e01040088b07000601a4477401183d610940068c4f04562302005c003016a02940ff800a801b124c00180b5002204fc5da8c330006004400a80b518c22ed409f800d123205d405f80770036222c6d88b068023003400881ff11f10046006891900160d1400188ee8017000c05a8c2303ba0074005400d800602d434d81cd024e045a004c00911a62424008809b0816))) (q (ReplayFast.packedGroup 2 0x21e400c8b0d162e0bd41698a07002620d200cc4870cea23c413488f4802b21e4349891905820cd458d400f89262464006800711160f0c03d8b071b4e2c6a006cf05000601ec05a864b001a003c45e8c4f110d004600180b5027e3814010400f8006003424085fb016a192c0078011189e222a008c8730082) (q (ReplayFast.packedGroup 1 0x2400388c4800b001447280078926246400180b50016308c00780110082003424680070922005a007c003001e124c48c800d016a1234003807b002a) (ReplayFast.packedGroup 0 0x5511ca000400180b48003040400480050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20145 : (runProg 6 (evenMask 217) (s20145,get4 s20145 0) p20145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h51 h53 h57 h59 h66 h67 h70 h74 h85 h115 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u16 := (R (R (R (R Z6093 u6 6) u59 59) u70 70) u123 123)
  have u80 := (R (R (R (R Z6094 u6 6) u59 59) u70 70) u123 123)
  have u64 := (R (R (R (R Z6095 u6 6) u59 59) u70 70) u123 123)
  have u128 := (R (R (R (R Z6096 u6 6) u59 59) u70 70) u123 123)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s20145 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z6744,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1403,Z7343,Z1403,Z1403⟩,Z2314,Z3660⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z6894 u6 6) u70 70),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1608 96),Z7468,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2478 112),Z3877⟩,⟨⟨Z883,(R (R Z6994 u6 6) u70 70),Z883,Z883⟩,⟨(R (R Z1896 u5 5) u53 53),Z7707,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,Z2991,Z5069⟩,⟨⟨(R u21 Z1164 21),Z7097,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z7821 u59 59) u123 123),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3339,Z5402⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6799,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),Z7369,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2343,Z3713⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z6927 u6 6) u70 70),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1723,(R (R Z7499 u59 59) u123 123),Z1723,Z1723⟩,(R u115 Z2660 115),Z4764⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7011 u6 6) u70 70),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1972 u70 70),Z7735,(R Z1972 u70 70),(R Z1972 u70 70)⟩,(R (R Z3126 u53 53) u57 57),Z5155⟩,⟨⟨(R u96 Z1229 96),Z7133,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2168,Z3446,Z5566⟩⟩,⟨⟨⟨(R Z347 u67 67),Z6845,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1513 u85 85),Z7392,(R Z1513 u85 85),(R Z1513 u85 85)⟩,(R u112 Z2386 112),Z3773⟩,⟨⟨Z653,(R (R (R (R Z6944 u6 6) u59 59) u70 70) u123 123),Z653,Z653⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7586 u59 59) u123 123),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R (R Z2781 u114 114) u117 117),Z4864⟩,⟨⟨Z1019,(R (R Z7027 u6 6) u70 70),Z1019,Z1019⟩,⟨Z2014,Z7765,Z2014,Z2014⟩,Z3189,Z5225⟩,⟨⟨Z1286,Z7152,Z1286,Z1286⟩,Z2219,Z3503,Z5777⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z6870,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1572,Z7440,Z1572,Z1572⟩,(R u112 Z2430 112),Z3832⟩,⟨⟨(R Z747 u16 16),(R (R Z6967 u6 6) u70 70),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,(R (R Z7630 u59 59) u123 123),Z1853,Z1853⟩,(R u115 Z2830 115),Z4992⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z7065,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2047 48),Z7793,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3262 u123 123) u128 128),Z5356⟩,⟨⟨(R u74 Z1343 74),(R (R Z7172 u59 59) u123 123),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2255 48),Z3589,(R (R Z6720 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1411 u123 123),Z7349,(R Z1411 u123 123),(R Z1411 u123 123)⟩,Z2327,Z3670⟩,⟨⟨Z522,(R (R Z6898 u6 6) u70 70),Z522,Z522⟩,⟨(R u96 Z1643 96),Z7473,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u115 (R u113 Z2602 113) 115),Z3881⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R (R Z6999 u6 6) u59 59) u70 70) u123 123),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1920 u97 97) u117 117),Z7711,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R (R Z2997 u114 114) u121 121),Z5082⟩,⟨⟨Z1191,Z7118,Z1191,Z1191⟩,⟨(R (R Z2133 u97 97) u121 121),Z7829,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3385,Z5413⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6811,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 Z1475 21),Z7373,(R u21 Z1475 21),(R u21 Z1475 21)⟩,Z2347,Z3721⟩,⟨⟨(R u74 Z594 74),(R (R Z6931 u6 6) u70 70),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R Z1733 u50 50),Z7527,(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2671,Z4791⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7015 u6 6) u70 70),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1978,Z7741,Z1978,Z1978⟩,Z3134,Z5179⟩,⟨⟨(R u96 Z1238 96),Z7138,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u74 Z2172 74),Z3460,Z5582⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6854 u59 59) u123 123),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1518 u85 85),Z7404,(R Z1518 u85 85),(R Z1518 u85 85)⟩,(R u112 Z2390 112),Z3810⟩,⟨⟨Z663,(R (R Z6949 u6 6) u70 70),Z663,Z663⟩,⟨(R u115 Z1808 115),Z7593,(R u115 Z1808 115),(R u115 Z1808 115)⟩,Z2787,Z4887⟩,⟨⟨Z1029,(R (R Z7031 u6 6) u70 70),Z1029,Z1029⟩,⟨Z2019,Z7771,Z2019,Z2019⟩,(R Z3206 u128 128),Z5269⟩,⟨⟨(R (R Z1305 u81 81) u121 121),(R (R Z7156 u59 59) u123 123),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,Z2230,Z3517,Z5833⟩⟩,⟨⟨⟨(R u65 Z446 65),Z6874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1580 32),Z7445,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2434 112),Z3854⟩,⟨⟨Z764,(R (R Z6982 u6 6) u70 70),Z764,Z764⟩,⟨Z1859,Z7691,Z1859,Z1859⟩,(R Z2864 u64 64),Z5014⟩,⟨⟨(R u21 Z1102 21),Z7071,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2061 112),Z7802,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3320,Z5374⟩,⟨⟨(R u74 Z1353 74),Z7300,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2274 112),Z3620,(R (R Z6724 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6778,Z158,Z158⟩,⟨(R u32 Z1430 32),Z7358,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2334,Z3701⟩,⟨⟨Z545,(R (R Z6918 u6 6) u70 70),Z545,Z545⟩,⟨(R u96 Z1649 96),(R (R Z7484 u59 59) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u115 (R u113 Z2614 113) 115),Z4733⟩,⟨⟨Z920,(R (R Z7003 u6 6) u70 70),Z920,Z920⟩,⟨Z1930,Z7715,Z1930,Z1930⟩,Z3092,Z5108⟩,⟨⟨(R Z1198 u85 85),Z7122,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2144,(R (R Z7849 u59 59) u123 123),Z2144,Z2144⟩,Z3397,Z5488⟩⟩,⟨⟨⟨Z300,Z6832,Z300,Z300⟩,⟨(R u21 Z1486 21),Z7377,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2360 48),Z3759⟩,⟨⟨Z618,(R (R Z6936 u6 6) u70 70),Z618,Z618⟩,⟨Z1749,Z7542,Z1749,Z1749⟩,Z2734,Z4805⟩,⟨⟨Z992,(R (R Z7019 u6 6) u70 70),Z992,Z992⟩,⟨Z1990,Z7747,Z1990,Z1990⟩,(R (R Z3153 u117 117) u121 121),Z5192⟩,⟨⟨(R u96 Z1245 96),Z7142,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u74 Z2182 74),Z3488,Z5703⟩⟩,⟨⟨⟨(R (R Z379 u6 6) u16 16),Z6859,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u96 Z1546 96),Z7416,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2406 48),Z3823⟩,⟨⟨Z668,(R (R Z6953 u6 6) u70 70),Z668,Z668⟩,⟨Z1822,(R (R Z7603 u59 59) u123 123),Z1822,Z1822⟩,Z2807,Z4909⟩,⟨⟨Z1036,(R (R (R (R Z7036 u6 6) u59 59) u70 70) u123 123),Z1036,Z1036⟩,⟨Z2028,Z7775,Z2028,Z2028⟩,Z3211,Z5294⟩,⟨⟨Z1316,(R (R Z7161 u59 59) u123 123),Z1316,Z1316⟩,(R Z2239 u123 123),Z3524,Z5848⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z6885 u6 6) u70 70),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1600 96),(R (R Z7451 u59 59) u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2456 48),Z3866⟩,⟨⟨Z768,(R (R Z6986 u6 6) u70 70),Z768,Z768⟩,⟨Z1866,Z7697,Z1866,Z1866⟩,Z2869,Z5029⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z7076,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u112 Z2070 112),Z7808,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3324,Z5390⟩,⟨⟨Z1374,(R (R Z7305 u59 59) u123 123),Z1374,Z1374⟩,(R u112 Z2281 112),Z3639,(R (R Z6728 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z6789,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1446 96),Z7363,(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2339,Z3707⟩,⟨⟨(R Z562 u67 67),(R (R Z6923 u6 6) u70 70),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7491,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2647,Z4745⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R (R Z7007 u6 6) u59 59) u70 70) u123 123),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1956,Z7726,Z1956,Z1956⟩,(R Z3104 u128 128),Z5149⟩,⟨⟨(R u32 Z1210 32),Z7127,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2164,Z3434,Z5547⟩⟩,⟨⟨⟨Z320,Z6838,Z320,Z320⟩,⟨Z1504,Z7382,Z1504,Z1504⟩,(R u112 Z2376 112),Z3765⟩,⟨⟨Z646,(R (R Z6940 u6 6) u70 70),Z646,Z646⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7562 u59 59) u123 123),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R Z2757 u50 50) u53 53),Z4847⟩,⟨⟨Z1014,(R (R Z7023 u6 6) u70 70),Z1014,Z1014⟩,⟨Z2002,Z7755,Z2002,Z2002⟩,Z3163,Z5201⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7146,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2204,Z3496,Z5767⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u80 80),Z6864,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u96 Z1557 96),Z7435,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2410 48),Z3828⟩,⟨⟨(R u74 Z704 74),(R (R Z6962 u6 6) u70 70),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1845,Z7614,Z1845,Z1845⟩,(R (R Z2813 u51 51) u53 53),Z4929⟩,⟨⟨Z1040,Z7061,Z1040,Z1040⟩,⟨(R u48 Z2038 48),Z7783,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3251,Z5330⟩,⟨⟨(R u74 Z1336 74),Z7166,(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2243 48),Z3559,(R (R Z6713 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6890 u6 6) u70 70),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1604 96),Z7455,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2472 112),Z3873⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z6990 u6 6) u59 59) u70 70) u123 123),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1870,(R (R Z7703 u59 59) u123 123),Z1870,Z1870⟩,(R Z2891 u128 128),Z5043⟩,⟨⟨(R u21 Z1149 21),Z7081,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2076 112),Z7814,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3328,Z5396⟩,⟨⟨Z1394,(R (R Z7318 u59 59) u123 123),Z1394,Z1394⟩,Z2295,Z3645,Z6738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1408 u123 123),Z7345,(R Z1408 u123 123),(R Z1408 u123 123)⟩,Z2315,Z3663⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z6895 u6 6) u70 70),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1624,Z7469,Z1624,Z1624⟩,(R u112 Z2481 112),Z3878⟩,⟨⟨Z895,(R (R Z6995 u6 6) u70 70),Z895,Z895⟩,⟨(R (R Z1897 u5 5) u53 53),Z7708,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,(R (R Z2993 u114 114) u121 121),Z5078⟩,⟨⟨Z1167,Z7103,Z1167,Z1167⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z7825 u59 59) u123 123),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3351,Z5404⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6800,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1457 96),Z7370,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2344,Z3715⟩,⟨⟨(R Z590 u16 16),(R (R Z6928 u6 6) u70 70),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1725,(R (R Z7520 u59 59) u123 123),Z1725,Z1725⟩,(R u115 Z2662 115),Z4766⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7012 u6 6) u70 70),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1974 u70 70),Z7737,(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R (R Z3127 u53 53) u57 57),Z5165⟩,⟨⟨(R u96 Z1232 96),(R (R Z7135 u59 59) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u74 Z2169 74),Z3447,Z5568⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6851,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1514 u85 85),(R (R Z7393 u59 59) u123 123),(R Z1514 u85 85),(R Z1514 u85 85)⟩,(R u112 Z2387 112),Z3774⟩,⟨⟨Z654,(R (R Z6945 u6 6) u70 70),Z654,Z654⟩,⟨(R (R Z1789 u3 3) u51 51),Z7588,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z2782 u114 114) u117 117),Z4866⟩,⟨⟨Z1021,(R (R Z7028 u6 6) u70 70),Z1021,Z1021⟩,⟨Z2016,(R (R Z7768 u59 59) u123 123),Z2016,Z2016⟩,Z3191,Z5248⟩,⟨⟨(R Z1301 u81 81),Z7153,(R Z1301 u81 81),(R Z1301 u81 81)⟩,Z2224,Z3505,Z5784⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z6871,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u32 Z1577 32),(R (R Z7442 u59 59) u123 123),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2431 112),Z3842⟩,⟨⟨(R Z749 u16 16),(R (R Z6968 u6 6) u70 70),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1856,(R (R Z7632 u59 59) u123 123),Z1856,Z1856⟩,(R Z2837 u117 117),Z4994⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z7066 u59 59) u123 123),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2048 48),Z7798,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3317,Z5359⟩,⟨⟨(R u74 Z1347 74),Z7296,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2260 48),Z3613,(R (R Z6721 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1412 u123 123),(R (R Z7351 u59 59) u123 123),(R Z1412 u123 123),(R Z1412 u123 123)⟩,Z2328,Z3680⟩,⟨⟨Z531,(R (R (R (R Z6899 u6 6) u59 59) u70 70) u123 123),Z531,Z531⟩,⟨(R u96 Z1644 96),(R (R Z7477 u59 59) u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u115 (R u113 Z2604 113) 115),Z3882⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z7000 u6 6) u70 70),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1922 u97 97) u117 117),Z7712,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R Z2998 u114 114),Z5086⟩,⟨⟨Z1194,Z7119,Z1194,Z1194⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7835 u59 59) u123 123),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3388,Z5414⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 Z1483 21),Z7374,(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2349 48),Z3735⟩,⟨⟨(R u74 Z605 74),(R (R Z6932 u6 6) u70 70),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1735 u50 50),(R (R Z7529 u59 59) u123 123),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2673,Z4793⟩,⟨⟨Z989,(R (R Z7016 u6 6) u70 70),Z989,Z989⟩,⟨Z1980,Z7742,Z1980,Z1980⟩,Z3141,Z5181⟩,⟨⟨(R u96 Z1241 96),Z7139,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u74 Z2177 74),Z3464,Z5685⟩⟩,⟨⟨⟨Z353,Z6855,Z353,Z353⟩,⟨(R u32 Z1523 32),(R (R Z7409 u59 59) u123 123),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2401,Z3813⟩,⟨⟨Z664,(R (R Z6950 u6 6) u70 70),Z664,Z664⟩,⟨(R (R Z1813 u67 67) u97 97),Z7594,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2795,Z4892⟩,⟨⟨Z1030,(R (R (R (R Z7032 u6 6) u59 59) u70 70) u123 123),Z1030,Z1030⟩,⟨Z2021,Z7772,Z2021,Z2021⟩,(R Z3207 u128 128),Z5270⟩,⟨⟨(R (R Z1306 u81 81) u121 121),Z7157,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,Z2233,Z3519,Z5839⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z6879 u59 59) u123 123),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1581 32),Z7446,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2435 112),Z3858⟩,⟨⟨Z765,(R (R Z6983 u6 6) u70 70),Z765,Z765⟩,⟨Z1860,Z7693,Z1860,Z1860⟩,(R Z2865 u64 64),Z5015⟩,⟨⟨Z1134,Z7072,Z1134,Z1134⟩,⟨(R u112 Z2064 112),Z7804,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3321,Z5376⟩,⟨⟨Z1360,Z7301,Z1360,Z1360⟩,(R u112 Z2275 112),Z3632,(R (R Z6725 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6782,Z159,Z159⟩,⟨(R u96 Z1440 96),(R (R Z7360 u59 59) u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2335,Z3703⟩,⟨⟨Z557,(R (R Z6919 u6 6) u70 70),Z557,Z557⟩,⟨(R u96 Z1652 96),Z7485,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u115 (R u113 Z2617 113) 115),Z4741⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z7004 u6 6) u70 70),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1951,(R (R Z7716 u59 59) u123 123),Z1951,Z1951⟩,(R (R Z3100 u123 123) u128 128),Z5113⟩,⟨⟨(R Z1200 u85 85),Z7123,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2159 u10 10),(R (R Z7851 u59 59) u123 123),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3399,Z5537⟩⟩,⟨⟨⟨Z308,Z6833,Z308,Z308⟩,⟨Z1489,Z7378,Z1489,Z1489⟩,(R u48 Z2361 48),Z3760⟩,⟨⟨Z634,(R (R Z6937 u6 6) u70 70),Z634,Z634⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7544 u59 59) u123 123),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2750,Z4808⟩,⟨⟨Z993,(R (R (R (R Z7020 u6 6) u59 59) u70 70) u123 123),Z993,Z993⟩,⟨Z1993,Z7750,Z1993,Z1993⟩,(R (R Z3156 u117 117) u121 121),Z5194⟩,⟨⟨(R u96 Z1247 96),(R (R Z7143 u59 59) u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2183,Z3489,Z5761⟩⟩,⟨⟨⟨Z385,Z6860,Z385,Z385⟩,⟨(R u96 Z1547 96),Z7419,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2407 48),Z3825⟩,⟨⟨Z669,(R (R (R (R Z6957 u6 6) u59 59) u70 70) u123 123),Z669,Z669⟩,⟨Z1828,Z7604,Z1828,Z1828⟩,(R (R Z2808 u51 51) u53 53),Z4914⟩,⟨⟨Z1037,Z7057,Z1037,Z1037⟩,⟨Z2030,Z7777,Z2030,Z2030⟩,(R (R Z3234 u59 59) u64 64),Z5301⟩,⟨⟨Z1322,Z7162,Z1322,Z1322⟩,(R Z2240 u123 123),Z3525,Z5858⟩⟩,⟨⟨⟨(R u74 Z491 74),(R (R Z6886 u6 6) u70 70),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1601 96),Z7452,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2457 48),Z3868⟩,⟨⟨Z769,(R (R Z6987 u6 6) u70 70),Z769,Z769⟩,⟨Z1867,Z7698,Z1867,Z1867⟩,Z2870,Z5032⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z7078,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2071 112),Z7811,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3325,Z5391⟩,⟨⟨Z1381,Z7306,Z1381,Z1381⟩,(R u112 Z2285 112),Z3641,(R (R (R (R Z6729 u6 6) u59 59) u70 70) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),(R (R Z6791 u59 59) u123 123),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1450 96),Z7365,(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2340,Z3708⟩,⟨⟨(R Z563 u67 67),(R (R Z6924 u6 6) u70 70),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7492,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2651 u50 50) u51 51),Z4749⟩,⟨⟨Z936,(R (R Z7008 u6 6) u70 70),Z936,Z936⟩,⟨Z1958,(R (R Z7728 u59 59) u123 123),Z1958,Z1958⟩,Z3105,Z5150⟩,⟨⟨(R u32 Z1218 32),Z7128,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2165,Z3437,Z5549⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6840,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1505,Z7384,Z1505,Z1505⟩,(R u112 Z2377 112),Z3767⟩,⟨⟨Z647,(R (R Z6941 u6 6) u70 70),Z647,Z647⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z7578,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R (R Z2759 u50 50) u53 53),Z4860⟩,⟨⟨Z1016,(R (R Z7024 u6 6) u70 70),Z1016,Z1016⟩,⟨Z2004,Z7758,Z2004,Z2004⟩,(R Z3179 u64 64),Z5202⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7147,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R Z2212 u59 59),Z3498,Z5768⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),Z6865,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R u96 Z1558 96),Z7437,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2411 48),Z3829⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z6963 u6 6) u70 70),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1846,Z7615,Z1846,Z1846⟩,(R u115 Z2818 115),Z4935⟩,⟨⟨Z1041,Z7062,Z1041,Z1041⟩,⟨(R u48 Z2039 48),(R (R Z7789 u59 59) u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3252,Z5333⟩,⟨⟨(R u74 Z1339 74),(R (R Z7168 u59 59) u123 123),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u48 Z2247 48),Z3560,(R (R Z6715 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z6891 u6 6) u70 70),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1605 96),Z7457,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2473 112),Z3874⟩,⟨⟨(R Z773 u80 80),(R (R Z6991 u6 6) u70 70),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1871,Z7704,Z1871,Z1871⟩,Z2946,Z5052⟩,⟨⟨(R u21 Z1159 21),Z7085,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2083,(R (R Z7815 u59 59) u123 123),Z2083,Z2083⟩,Z3333,Z5397⟩,⟨⟨Z1397,Z7321,Z1397,Z1397⟩,Z2307,Z3649,Z6739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z6747,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R Z1409 u123 123),Z7346,(R Z1409 u123 123),(R Z1409 u123 123)⟩,Z2319,Z3665⟩,⟨⟨Z512,(R (R Z6896 u6 6) u70 70),Z512,Z512⟩,⟨(R u32 Z1636 32),Z7470,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3879⟩,⟨⟨Z897,(R (R Z6997 u6 6) u70 70),Z897,Z897⟩,⟨Z1899,Z7709,Z1899,Z1899⟩,(R (R Z2994 u114 114) u121 121),Z5080⟩,⟨⟨Z1180,(R (R Z7105 u59 59) u123 123),Z1180,Z1180⟩,⟨Z2122,Z7826,Z2122,Z2122⟩,Z3357,Z5406⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6804 u59 59) u123 123),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1458 96),Z7371,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2345,Z3716⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z6929 u6 6) u70 70),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1727,Z7522,Z1727,Z1727⟩,(R u115 Z2663 115),Z4774⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7013 u6 6) u70 70),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1976 u70 70),(R (R Z7739 u59 59) u123 123),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R (R Z3130 u53 53) u57 57),Z5168⟩,⟨⟨(R u96 Z1235 96),Z7136,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2170,Z3449,Z5570⟩⟩,⟨⟨⟨(R Z349 u67 67),Z6852,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1516 u85 85),(R (R Z7397 u59 59) u123 123),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u112 Z2388 112),Z3793⟩,⟨⟨Z658,(R (R Z6946 u6 6) u70 70),Z658,Z658⟩,⟨(R (R Z1791 u3 3) u51 51),Z7589,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z2783 u114 114) u117 117),Z4881⟩,⟨⟨Z1023,(R (R (R (R Z7029 u6 6) u59 59) u70 70) u123 123),Z1023,Z1023⟩,⟨Z2017,Z7769,Z2017,Z2017⟩,Z3192,Z5250⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z7154,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,Z2226,Z3506,Z5785⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6872 u59 59) u123 123),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1578 32),Z7443,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2432 112),Z3847⟩,⟨⟨Z761,(R (R (R (R Z6969 u6 6) u59 59) u70 70) u123 123),Z761,Z761⟩,⟨Z1857,Z7688,Z1857,Z1857⟩,Z2840,Z5000⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z7067,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u48 Z2050 48),Z7799,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3318,Z5361⟩,⟨⟨(R u74 Z1350 74),Z7297,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2269 112),Z3614,(R (R Z6722 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6776,Z141,Z141⟩,⟨(R u32 Z1418 32),Z7352,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2332,Z3684⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6900 u6 6) u70 70),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1645 96),(R (R Z7481 u59 59) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u115 (R u113 Z2605 113) 115),Z3885⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z7001 u6 6) u70 70),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7713,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3052,Z5087⟩,⟨⟨(R Z1196 u85 85),Z7120,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7840 u59 59) u123 123),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3394,Z5417⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6830,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u21 Z1484 21),(R (R Z7375 u59 59) u123 123),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u48 Z2350 48),Z3756⟩,⟨⟨(R u74 Z606 74),(R (R Z6933 u6 6) u70 70),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1736 u50 50),Z7530,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2674,Z4795⟩,⟨⟨Z990,(R (R Z7017 u6 6) u70 70),Z990,Z990⟩,⟨Z1988,Z7744,Z1988,Z1988⟩,Z3147,Z5188⟩,⟨⟨(R u96 Z1242 96),Z7140,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u74 Z2178 74),Z3465,Z5689⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u16 16),Z6856,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u32 Z1534 32),Z7412,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2402 48),Z3820⟩,⟨⟨Z665,(R (R Z6951 u6 6) u70 70),Z665,Z665⟩,⟨Z1818,(R (R Z7595 u59 59) u123 123),Z1818,Z1818⟩,Z2796,Z4899⟩,⟨⟨Z1031,(R (R Z7033 u6 6) u70 70),Z1031,Z1031⟩,⟨Z2024,Z7773,Z2024,Z2024⟩,(R Z3208 u128 128),Z5273⟩,⟨⟨Z1307,Z7159,Z1307,Z1307⟩,(R Z2236 u123 123),Z3521,Z5841⟩⟩,⟨⟨⟨(R u65 Z449 65),Z6882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1582 32),Z7447,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2436 112),Z3860⟩,⟨⟨Z766,(R (R Z6984 u6 6) u70 70),Z766,Z766⟩,⟨Z1863,(R (R Z7695 u59 59) u123 123),Z1863,Z1863⟩,(R Z2866 u64 64),Z5017⟩,⟨⟨Z1139,Z7073,Z1139,Z1139⟩,⟨(R u112 Z2065 112),(R (R Z7806 u59 59) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3322,Z5378⟩,⟨⟨Z1362,Z7303,Z1362,Z1362⟩,(R u112 Z2279 112),Z3633,(R (R Z6726 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6784,Z160,Z160⟩,⟨(R u96 Z1444 96),Z7361,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2337,Z3704⟩,⟨⟨(R Z559 u67 67),(R (R Z6921 u6 6) u70 70),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7486 u59 59) u123 123),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R (R u115 Z2626 115) u123 123),Z4743⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7005 u6 6) u70 70),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1953,Z7717,Z1953,Z1953⟩,(R (R Z3101 u123 123) u128 128),Z5134⟩,⟨⟨Z1201,Z7124,Z1201,Z1201⟩,(R Z2161 u10 10),Z3427,Z5543⟩⟩,⟨⟨⟨Z309,Z6834,Z309,Z309⟩,⟨Z1499,Z7379,Z1499,Z1499⟩,(R u48 Z2364 48),Z3761⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z6938 u6 6) u70 70),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1760 u66 66) u97 97),Z7548,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R (R Z2755 u50 50) u53 53),Z4816⟩,⟨⟨Z999,(R (R Z7021 u6 6) u70 70),Z999,Z999⟩,⟨Z1996,(R (R Z7752 u59 59) u123 123),Z1996,Z1996⟩,(R (R Z3157 u117 117) u121 121),Z5198⟩,⟨⟨Z1254,Z7144,Z1254,Z1254⟩,Z2189,Z3491,Z5764⟩⟩,⟨⟨⟨Z386,(R (R Z6861 u59 59) u123 123),Z386,Z386⟩,⟨(R u96 Z1549 96),(R (R Z7421 u59 59) u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2408 48),Z3826⟩,⟨⟨Z670,(R (R Z6960 u6 6) u70 70),Z670,Z670⟩,⟨Z1834,Z7605,Z1834,Z1834⟩,(R (R Z2809 u51 51) u53 53),Z4917⟩,⟨⟨Z1038,Z7058,Z1038,Z1038⟩,⟨(R u48 Z2032 48),Z7778,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3235 u64 64),Z5308⟩,⟨⟨Z1325,Z7163,Z1325,Z1325⟩,(R Z2241 u123 123),Z3555,Z5862⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z6887 u6 6) u70 70),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1602 96),Z7453,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2461 48),Z3869⟩,⟨⟨Z770,(R (R Z6988 u6 6) u70 70),Z770,Z770⟩,⟨Z1868,Z7700,Z1868,Z1868⟩,Z2879,Z5036⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z7079,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u112 Z2073 112),Z7812,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3326,Z5393⟩,⟨⟨Z1388,Z7310,Z1388,Z1388⟩,(R u112 Z2287 112),Z3642,(R (R Z6730 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z187,Z6796,Z187,Z187⟩,⟨(R u96 Z1451 96),Z7366,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2341,Z3710⟩,⟨⟨(R Z564 u67 67),(R (R Z6925 u6 6) u70 70),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7493,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2652 u50 50) u51 51),Z4758⟩,⟨⟨Z941,(R (R Z7009 u6 6) u70 70),Z941,Z941⟩,⟨Z1962,Z7729,Z1962,Z1962⟩,Z3115,Z5151⟩,⟨⟨(R u32 Z1219 32),Z7129,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u74 Z2166 74),Z3439,Z5550⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6842,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1508,(R (R Z7386 u59 59) u123 123),Z1508,Z1508⟩,(R u112 Z2378 112),Z3769⟩,⟨⟨Z650,(R (R Z6942 u6 6) u70 70),Z650,Z650⟩,⟨Z1765,Z7579,Z1765,Z1765⟩,Z2774,Z4861⟩,⟨⟨Z1017,(R (R (R (R Z7025 u6 6) u59 59) u70 70) u123 123),Z1017,Z1017⟩,⟨Z2006,(R (R Z7761 u59 59) u123 123),Z2006,Z2006⟩,(R Z3182 u64 64),Z5204⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7148,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R Z2214 u59 59),Z3500,Z5772⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z6867 u59 59) u123 123),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R u96 Z1559 96),Z7438,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2428 112),Z3830⟩,⟨⟨Z724,(R (R Z6964 u6 6) u70 70),Z724,Z724⟩,⟨Z1848,(R (R Z7616 u59 59) u123 123),Z1848,Z1848⟩,(R u115 Z2819 115),Z4948⟩,⟨⟨(R u21 Z1044 21),Z7063,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2041 48),Z7790,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3253,Z5338⟩,⟨⟨(R u74 Z1341 74),(R (R Z7170 u59 59) u123 123),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2248 48),Z3561,(R (R Z6716 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z6892 u6 6) u70 70),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1606 96),(R (R Z7459 u59 59) u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2474 112),Z3875⟩,⟨⟨(R Z774 u80 80),(R (R Z6992 u6 6) u70 70),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1873,Z7705,Z1873,Z1873⟩,Z2965,Z5061⟩,⟨⟨(R u21 Z1160 21),Z7091,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2084,(R (R Z7817 u59 59) u123 123),Z2084,Z2084⟩,Z3335,Z5399⟩,⟨⟨Z1398,Z7322,Z1398,Z1398⟩,Z2312,Z3651,Z6740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z6768,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1410 u123 123),Z7348,(R Z1410 u123 123),(R Z1410 u123 123)⟩,Z2326,Z3668⟩,⟨⟨Z519,(R (R Z6897 u6 6) u70 70),Z519,Z519⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7472 u59 59) u123 123),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3880⟩,⟨⟨Z900,(R (R Z6998 u6 6) u70 70),Z900,Z900⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7710 u59 59) u123 123),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R (R Z2996 u114 114) u121 121),Z5081⟩,⟨⟨Z1184,Z7106,Z1184,Z1184⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7828 u59 59) u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3384,Z5407⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6807,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1466,Z7372,Z1466,Z1466⟩,Z2346,Z3719⟩,⟨⟨(R u74 Z593 74),(R (R (R (R Z6930 u6 6) u59 59) u70 70) u123 123),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1730,Z7524,Z1730,Z1730⟩,(R u115 Z2664 115),Z4789⟩,⟨⟨(R u115 Z971 115),(R (R (R (R Z7014 u6 6) u59 59) u70 70) u123 123),(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1977,Z7740,Z1977,Z1977⟩,(R (R Z3131 u53 53) u57 57),Z5174⟩,⟨⟨(R u96 Z1236 96),Z7137,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u74 Z2171 74),Z3456,Z5575⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6853,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R Z1517 u85 85),Z7401,(R Z1517 u85 85),(R Z1517 u85 85)⟩,(R u112 Z2389 112),Z3794⟩,⟨⟨Z660,(R (R Z6948 u6 6) u70 70),Z660,Z660⟩,⟨Z1796,Z7590,Z1796,Z1796⟩,(R (R Z2785 u114 114) u117 117),Z4885⟩,⟨⟨Z1027,(R (R Z7030 u6 6) u70 70),Z1027,Z1027⟩,⟨Z2018,Z7770,Z2018,Z2018⟩,Z3193,Z5256⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z7155,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,Z2228,Z3515,Z5819⟩⟩,⟨⟨⟨(R u65 Z443 65),Z6873,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1579 32),Z7444,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2433 112),Z3848⟩,⟨⟨Z762,(R (R Z6970 u6 6) u70 70),Z762,Z762⟩,⟨Z1858,Z7689,Z1858,Z1858⟩,Z2841,Z5013⟩,⟨⟨Z1095,Z7069,Z1095,Z1095⟩,⟨(R u112 Z2058 112),(R (R Z7801 u59 59) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3319,Z5362⟩,⟨⟨(R u74 Z1352 74),Z7298,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2273 112),Z3617,(R (R Z6723 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z154,(R (R Z6777 u59 59) u123 123),Z154,Z154⟩,⟨(R u32 Z1419 32),Z7354,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2333,Z3699⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6917 u6 6) u70 70),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1648 96),Z7482,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u115 (R u113 Z2613 113) 115),Z3886⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R (R Z7002 u6 6) u70 70),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1924,Z7714,Z1924,Z1924⟩,(R (R Z3075 u59 59) u64 64),Z5107⟩,⟨⟨(R Z1197 u85 85),Z7121,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2136,(R (R Z7846 u59 59) u123 123),Z2136,Z2136⟩,Z3395,Z5458⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z6831,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1485,Z7376,Z1485,Z1485⟩,(R u48 Z2359 48),Z3758⟩,⟨⟨(R Z616 u80 80),(R (R Z6935 u6 6) u70 70),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1737 u50 50),(R (R Z7537 u59 59) u123 123),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R Z2680 u114 114),Z4797⟩,⟨⟨Z991,(R (R Z7018 u6 6) u70 70),Z991,Z991⟩,⟨Z1989,(R (R Z7746 u59 59) u123 123),Z1989,Z1989⟩,(R (R Z3152 u117 117) u121 121),Z5189⟩,⟨⟨(R u96 Z1244 96),Z7141,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u74 Z2180 74),Z3467,Z5691⟩⟩,⟨⟨⟨(R Z378 u16 16),Z6857,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u32 Z1535 32),Z7413,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2403 48),Z3821⟩,⟨⟨Z667,(R (R Z6952 u6 6) u70 70),Z667,Z667⟩,⟨Z1821,Z7601,Z1821,Z1821⟩,Z2797,Z4904⟩,⟨⟨Z1034,(R (R Z7035 u6 6) u70 70),Z1034,Z1034⟩,⟨Z2025,(R (R Z7774 u59 59) u123 123),Z2025,Z2025⟩,(R Z3210 u128 128),Z5292⟩,⟨⟨Z1314,Z7160,Z1314,Z1314⟩,(R Z2238 u123 123),Z3522,Z5842⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z6883 u59 59) u123 123),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1599 96),Z7449,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2437 112),Z3861⟩,⟨⟨Z767,(R (R Z6985 u6 6) u70 70),Z767,Z767⟩,⟨Z1865,Z7696,Z1865,Z1865⟩,Z2867,Z5019⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z7075,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u112 Z2067 112),Z7807,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3323,Z5380⟩,⟨⟨Z1371,Z7304,Z1371,Z1371⟩,(R u112 Z2280 112),Z3635,(R (R Z6727 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6787,Z161,Z161⟩,⟨(R u96 Z1445 96),Z7362,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2338,Z3706⟩,⟨⟨(R Z560 u67 67),(R (R Z6922 u6 6) u70 70),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7488 u59 59) u123 123),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2628,Z4744⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z7006 u6 6) u70 70),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1955,Z7718,Z1955,Z1955⟩,(R (R Z3103 u123 123) u128 128),Z5136⟩,⟨⟨(R u32 Z1206 32),(R (R Z7126 u59 59) u123 123),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R Z2162 u10 10),Z3428,Z5544⟩⟩,⟨⟨⟨Z310,(R (R Z6837 u59 59) u123 123),Z310,Z310⟩,⟨Z1502,(R (R Z7381 u59 59) u123 123),Z1502,Z1502⟩,(R u112 Z2375 112),Z3763⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6939 u6 6) u70 70),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7550 u59 59) u123 123),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2756 u50 50) u53 53),Z4824⟩,⟨⟨Z1005,(R (R Z7022 u6 6) u70 70),Z1005,Z1005⟩,⟨Z2001,Z7753,Z2001,Z2001⟩,Z3158,Z5200⟩,⟨⟨Z1255,Z7145,Z1255,Z1255⟩,Z2191,Z3495,Z5766⟩⟩,⟨⟨⟨Z398,Z6863,Z398,Z398⟩,⟨(R u96 Z1556 96),Z7434,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2409 48),Z3827⟩,⟨⟨(R (R (R Z697 u6 6) u10 10) u16 16),(R (R Z6961 u6 6) u70 70),(R (R (R Z697 u6 6) u10 10) u16 16),(R (R (R Z697 u6 6) u10 10) u16 16)⟩,⟨Z1843,(R (R Z7610 u59 59) u123 123),Z1843,Z1843⟩,(R (R Z2810 u51 51) u53 53),Z4927⟩,⟨⟨Z1039,Z7060,Z1039,Z1039⟩,⟨(R u48 Z2035 48),Z7781,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3236 u59 59) u64 64),Z5328⟩,⟨⟨Z1335,(R (R Z7165 u59 59) u123 123),Z1335,Z1335⟩,Z2242,Z3557,Z5871⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z6888 u6 6) u70 70),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1603 96),Z7454,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3870⟩,⟨⟨(R Z771 u80 80),(R (R Z6989 u6 6) u70 70),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1869,Z7701,Z1869,Z1869⟩,(R Z2888 u128 128),Z5040⟩,⟨⟨Z1148,(R (R Z7080 u59 59) u123 123),Z1148,Z1148⟩,⟨(R u112 Z2074 112),(R (R Z7813 u59 59) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3327,Z5395⟩,⟨⟨Z1389,Z7313,Z1389,Z1389⟩,Z2292,Z3644,Z6737⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6797,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),(R (R Z7368 u59 59) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2342,Z3712⟩,⟨⟨Z565,(R (R Z6926 u6 6) u70 70),Z565,Z565⟩,⟨Z1712,Z7494,Z1712,Z1712⟩,(R u115 Z2659 115),Z4761⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7010 u6 6) u70 70),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1967,Z7733,Z1967,Z1967⟩,Z3121,Z5153⟩,⟨⟨(R u32 Z1221 32),Z7131,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2167,Z3445,Z5564⟩⟩,⟨⟨⟨Z328,Z6844,Z328,Z328⟩,⟨Z1511,Z7391,Z1511,Z1511⟩,(R u112 Z2385 112),Z3771⟩,⟨⟨Z652,(R (R Z6943 u6 6) u70 70),Z652,Z652⟩,⟨Z1770,Z7581,Z1770,Z1770⟩,Z2780,Z4862⟩,⟨⟨Z1018,(R (R Z7026 u6 6) u70 70),Z1018,Z1018⟩,⟨Z2010,(R (R Z7764 u59 59) u123 123),Z2010,Z2010⟩,(R Z3184 u64 64),Z5206⟩,⟨⟨Z1281,(R (R Z7150 u59 59) u123 123),Z1281,Z1281⟩,Z2217,Z3501,Z5775⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z6868,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1560 96),Z7439,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2429 112),Z3831⟩,⟨⟨Z735,(R (R Z6966 u6 6) u70 70),Z735,Z735⟩,⟨Z1851,(R (R Z7628 u59 59) u123 123),Z1851,Z1851⟩,(R u115 Z2820 115),Z4950⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z7064,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2044 48),(R (R Z7792 u59 59) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3260 u123 123) u128 128),Z5339⟩,⟨⟨Z1342,Z7171,Z1342,Z1342⟩,(R u48 Z2253 48),Z3572,(R (R Z6718 u6 6) u70 70)⟩⟩,⟨⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z6893 u6 6) u70 70),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1607 96),Z7460,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2477 112),Z3876⟩,⟨⟨(R Z775 u80 80),(R (R Z6993 u6 6) u70 70),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1894 u5 5) u53 53),Z7706,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,(R (R Z2971 u50 50) u57 57),Z5066⟩,⟨⟨(R u21 Z1161 21),Z7096,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7818,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3337,Z5401⟩,⟨⟨Z1400,(R (R Z7330 u59 59) u123 123),Z1400,Z1400⟩,Z2313,Z3658,Z6743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20145 ok20145)
