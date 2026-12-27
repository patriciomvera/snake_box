import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s21418 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 9297996769550045495326) (lf 2113542) (lf 2113542)) (node (lf 134702859460773) (lf 7748380185467472363532) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 16375513138) (lf 8120901717) (lf 8120901717)) (lf 3490077)) (node (node (lf 82209907429036952849055752) (lf 738678858701897736) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9298010295745849426076) (lf 135249460641806) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1056857) (lf 3440993)) (node (node (lf 52228882915351) (lf 1107975679092113444) (lf 52228882915351) (lf 52228882915351)) (node (lf 12101460473106039078920) (lf 909809593067388950) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 139653681889454) (lf 7379409277394614468624)) (node (node (lf 163831125229612) (lf 7453160220494521352200) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027448521) (lf 8707755005684329529380) (lf 14027448521) (lf 14027448521)) (lf 139104664395965) (lf 8043537106642709839900))) (node (node (node (lf 40133852274697) (lf 8855419026968287068190) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802505322647) (lf 111060070252556) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909905995) (lf 115462009143366) (lf 52232909905995) (lf 52232909905995)) (lf 3260715)) (node (node (lf 47830836371463) (lf 1157516373094875148) (lf 47830836371463) (lf 47830836371463)) (node (lf 516145) (lf 909818389160312852) (lf 516145) (lf 516145)) (lf 1990891) (lf 3309941)) (node (node (lf 270365) (lf 1157533969039278148) (lf 270365) (lf 270365)) (node (lf 120410416455883) (lf 129752439291926) (lf 120410416455883) (lf 120410416455883)) (lf 1675405039931916340) (lf 7379481334988652527632)) (node (node (lf 130304007577741) (lf 882780298319118344) (lf 130304007577741) (lf 130304007577741)) (node (lf 133055269994707) (lf 882796790993535014) (lf 133055269994707) (lf 133055269994707)) (lf 2105599) (lf 7527109337371195686940))) (node (node (node (lf 1663119) (lf 8855419034664868462636) (lf 1663119) (lf 1663119)) (node (lf 12416622761) (lf 6125012664882062114830) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 135256305746036) (lf 6241820701) (lf 6241820701)) (lf 3506497)) (node (node (lf 84628054252200188107210772) (lf 891801246435426318) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105529) (lf 13153894420) (lf 2105529) (lf 2105529)) (lf 1941613) (lf 3506557)) (node (node (lf 11544101029) (lf 17248911468) (lf 11544101029) (lf 11544101029)) (node (lf 130305886871693) (lf 10335174682) (lf 130305886871693) (lf 130305886871693)) (lf 136905775538391) (lf 6715326495137909162008)) (node (node (lf 11879702695) (lf 8707809033486695284744) (lf 11879702695) (lf 11879702695)) (node (lf 134704470319301) (lf 8707809049979369701414) (lf 134704470319301) (lf 134704470319301)) (lf 3547567) (lf 9298140883638609985564))) (node (node (node (lf 1171471) (lf 9371927876426256826426) (lf 1171471) (lf 1171471)) (node (lf 104466222637210) (lf 1062927584633176078) (lf 104466222637210) (lf 104466222637210)) (lf 8523604047) (lf 3342667)) (node (node (lf 1270064576834289691) (lf 1098966829831716886) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 14228750533) (lf 16375513108) (lf 14228750533) (lf 14228750533)) (lf 1135039063399415980) (lf 6198808649475800924176)) (node (node (lf 1384489) (lf 7305550239107557474312) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 7748380198661611896868) (lf 13893198023) (lf 13893198023)) (lf 13872528070710259286072) (lf 6346391615862070296604)) (node (node (lf 16174686377) (lf 6051207673089068548108) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631495) (lf 1098987168514752562) (lf 122609976631495) (lf 122609976631495)) (lf 3277077) (lf 7822230222052832739358)))) (node (node (node (node (lf 4764803079) (lf 7600977379558972555294) (lf 4764803079) (lf 4764803079)) (node (lf 134152768102564) (lf 909804095509250060) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384981) (lf 7748542345840383574084) (lf 14564384981) (lf 14564384981)) (lf 3260709)) (node (node (lf 46731190542357) (lf 891801246032773128) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341883) (lf 1098962979258581012) (lf 8523341883) (lf 8523341883)) (lf 1827033) (lf 3539297)) (node (node (lf 34636696838159) (lf 1157532867514368038) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027399367) (lf 7453367393773962166294) (lf 14027399367) (lf 14027399367)) (lf 13577380161132188794928) (lf 7895918111459421437968)) (node (node (lf 1417261) (lf 9002704737087451774984) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 7748542328248197529636) (lf 16174948553) (lf 16174948553)) (lf 1153060608667254972) (lf 8043555121041219354652))) (node (node (node (lf 9740205152083657170950) (lf 7822230227550390878248) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1107989974287310998) (lf 115458116829196) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510733439131) (lf 9002956974950468698186) (lf 121510733439131) (lf 121510733439131)) (lf 3457327)) (node (node (lf 10256777044239291965446) (lf 891801246301208588) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1056825) (lf 107756703334420) (lf 1056825) (lf 1056825)) (lf 581671) (lf 3408249)) (node (node (lf 1319069) (lf 909835987185123398) (lf 1319069) (lf 1319069)) (node (lf 1679437) (lf 738675004639838234) (lf 1679437) (lf 1679437)) (lf 134706483601589) (lf 7600959357463881646096)) (node (node (lf 130304812884109) (lf 1062924286098292744) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135158341) (lf 1107976775717503014) (lf 64327135158341) (lf 64327135158341)) (lf 3162371) (lf 8855274910680699322396))) (node (node (node (lf 42333143965709) (lf 9298239972726016966702) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622825) (lf 9002704740385986658318) (lf 16711622825) (lf 16711622825)) (lf 14832853205) (lf 3195205)) (node (node (lf 972865490711134344) (lf 17248141326) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 9445588753034933305504) (lf 945866977925742612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68726792233005) (lf 3441023)) (node (node (lf 3154452519) (lf 16509837430) (lf 3154452519) (lf 3154452519)) (node (lf 130306960629901) (lf 9002902905366661087258) (lf 130306960629901) (lf 130306960629901)) (lf 136905775308983) (lf 7895918115857467949080)) (node (node (lf 3288719401) (lf 129751499767816) (lf 3288719401) (lf 3288719401)) (node (lf 1098999269854716114) (lf 129753513033766) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3244301) (lf 6862963501421172195358))) (node (node (node (lf 43433863553039) (lf 9298140910026889052236) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124077) (lf 8707745986390446866446) (lf 4094124077) (lf 4094124077)) (lf 14967070927) (lf 3162451)) (node (node (lf 15944730714125) (lf 882794047985975322) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528711) (lf 8707556839604143472662) (lf 4899528711) (lf 4899528711)) (lf 16175161551) (lf 6715317483540607893520)) (node (node (lf 97318121824421) (lf 9076437670186895654920) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 891802890870865956) (lf 14966972615) (lf 14966972615)) (lf 16712114393) (lf 6862900449926877265948)) (node (node (lf 168229171789875) (lf 693631311784656908) (lf 168229171789875) (lf 168229171789875)) (node (lf 118211661586583) (lf 1062960569982206002) (lf 118211661586583) (lf 118211661586583)) (lf 3277079) (lf 8043600158137004769310)))) (node (node (node (node (lf 2617434119) (lf 8043735266125826129950) (lf 2617434119) (lf 2617434119)) (node (lf 30239992635415) (lf 1107962482066341900) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564368585) (lf 9002956971651933814852) (lf 14564368585) (lf 14564368585)) (lf 3309863)) (node (node (lf 1243039678521868309) (lf 1107974028146950152) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8523341871) (lf 882795691481792532) (lf 8523341871) (lf 8523341871)) (lf 1810649) (lf 3285391)) (node (node (lf 105014032031895) (lf 1157554857747251238) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564270277) (lf 7453376400973216923670) (lf 14564270277) (lf 14564270277)) (lf 16577896691) (lf 6420241635954756255760)) (node (node (lf 7315234853) (lf 7453223270889304653832) (lf 7315234853) (lf 7315234853)) (node (lf 1522266157846528083) (lf 9002956954059747770404) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 14093889002893308837950) (lf 7527055294175667142684))) (node (node (node (lf 109961364504713) (lf 9297942734051098345516) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639541) (lf 9529622542) (lf 8120639541) (lf 8120639541)) (node (lf 999920078253867210) (lf 134153975529546) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309875)) (node (node (lf 117659959230615) (lf 10805673996) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564833) (lf 129749620244500) (lf 1564833) (lf 1564833)) (lf 16711753897) (lf 3539321)) (node (node (lf 29140078370853) (lf 1107994370789785670) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710733) (lf 9002749782979330211866) (lf 59928551710733) (lf 59928551710733)) (lf 139104664330421) (lf 9371864802941729341456)) (node (node (lf 1062952877965025420) (lf 7453367386077380771848) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 64327672045637) (lf 9002893904764476096550) (lf 64327672045637) (lf 64327672045637)) (lf 3260675) (lf 8043681221830785957916))) (node (node (node (lf 1207006483456327693) (lf 8043618185729653817398) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 4094124059) (lf 9076536752677232869390) (lf 4094124059) (lf 4094124059)) (lf 16980353237) (lf 3342663)) (node (node (lf 1269787) (lf 107762944606228) (lf 1269787) (lf 1269787)) (node (lf 1459212463857270853) (lf 1062964968028782612) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 132507057873101) (lf 5756068777307456864272)) (node (node (lf 3154436103) (lf 7453115184498247565320) (lf 3154436103) (lf 3154436103)) (node (lf 8707854109071898083468) (lf 115459056353306) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204310192311) (lf 9297870665461944008728)) (node (node (lf 3288702993) (lf 8707502790911056789516) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 909834881834975282) (lf 1761367) (lf 1761367)) (lf 3244303) (lf 6862972508620426952734))) (node (node (node (lf 9961593105864873598982) (lf 88520216551438) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094074909) (lf 9076707889463073259534) (lf 4094074909) (lf 4094074909)) (lf 14967038111) (lf 3342675)) (node (node (lf 85837127663781805736280084) (lf 17248239642) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 7748371183765775745046) (lf 118211393167559) (lf 118211393167559)) (lf 17114685647) (lf 7600761199080276983824)) (node (node (lf 11879653543) (lf 945830694041583624) (lf 11879653543) (lf 11879653543)) (node (lf 5436465225) (lf 11006263332) (lf 5436465225) (lf 5436465225)) (lf 68727329366077) (lf 7822131141761518780444)) (node (node (lf 33538661834789) (lf 84671790792716) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116066455) (lf 1062964968028782642) (lf 135804116066455) (lf 135804116066455)) (lf 3424537) (lf 7379535385880762466334)))) (node (node (node (node (lf 13745036271623) (lf 8043744273325080887326) (lf 13745036271623) (lf 13745036271623)) (node (lf 101717107859607) (lf 7453376395475658784780) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 134153572876356) (lf 16711884953) (lf 16711884953)) (lf 3522857)) (node (node (lf 17044108140551) (lf 88520081440780) (lf 17044108140551) (lf 17044108140551)) (node (lf 17114325175) (lf 1098968476816801812) (lf 17114325175) (lf 17114325175)) (lf 1777825) (lf 3482023)) (node (node (lf 8191210140627843104910) (lf 108862456250418) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 50033081294923) (lf 111060741341206) (lf 50033081294923) (lf 50033081294923)) (lf 2007157) (lf 7600833256674315042832)) (node (node (lf 59926403915789) (lf 7453232278088559411208) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953392339) (lf 129753378816036) (lf 120410953392339) (lf 120410953392339)) (lf 1056895) (lf 8043591149838238384156))) (node (node (node (lf 1171597) (lf 7600977387255553949740) (lf 1171597) (lf 1171597)) (node (lf 12416639157) (lf 675618012786769934) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 134154512400466) (lf 6241869901) (lf 6241869901)) (lf 3375425)) (node (node (lf 13745439023113) (lf 1157515273717448718) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548449) (lf 909834881834975252) (lf 1548449) (lf 1548449)) (lf 16644636840) (lf 3391869)) (node (node (lf 160532187643941) (lf 13557309514) (lf 160532187643941) (lf 160532187643941)) (node (lf 130305886871749) (lf 882790193923768346) (lf 130305886871749) (lf 130305886871749)) (lf 1135043461982617780) (lf 7526974227183351070744)) (node (node (lf 3288719375) (lf 108860778528776) (lf 3288719375) (lf 3288719375)) (node (lf 119311307530437) (lf 108862791794726) (lf 119311307530437) (lf 119311307530437)) (lf 3350935) (lf 8043735265026314502172))) (node (node (node (lf 13758505101) (lf 8043735281518988918842) (lf 13758505101) (lf 13758505101)) (node (lf 11584834534455804051482) (lf 91268994875406) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6376087631) (lf 3195211)) (node (node (lf 50031738740763) (lf 135250735710228) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747322053) (lf 1099008059235991572) (lf 117111747322053) (lf 117111747322053)) (lf 139104396091565) (lf 7600743184681767469072)) (node (node (lf 100067236446375) (lf 5682236760618164142088) (lf 100067236446375) (lf 100067236446375)) (node (lf 100948774286038799349235726) (lf 134150754304026) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144050661371592886) (lf 6715425574329711493144)) (node (node (lf 11879702697) (lf 891789696731086860) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215052822) (lf 1107993268392067122) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3457297) (lf 9297942726354516951070))) (node (node (node (lf 927837191354318991) (lf 725156514947497992) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107741) (lf 9076861011850404134926) (lf 8389107741) (lf 8389107741)) (lf 778329) (lf 3359067)) (node (node (lf 990895282853224602) (lf 1157533966891794468) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14362984647) (lf 7748380190965030502422) (lf 14362984647) (lf 14362984647)) (lf 139654084772046) (lf 9371648630159615164432)) (node (node (lf 12416524453) (lf 6051207670890045292552) (lf 12416524453) (lf 12416524453)) (node (lf 5436448785) (lf 9076680879959936892964) (lf 5436448785) (lf 5436448785)) (lf 14020102025498287898684) (lf 9150296715071022415900)) (node (node (lf 33538661720085) (lf 7748371178268217606156) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 1099008059235991602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244315) (lf 7896044219945569435678))))) (node (node (node (node (node (lf 1006706695) (lf 9371783745845017919518) (lf 1006706695) (lf 1006706695)) (node (lf 103366442524836) (lf 91268860657676) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973385241) (lf 16509747250) (lf 5973385241) (lf 5973385241)) (lf 3490079)) (node (node (lf 7674638256168252850316) (lf 747686057956655112) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341815) (lf 10066509844) (lf 4228341815) (lf 4228341815)) (lf 1056849) (lf 3473761)) (node (node (lf 34636696870927) (lf 1157560355171254308) (lf 34636696870927) (lf 34636696870927)) (node (lf 119310502125765) (lf 945838390623223830) (lf 119310502125765) (lf 119310502125765)) (lf 1974385) (lf 7526983229984559317008)) (node (node (lf 19998818348) (lf 9076473698983914684424) (lf 19998818348) (lf 19998818348)) (node (lf 16174948559) (lf 9002902910864219226148) (lf 16174948559) (lf 16174948559)) (lf 139104127525053) (lf 6862963500321660567580))) (node (node (node (lf 40134926016521) (lf 9150566932148176764958) (lf 40134926016521) (lf 40134926016521)) (node (lf 135801968320663) (lf 8707809035685718540300) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 129755660517446) (lf 50033349713947) (lf 50033349713947)) (lf 3309867)) (node (node (lf 47832447049751) (lf 88520081686540) (lf 47832447049751) (lf 47832447049751)) (node (lf 499769) (lf 945847186716147732) (lf 499769) (lf 499769)) (lf 1982698) (lf 3342709)) (node (node (lf 270361) (lf 1098986072023400516) (lf 270361) (lf 270361)) (node (lf 14698520779) (lf 9076897045045469675542) (lf 14698520779) (lf 14698520779)) (lf 1675407238955171892) (lf 7527055287578597376016)) (node (node (lf 103915460010125) (lf 891787497708077064) (lf 103915460010125) (lf 103915460010125)) (node (lf 133055538430163) (lf 909818389160411174) (lf 133055538430163) (lf 133055538430163)) (lf 2105597) (lf 7600896313666168111132))) (node (node (node (lf 1663131) (lf 9298140892434703007788) (lf 1663131) (lf 1663131)) (node (lf 12416622745) (lf 693632411296284686) (lf 12416622745) (lf 12416622745)) (lf 8389369933) (lf 3522881)) (node (node (lf 84628054252200188107210760) (lf 909815644944941070) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1450145) (lf 909835981346619412) (lf 1450145) (lf 1450145)) (lf 68727060930637) (lf 3539325)) (node (node (lf 12080971941) (lf 16375881844) (lf 12080971941) (lf 12080971941)) (node (lf 114912724033677) (lf 8707745992987516633114) (lf 114912724033677) (lf 114912724033677)) (lf 136905775538359) (lf 6862900447727854010392)) (node (node (lf 12819226791) (lf 9002956938666584981512) (lf 12819226791) (lf 12819226791)) (node (lf 134704738771141) (lf 9002956955159259398182) (lf 134704738771141) (lf 134704738771141)) (lf 3178761) (lf 9371927859933582409756))) (node (node (node (lf 17043571204103) (lf 8855355999663247949896) (lf 17043571204103) (lf 17043571204103)) (node (lf 12617998490) (lf 1098956382189010958) (lf 12617998490) (lf 12617998490)) (lf 6375989279) (lf 3490125)) (node (node (lf 12550660251) (lf 10805755926) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 16509747220) (lf 1630279) (lf 1630279)) (lf 1080994218401956012) (lf 6346382602065745772560)) (node (node (lf 22542605918217) (lf 7453124191697502322696) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 9076545771971115532324) (lf 113813078204559) (lf 113813078204559)) (lf 13872528070710125068344) (lf 6420178592157042720796)) (node (node (lf 16174686353) (lf 7453160222693544607756) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068499) (lf 1107994367903711282) (lf 135804653068499) (lf 135804653068499)) (lf 3293461) (lf 7896017198347805163550)))) (node (node (node (node (lf 1543626759) (lf 8043699237328807100446) (lf 1543626759) (lf 1543626759)) (node (lf 134153036538020) (lf 945832893065084940) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384969) (lf 9002920942854914785348) (lf 14564384969) (lf 14564384969)) (lf 3309861)) (node (node (lf 46732801155093) (lf 1157533965012746248) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 1107970178647539732) (lf 4228309039) (lf 4228309039)) (lf 1827025) (lf 3178861)) (node (node (lf 52228882882575) (lf 891803996489564198) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564270279) (lf 8707745990788493377558) (lf 14564270279) (lf 14564270279)) (lf 1974509) (lf 8043492064049366286352)) (node (node (lf 3288702989) (lf 9076491713382424199176) (lf 3288702989) (lf 3288702989)) (node (lf 16174948497) (lf 9076707901557701165092) (lf 16174948497) (lf 16174948497)) (lf 9445872510601273245884) (lf 9297933718055750565916))) (node (node (node (lf 110512261177481) (lf 8043618178033072422952) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655833) (lf 129751768203276) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066955) (lf 9076743951245441122378) (lf 122610245066955) (lf 122610245066955)) (lf 3162419)) (node (node (lf 118209782210711) (lf 909815644810723340) (lf 118209782210711) (lf 118209782210711)) (node (lf 96718788214909369626001440) (lf 108856349179924) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16712081609) (lf 3424633)) (node (node (lf 1319065) (lf 945864784204152902) (lf 1319065) (lf 1319065)) (node (lf 44535388921925) (lf 7231862351899992031258) (lf 44535388921925) (lf 44535388921925)) (lf 139104933028053) (lf 7600977371862391160848)) (node (node (lf 846773498580074636) (lf 1098953083654127624) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 46734814781461) (lf 11140481062) (lf 46734814781461) (lf 46734814781461)) (lf 3195139) (lf 9150422815860589019164))) (node (node (node (lf 42334217707533) (lf 7896026217641687826484) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622809) (lf 9076491716680959082510) (lf 16711622809) (lf 16711622809)) (lf 14832853197) (lf 3227973)) (node (node (lf 972878685320454294) (lf 88520752545812) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1613893) (lf 1098989367538040852) (lf 1613893) (lf 1613893)) (lf 1639378441600868428) (lf 3473791)) (node (node (lf 3691323431) (lf 17248993398) (lf 3691323431) (lf 3691323431)) (node (lf 8707854109071898132676) (lf 108861986488346) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140204310421719) (lf 8043492068447412797464)) (node (node (lf 3288719377) (lf 134149546344456) (lf 3288719377) (lf 3288719377)) (node (lf 1098997070630109380) (lf 134151559610406) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293453) (lf 7527046288075924013086))) (node (node (node (lf 43433863667727) (lf 9298239996915272777818) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124061) (lf 9076680867865308987406) (lf 4094124061) (lf 4094124061)) (lf 17114587355) (lf 3227987)) (node (node (lf 51129237069845) (lf 891801247240732698) (lf 51129237069845) (lf 51129237069845)) (node (lf 5839118407) (lf 9002704744784033169430) (lf 5839118407) (lf 5839118407)) (lf 17114734799) (lf 6862891436130552741904)) (node (node (lf 101716168335525) (lf 78074452492296) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165199) (lf 909817289648783396) (lf 13893165199) (lf 13893165199)) (lf 9445854497302812229816) (lf 7379409283991684235292)) (node (node (lf 168229171806259) (lf 7231817308207136849932) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804116164759) (lf 1098989367538040882) (lf 135804116164759) (lf 135804116164759)) (lf 3326231) (lf 8855256897381701435422)))) (node (node (node (node (lf 4764917767) (lf 8855392005370522796062) (lf 4764917767) (lf 4764917767)) (node (lf 65424633258023) (lf 9395650572) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 115461874925636) (lf 14564368537) (lf 14564368537)) (lf 3424553)) (node (node (lf 1243039680132481045) (lf 10805641224) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8523341855) (lf 891802890870751252) (lf 8523341855) (lf 8523341855)) (lf 2105565) (lf 3375473)) (node (node (lf 122606218043535) (lf 1107976778603741222) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495625) (lf 108861718052886) (lf 13490495625) (lf 13490495625)) (lf 16443662547) (lf 6715389541134645952528)) (node (node (lf 4094009357) (lf 7748371176069194350600) (lf 4094009357) (lf 4094009357)) (node (lf 185823237144659) (lf 9076743930354720194596) (lf 185823237144659) (lf 185823237144659)) (lf 17114783967) (lf 7600842270470639566876))) (node (node (node (lf 109962438246537) (lf 7527109346167288709164) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825541145) (lf 5682272792713718054926) (lf 3825541145) (lf 3825541145)) (node (lf 999920078253867162) (lf 135253487173706) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326259)) (node (node (lf 963870386419859607) (lf 17248124940) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105535) (lf 134148203626516) (lf 2105535) (lf 2105535)) (lf 16644964552) (lf 3187075)) (node (node (lf 1315079681447624741) (lf 13288874054) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 59928551661581) (lf 90170288537626) (lf 59928551661581) (lf 59928551661581)) (lf 1135043461982863572) (lf 5829873772398985314328)) (node (node (lf 1062952877763625100) (lf 107761266884616) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 9076680881059448520742) (lf 64327135043605) (lf 64327135043605)) (lf 3293443) (lf 7600977378459460927516))) (node (node (node (lf 1207006484530069517) (lf 8043681238323460374586) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 4228341811) (lf 90169483231246) (lf 4228341811) (lf 4228341811)) (lf 16980353229) (lf 3424585)) (node (node (lf 32437673631771) (lf 108862456250388) (lf 32437673631771) (lf 32437673631771)) (node (lf 178125984563269) (lf 1098993765584617492) (lf 178125984563269) (lf 178125984563269)) (lf 139104127639725) (lf 5829855753602429288464)) (node (node (lf 3691307015) (lf 76974940848136) (lf 3691307015) (lf 3691307015)) (node (lf 1695823) (lf 9003074042152501477402) (lf 1695823) (lf 1695823)) (lf 1144050661371822294) (lf 6641602569237720039448)) (node (node (lf 3288670225) (lf 78074720927756) (lf 3288670225) (lf 3288670225)) (node (lf 65426781003847) (lf 945863679390810162) (lf 65426781003847) (lf 65426781003847)) (lf 3375377) (lf 7379481342685233922078))) (node (node (node (lf 11745239183) (lf 108862456733766) (lf 11745239183) (lf 11745239183)) (node (lf 8389107765) (lf 111060204470286) (lf 8389107765) (lf 8389107765)) (lf 17114587343) (lf 3391829)) (node (node (lf 85837127663781805736280076) (lf 1157516374705487908) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661570236615) (lf 9076536757075279380502) (lf 117661570236615) (lf 117661570236615)) (lf 17114685615) (lf 7895909104260166680592)) (node (node (lf 12416524455) (lf 1107960283042840584) (lf 12416524455) (lf 12416524455)) (node (lf 7583965263) (lf 7453367401470543560740) (lf 7583965263) (lf 7583965263)) (lf 14020102025498824900700) (lf 7895918118056491204636)) (node (node (lf 29140480991253) (lf 738667308058443788) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 1098993765584617522) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473689) (lf 7527109338470707314718)))) (node (node (node (node (lf 22541666164743) (lf 8855401012569777553438) (lf 22541666164743) (lf 22541666164743)) (node (lf 135802102669479) (lf 8707754992490189996044) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 135253084520516) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 30238650343447) (lf 725162012774154252) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 1107975676205760532) (lf 12819226783) (lf 12819226783)) (lf 2105553) (lf 3506545)) (node (node (lf 8191210140627843072142) (lf 135250735710258) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 181424653697099) (lf 8707809041183276679190) (lf 181424653697099) (lf 181424653697099)) (lf 68727597867093) (lf 7895981161854204739600)) (node (node (lf 90673421238059478307602444) (lf 7748380183268449107976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 133605361361107) (lf 9076897052742051069988) (lf 133605361361107) (lf 133605361361107)) (lf 1056893) (lf 6863008536317934354460))) (node (node (node (lf 1269901) (lf 8043699245025388494892) (lf 1269901) (lf 1269901)) (node (lf 12416639145) (lf 7305586271203111387150) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 135254024044626) (lf 8389369947) (lf 8389369947)) (lf 3408193)) (node (node (lf 31337759301653) (lf 747686058359308302) (lf 31337759301653) (lf 31337759301653)) (node (lf 2105533) (lf 945863679390810132) (lf 2105533) (lf 2105533)) (lf 1941739) (lf 3416479)) (node (node (lf 160532187676709) (lf 17248632906) (lf 160532187676709) (lf 160532187676709)) (node (lf 112713566560397) (lf 891797393312727066) (lf 112713566560397) (lf 112713566560397)) (lf 2023543) (lf 8043483061248158040088)) (node (node (lf 3154436111) (lf 7748542312855034740744) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771155) (lf 7748542329347709157414) (lf 134704738771155) (lf 134704738771155)) (lf 3449251) (lf 8043744272225569259548))) (node (node (node (lf 13758734477) (lf 8855419042361449857082) (lf 13758734477) (lf 13758734477)) (node (lf 104466222637210) (lf 891790796242960398) (lf 104466222637210) (lf 104466222637210)) (lf 8523604059) (lf 3244363)) (node (node (lf 1270046982769180699) (lf 1318932) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 116561924391109) (lf 1108015258624950292) (lf 116561924391109) (lf 116561924391109)) (lf 132507057627309) (lf 7895891089861657165840)) (node (node (lf 11678318759) (lf 6051171642093026263048) (lf 11678318759) (lf 11678318759)) (node (lf 12322848423588720590862) (lf 135250265948186) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1144050111280234678) (lf 7896017195049270280216)) (node (node (lf 11879702673) (lf 1098955282677137420) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 13153894450) (lf 119311441748167) (lf 119311441748167)) (lf 3490065) (lf 6715425577628246376478))) (node (node (node (lf 9346855575561) (lf 725157614459142152) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058221) (lf 129751902421006) (lf 12685058221) (lf 12685058221)) (lf 778321) (lf 3318163)) (node (node (lf 1302559) (lf 909817295487451172) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 9076545764274534137878) (lf 1646665) (lf 1646665)) (lf 139654084772014) (lf 6346391609265000529936)) (node (node (lf 11342749833) (lf 6124994647185017716744) (lf 11342749833) (lf 11342749833)) (node (lf 5436416017) (lf 107763145932836) (lf 5436416017) (lf 5436416017)) (lf 114852675792886373586534460) (lf 9297870667660967264284)) (node (node (lf 64325524299813) (lf 9002749775282748817420) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 1108015258624950322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277083) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 1543577607) (lf 7600959365160463040542) (lf 1543577607) (lf 1543577607)) (node (lf 1098981675520925860) (lf 882782497342373900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 9076689904751377694788) (lf 5973286937) (lf 5973286937)) (lf 3178789)) (node (node (lf 7674638256168252850312) (lf 1157516372826439688) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341807) (lf 738675003700232212) (lf 4228341807) (lf 4228341807)) (lf 106390194915959185433296928) (lf 3490145)) (node (node (lf 52228882915343) (lf 11007172644) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512069) (lf 1107967979624480790) (lf 13490512069) (lf 13490512069)) (lf 13577380161132188794928) (lf 7600770206279531741200)) (node (node (lf 19998916652) (lf 82472499068936) (lf 19998916652) (lf 19998916652)) (node (lf 14027432137) (lf 9076689887159191650340) (lf 14027432137) (lf 14027432137)) (lf 1153060609204256956) (lf 7379472334386467536924))) (node (node (node (lf 9740061028098951421958) (lf 9298140884738121613342) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 855785096552431766) (lf 9002956940865608237068) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765570287955625000986) (lf 134153707094086) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326251)) (node (node (lf 10256632915856673923078) (lf 882794047046451212) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 499761) (lf 1098969576328445972) (lf 499761) (lf 499761)) (lf 974919) (lf 3252619)) (node (node (lf 270353) (lf 13154656324) (lf 270353) (lf 270353)) (node (lf 15772377291) (lf 134150485868566) (lf 15772377291) (lf 15772377291)) (lf 139104664576213) (lf 7527091316375616405520)) (node (node (lf 130304812884133) (lf 909801896485994504) (lf 130304812884133) (lf 130304812884133)) (node (lf 133055538446547) (lf 945847186716246054) (lf 133055538446547) (lf 133055538446547)) (lf 2105593) (lf 7822257242551085383708))) (node (node (node (lf 1155085) (lf 8043618181331607306286) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 7231817309306648477710) (lf 16711622837) (lf 16711622837)) (lf 6241755165) (lf 3547567)) (node (node (lf 84628054252200188107194376) (lf 1062938032275816462) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105521) (lf 1098987168514752532) (lf 2105521) (lf 2105521)) (lf 68727060930605) (lf 3359103)) (node (node (lf 12081004709) (lf 16509747233) (lf 12081004709) (lf 12081004709)) (node (lf 121509793800333) (lf 9076680874462378754074) (lf 121509793800333) (lf 121509793800333)) (lf 140204444672215) (lf 7600770210677578252312)) (node (node (lf 11745419407) (lf 9076743914961557405704) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206597) (lf 115459861659686) (lf 134705007206597) (lf 134705007206597)) (lf 3211529) (lf 6862945487022662680606))) (node (node (node (lf 25840603766799) (lf 9298077857433082495048) (lf 25840603766799) (lf 25840603766799)) (node (lf 12752216218) (lf 1107963581577969678) (lf 12752216218) (lf 12752216218)) (lf 8523603999) (lf 3359055)) (node (node (lf 981886983952629915) (lf 17248206870) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 47834058006599) (lf 6051225692985136201750) (lf 47834058006599) (lf 47834058006599)) (lf 1135037413930401964) (lf 6420169578360718196752)) (node (node (lf 10920724719606218145800) (lf 7748272096877392019464) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14966972619) (lf 91270471270436) (lf 14966972619) (lf 14966972619)) (lf 16712130805) (lf 6641539521041959993372)) (node (node (lf 1378133375436881971) (lf 9002686724887965515788) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609976631447) (lf 13288128562) (lf 122609976631447) (lf 122609976631447)) (lf 3326229) (lf 8043591150937750011934)))) (node (node (node (node (lf 2617368583) (lf 8043708244528061857822) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675520925860) (lf 1062926485121548300) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885015) (lf 9076707919149887209540) (lf 16711885015) (lf 16711885015)) (lf 3326245)) (node (node (lf 46732801187861) (lf 909815644542287880) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 10334978068) (lf 4228309023) (lf 4228309023)) (lf 2105567) (lf 3244397)) (node (node (lf 86441664369572614550765582) (lf 1157533967026012198) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490512009) (lf 9076680872263355498518) (lf 13490512009) (lf 13490512009)) (lf 1974481) (lf 6346436645261274316816)) (node (node (lf 7315267629) (lf 84671522357256) (lf 7315267629) (lf 7315267629)) (node (lf 1728595) (lf 111061680865316) (lf 1728595) (lf 1728595)) (lf 1720445434923499582) (lf 9371720694350722990108))) (node (node (node (lf 110512261243017) (lf 7527055302971760164908) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 134149814779916) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066907) (lf 115462277578826) (lf 122610245066907) (lf 122610245066907)) (lf 3227955)) (node (node (lf 100066162573463) (lf 1157554856002420748) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564861) (lf 111055640870932) (lf 1564861) (lf 1564861)) (lf 16712081577) (lf 3449251)) (node (node (lf 1319057) (lf 1157554859894734918) (lf 1319057) (lf 1319057)) (node (lf 59928551710789) (lf 7305649328194964455450) (lf 59928551710789) (lf 59928551710789)) (lf 139104933028021) (lf 7896125277042280857616)) (node (node (lf 1062952877965025444) (lf 1107960283043086344) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 64327135158293) (lf 7453367402570055188518) (lf 64327135158293) (lf 64327135158293)) (lf 3227907) (lf 9297996768450533867548))) (node (node (node (lf 42334217805837) (lf 7822257255745224917044) (lf 42334217805837) (lf 42334217805837)) (node (lf 1531963) (lf 84671925010446) (lf 1531963) (lf 1531963)) (lf 16980353243) (lf 3293509)) (node (node (lf 7969822190145161576584) (lf 88521021014036) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 1107996566926999572) (lf 46734412161093) (lf 46734412161093)) (lf 1639371844329504812) (lf 3506559)) (node (node (lf 2751782919) (lf 5239505895649074839560) (lf 2751782919) (lf 2751782919)) (node (lf 8117504253868195217548) (lf 9076707896060143026202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140204310421687) (lf 8855148807692109463576)) (node (node (lf 7583703087) (lf 135249057988616) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653364932) (lf 135251071254566) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3326221) (lf 7600833264370896437278))) (node (node (node (lf 9961448981879765196806) (lf 88519813898248) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8389107771) (lf 107761669537806) (lf 8389107771) (lf 8389107771)) (lf 14967038159) (lf 3277139)) (node (node (lf 33537051025421) (lf 1098966830100152346) (lf 33537051025421) (lf 33537051025421)) (node (lf 5839052807) (lf 84672461881366) (lf 5839052807) (lf 5839052807)) (lf 17114734767) (lf 7379400270195359711248)) (node (node (lf 92919941079177) (lf 675614712372822024) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 945846087204618276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2072701) (lf 7526983236581629083676)) (node (node (lf 1482805) (lf 8707556834106585333772) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1107996566926999602) (lf 135804653068487) (lf 135804653068487)) (lf 3375385) (lf 9150404802561591132190)))) (node (node (node (node (lf 4765048839) (lf 9150539910550412492830) (lf 4765048839) (lf 4765048839)) (node (lf 65424633258007) (lf 8707745985290935238668) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885001) (lf 129755526299716) (lf 16711885001) (lf 16711885001)) (lf 3457321)) (node (node (lf 1243039680132513813) (lf 17248092168) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819292335) (lf 909817289648668692) (lf 12819292335) (lf 12819292335)) (lf 1810593) (lf 3408241)) (node (node (lf 8191075032088930599054) (lf 11141390374) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7969930299079227113608) (lf 7748542320551616135190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16577880275) (lf 7379472327789397770256)) (node (node (lf 7315365933) (lf 90169080578056) (lf 7315365933) (lf 7315365933)) (node (lf 185823505580115) (lf 115459727441956) (lf 185823505580115) (lf 185823505580115)) (lf 17114783935) (lf 8043564128240474112028))) (node (node (node (lf 109962438312073) (lf 8043618180232095678508) (lf 109962438312073) (lf 109962438312073)) (node (lf 8120639529) (lf 6051207674188580175886) (lf 8120639529) (lf 8120639529)) (node (lf 999920078253801626) (lf 9076861049233799479378) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359035)) (node (node (lf 117659959279767) (lf 88520215658510) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548473) (lf 135247849472020) (lf 1548473) (lf 1548473)) (lf 16644964520) (lf 3219847)) (node (node (lf 1315079681447624741) (lf 17248600134) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 100344827939109294114897932) (lf 7231871359099246788634) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1135043461982863540) (lf 6346382606463792283672)) (node (node (lf 8707709976289488437388) (lf 7453376393276635529224) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632852) (lf 107763280150566) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3318163) (lf 8043699236229295472668))) (node (node (node (lf 1207006484530167821) (lf 8043699252721969889338) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 4228341787) (lf 7453232281387094294542) (lf 4228341787) (lf 4228341787)) (lf 14832738461) (lf 3490121)) (node (node (lf 50029859676187) (lf 111061479538708) (lf 50029859676187) (lf 50029859676187)) (node (lf 178126521434181) (lf 1108000964973576212) (lf 178126521434181) (lf 178126521434181)) (lf 130307900154029) (lf 6346364587667236257808)) (node (node (lf 10846928735012546469894) (lf 639585915219591176) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535523139599) (lf 9076861018447473901594) (lf 44535523139599) (lf 44535523139599)) (lf 1144050661371822262) (lf 7527046284777389129752)) (node (node (lf 7583703057) (lf 738667307118788620) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 1062957271447273522) (lf 47834326425623) (lf 47834326425623)) (lf 3408145) (lf 8043564129339985739806))) (node (node (node (lf 13892722831) (lf 134151224172660) (lf 13892722831) (lf 13892722831)) (node (lf 4094009373) (lf 8707809036785230168078) (lf 4094009373) (lf 4094009373)) (lf 14966972575) (lf 3539285)) (node (node (lf 85837127663781805736230924) (lf 1157532867380150308) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13826064583) (lf 90170020102166) (lf 13826064583) (lf 13826064583)) (lf 15772278959) (lf 8043483056850111528976)) (node (node (lf 11342766217) (lf 9126969352) (lf 11342766217) (lf 11342766217)) (node (lf 5436465169) (lf 7748515306650433257508) (lf 5436465169) (lf 5436465169)) (lf 14020102025498824900668) (lf 8043492070646436053020)) (node (node (lf 64324987412517) (lf 7231862344203410636812) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571222) (lf 1108000964973576242) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490073) (lf 7600896314765679738910)))) (node (node (node (node (lf 40133852209159) (lf 9150548917749667250206) (lf 40133852209159) (lf 40133852209159)) (node (lf 105015642742935) (lf 108861046964236) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398278219) (lf 9076707920249398837318) (lf 51133398278219) (lf 51133398278219)) (lf 3195179)) (node (node (lf 47830836387863) (lf 725164211797442572) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325167) (lf 11006148628) (lf 17114325167) (lf 17114325167)) (lf 1712289) (lf 3539313)) (node (node (lf 1318945) (lf 1318962) (lf 1318945) (lf 1318945)) (node (lf 181425459003467) (lf 115458787917846) (lf 181425459003467) (lf 181425459003467)) (lf 68727597867061) (lf 9150359758868735950864)) (node (node (lf 97318390243469) (lf 9076545756577952743432) (lf 97318390243469) (lf 97318390243469)) (node (lf 133605361377491) (lf 134151425392676) (lf 133605361377491) (lf 133605361377491)) (lf 1056889) (lf 8043600157037493141532))) (node (node (node (lf 1663117) (lf 8855364991469339918380) (lf 1663117) (lf 1663117)) (node (lf 12416639129) (lf 9076473702282449567758) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 134156257230956) (lf 6241869853) (lf 6241869853)) (lf 3440961)) (node (node (lf 48929945346069) (lf 78068681285646) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515697) (lf 1062957271447273492) (lf 1515697) (lf 1515697)) (lf 15906726091) (lf 3441021)) (node (node (lf 99517413531813) (lf 1157560360003092588) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306960629963) (lf 1062934181702942746) (lf 130306960629963) (lf 130306960629963)) (lf 8523817079) (lf 6420178589958019465240)) (node (node (lf 4228243471) (lf 9076707886164538376200) (lf 4228243471) (lf 4228243471)) (node (lf 121510330785989) (lf 9076707902657212792870) (lf 121510330785989) (lf 121510330785989)) (lf 3482023) (lf 8855419025868775440412))) (node (node (node (lf 112711552868493) (lf 9150566947541339553850) (lf 112711552868493) (lf 112711552868493)) (node (lf 12752224443) (lf 909805195020877838) (lf 12752224443) (lf 12752224443)) (lf 6376087583) (lf 3260747)) (node (node (lf 1270064574955225115) (lf 738678859641421846) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 13691846853) (lf 15838576660) (lf 13691846853) (lf 13691846853)) (lf 139104127393965) (lf 8043465042451602014224)) (node (node (lf 12215189671) (lf 6124958618387998687240) (lf 12215189671) (lf 12215189671)) (node (lf 14027448523) (lf 7305658340891777351716) (lf 14027448523) (lf 14027448523)) (lf 2039929) (lf 8043618169236979400728)) (node (node (lf 11879686289) (lf 1107962482066096140) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 909835981346619442) (lf 135804250415303) (lf 135804250415303)) (lf 3522833) (lf 6862999530218191224862))) (node (node (node (lf 82209907429036952849072140) (lf 725162012505718792) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 9076897040647423164430) (lf 16980091061) (lf 16980091061)) (lf 761945) (lf 3375457)) (node (node (lf 17044242358287) (lf 1157554857613033508) (lf 17044242358287) (lf 17044242358287)) (node (lf 40136939708425) (lf 91269531746326) (lf 40136939708425) (lf 40136939708425)) (lf 131957100495022) (lf 6641539514444890226704)) (node (node (lf 6789194545579406164104) (lf 675614714251886600) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7583965201) (lf 7453376408669798318116) (lf 7583965201) (lf 7583965201)) (lf 139104664527069) (lf 9371657643955939688476)) (node (node (lf 64324987297813) (lf 90169349013516) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 15838576690) (lf 8120901719) (lf 8120901719)) (lf 3391773) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 2617319431) (lf 8043681222930297585694) (lf 2617319431) (lf 2617319431)) (node (lf 134153036562613) (lf 891789696731332620) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 108864805060676) (lf 8120901657) (lf 8120901657)) (lf 3227941)) (node (node (lf 29139004497941) (lf 88519813251080) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341791) (lf 1062934181702746132) (lf 4228341791) (lf 4228341791)) (lf 1827037) (lf 3514795)) (node (node (lf 52231030431771) (lf 17248321572) (lf 52231030431771) (lf 52231030431771)) (node (lf 110514274869385) (lf 10066739222) (lf 110514274869385) (lf 110514274869385)) (lf 1657395039200477232) (lf 7822131135164449013776)) (node (node (lf 19998916654) (lf 7231817306008113594376) (lf 19998916654) (lf 19998916654)) (node (lf 14027432081) (lf 108862657576996) (lf 14027432081) (lf 14027432081)) (lf 1153060609204125884) (lf 7600833263271384809500))) (node (node (node (lf 9740205143287027277830) (lf 9371927861033094037534) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1107989974287311014) (lf 9076743917160580661260) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510733439179) (lf 135253218738246) (lf 121510733439179) (lf 121510733439179)) (lf 3506477)) (node (node (lf 10256777044238889312262) (lf 1157532865769537548) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 466993) (lf 11140382740) (lf 466993) (lf 466993)) (lf 974887) (lf 3375481)) (node (node (lf 1319071) (lf 17248583748) (lf 1319071) (lf 1319071)) (node (lf 1053962173398221003) (lf 135249997512726) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 139104664576181) (lf 8043618164838932889616)) (node (node (lf 130303739076749) (lf 945830694041829384) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1062940778772709414) (lf 1744981) (lf 1744981)) (lf 2105585) (lf 8043618171436002656284))) (node (node (node (lf 24740957921293) (lf 7600959373956556062766) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416524441) (lf 8707556835206096961550) (lf 12416524441) (lf 12416524441)) (lf 8389369885) (lf 3178821)) (node (node (lf 119307280507017) (lf 10805690382) (lf 119307280507017) (lf 119307280507017)) (node (lf 2105505) (lf 13288128532) (lf 2105505) (lf 2105505)) (lf 62129722466349) (lf 3383707)) (node (node (lf 1368103) (lf 16510099574) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 107762474844186) (lf 130305886822541) (lf 130305886822541)) (lf 140204444672183) (lf 7822131139562495524888)) (node (node (lf 855780697969049742) (lf 115457848393736) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 990910679573217476) (lf 9076861025044543668262) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178765) (lf 8043537107742221467678))) (node (node (node (lf 43432789811215) (lf 8855419052257054507084) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124085) (lf 9529868302) (lf 4094124085) (lf 4094124085)) (lf 14967070935) (lf 3457359)) (node (node (lf 1286173) (lf 747686059164614682) (lf 1286173) (lf 1286173)) (node (lf 5839069255) (lf 6125012669280108625942) (lf 5839069255) (lf 5839069255)) (lf 17114734827) (lf 6641530507245635469328)) (node (node (lf 10920724719606218129416) (lf 9002650693891923230728) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13893197967) (lf 882795691481907236) (lf 13893197967) (lf 13893197967)) (lf 16712130745) (lf 6715326497336932417564)) (node (node (lf 168228903354419) (lf 6051225687487578062860) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804116164807) (lf 945866977925742642) (lf 135804116164807) (lf 135804116164807)) (lf 3211543) (lf 6863008537417445982238)))) (node (node (node (node (lf 4764852231) (lf 7896161313535881281566) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 1098955282677383180) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 111063828348996) (lf 14564384921) (lf 14564384921)) (lf 3211559)) (node (node (lf 1243022086335823893) (lf 1098966828892192776) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4228243487) (lf 90163309215764) (lf 4228243487) (lf 4228243487)) (lf 1826977) (lf 3342701)) (node (node (lf 87421577519247) (lf 909818394999078950) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399365) (lf 107762206408726) (lf 14027399365) (lf 14027399365)) (lf 1974449) (lf 7527028265980833103888)) (node (node (lf 3020201997) (lf 738665109035188232) (lf 3020201997) (lf 3020201997)) (node (lf 50033618231379) (lf 8707809048879858073636) (lf 50033618231379) (lf 50033618231379)) (lf 1720445434923302974) (lf 6862972507520915324956))) (node (node (node (lf 92369178460297) (lf 8855220876281263800364) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825639449) (lf 135249326424076) (lf 3825639449) (lf 3825639449)) (node (lf 120410684874907) (lf 129755928952906) (lf 120410684874907) (lf 120410684874907)) (lf 3277107)) (node (node (lf 117658348617879) (lf 1098966829160628236) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564857) (lf 115454224252948) (lf 1564857) (lf 1564857)) (lf 16174882985) (lf 3506553)) (node (node (lf 1351717) (lf 1098987171535028294) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 8707601877799440515098) (lf 42336231399437) (lf 42336231399437)) (lf 136905641074869) (lf 9150503874056812068880)) (node (node (lf 1062946280693858444) (lf 9127215112) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327403610181) (lf 7748515307749944885286) (lf 64327403610181) (lf 64327403610181)) (lf 3252619) (lf 9371783744745506291740))) (node (node (node (lf 1206988891270283277) (lf 8043618184630142189620) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 33539064487963) (lf 7748371179367729233934) (lf 33539064487963) (lf 33539064487963)) (lf 14832804045) (lf 3342661)) (node (node (lf 972878685320454280) (lf 10804936724) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1459212463857270853) (lf 13556596756) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1639378441399271468) (lf 3539327)) (node (node (lf 3691372583) (lf 7305541231908302716936) (lf 3691372583) (lf 3691372583)) (node (lf 8707854109071898132620) (lf 111061009776666) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805995245751) (lf 9150296712871999160344)) (node (node (lf 3288703017) (lf 7305550241306580729868) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269854716100) (lf 891820483057057842) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3211535) (lf 8043555122140730982430))) (node (node (node (lf 9961593105863934074886) (lf 88520082333708) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4094074925) (lf 108861181181966) (lf 4094074925) (lf 4094074925)) (lf 17114587351) (lf 3293523)) (node (node (lf 51129237069837) (lf 10805788698) (lf 51129237069837) (lf 51129237069837)) (node (lf 12027664488512367419398) (lf 7453223278585886048278) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16174932143) (lf 7526974222785304559632)) (node (node (lf 11342766245) (lf 74770146295816) (lf 11342766245) (lf 11342766245)) (node (lf 5436465229) (lf 1107975676205875236) (lf 5436465229) (lf 5436465229)) (lf 68727329366109) (lf 7600770212876601507868)) (node (node (lf 31339638579237) (lf 9002704739286475030540) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 13556596786) (lf 122609976533143) (lf 122609976533143)) (lf 3408153) (lf 9297978755151535980574)))) (node (node (node (node (lf 1122313) (lf 9298113863140357341214) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 107761535320076) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564270233) (lf 9076897070334237114436) (lf 14564270233) (lf 14564270233)) (lf 3506473)) (node (node (lf 1237015) (lf 725157614727577612) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 945846087204503572) (lf 12819292319) (lf 12819292319)) (lf 2105561) (lf 3457393)) (node (node (lf 8191210140627843104918) (lf 17248337958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 9076707893861119770646) (lf 1663051) (lf 1663051)) (lf 135256306770130) (lf 7527046280379342618640)) (node (node (lf 7315234829) (lf 747672308289945608) (lf 7315234829) (lf 7315234829)) (node (lf 185823505596499) (lf 9076861023945032040484) (lf 185823505596499) (lf 185823505596499)) (lf 1153061708849987774) (lf 6862999529118679597084))) (node (node (node (lf 900812294652559497) (lf 7527172396562072010796) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639513) (lf 6124994650483552600078) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 129756465823826) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 1253401) (lf 738678859104550926) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 409620) (lf 1548465) (lf 1548465)) (lf 16107765928) (lf 3375485)) (node (node (lf 160531650773029) (lf 1107996569813041226) (lf 160531650773029) (lf 160531650773029)) (node (lf 114912724082829) (lf 91269800181786) (lf 114912724082829) (lf 114912724082829)) (lf 1117027414004367540) (lf 6862891440528599253016)) (node (node (lf 1433647) (lf 9002902895471056437256) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 9002902911963730853926) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326211) (lf 8043708243428550230044))) (node (node (node (lf 11611021453) (lf 8043708259921224646714) (lf 11611021453) (lf 11611021453)) (node (lf 3959840795) (lf 7748380186566983991310) (lf 3959840795) (lf 3959840795)) (lf 6376087639) (lf 3162443)) (node (node (lf 50031738724379) (lf 134151224066068) (lf 50031738724379) (lf 50031738724379)) (node (lf 178126521466949) (lf 14093533204) (lf 178126521466949) (lf 178126521466949)) (lf 139104396091597) (lf 7526956208386795044880)) (node (node (lf 100617059377319) (lf 5534662808028219293704) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 129752707727386) (lf 43435743043599) (lf 43435743043599)) (lf 1117028513516011702) (lf 8043555118842196099096)) (node (node (lf 11879702701) (lf 76969169551372) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 1098986069003108402) (lf 65426781003799) (lf 65426781003799)) (lf 3440913) (lf 8855220868584682405918))) (node (node (node (lf 113811198828687) (lf 1319041) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107757) (lf 115458251046926) (lf 8389107757) (lf 8389107757)) (lf 778333) (lf 3359063)) (node (node (lf 121508719730843) (lf 891802896977936420) (lf 121508719730843) (lf 121508719730843)) (node (lf 14362935495) (lf 747680004871340054) (lf 14362935495) (lf 14362935495)) (lf 17114456239) (lf 9150287701274697891856)) (node (node (lf 11879653541) (lf 5682272789415183171592) (lf 11879653541) (lf 11879653541)) (node (lf 5436448841) (lf 9002893903664964468772) (lf 5436448841) (lf 5436448841)) (lf 14020102025498824769596) (lf 8855148809891132719132)) (node (node (lf 64324987412501) (lf 7305649320498383061004) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076770979996205891734) (lf 14093533234) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522841) (lf 7822257243650597011486)))) (node (node (node (node (lf 22541666230281) (lf 9298122870339612098590) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802505322663) (lf 9076707888363561631756) (lf 135802505322663) (lf 135802505322663)) (node (lf 51133398212635) (lf 111063962566726) (lf 51133398212635) (lf 51133398212635)) (lf 3244331)) (node (node (lf 47832447000599) (lf 1157515273583230988) (lf 47832447000599) (lf 47832447000599)) (node (lf 516153) (lf 882796790993436692) (lf 516153) (lf 516153)) (lf 9445732885817342951584) (lf 3178869)) (node (node (lf 270367) (lf 2105394) (lf 270367) (lf 270367)) (node (lf 181425459019851) (lf 9076861016248450646038) (lf 181425459019851) (lf 181425459019851)) (lf 68727329169461) (lf 9371720687753653223440)) (node (node (lf 130304007577765) (lf 91268592222216) (lf 130304007577765) (lf 130304007577765)) (node (lf 119861130461395) (lf 135250937036836) (lf 119861130461395) (lf 119861130461395)) (lf 1056881) (lf 7379535384781250838556))) (node (node (node (lf 1269903) (lf 9298086849239174463532) (lf 1269903) (lf 1269903)) (node (lf 16711622839) (lf 82472901722126) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 135255768875116) (lf 8389369941) (lf 8389369941)) (lf 3473729)) (node (node (lf 84626873552489231146975240) (lf 78073983025166) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515681) (lf 1107993268392067092) (lf 1515681) (lf 1515681)) (lf 1925323) (lf 3473789)) (node (node (lf 98967590600869) (lf 15839010924) (lf 98967590600869) (lf 98967590600869)) (node (lf 121509793849485) (lf 1098962979258777626) (lf 121509793849485) (lf 121509793849485)) (lf 140204444672243) (lf 6641539518842936737816)) (node (node (lf 11142112670088899641358) (lf 111059801817096) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206611) (lf 111061815083046) (lf 134705007206611) (lf 134705007206611)) (lf 3514795) (lf 9150566931048665137180))) (node (node (node (lf 918828892453732493) (lf 9298140900131284402234) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 104466222637210) (lf 945833992576712718) (lf 104466222637210) (lf 104466222637210)) (lf 8523604055) (lf 3293515)) (node (node (lf 1270064576834273307) (lf 945844442500841494) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 14228717765) (lf 1108019656671526932) (lf 14228717765) (lf 14228717765)) (lf 1135039063399416012) (lf 5829873768000938803216)) (node (node (lf 12215238823) (lf 639585917232857096) (lf 12215238823) (lf 12215238823)) (node (lf 14027448519) (lf 7453232293481722200100) (lf 14027448519) (lf 14027448519)) (lf 113643749955258445950812216) (lf 6198817663272125448220)) (node (node (lf 16174686381) (lf 9395404812) (lf 16174686381) (lf 16174686381)) (node (lf 119311441649815) (lf 1062958370958917682) (lf 119311441649815) (lf 119311441649815)) (lf 3178773) (lf 7600869293167915466782))) (node (node (node (lf 82209907429036952849072136) (lf 725164211529007112) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 134149948997646) (lf 16980091053) (lf 16980091053)) (lf 761937) (lf 3408225)) (node (node (lf 34636696870935) (lf 1098968479837356068) (lf 34636696870935) (lf 34636696870935)) (node (lf 12101460473106039095304) (lf 891795194289471510) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 139654084542638) (lf 6862900443329807499280)) (node (node (lf 3959808045) (lf 7305586267904576503816) (lf 3959808045) (lf 3959808045)) (node (lf 14027448525) (lf 7748524313849688014884) (lf 14027448525) (lf 14027448525)) (lf 139104664527037) (lf 6862945485923151052828)) (node (node (lf 134702591025317) (lf 7453232280287582666764) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401625) (lf 1108019656671526962) (lf 5973401625) (lf 5973401625)) (lf 3473693) (lf 9150422816960100646942))))))
set_option maxRecDepth 524288 in
private def p21418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x334a1dac59b076919ee2018ce48ce7166c66e42738b3a09ca32ac121196d163e11d86728ac716742b145618b3a1582079c12101e503c609080f081eb048407a458d8b32163a2bac5990b19157e2ce855e824b166c2ba4081824a020203ec12500f9031609180c48183048c06040bf824602fa061c123018515de2cd85768af7166c2bd45738b3615ca2bcc59b0af114162cf85048c6f1a1c32a46038d0e180a08fc637023d18ce31b86328bd718dc2f545e58c6e17922e6c6370b99178e33d85e28b9719ec2e546678d32199a314c6990c51194e35686528bf71a442fd45e18d221782340c6a50d19172635285c88b8b1ad42e2467f8d661a7a242c689090919f634184848c831a04242463f8cfe12122dbc67d09090aae32082aa8b5318fc15540018b52000208fc5b7000101fe092807e821b047c0864c878b463382430c12510c114262cf8508908f10446434685870a211a102c241040902160968084810704b4041411b824e046a08bc127022d033e09580ce819304ac06440cb8256032a2c5c5a30b1515ae2d2856a822b049c08a4119824e04622cbc5a10b2d16262d185888b0f168c2c345858b461612309c6ad0c25190e0f5862f030918e615584850d0a190a31ac3a70725096615582590c6a18e2675c6390555191615586450c8532160f581870c5f32143174ce986d60be2657c5dd195d339e10781ea8b6316c400048a1815a153c0574869895224d2037c07b00dd16ae2d5800090cf22840cb891090cb22cc19889408e471c8c395806b0e05218e03380690fa920de4348867098a20ea417c865106e131443147298fa61ca22e8c071000220bc2e84ce58242022411980c499c70e14225849e8a0f167c2834ce18a6211442c34cdf8b460914296856a83bb07740d84cdd84f215e266dc1250092111407a4cd9824209d402380f499af07d40fe8aaa8c4b000431280da8bb308dc20384850bb2030266ac5a70b4a318a11ac23502cd334e04484410bf9176e34385da90c307541be807c8f5f111c65b87af0af5200e1f480ae8f870c1c16e47af8d82180634386008f1b1444251477d8f1a1f0c3d780d90ef91e363c6880301aa2182668c2d906a1333e2898c42999b23c412b891e904f169c2d081b709fd1e3606b80d3104d1c7e2d385a109f11be63c686f9009a1c7a3c6c04900961e32665c30505bd33261838030998f0aec159825c998b048c2238087196d185634c86148bfb048c2fe4cc38a2614ca31ec2ab018618f42f8c6ad0be1330631e82aa991f323c15546ab8b4e168424d86ab09fd32fe09180c5010232f62f886ad0bad198e09080d508ba198c07945f58d0e17d265dc4bb09c132e625d84f8996f09e407a42738a3a09ca65ac4850bb317c435686808b7b16f42ec4cb3897613ea2fec0c50bfa03d262fc39318be079a658c5a50b420fc42a94caf8b4e169424d8497062a12ca656c31305b932ae64c81388bbb169c2d28175096917062e085dc858f126c16382c500be00e40424ca98b4e16940b784b48d770b4c64c81368bfb17f435d85ee8d2f16f434b4ca7858a0aec0d64ca399460c02652c12f0419328e16583ce8c33170430c4ca18b4e16942594c9f827a083264ec03d06a114260ea837d0a1109ce139857a8d731aec35c43b58a36100421f8563076a16fc3544c9b85ae193c306813a9933182c326c67b0c9923f628984a28bef17042fb48ad915a063c47e4c978b4e168c25d84de992b0e5c336c0010cda1a442d845c3800200a42d486b30b85324e1f482f88f1707f409d427784ee09b4134878a84ef1e0c13b87ac99230aac2b08c8f8b7618f2643c385190d1aae24685a10d5503e609480f8991b121463d86c50cf9322e36385909913075c0d84c8785b20c52453c41105c1229645288a70591211e16c844f069918ee31d82aa900b0e04643849e8fa7201403480670fa520164028065108d1b1e36382aa990f0c0c1b646ab86da12fc27d46858b821a22339c157044916ee2dd86aa8cc712142fe86bb0cfd16fe35d8672899316fc3428484866b09dc22184c903360cd431386870cc51b1e31c86c58d8e1b122f3c6b50bcd17e635285f8920b241448382c8840b04f413d8204990b1a4431040cd82560332641c395063a320630f866a98ff1a942e846358d8e18d263ec329063916462cc84610b2131ee2cc859098f31aec2fe4c778b3e141c63ac2ab0d2e1a6431f4679890a19e4363867c8cef1b1c33b46658d261b1c332468b8d661a2a2f4c6910bd131ce2da818698e306ec0c34625905e17e22dcc5b90c4916d631185b3800216d42d94849863e21240c345cf8d6a173a637c3e9016931b6211865b98a20c7a2d6c5ad0001187e352865a8b5f187c09b85af0c0d18362dc860c98d7181430d4c698c8e19a2624c001189204ea2efc6b30bbd319e0f48c5f072919be33d866e98cb1a443364c63860a12ca630c39703d6317e337867b0c613176074809498b7084c0f54c598c561816359860498af07d40f445c78d66171a62ac6910c5d314e18e8c518002196c417c6a50b59131e2d385a3098e20ba627c83105a52126311865f8cf6197a418c6570c8f1acc32344c78b4e168c26384c9109120be41884c3105d313609c8c4b8002312630286b30b51311e0748054988b1a9430f4c4387d20e92435c4c7099221aa307c6b50c1d) (ReplayFast.packedGroup 6 0x1f5a30ec93b104e06b42d385a109f61c7c0db835300e2173c30e865903060c6c0c4832919660b1a41dc493057603e408d85b9904e24ec24b849b09260b1415d803b007e06c41a7808310ca22cc46481970f961c5c03380650b71046e04b848d0566046c08bc03f022d20de66a81ac869733541a54827892e25022eec1b719cd0b062d385a3058220ec42184c310810b060c485a70b4621ac41b41ad90d2245c0d685a50b4e12d40b082c505820aec15985dd195224d444a890500123612355cca9195d06b624d848d035a0db424b86ab0072219a355c497195200e445641ad892e06b4413886700721aaa413c1ad127624342d285a7096a20f40bd88850012209c33446ab85660b140e386aa907b125c48885a70b4a12cc17d84b502c20b1416088f302fa06441898dd5121106b62d385a5096a168465484ff0e3e06dc0e281570942155424b81ad120620f40c884a5125920f625288f8835b0aec1628497035a24ec45c84970b4e168c2dc883d107e130c4a048b9927633dc47c83571171377e10881e69207125c48144c78b42125c2d384ff06a616e426389409bbb064467b4ddb87e2089a6dfc5a50b4236fa6ecc85f01a61f0264bc497192e250241bc5a70b4620da6ebc1970b71375619686ba9ba7108c1ca4dd18b7619026e7c4c30b7124f662a81e6920724f40c889029b9b1a042664dcb8ff21f9c04f87429b9306dc27d4cb386521f0c64b4caf892e0b1416082bb056625040c88904994314ec63d48ad915a227e0c88197113d325e49d832d124d24860b68140892f125c445c2fb1941125e65981b70b4e16942d182c50576125c66a84b3062612ec27084df03120d1c0d58ca91242222c4868183000e16d2490c4a9110a060c00485b491eb07f409c44978b4e16942d1849b092e12d4259816111ea32bc18a817b0976325c27083290312248435d88f3095223e2490ccaf124212a448448f5992e0ca42d285a7096a32cc6e481571952168c6e588f51b9a33da6e5c5a70b46372c6e6c1891975372e65981b703060b4c323861a8b7316e418d4dc99966169c2d082c50566071c25d836b09f1371e19482da9b8b12ec2514dbb9b7614126e1c5a70b420d8427c439187520e4267ac32f19e916be2d781849b831ae431f4dbf87e215626dec18f0c0a04da6ddc6970d9536e662281869967169c2d08cb29b6f112421a429b85360462016c02d048e033a689c1b71a2536d614a82288b9b17343304d5d841e35726d9c32d05ae0c741d3841b074536c6107815c9b5f16d40c24dad82de05726d5c0e900aa17242d64da9836e083c64240dd8b6217ec06e4da784f6075c1644da580f6367a6d1c00319f519a62da8182859f0b3c325861f06360d4c33482f8954b0ea455246798002191c6c540cb8826032a212c67908490e0e1c182f49a2b001c08f46c78d8e16320ffcd371a2905e60bc81ff028534be69786b58c4618c435a4da185f63592167c2cf05f60bdc334c3d10cd1367e0cb80529b3b05ec18684b69b370e4c17d83d105ed36660b7815a8b7316e43304ce799ce057a6cbc2151a59365612b8c8499f30c1467c4d9386260b7a6c8c2d71b1f0e9c1d14d8d88360c7432b864705ad362e19682d699f716b46b2861f19f536260f58d8798aa16c26c2cc4b026d360e21b82d69b03055c67b4d7f84ae07aa6bec23f0ad535ee1af830905e935e610a81ea9aef056c25784fc9a830d4c6a082f498b7095c62d4d75860a0b726b9c41b07460e9c6b8cd3705ad35be005811e9adb0f041704d6b8c4635a6326865f05a633ee67d831a9acf002c2d94669872619ac334861f0c8e0c6c67d82ce9acb34dc1694d63800a16b26b0c173043205726afc0050b6135760f681e69ab70bec16d465d8cba0c6a6acc1c102e2056a6abc3ad0725355610a8d3a9aa719b41c94c4f989e0c6a2dcc5b90305354618382de9a9f0c1417a4d4b82c604da32ecd4b0cb935362d883a71a9731941c94d498c060aaa6a3c30505ed351616f82dd0812113c24f4d43881a15aa6a0c2fb1a3134fe32f866f0c6b0c6c194863505b534f61968d1910620c6a69dc1f503cd34e668c8d378c8e000269ac24d18e134ce0c8813a9a6306ec0c14d2f8cde197c211831d072a0ca41d382e09a5b02e400280a70bd216c2695c0030b6534a62d9863103cd349e08f8d258cc20c6a691c6970a0d34860ff816b0285347e0fb81e69a3b1aa435c85769a37079c290867f0c550d161a282e09a330cb41694d1780f6014a68ac32d07560b5a689c20f02bd344618f83d106a60be2640c42305ea0bdc1a983d1063e32043464d0f82c2056a686c0050b65342e337860a9a1307140ad4d0786d60bd2682c1f319d9340e1d681f718bd34061078cf782be05740db816119ed33fe0db818299fb108c34682570cd63184622820f030e06dc0af4cfb85f633e61a982f499ef16bc0c14cf587561a7a679c00300f616b42e4805299e3182c3118cd299df07d4676c1e718b3316409d4ce584ae190a670c64b0d02133a66ec5b919a704dc65bc1830f5f05840db815a8d6b095c0f4818503da06240a246b389921b32265c56d0a06132a356c1bf0c5216a2352c35306351a7e1c98c6905ad1a66198831a8d23108c12b831f03d618cc330468d88460e5a344c5050d2e19f22ecc1230bb11a1e09087ae8cc710f433146838806)) (q (ReplayFast.packedGroup 6 0x151e24782b10a8e165a168c56101a6049c09482d1050a0a0c14487d50fd21df40ab84f319620afc15882269963153425144618d2e21aa168c56101a61efc09681270e16047409482b9092a0b440e581d50faa208425784ef09da201c406877d06f611842c4858d16ee1aca168c56101a61efc09681270e1609ac54c811d19820aac2f885db195e201c16884b1104519d62bb882485a31584069812705a21f9454c812d0e1604743df826b198217c415585db195e201c25788210c02191433a86c305721254658858b0a3214c44088441076d0b4608e856101a61efc1358cc10be22a6404382d101890ede04480c519b60edc00c8d649963158413580d3024e04a45bb88250ce615dc28e84c50a321f94102871e995f00841bd8ca9818a237607480808f7f049c2cf859d104212b441142d1824e158406982b9092a0b442cd858910490b462b0812701a62a64096870b0032047c3278021100e021c135811d02520aac3008cdb04c21efc40882d10f830b6449247bf99b6127424a844119b203d40228cf3069e010445a46a7803e074c46e80c48ac304a42b0856f0f8115d629e8c7a8adf125415c85888ac3049c0948775050e2a641368ca90f7e08dc2038129024e123c158893f0ac2165c3be812702521dd4232859b025a1bd408e85750f7a07541be86450c721ac42b785628aeb049c094877508ca166c09686f5023a163436486cd0d9e16ec3228563039615bc3ca84c909de0dd43db45618b3604a409686f5024e047429d85610d4e1ac43628645039607543ca87bd09da15d43be4ca999522a62655c52f0f7132a6094812d0dea32a44498021003e1ec42588780995304b40958031096200ba018c12d025600c2653c037003e224a64bc0b30136238a646c12d024e1bfc0ea87fc990f049c09487ff01aa1eaa0d6c127025206b2634c127025204ac39b80d50e85318643080e9018131663df80d310452dde069844710492a66093812902561d2c069873a9523167411b84071ba215824a5c07f0b7a16a24a0c09b0456352408641ad835a200249dc2f505f20bec1e88864926b24d454c83ab16ed24d61d483ad152124b61868c808803063c09b43c58802146c2af43c387860f14132492783220612490c2231009247e17b838105f1245e635813a8d7709fc0eb81aa89cb069c445834709c61aec27249138cc20c7a488c3b905bd24362f0860892130c1425b4907857e049c158812b015a376c05743918752210c1c8490587ae3182481c931094e242a47cc4a9094a244a479c4a91175239e25488e690ff23ac17e887e91e331640f44803824e04ac40148e58aca14d246ec5f11981232613c857691730ae4158825c9167159425c48ad9106129c448489f825a04ac0b0801f006e21e244ac1391a1a182a2f1c3eb044d09062aa84e7096508e6120823902b900762f1864d0b66024c00e82d49117069c0a241b3861a0bd20d7c1af056e06ca442c00f06ae349a435c1d506fa141a1fdc237080e030c65e807e87ef0fec24483f690d308dc2af48678822102417b41a3834a067c131419d833a068c13148658726210e63482d4822f0be408b84fe843b08740af484187aa0e4a41fc0b9011d05b60b68d990286248407cc15d052a08e407c483d889a162241dc16f047e057241bc47305330a642cb42c988ce0b22413c32f05a5202e6e08576900b07140af47d9828209ec0a147d787e202c2123c247015900a605c80288f9f05d40ad42c988160b223e4c16f09711e1646e887d0e2b04b4095816d005d1bb617d80368d7709f426b8c8705c11aae27084e304fa1a7e229858688e311c408a4659865a0c6a324c40907320fd230ec3eb0a2a0e822dcc6b90af1169e118851d0abd045e23785a6815701e423880ab052e045a2d3c2990aa2165a20cc27f09ba1622125c4190496033a2d2c5a50092013438a45a58f0a012c37645a187e20be224fc27d0b11126e1a382dc892f142c27e434989760d24249c50b09c512360b9821b02b903e607c8da6869703e46a242c981f2338a15ac0f91009099607c849e84c703e4164420b84c60ab4132420984160ad410442c79a6e0b5215dc05d00650ace6ec8824835b03543d6411b99560b5207cc11b126a03e425f8dc2823703e42d385a50b4212a448b84b5195212fc4838caf1b0213ea07cc4970936124c0d6834b035a0acc41b8927111603e448b88270236239449d81ad0b4e16942d084b509660c340b088951a32001c324860f094e252c6df8cb1041e12846e4815481f3222c41b8927035a169c2d28493057612cc1868ca90b720624246803b01f20b1a2dcc5a70b4a12d465481610d76241a2d1c197030513d623282931919131e149858c891b227c41342c587521a7a160c6c50b190ace66a8c9684c31ed440580d310a9046e41d811b098e16e4459849712762194249848d086a23c424d834f104e0b1415d82b30362098416081970e3e036441944c79076046c2d385a10926123416282b3007600e466388f1086a232400580fd0c3a131c27f81c709ea1aac38f44f5892e32a465344c78926123421a88f1104e24ec2d385a306a613d426381890cb2245c0dd87d91b9e1f5a32cc18902be083c48f8ccd0c85131e41384c70cb21c7e3b087cf01ae1f2232cc5a70b4605fc3fe84c51001131e413893b0b4e168c26387d9098a) (q (ReplayFast.packedGroup 6 0x13bc255877d0ec61de414481cb046e1b1a083c0eb025a049c08e812905721254634826b0ed21bfc43b8283190e08dc083847b06fa0dd43fe87f509d613bc2c4877d0fa206b414881cb04f21b1a083c0eb18d20a0c6438407046e21dc093812904d61da421e812d0dfe04740da877d08b6132424286cd0b8217dc083858d054232bc1db87f1003e12bc3e241b590ee03ac6348283190e101c093812904d61da421e811d051a12142fb85c109921abc11b812d0dfe06d43fa84c309da15bc3e88563035a072c034851b195e01f43fb84c70fe1130e093826b10ee03ac6348283190e101c0948769087a047414684c90d361ff46468506876f17dc2e08ca8851b09ac09380eb08b21fd40dac4eb020f09ac64681270ffa03ac6348283190e101c11b81290ed210f409686ff0ade21ac0d6869b0d2a09e42ed86b9020e19cc28c851b0a3a130c26287f70fba1fcc0da871e850721dc093826b01d604a41db8283051a115c22d87f908be1df2141c12704d603ac6348403080a1fdc3f884c70956323409387fd076e04b437f84b10f8a007c04085db0505131e093812d0dfe04a43b4849d092a01140248cd10fe50ede093812d0dfe0a3e1be837b0ffa12ac3f8428d81d6049c094826b0ed210f409686ff18d20474264863f090a1b0430b8c790b7e17042fb828d0ffa12b425587c50fe2074c1198cae851b03ac093812904d61da421e812d0dfe31a415c849d092a140c0ea828d0a32162c0d68673098613143f9871f051e1fdc0da87dd045e3314657804519a21fc20dac127025a1bfc15f82b9036a0114040801f041a04f43e241b58572127424a82c3036a0d4409e82d9096d0a3e093812d0dfe04a43b482b90586022428f86550fba01140da812f027a1f1400f823302cd0a36093812d0dfe04a43b482b9092a2324400858b0a5614b43fb87dd045e09c465783b684d704b409480eb01aa1bac14787a906fa0754093828d0efa09ac22e84818b1a348c365428f824e04a4146877d0b3209ac09680eb01aa1bac22e8c69025615bc2c681ad0d921b34367843b127e16ec1478c87095a12ac653877e851f04b409486eb023a08dc2038563099215c41ba86450f46072c277878e851b04b409480eb01aa1bac093828d0f5213b4275878f00f20194463428d825203ac06a8c69024e04ac1468c870a8e117c64b879a851b04b409480d50dd60df40ea859f08ba31a408e8407051a04a415c8495087616243d6428d89920a0e34d850684d704b409480eb01aa1bac634812705420a4c08180ff051e0a343be878f0f3613b42a387a9190e0df41fd8019003e16cc3bf861102ae055448a40eb824e04a413587fb01d6216c141846385260a3c3be84ed10890a0e094826b0f4e049c3fd80eb10b615bc6ec8279088e04ac3ae828310ba101c11b8877025a1c9c08e84630efa11942c686cd0d9e13243228375039611e642b84ef1089118e0968727024e1fec08e84ed09d6211442b81cb08c60dd431c444188ca131a083cd1d0ac503ae095826b0eba0a0c42e887702521e9c0968727024e1fec08e82b9092a0a7c2c48dd88183041c1be81d50c720aac07580ef0bb617d443080fd0181041e0ea8106853f0754203823704f20a7c083c107020a040415585db0bea318214fc279088e0df40ea8407046e18e4242810301fe170443080e90bb10a0e43b826b02561d7409487a7025a1c9c09387fb09320afc08e82b9092a12041418233045608bc4158851109e12b42a3885b0efa0df4232829f0b1615ac2588dd90a76214c223840509e90a7e095875d02521e9c09387fb023a1464297852d10b23764220840310150a0e135854509020a0c095875d02521e9c0968727024e1fec08e82b9092a0b0c155863b1982176c2fa84610d72184c42984791056007c33d8859053e162c6ec84ab088e19cc0b3885b025e0df42628081106a01140da447984d61514240828308f1151609387fb02520a4c146877d0a8e2142240c12904d61e9c09387fb057212541388279109e20946ec447982561d7409487a7025a1c9c08e82ab08c212c442944618bea176c2028cae853f14642958dd9088e15da141c12d0e4e074c0ea882b095a216a135c12d024e04740948a990ac2034c135870b053e11e4240847d08060ffc20284071022206440388230506117c3be84610a8a19140e981d50f8e12bc4104545824e08cc25887c688c3126415f81270d9e1b0c63d853b0ad61464295867488bf123c15885450b2d0a0e093812905060a243f482d18a8e1df214fc1270ac2034c096870b04d62a6415f811d02520ae414f87c7003e074c11982d10efa117c410859f06fa118414187e90a8e208c2f98cbf0102021c2eb87e50b76184c2b182350a3232922f9c23303a6007c093812905720b0c022804701d21c7c06281b50be604bc30a823488c308cc0e9801f05561a9c2ed88dc88bf04b4093870b023a13ac276880d00f21f541ba8863050a21c44a542d1953208cc096812701a61c2c0e9801f04d604742cc82890d4e191415580e90d9e176c040847b0b190a7e093856101a604b43858a99023a04a415c84950f7e0b4414f822b046e08bc3f488230fca12b4410837d0a8e1df4230853b0a92206422f8c7b0d9a13245bb88258a5a162a230c12701a604b4385826b0932337c6be8b77104a14642bb84610d7d) (ReplayFast.packedGroup 6 0x1b0c3628645045608dc117879d0ac21e642a3877d08ca31ec264853b080632ac2b540ed8252017c3d381270eea0a1c095873b025a1bd414680eb09820474241847f06f20df413080d309b6135c15982770af21b0c3228233046e1e04060c4ad0ac1017e146805f04ae2472044c2b9092a14b42c3405f851a03ac15f812d024e047409482b102561fec3ae872701da022409a85610b3a101c02f858d0efa0a4c23280c110b612ec077885709de21143c681cb00ca16a44a086290a3e06fc0a3822681df047414681270ff604b4393812b0eba04d42b0859d080e0224076812901d6017c2c6877d0526030442d8465033613041ba806701de074441a84d90566111c26486c10af503be2d486390b7a03bc03e405f82561d7409a85610b3a04b439381270ff60a3408e82b9092a017c42d829f04e1017e09387fb051a04a423181350ac21674044819b01da04b439380eb0982047409480f50c8a08143618835008e22bc02f84d70566111c2bd40f582561d7409a8561080e16740cd80ed025a1c9c09387fb051a03ac260811d025207440e58835108a03d426d84ed056621543be84470af60de42328dc0826b02240cd80ed025a1c9c095875d051a03ac260811d0a8a04d443a849f10b612b4255882b006e007c4474135851a1514044819b01da04b4393812b0eba049c3fd80eb09820474094858d0efa1664240885b03aa0304322847d08061b0c42c857b0a56217a044c19b01da04b4393812b0eba049c3fd828d01d6130408e8129055208ac11b822f0a3e158442785470efa119409a852d0a5e0acc42c8447080602242bd86870d82011c02484c9106a09841be84db10b504d6095875d046e1584119882b054e0ae424a84ad10b6161c09a82b283370ae424a8519033609c62c3885e833711e42b0851b10b21474427812b0eba08dc19a812d0e4e09c441a804703a21464076828d01d6130424c82bf0572125410683cf025e0b640cd885308c2189a23cc12d0e4e09c441a81d1026a216c2cd80ed02561d74146811d0a8a12b4255882b10a608cc23082aa866b04b43938271106a074409a885b008e04ac3ae812910aa017c19a8561095a12ac44f882a866b04b4393837904e220d402381d10a32126415f82b9092a147428d884f10b208341e7812f05960cd2138c519025a1c9c15f82b901ea0acc10281d303aa20ac42d84ad0ac2147464f884e840b03d4159812d0e4e049c3fd80eb026a216c26d885506f2012410285bd00fa01940338478840b04b439380eb01ea0acc09a885b09b62154024812b0eba0afc15c85ff198a081c4274135888e166c076812d0e4e04ac3ae81270ff60a3407584c1023a04a414f837d0ac21514284869b0d3a1a5c2ed86450b7e08ac415851f0962151c429877d080a119433e40f581da04b4393812b0eba03ac26c84dd10b621540248445026a17fc07a8205010e213a102c2bf0572081a09ac12d0e4e0df40ea80eb09821a5c28240ed851a04b4393812b0eba03ac152827501da09c413c8835109e217c26c885b0c2a007c09a882b0a32081230ac12d0e4e0df407584c10102176c34d8504826b20d407584d3109e04b4393812b0eba007c00c882b0b6604f430581350946149c47f46138af60de46e045f3825204b437a87a7051a03ac0e881d50f1213640694525825604a439d85250a4e1ee43cc808b119d1766093828d0be615cc06a8c690a561fdc04488da8ae70a342f98c6901d614642608127025216343be85730a5614b43d285d90f2d15ce09381290ed20a4c22e81ad0876184c2b945f381d6146414684c1024e04a406b80d90b1a1df422d82890be61dec13681250c270b0435b45f3824e04ac09487330a5614b43b887650bb3022c46d40d3824e04a43de80d3104116fe00f8233010203b4322458d891e0ac42cb858b89761e322b0c28d0ac22172159c28d024e04a41594577851231ea2b8c0d30f311586093812918b1147e1468127025221443f380d50f3513d628584b2898f165c262c4bb0a1613ea261c51507ce0e9224fc1d506fa31d415044818a1603aa150c1d50a090a460ea837d0d110a36093812901ca23ba141c17b028108d62b284b2836b049c09587510fde027c40f4107846e101c64840eb824e04a407288ef025a049c09480eb020e036406b86df036a1ddc0ea837d046a0a0c3be828909010a0e11a812901d6041c06c812d024e035c36f81b50eee0df42cf811d05721254135886b0d36132421d85890ef509ae094812702561ccc1ff84070ee6117c3bc4235825203ac08380d701b2049c24a823504da099c3bd849f0ec908d608380eb01b2035c093812908b61df422c876f09ee1d8c142812b0e66115c3b9845f0ef208dc09686df036a1ddc1be81d5023a31da0dac0eb020e035c06c8127025206d422d84590efa13ac3b741b581d6041c06c80d704d606d409381290ade1dec136843b0b3604b436f812b0e66047426486410d82185c3298577046a1dac010830105960a0c3bc84ad006e224a141c519024e04a424c84950a360f3c3b842358a32049c094856f0ef604b436f812b0e660afc15c84ab095e1de43af851d003e074c11a8ca50ec909ae093812b02521ccc20284070ed612ac3bc41b5820e049c07580d901ae04a42b7877b04da166c09686df02561ccc08e847b06ea0dec3b7876b09d6)))) (q (q (ReplayFast.packedGroup 6 0xa340758129017e32340e881cb0e3e1f4426d87f306f213b4146805f024e04a43be845b0ed210f40318c69080e167407584c1023a0ae424a84c90d820222060c127025a1bfc08e84af018103be010837b01a70edc24240bf80be049c0948769087a04b437f8063051a31a4203859d01d6130408e80bf0a16030614887fc817f0a3402f80eb024e11ec26080bf0a0a142c3fe40bf824e04a43b4843d09820ae424a86950d720226339807d8b0e06b2031c05f051a03ac260812d024e0474094812b00c6035421e80d70dfe1d0c3ff807d096212b43f8828f0ffa3234202859f0a121a6c23084c90456116c168851e80fb017c146806301aa049c06b87ff02561d0c09686ff087a03ac26087c5003e01f428c85d9035a09e42bd86bd0be219ec3fb852f0fba021c46d407d851a017c03180d70256049c06a8743025a1bfc00f81d30ffe03ac2608499057e04a42b5828f00fa020402380490e3e1fcc26a84a30a8615046e580b311c501f6093812d0dfe1264147812b0e86007c0e984950bae176c2f886530d3619ec28287f70ffa12ac3f884051945018e02f828d01d613040968129018215cc031807d18d21bac05f808906fa0dec3d484ab0f3d022609681290dd61dfc00f81d3011201fa05fc12d02521bac3bf801f03a608cc0938769057e130408e82b901fa040c28587a90b3e142424f869b0d3a17d430c80bf02ce04bc0fc820d0f2d03161f882f6811304b409486eb0efe007c0e981270ed2117424c811d092a04ac2eb85db0b82194c34d85050f5212ac01b879f10da10141808485059610dc1e787a480fb017c044853b051a03ac093812901b2034c3af807d0a161dda03ec127025604a4146805f01b21ccc09686df003e074c11980eb098204742cf837d0a121a4c34d869d0d8a176c30c807f0102059c0b2800d0b6216b42f085c900fa09ac2bb877c80fb17d411984c9018a10e421b8c5d02620152031c28d00be030407584c100fa12c4077812d024e04740948c690dd61da43d4879f08ba167c0ea837d0a121014010869b0bb618dc264807f060210e421b80631ae103be02f828d01d613040968127023a04a409580d90dbe1ccc3bb876b0b3e07541be8509080a008434d86970bb618dc03f82ff0602003c08f864f01a619f421c8d8281a7017c14681270252116c22b877d08be1dca060c1270252321c06c87788113017c24c82bf0ae615aa03ec12900fa12b43d5407d80be0a34093812901b212b43bc405f851a04b4094805f0f4e1bd403e81d303aa1e0406980c100be01f414681290f4e04b437a81d501a602240e9878103961e5415381270eea04ac39d82b1080e03bc06180970136163c3ce40ef80be01f42f982b3025204b437a81d10f1203ac14687a703aa034c26d87b508860a9426085b90bdd03b607e8105196a030a044c129025a1bd40e9878102561cec01084af0f6101f6093812900be1dd4095873b025a1bd43d3828d01d60afc15c807d01da03f407782a304d2093c13387890f32134c0448561080e03d4061801f0f0204f41068525094503d6094805f01da049c3ba812d0dea01943ca80670f6e13dc3d3828d0efa041414382c10bd903be0938129051a017c03e80ed0eea04b437a80650f2a019c3db84f70efa166408280fd0f4e0a1c095873b09320afc08e80ef0202158407a8ceb19821b142f88c7b018614ec201856b0a561ee2080c407046e18f2077c12900be049c3ba812d0dea01f43d3828702561cec08e801f00421e043d884b10ac2167411b80ee81db04a402f87a7051a0944095812900be1cec03e812d0dea03b400f878100421ec42588561046e16743d381270eea0a1c08e80ef998216ec095812900be1cec3c087b10962158411b8407057212542c385190ac503b603e80ed0252017c3d381270eea0a1c09686f50932047403f85db01de04042b080f519be1e6443b826705550406094812d00be1bd407681270eea04ac39d82bf05620fec04b809b04521e72077c129025a017c37a80ed00fe174c36285db0f4e049c3ba828702561cec146853b01de15841fd809b013a04043ce87bb18f615443be40ef80fa04a402f87a7024e1dd4143811d01ea21dc155826701dd03d6095812900be1cec11780ef81121e6203ec0ed0252017c3d3828d024e1dd4143812d0dea0acc0778477088610fc13087b900fa1df407a812500fe174c08686c51941049609581290e7604b437a802100321ec46b287c0821b04a402f87a7056609b42cd81270eea0a1c095873b01d6130424c82bf023a17542ed86b90556049411b85190ad6158207ac05f0252049c3ba812d0dea019c3db80650f2a0a3403e877d01da1e9c07584c109de11046dd80d280fb04a4093805f0eea04b437a807d0f6e03d403284f70f2903d602f812900fa1edc15980ef087e1ee4093828d0886098423b87a704da166c0768775050e04ac39d812d0dea04744a0879d0a8e158411b85a9055616f4301807f021a005c010809d0f621eec178884680fb04a402f82b301de10fc3dc8127051a110c13084770f4e09b42cd80ed0eea0a1c095873b025a1bd408e806712821e742a38561046e16a42de866700fe01f400b8021008a1ec43428847062e0b8c1ac40ef856604a402f87a704da166c07681270eea0a1c095873b051a03ac2608499057e04742bc86b70d82) (q (ReplayFast.packedGroup 6 0x146c4a1407d824e04ac059874f103a1fb44118815013e0e3c46f405f892a12641e48127025602cc0da881711be23841d688ca8043167424782b10032165c15c82bf0a22097c0938207092a145424c83c901a215342a5853b003e04b408e812b0042020402f870b0e960dd42038dd100f9008613c859d025a049c08e812b09d613dc010807f0da61d2439f873d0e8207541be83fd04620a2c31c4081824e04ac3a287df010e147446b407f84f216740968127023a101c03e86a90d5e31e426480f106fa021c37e405f891e0ac42cb82b9057e144410384950a2a12641e4854b0a76017c00f407d846e101c1e285a70fc1017e093812b00fa1d2439f87470462023402f407d825a049c08e8a91046e0dd437e87070e12021c02fc38f07690086093812b0166204c3a6881b0fd6146c04f88e0803f123c0968127023a04a4158812b0eea1b7c399826b00be15bc3bd843b00fa166c3b7837508b212142fb801f0ef2165c29d8a90803f09ac093812b02521ccc09686df0a8e117c3b387730456027c061801f00421d7c258876a80fb13c42518127025204ac399848f0562165c2a5854d0ee61d9c059809f11c5017e093812900fa1dec21d859b098209ac09686df091e0474158805f09d61ddc14884570ee6165c03cc4bb00c7152c251405f824e04a403e877b0876166c260826b025a1b7c08e876f08b2026409481270ede04b436f84ed0ec601e403488c68033049c09480eb09820a3402f801901ae036403f877d00c611dc23d84590ede02043bd826d0af21afc34b8129025a049c36f84eb05421dda040c12702520a3403f877d01d601f615c84950b1a161a031c28d003209540938129051a018c02f801901ae04ac06c8733080e04b436f859d01d61304040869d01121c7c13481d100fa11fc21d84390ef61db426b85050eed01f636184c1024e047409484850af201f43bd4089825204b409386df023a0224242837906fa1db426d87768113049c09480be8103018c146805f0032035c093812b025203643998237025a1b7c2ce80eb023a022438f8081017f10ec21c877b09ba1db2040c28d0252049c02f801901b20474031859d01ae04b436f812b0e6608dc044871f080e03ac26080810ef6136404cc2910eed022613481d10c890206031828d00be006406b8127025604a406c8733046e101c09686df0b3a03ac260811d04da15e432286c103aa074426487770e3e0de426d876c80ff018c146805f0032035c093812b025203643998237080e04b436f859d01d6130408e845b051201fc3bd843b04da15e436086c3099219141bc837d03a21db43bb84db0e3d01fe00c828900be116c031828d01ae049c095812901b21ccc11b812d0dbe1674075811d00fe10e43b684d709ba1ddc38f81d504d21b1a03fc0eb051a017c00c80d701b201f4144845b00c6049c09581290e66101c2ce811d0b6e1b142ba407d825204b409386df06f20df43b684d70eed0066031859d00be0a3407584c1025a049c08e812918d2101c11b807d0a32006406a843d0dfe16343be845b00fe00841bd80ef0102132415281d10d8215ec38f84d9035901fe02f812702520a34075807d003203542c6877d08b604b437f843d0a32018c63484070b3a047403f837909921abc044407f80be0a3400c80d5024e04a4075807d0b1a1df422d812d0dfe10f40318c69046e101c2ce84c10fe601fc04084db09a21c7c13a80470bfa021c3ee8683094614a43fb4081824e04b437f811d0ffa32341be80d280ff049c3f8812d0dfe101c2ce801f01821f1200cc28d00be31a409681290dd601fc01080190f3e020421c84370f4235943e087a48103017c146812702521da409686eb18d203ac03e858d0efa0a4c22e851900c608dc203859d023a020404c86af0d621324322837906fa1e843d484db09ae09da04cc407011314f44344081825204b4375828d00be31a403f80210f3e007c3bf81d5095e1ea203fc12702520a34075807d0b1a1df402f876908ba04b4375851900c631a411b84070b3a130408e808101121ea403f82a503a21e0c26d84d90f42184c0d6407f82520474634812d0dd6049c3b4845d01121ea414980bf00fd02260ea837d00fd020609381290ed20a34075807d0b1a1df4149805f025a1bac63480630b3a047421d8439086e107c07a81ad0f421e9449c87a909ba14c419c81d50f061e5c492826f05ae04043278099023d01f602f828d05721254040843b00f90206096812900be0a3404480d50dd602043d4845d00c631a4203859d01d6130408e8290810304a402f828d0112035422e806318d2101c2ce80eb023a03d4076877f01fe121426485c10d8204143c1808102061e82082c0f50252130415f82b909b206b41398c9f0f2d020609681290dd607440258081004212bc3cf410381ea130409484db09ae09dc2bc81ac81ff017c146808901aa04a409686eb00c631a411b859d01d6049c1bc83750f421e8c26d878309d607443be8293017d03b6075828d00be018c6348237080e167406a8129025a1bac08e8c6908ba03d407683790f42135c0d684db04ee007c0e984c1017e15e407f86bd0be2030a07ac129087610e40d684d70f4103b600f81d300ff03b424285c100fd02fe09681290dd6130408e847f06f21e8426d84d704ee06b432286c30af10226093812d0dfe) (ReplayFast.packedGroup 6 0x2f2c5e6864183da16fa31fc4bd0f1918f60e280ea8c7714442b285328c6f151c5db462f842a24122fcc50b09bd028633586710bf2028408f4629897e1e32313c50b096d18660f98d288c2f34ac2b840d99a1a18c2054c3d7042a16c464a85e918aa02a406c8d78805726fc0158a72822f142c08b46158aee2e32291c3a90a460a42309c3290312138a053c0050172029a304c16f02810f1e28883c68ac700442b14603842207cc0f386330add17de25d85f68bff0cbc67d45fd8b6615c22b0c0110ac115c631886230ae1028e0028d630b6232542fc8c55014517de1b58ce90a16152c27c42cf865e0b3a2fac11f192a198468845f3876630a22bcc1f50af10f6633b83d88a4b053c0f5425f8a4a097a23dc003133d097e1d4884308f5040615884950572097c08045f188462efa2f7c0031309157e0b1898c8a6b323c2af40b38c9e198405943c78aca14dc29a8451078d0836106840281c30df4296860a8143028407045d9801603f42ec85b08bdb06446724569861615a425945dd83ea2b822b9c19106ea095c31185730c85135600580fd09aa16c213cc1ed04f1176e1b58d09022e12bc17a45d98bd202a22ebc5650aa917562ad85d389e20be22e0c25f00310fee31983fa8b7f144429bc5650a6d16f60f68d288b7714442b285528b7306cc186817502b613bc25b45a98c4631c205fc565028a14dc05f85348b4f0dac0d94547842200442a3459f82861f6410340f99b3205bc0a180f902810a6e0028011133100a60028028822f0dac0e28117100902ce6a0865880ef02cc04080770b4211d414d45478b66151a2cdc1f7170516661d582ce80ef168405980770101163e1f88ce88b1b06441e5457b8c1a15ba1e5c00d079515e61d481d28aef095c2118cfd07a20be41a986911a2621222bac1611b6207aa2b9c1530b6515c612b83fa8167088c1f880c502ba00b4059456f87560a422b1c2111a5115861088d888a8f18c46bf4545874e0b522a1c52d0799119605c84651abd15060dd853f8322060a29ec6591062362a221c18f065e35a43058623088514c61f38ce88a47183431981d481df024c29185210b3603ba297c0b90125079612b81e488cb1784049433584ae07cc0f483350c560584232452d865a35a2295c32905a50ede2d983b68a530d8417c452585f6320228fc4cf076d14760c48cfe8a3709941f6850986d20be2283c3a909a114160c88cd289db0eac26b44eb875613421e5c5b30795137619682ce89b3002c6b244d786d624ea055c3d119d100ae674836b038a201468480ab00560bd2051c0e1014607aa26ac5fb01c1134e1078d9489a3047c148c6710c9e0a42267c3ab052513261e88c9487bb0c2c1ee82f6893f06646794497875a0e52248c32d055112162e6831c89070d5c1bc8912890331240fe8aac88ff1a34175831e88fb0644091cd011a09023e0908123011d11ee1d48dd288f3095c0cb818488ef063c62444658c0a100a231c1fd17f111861118cf688bb0ccc6b842e9875606fc174811e85db177c31542e985da0ba4432445b8666359222bc1f504ae11360c788f0888f07cc4ed4443996e1002220c3ad108107360fa81cc86cf0d9c27e443f875606fa21dc1b70f9d10de12b8276883f07dc123441983ea105e00784058b660732201c1f3027109e62b6827887fb188c31883fb8bba061a1e6c19119e10f2e3118d30878b2d1c12b8bda876f07cc0e643b5801e16ca1c0c1fd18910df60f98d3286f7095c62b862f124d0de6007811e86eb06441acc25703090cfe1d58d70866f095c0ba833582ba36a40ad431184463772139c00904e50c06111815c85e307f41d682f085ff07dc04942f18126243447a401b8036024a173c3ab05a90b4600983d503590b0621180f085670bbc08f865085530ecc6b842a79b9a192a152c3ad01e90a8e2348db6854335a4305429f8276182c149c64d0cde0a466cd82d4851f0fa417b428d8c9a197c6d9428b865a33ea144c19118910a1e00985b284f304ec26786810c0d09de6c381e884e70bf46b242718386057a136c257032233dc107864284d7095c0824269853a1552081c3370205099e0ba815c81ab0354133876501ae1f92133c0d90ae103563cb884f01aa1f72123c25703d1086610c824702b9098632782d484a3212c3ed809d0eb1093e11b87e301361d6a11bc0a3013e1cfa118c3db06160bda117c64f05ad08ae09c820d927a1822102c1a90342098a0fcc1b71b71075e3068633039507560fa81ca83a7108c12b8c66839b182c31881cb827205846d881e6837f19c4327839305ce0b520dac30b07be0bda0d6c11f0ce21a320cdc423063d05b62538a5082cf0c3417b41658846314a09ec661063904d6008811e824b07d46ef410d879a12441e5410784ae361c62b41058322245c4934103867e0992080c433003103fe1d480f580260f546a940f18cda0e52077c123020d02261bf808881db0c4448840eb8976125a069c4670c91030e38a816c8183114c20c402d882e00b205fc27f08a2162204cc50b09690236100813e81130e0416e40878382057a040c22302bd01fe226858680fb075c0e3405f839a141a010c1d9052a055c0e3401f803e126424782b9092a0ac42cb85110a2a152c2a6853f0b0e0f2402f807d00fe111c010407f892a12641e4812700fe204422b880e80ff))) (q (ReplayFast.packedGroup 6 0x4a42638723035620b40238790835701940348808805f049c09581ab005e02ba0d5c325086210bc27f402f805e200c1f581ab12310c96192848f092a10ca2f1c3291ac90c9601788031232049c09580af07d606aa017c02f09fe200c49942278d26243a017c68309fe0afc09382b1025600bc05780ad07d60e741078227064a178c304860e8bc7123c24a803f008210d2192c07d064a128a017c4ff057e04b409382b1025602b401780af02ea178a106c1f3041918be19c82dc8c1f183c2d9863103ce1a6c0f984a51201183e004800f10f517560b18c4c8b4b083c1e88c5e89ff040402184308203123c08044e7860a0312256c3311a4d117e19881bb1bad089624a82b90d2a37142c4849d00fa1a2401d834f094600fc0a08145091e049c16182b1025610c412e801902de071c2ea836d08be02bc112445f857e0ae41cc862f08be12b427f4225857e0ac411281ed0742156c2ab83a709ce15742b2828309620b742d2867f0c1e1a340968127098e01ec391460f9106221c43e860f111d131e0968127098e1aa4357804d0df601ac38846af825a049c09486e500d61b7a354c1270252012c03380490ec1131e3488049098d1a4609681290e320134378467f857e0ae416182b110f222a417e88a48b4b19fc2d245d5857e0ac448383e7044a17522d2c12d0252225c46285a5105d01f603e86910d2b1454218407d8d2a01f2353c4a511211a6e25288d88d2f223405c88d48357129448d407d835601f46cc81b70312060c46386230d2e06ac03e869b0042050c15f82b9040e1a4428984308d3b02640d8469b825e049c09580ad1a561e1234bc2bf0562025c11481ab1b5a01f234ac03f0d111a4e1ab88ba8d23123c15c8495058637140d886370d051a3647988c0898f049c094879300ca1dba03ec68905621a34030807d091e0ae41618431007606c425d84a30a2a131a218c48f05721254158825d08620062346c03f118d06ae16182b9035600ec344c48f092a10d434146878452099a0fcc00703f11a16451889b113a095c26a4323892a1274165805b069a0ae415880430646170233fc12d024e19fa341c8b9003119fe3e9867f0e4201ac380467f825a049c39446758836093400c466d889e0f22324c4151af916162c2883d077e1622207c40f08260e8231bc03b007a10d214bc29701620452317ccc3040d0e2e2118b4a83c70e2c0f1462d801a16ca1dfc3bf0aed18ae6c38c5a843b070c10e4251894e30ca127c24f04a1183e1088d1a8be32d1c6098423181d161e5e285f1166d15e62bc8baf17620eb454f45798af22a94551457987660eac5e143f787ee0fd420582f483c7078c04145778a260e8a2a7c50b09c6137c13f84510b0d152e28983c1074114de224840908ce0992259c4b305bd146e197831c89670b8416483a287070584115430986120e0c25944d38b26155219dc33b05b901be63f806e881b063c1e5415583760f2c0aa818902c204fa098c211002204c21acc3dd0a35017e1b9805e826316ac2b1860f0376055409883ca8537129c5c242478376321207fc2fb0a5503d60118052814712945c5402b805619d416880ff014603d41d58acc814703fc01580a30cea004c1ea811f192a194420d89cd05fa35941778329053503fe01580ff0a220a1c07a8631074e14dc0f6824681ff03fc01582d10a9e03d207fc02b014618a407f801307aa272c17e804114fe0de426c8c950ca20ca420d82ef05370d4c25f832681470cdc051425f894a2d8a054c25703d218b46228358814700ac0518519002603d41d38648814700ac33f80f48057028c0158097071a02a412f8363053619b42bb89be85370e3404b836307ae08542ec80410cda25aa12fc0a3015200ac12f829a86c706cc0b3830d02ea11b425c840d07e9097e01580a90082097c540429b8aee30ca12fcd6f0ade2b8a054c25f042a028c0548005137205d40ad81b71b29097e0158c26814700ac2a5825f06c6095c05183d7042a1764317842314aa02a42d3829a86c7028c1eb82150bb20d8c0d980a9000a267a12fc547179907e66258d4a8147004405440a182b605740db84d2805700ac0508577014200ac12f80a30a2207e41d383ab0a6e07b42b18aa68147028c1d58ae083f30b040088005125a267a051c2c100222f2a050c02b014218ac05183ab158d028e16080050d05028601584230c5615e4612851101420e9c29b81ed04ae028c0f489b90c5a05d40fc815a8143108c1ca8257014233f2315c6850c6e144431583a70a6e07b42b18bb88d0b0ea4315c2c100222ee228dcd7b0a3507ae0bd8142805707ac60f8547177e00ac2b78ace805735bc08f8005005507ae25f878d03d5152e2a38bb883d712fc31583610a9607ac33fc3a90cfd07ae02086850ce2095c0f5468586c20e4c1e882f883d718cc0f582111ade296233fc547179518ae12b8547177224cc31580f9170d18ae61283a903ea315c31586050cfe0dec09c8521184605842ae80988a9f0eac1d48aca8a97128c17a82f90a9e152c0ae84af09f119262d88c550c910d8e52c836317711a0e5c380c3137119f628888e48cf70ba45564677894a2ffa33ac013015119ce2528b6e8cdb00140544667894e307232ac5b3079918660a1814502d606722ebc01104221862279c4f30bad194e2528c028c93095c2a380a903d2) (q (ReplayFast.packedGroup 6 0x106c1a980e5097609340c384a3036e01ac00f8500805f036c02188ab004e0ca401f8049023e1984341831c804f00640808027112e012c656887a804f009c080802f00ce22a4437804901b61a34247812d024e04a424e812b00860db4455889906ae0c542d9811f0836188c33080e506360934639818500ca1b643788031017a09d41bb866280cf009c01788a910de040402480db01a21a34247812d024e0474094849d0256010c03e836d115622641ab88090f9a0c54382876f0b5a074413a843918fe03cc03887450c0206f405d82aa805f009c08080db008600ba018c68d013a0aca017c68d005e1264247812d023a04a424e82c3056201f41b686b1006206ac085810900ce071c04f809b01a60fe429d8695044a073c38b86e30e260dbc22285490aa21c7437c859d080e1acc2c841cf8a76034c358868d013e026c096811d025208a4377872504ea055c2a485510e1e1cbc3988233039e167464542298a760afc096811d02520ae402686e902ae15242a886e10dee1be41018233039e16742c886e70d9e09bc32240d38d1a1ac404f809d025a04a4192409f825a04ac33a86bf0d79009e1718683004d012e06d868d025a04ac021807d116a02e4360404980321a34096812b0026034a018c1290d5e1a4402580490f0d009e0188027086a047c48c8671004e10d446984ff013e07b40f988f700fa051204fc027006210d404f88d307a214ac114892b075a24bc34683d71262144415f8127057204ac6948237044a080a114c8d300321a3401782bf024e0ae4158812b0742152c28a892f040e08a4127409f804e00c421a88d30b62178404f83d100320bfc1ca892f0a9624aa295c027006210d446985b10bc2027c00c83a705fe0e5449783c1125513fe013843501b6034427f409f804e10d406d80d109fe009c01884350d1a246404f8929023e16cc46986710cc218c468f892f18fa00641708d6d074e0e54495431598a20c5221ac01908630f446a34315863e22aa018c0db003204b40958031199200fc35b4027804e010c06d40d380161adc66488c0804f0404499807d025600640968cc90d6e10c4346848f092a0c544618697086a009c31b88aa804f04ac00c812d199222343468697005e01ec36d85ab07ce034c2e2867f004d10d606d812d025204ac01d873b0dba1d5c02388aa862b04ac00c812d19921adc08f8661063e0d4c6a78018820300fc06dc48f0572125415884350202251c01e84a50082036a018c01900620c52263c3570635036e26388eb0c12036c46044c780321a241a0c3611a9d0c8e41f868c8643145425f84a28203040428a84a3097e1a2218ac68d00260014444425b87ce351a112c4a3097e0892127c1f7049d03d61d388408117142c27040198d8a010c18a80f50d8a022c15c82b104b60bd41908018862b1b1404580f50082249419482fb061a1adc6b240f58d8a022c24e8495193a022c492832301ea050407a83150d9205bc48140f5862a03d447b425d8c16100207ac6c7062a1b2449286c501160d04194812d0256131c0b080f504ba242c6b281630a5503d634686c501160d04263892511520ca40c785e3111200146b18d650b9203d22f1c02f057e0ac4343452b8dda2222263c8a901160ca4200818f0c16172c2638054862b1a34096812b0026047c32783150d9214ac17d803702ea23e2295c9250a56022a18ac6c5097a1a9c18a868d002624942d986310d92178c17e8891111e22046aa88868d931b1425e86c8862b1b1425e86a7062a1b26251851502010c5624e8499062a249415f856b0bc61f2417e88ac8d4f24943c685e305fa1a9a363c92501161a344758013065204b409586c711ce05d46d080368d8f2494475887f0bc71a3400989250bc6022a362c689092a1274045803b06991ade35b868c8d07106c34146c3831e33ca360c6750d7a012435fc04d0da91af60968129025619d439a804b0da1036e346800b0b6217ec06d40df809a037a358c6bd0d6119d6094812b0e7204b40958755008e1b5a06dc0fd01b619d406e46bd825a049c09486bd0eda011c38146bd825a049c094804d00961b7a35cc41b0a351ade002800b10f51ac6096812702521f2c3b080490df51abe09681290e5620e402387b28d0b0cbc69344ff808623aa26ac1891b5d0f3e0968127025601ac03486d284bb1a3400880131215037600580fd01b904f61a9865a80df01bc2d6408b89320afc15c84950562097426a891d040e0f3c09e86850d6204a409586af09fe23b446b80e90f4a1cdc045879689ff1abc35b84ff11991ade09488db01d20ecc3d246b18252248c47488d103ee1abc07487968d0b04f434480410d120ae4158825d0032106c01e802f0d0a225a09ec49505720ac412e8019091e04f227fc3b303ee213226ac4ff05720ac412e8019091e125426a813d808600fc31b88b10d1a006420d89251272231c1978d6f0279135634484d5007a22c226ac2b90562097448e88ef124a1a2435784d5097a23f226ac01908361a3426a804505720b0c0d886b100822312358c333032e20ca357c25711dd1aa61d38d5a8d37063c0c144c9883613222e0c3790cc110d621a85c08d2701f40a0468d805e238a33fc2fb05bd183e3388009023d00be017868280630c4c018460991d6131e46980e911510c96379871b009a1cb20d5c12d024e) (ReplayFast.packedGroup 6 0xaac1948d1680ab035c02a8b1c830336f430d40d7831e2fdc25f821d06c20d2c294804307de2d442cb82570a0206dc0c0861b0c42181462a8575026d015602a8161080211c429540558082063c0ad81b70306188c6b38a768047063c02a86230c361814345813702c2035c01184cd1826140c48484fe81af015431183330662304c616834109fd0156297818f030606dc02a860b033101560c78185030606dc2e5865f00aa345c53b819906ce30b418e80d709ed06660c7819886cf060c0db86070d02133428184bf06cd14be1988c2d0a5e182c695852a8a5f063c0c181b70333066409b8d0f178914ae0208a7689ff0ddc61044f7807e2d420e8c1f308ed05ae19c849282d332240e881b081a305a40b580d109c70804025448f9896123a26dc18f0c1a337213cc3051a0d014e2df82790c75008e311861b0b961934302805305a6008c09b42df8006041a16ec2df0cda0b72265c4a7144d12d66c5832d19c10b3618a82cd037d12ce35c83a2893b15ec20142a1865e0a8420044998b5a047c30f83f38c9e36ca0b9c4a11ac205cc2b3855709a612e420583f2892b086c6d6401f81d6007c249c4bb0925123e11487af08010bce17d835305e511fe18183db05ed0d961b2806488e3359c305446388c61126008844888c7118c51b800712ad118e006800b08c511be47a8d0b1aad0456238811508ea0be2236cbf708462fba234c0030809118e001897a8893002c002895c888f000c1db44458016292221ec3d11aad10e61c3815c886b129c5ec4415841e34a2209c00b1a511046213806487870cb46c582d3074e0bec1e143d98a1e12d20f0c51903c10a1625d854e84eb104413a42598aca1444299827d0b7d04ee0c8860b0c4604dc09d8185030608b40e481f503f60a1412c41998332352a1b6c25718e5093e236824e83c30db41d683b317a5073e1ec8be119ae2da2065c0cb03c2073c4f94407832227e21fcc4a715ed0f661ec81f303ea2b121ecc59b15250f3e1ec85b6878718ec2658234872b0f9c179438f885a019218ac11f0ca2198418a81be870f087c10d804a84870ce4453862e819707840fb81f513a9017628a83a4806f32b46c98313050607ac0bd805d006e090c06542bb995a0c4c141817b05750126196804886ff1a64198807b0cae171c6cf404782f60c4c0234377801216ca035c30500d50dce28a8dc486df06641988d1686db2abc55983a915510da654b8ad303ea2aba0f0c9fb088e283a0bec565046a12e40f0817c81b70c9c06d82f886bf0f042bb435b87c20d661de806480d70bdc03582f486ab0f0416f42ef85fa0024177831f07a2106c16a83a7073d02c6058824b0aad08ce1b48232869f1f640d8434b87e214a2192c4230cbe19bc23f432382ee050202cc17500b10c56177838f063d0c1e1f382ed874a0b261d082f9123e11a4224886700c9022620a856a8107059c6c987c303661024227846d01120192039c1e705da14ba02cc15b062632b4019838700e6016404142b7865e313a156c2ad056e071a161c1f5031e33b215fc60b02710af627e829d09f10ae620d8d9083b7076c58b83e91839076e1f383eb1621017e1b9805f0cca0d6a041c1db01050a7614e8596856b07cc0fb8b3085630ef417042ab89be1aec27142a3842634a2124cc63121209246a18d46852f12ec2be85f8825704ac4f38197165d09d6227838500c909be1378b81032e27da137c191031e286a132c50b1971098e6bd823100ca0f84284424f88de13e211bcb0515e607d4591423386be0192114c18f0cd1089e14b8118844b2a740fb8b9c840b24d45ba8b9107662a5a0efc1f30bb907460ef84fc839f07f44eb41ab951207cc59f41a3834607cc23141a3956207d456c419d8bba2ada0c9c1fd1801062e5ea832f17d1061e509825713e104b60cb818f173104ae0c7819113d904a615b82bd040d037607480dc805f02bc05a8413005d049e0c7813a8213324c62183e9036a11a4084891f0852019208ec22307e20be417b815f02ba12c427b855882170c3c16e406b88da0b741bf806a82130e8415183a48207144c1e0801880af0a0c0bd805701f1040616e834300d503e6186803281e730d42538bc080330e8400c84b281b7006429b40d380320d62068c0190c3102f600c80f881770064081409f8032081204ec0190785026e00c819c80fb00640d1407180320b22035c0190695019e00c82b480cb0064132404b8032098a024c3a91905011e0a082dd09b612da018c0af005f08f40674027860e0a3a012c96b036629ba00cc0db0076006200fc3290d49006606d803f0092010c03e802f00321a34096812b003e00c4461802712523324446869700f61b542d5818f0b8a23ec01281610d25009e06d8043092a009c24e834f008e1a546e2404781b6010c00f8031094a24da018c0db007e012408f86610b66188c00c8027008601f40178329025a049c094812b063a0c6c20d80e5049a06140c38193031e062c01888b7028a1a4c0f68161008e21ec6648715118212a4113404781b600fc02485ab0b8a16c42f0802f0d1a02e41918047004900c622c80190d1a04b4093811d025204ac1aa8357037a01ac03483cf0dbe02ec05c80bd087a18e44398cc910d9007e24a8027093a036c021834f007e012419481270252235445a811f0b661984311831d0636))))) (q (q (q (ReplayFast.packedGroup 6 0x366576836501b2263213ec2f904c5055e16a827d063d031e6e2838919ee031c0ab8062871306240c789e90692098a1b2cb591aaa2bb217ccd590976142c6b0821d07d2012c095858309bd0ad659b817d82fa0be425482b506ca2d2a1b8c0070ba90d96273808300ea2d04576898d01f22d6215acb29165a139c03a8ae50022084415a8a8486c3063c0fc4035862600d203ac083060a01d20becb4706ca0be4599837102fa0d821c2c1f50752319a0becb4116b207d42b18aed07e2059c2af817c86e32ccc2c58361169e0d9c1ae81b1167a158457443678a22128c2d083f109e216ea0f3c1f303cd0d965a882f905320d862548b4a86bb0644029435986a20d560a6815304550d46626814b1a510d2e3098d268683001c0ff413b865a04ec326865f1b160b4c32c831d075e0ec41b8845908490cf60c881bb0679014e1968053074e12d464d856d03da19f219ec53f18d6352a193c19103f1061e0078186864707cc2ea42b5856a34a2184c0eb106e131217cc2f916b50c1e0b0818901ff189c07f849286070cb426342f9894e2cda02fc4cd08b2017a17ac3e905790b7619481e280c7131403180ea84d312ec27241718aca14446a382bf061212341f6817104d2027412c42bf9a9e056c277890884d30e1c025826902bd0a4e0ba830d0c4d078e0c4849282fb0ea40fa8293057d031e3138649013100d601a80c705b903e60fa82a680eb14442b2878d02fa12e411d824080af05ec0d980571b3a03e403a81e285b30f741e342c98a2a1874111805d0ab611ac6db42c58962154a101c259040616fa15ec5130592333a153c163042208aa14cc515060d09f61d3841b04f70fa41cf4275959a129456141f18b3a07d40f8853484d7292c1ab8b4c847b095c59b42198322063c50640af844e02ba0e3c4a917c9018e239806283632ff412b8b56830f0d5c159403187d200c2064c0cf019208f46374169897e0c9c1ae836482270f94089802e816b121c24483c8806300c405a412d82560e1416c8303071e0e7a095c44b089e0e7a060c0c10b1209f40a241299696095c5f240dd825209ec0d84073842201ca06dc40906b1035e06b8a23031e2e3a06bc197080d01e603283bd068901c6182835480ab144c6e2402b8c3a0fac1d38d8d00b9009633083f28047010425f8361004600ac17a834b05f20fbc1ef803d05f6010c02a81e30a060e240328079095e06cc06b850f0956128c038834101b6009451589fd13a6254c0c88d2b07960f345014025825a009453d8b9913920f2c001848f1791036e0d781b301b6261c5958a4513d604ac001807b0e1a058c2478b3481b7036c10e8a1714da30541b38bb481b70be41f7838d0232061c10c804b0a2e160429c81ed182a2dec1358bda8177129c586402b807a01e425f8361005602ec1a083270652010450b8a6d182a065c67981b3136502ee1b081b30a52010c0118361097e0bd41e8841b0056010405d846306820e5c03c80bd1aee19ac0db8c4501b62c2c50a8abd14d203745a140bb8992008a031c54d053100ae02184bf06c2008c1c6852900560bd417d83d1008202ec1c88c9500c60c9c23383f70f1a111457540bb86c212fc20d832700c70d8425f8023071a0b2c29482f5070a0ca401583d100820b14031807903660d4424383f70f1a27bc4c48b311492127c5a9406386520d8401582f505f6010403180bb1aca28cc00680c315cd018e1b082f506520bec02080bd00c502ee6b2800b0022030c520402b80460d8425f82cb0a520bd417d83d1008202ec20d832706520b14015816906c212fc011838d0a520bd420d8327070a102c3c683f5090e01e419140bb804614a41e88041017600ae0158a3e8177008c165838d06c212fc05d832706520bd429482fb070a0e4403c8351090e0fdc3c6816989b22c9205dc023071a02ec21984670a5102ee011838d06c212fc24382f50a520bec1fb83910f1a2c9451680dd15c100ae0158a6680c7118c6b2402380f2008c1b082f5007a12fc03184af00e305043ec816880c714a41b084bf09f2018c02a4025866602ea011c03d00e200941718b95004628a205dc2a705a501561b084bf09fa13e402a829c804b02ec01241878b2e071c28040bb86c20be417a83db073209d2012c041097e0d8405d832706520bd417d84d91aca00141718024817702ec1b08c93097e010c01e82f905ea0f841ed82fb073209d403283270aee0cf41948aed05a6192c327864d188a18cc583818708f22c820c3c9e5030e1ad462b89e080e301c4238834105790e662458361097e0e2427e84f905f20f9c14e42bd86c2324c587427588561042038c07900e102ee1b084bf05ea14a41f0839904ea0c9a038c47106820d8425f8071064e00f4215842705ea14a420583e706460e2415e40718a520d8417a83e107b602ec1f38043065201c413a8577078a285c60a8197030a188c31085cb18aa12f427b8b39188e281227bc1e91af207dc60b44bd957e35e455444718682304a1b3c19707950c8e032835108ce0c9a127c3230095066600185c28273058c09c40db8306065c0c889f481af0d8425f834100f235ec06d844f06a101e61b080eb04ca142c02a829d06c2099403c852880ab0d8425f824f05f1008e610836100aa2f140c7812f008a06cc4e380231a9630dc30584bd0b96010428580eb14ee) (ReplayFast.packedGroup 6 0x85c60140a59af600841c6813b060a351c6a780a506a60b6c19481351a4904ee25380f9025a310461f8945173e306c4a48355027504b65b789ad067a2fea08cc2491996351c28680a481f3299453e896901f2294208ac4a70041041e0f6846481fb03f424c8bd881fb37145fd409787d20bdc64982fb06a6055a010c021017a025a071c6610c9e0c6c17982d2812f2eac01080bd012e038c57e828f060a2ed2071c02101c6015c07bc47b14b1038e04b811f0c9e2bf41478c9305f60d4c32d841b0a8a09ea04bc09700d62ed204bc02100ae112404b828b1791025e010805706e62f3410a8a59012e118c694899f03da222c0a28391140502fe28880be81ab086c0b940c18942090203ac17100e902961dc835a810b114c060406984b601c41244067827a0e52010c31701ee01a404280a500b602841f482ed09420a6417b84af043a142408c859718de008427d403187d2009c23f812d006211d403340a587d2038a042c06901ee0c5c042805b07d2059c15e8b6514b22f2c16f899e810b01a41f481b51a8e324c15e8353046610a4095827b050a0e9c5da853d179101a607b8317044a016c13181150416029457a8a5304ae002c6b780fd0b660db433086230c6206dc2dc8d591af606146bc808503122e7c37f801f04b601a45cc865916f5029608a80a501aa041c51f40d58462082c038825b1a8e0c146a782491af608cc104850b09de13a41ad815f09460b6c107839d08aa17b40d180d4820f2c3c2a18b21020e000c4c28167061a05d413387cf07ce12e411f8db4820f041c090c0551649029610580a500d629b42a18a7b024200142dc896a8243041c02a8a7e814b095c00585b301fa16ac1b686310c4a179c0db81bd037235e4090815b02be083c2ec81e5014a0f441ff81ef05ee07c425887fe84c703dc18b822500b62d941318afd00162962131c2570b66188c0c2818906ea0db40db811f0cc2007c5e4422581ee0a045b2822504c628d400185b912f1098e00580050b72256a112caf505322e7c131821503260894694428181ee0a0415882f90b7217bc51f42f98532002c00285b904c625a401d8193042a0d8a158c5b30c1618c4158819304c50ac60ef81ca850303dc01d8a59154e2bf4501800b03a1064e21483be81ef064c07b8bab07d2059c1188509043a02bc08c80c881ef064c1f4830b01c7059c1f482bd01c6324a033c2b100cd038e6b082311ab208cc10e842905f2012c13d8209006203dc228803b035e038c140430b99260d4c14782fb07d20af41858d4704662e84214812b189e09ec1968285174d064e5b88bab032616e41f64193975601ac5ed854317fa2adc02a8193060d0fb61f6895f001625f21f6c003000a28e206fc0df03090f9601c8a0687bf129c58243dd894e2c7a1edc2870c610f5e25289ac8793001c2ff43c792e205360a6827083030604114c5b30c1608a2183c11f0c9e31241838c4c878b047c330832f1ae6146a0edcce903b62c542c78c2a875f095c1c7c5b306da18c42924355820e07d41aa438986520e16075851d09250df6003801113010d8e4a682c312cd0d360a58c4c829b054c0a6820c845308a40a48400830305440a681810d350c06003896485bb020c2a08623036600ec1a9852d08be2812160c13d0365089e1e88226845f0cbc11742bf894a2fb215ac42309050abe16083a705c20ca40b2429385ba0f2a138c1f306a109ae31682570b510766157811883ab12945ec41bf83ea0dc20d5c00712c101de1e08d5080b7016c15a81bf00ee2ccc5a0805915da2634686860b0c6206ac0ea8b588357162c546837d16ad031e0fa81aa80ef06fc02d82b5044602040db807716662d2c06380591319031e0048ddd0b6608a45ab862313e2031c0c141bf96b60a4c0df82b500b62d0402c8d4707a22bb45468d97131906fe5ad8293037e0ad45a7805b16662a345a0847d151a2d5c5a081f31a8e0c1415f8d4f09360f440b0835313e2063c0998d3f0c1506fe02d8b5107d2351a063c189068e124a02dcb4704d6031c02d82b503b224840e281bf0f9e004c1c741d983b20e240dfc48d1ab206fc1c382710095076618080811ac208740ec8175009606fc004800f12b106fe08f81bf074e0ea412c8b5884d72d2c5a7834d056a031c02d826b16650d3615a80c700b62ccc5a7834d07162cec09483850b162d221a6cb410a46162c5ac426b823a0d8c2ed834d0016047c67d856f065a2a1a02dc0c700b62ccc13584a5168909ae15a8b4f04d612945aa832d04e6262c0ba83cd1a120ed4525426b894a2d3c13583af131605d4684862714960bec1d8c00f06290ebe004839f85fa0c5202dcb331696016c5a34399800617d213ec1f508d1016e15a805b04f90d8e2a18ae8869b150c523405b96b6031c1c682b500b60d8c5768b41131a0f5c10a8d2d1519016e5a7838d1ac2142c6bd8d590976371410e8517009615fc26f84e10652062402d8d6b069a121c2cb8cff09890e46197818919e5031e5a880c7168d0e3e0048976818f031c15a8b4f05920e3c28a8aed002612646e28b56871f0a645a543898026003c51942c987d60b22146c28d0799031e063829316b509ae1a9863d04d50a4e2528b4a818f2d445ad8b47056a2ccc063827d969e150c5ab40d9842a104a063cb33056a0154063827d052603621b2c3290925)) (q (ReplayFast.packedGroup 6 0x36600f89c11a5601c62ed8a7480af015c07180d9012e2dac0388b4f0076282406c8097031e169c1e58a5c81c7036404b85b91745025e041805700e2036402d80970076038c5ed8a1302ce0f4467a8ab681c700ec00f8bd316da282c197818f1ad2188c69885a714bd025e041809681b3015c033c08301762e3405d8071169e019c06c80e3007603e425380fd02ce0fc45678603163103f62d38a7081f3103451040e38176019c06c80e3181a2ae40b3830d07a20fc45848211041a340c0b088b31815038e253806681b3007c5c48ac9094e30ac0b383f10bae2c52033c0d900e202ec5a785b9175a2d7c01d89ff031e2a8403383ab053d036605d801f0b722eea05dc0830175033e68082c28177015c07180bb012e03641978181019d0366038809701b2277c0a689fc81d70eac16740e380ae007c05d809701c603ac5ca832f1ad61a6c0a482a081d7007c51440e380e2036601d805a819f2a741d5816703660f441a9865c8177015c04b80bb16f6059c1f88ac10bae2c3a05dc097015f129c60d40978b72025c05780c9007602ec50140c9803e2f1205dc32f0b322a9a057c07100ae016a04bc5b9176901fe1d58a9c80e301fc0388bee80ff01fc12b83af02a60544642407f80e216e45df40718b4e007c038846d0b7224b400f8ba500fe297a038c5b9125a01c203fc00d058101c600f8a7704d62f12034c01f178a129c61d40219826007e01083e919d2007a010c01f0a620082033c07116bd008600f8067004201a404b8b0517522fb4008836b19d209e41f08bd900fe0a2c5fd409780d2019c1fc84a700ce01a4010801f17460dac6838ce904f2169c17d83e11742265c03f80051a722e9a034c021003e0e34171836b1a0e33a413c85a705f60f840348097015e076c5868983000e01fc69c8b1e815f025c0108c33003e09e468382fb19d20f8404b806900220dac03f811f183630fc3278d18812f129c034c01f19d20f8468382fb0b4e09e41b5802100ce01a457d8bbd17662674002811f00fe193c68c8bc680d3019c0348afc80ff03ac14e826480d3019c00f85a7007e08f46bc86311a1a267a033c5db003d0086020801f804601a400f825100ce0f9c28a807f026a00842a981430fb2159c103406980ce02f40344067803e019c0118bee80cf007c0118a7300ce008c00f8b8c80cf019c00f80af0046025c5df81f5001a0a641518c32815f008c00f80af0b7226fa057c27d012f008c58c82f5186101a600f8bbe80cf008c00f8b8d00ce007c01184a7053230ca033c069003e002c0118bbf0076019a034c023003e01a45c6407780462e32034c0770016008c00f85b30c620494618807f00d230ca03bc02300b6007c14c8077001616cc31880230bb234ec1e882ed0a2630c203bc00b0b66182c011820f042a2ef40ae816108062b32038c1f3154101a606c81f3159d019e2478a208063129c4e64027866e016a00fc299003d008628a83e7026a0b1417b401f8042025c14c801f0042009c2898dc500e20bd403b80ba804f008400f803100420c5c253806707d214240138c1a80cf129c08c8b0c806300c425d8069094e2c9a018c00d023e129c018832d01c60fa45934031894e30fa00fc03104b6007c0648bda8063007c018802100ce02bc0108031003e019c0388434815f129c08c8bd880cf00342d986110ac607b410880ae803f007c28a8021001a047c32783e709860e8420d83a700cd007e01080c9094e0b2c010800d003e144c07e401f80420f2c0c4800d023e19840a38bff019e2fec00f84930a160ab434f8cba819f19e41d98ab481930084108856303da008400685b30c2200c4057c00d02a902960128abe80ef003424c83dc806301dc018807f87ce04d42dd407780fe01dc08a8a6480ef01fc010813b004200c403f85131b8a129c5fd812d0a8201dc311852d17b101fe03f8021012f129c540407f80fe00842538b9e80ff00c401084a705ea04c4593406785aa0bec033403180620dcc04b4031812e0c5c0188109094201a664981b507d2142c119812b09260a1426f827f00fe09ea018c031004201a42538a3c80d3025c0188021001a129c285806915e608dc1838b0c806300c40108011012e142c03484a717b22dbc5ff830703fa2ad2018c021012e00c410884a701f229f4528830d03ea0e0c31340318042359c3188211094e00c45cd8d1f153500c601084a70ac607d40f98ade804f324c14783e9004e11fc01880af0192076406740978532025c0528139004104ee2538b6e82730f7c1f4828f1926351c17d8353094e2fec69e8bd8812f02940108147062e025c1f3851504b6059c0848463023e2c840598b0e812f02940108097042604ec09c8a508277008404b8213014a04ec0108097041e04f46498c6f06a603ec006814f0ba104f6010800d012e084c05282370699025e0528097004205b401084a7027328f453e8a7907d20a3c0fa81671a8e0bec4b48a6b1a32326409c40978042029404b84a702772bcc5cb83e9051e324c6a382fb06a634f45bc40978042129c010800d014a025c1f482371a51025e0068d471a52047c11b81f50cc2193c04b8c16826b14541f385d30945029614c8021026a029401081151502059c1e881b306a600440a383170bb205f401d813b16de0b745fd413b9a52047c06586610d32068c5cb41358422) (q (ReplayFast.packedGroup 6 0x392002c00517ca00145378005158e0014034803b00422872034c069027502be34c85cd06dd01a601e8005143a01a4133820f031e34145634069800a28744dc800303a22b1a002c00514ce001401180af023a007c0358bdb17ce150c5f88057134e000c6958cfb0c460ca4034814382fa124a034c01f1b8a142c1c285170ad201a208ec00500d62f6c08e8003023e0a441d58ab6823b0014038c02300e102be0118005028600140358bda80e3015c4d740679a8e353c1e88353015d0016038801f14ee008c0338a7312d6006c08e8a3f000a02cc0d68a6c80e3008c033801f02aa01c428f8173000634ac08f860b0c620a440e583a703da2b3c00d85bf03bd01c60358070835b147c51841738a3e25d20b8c1ed05b1055e19482aa82a7008c02b400b801600144b041178a2a045a09dc33500b5045e0b984db074e19842594029827a028c06b80290a2a00e46848dc502c22dc458380130caa054c5064029838a1f3c09e80a30052035c09d81171a1205840b88c4d03e60674090c58b15b9045e402820f0b6618c41e68d3b02422c8206bc041007e0b22014c1c50f9e028c49080d71a120584402820f008204f428a80391b8a2bd454e811f0cc216ac2e285b10bd2265408b802905ca029a052c0a515b5028e051813d003e055c5b481c5100a3424184816117be06442d7803f0251055e051865281c30c7c25281568147028c6848161100a083c070820d035204f2051c0a31a120584402820f038a038418b8309007e016c2f6820d094a2b6a0d4c01f158d038609e801f01c103b661984a5183d028e09e801f008206a405180411a120584402820f027a007c106827480f303b403c41a9857e2f72051c041027a007c0518b7c834302e40d7875282fb06240d081a9070e33da0b9c4db045d05c614383cc82db086467b4167894a2fea0b2c1ad05d631b2038cc0f00e22f6a0adc20d158d055e32f83cd17f50556616801d17ed054630a8b7081c303845c3412d825a2db20a4c4a517e9050e5b88a1308862fba09ec5db027a00fc402820f170e04a40a18aab0c8600e40c789d8828734240b08805041e04f45c3820d17c904f60208143007e04f402d8b95100a24841078ad717ee2c740f982870c6207920a1c13d007e010402d8143100a2484107815102920b44583415197de2b3c58c83db03cd050e02d892116e22e3457a83d519f904f609e8041007e05440a14153850e09720a8c8051a12016c107816102a20afc1068ace82a3194c0a4c3250ae1050e01f804100b62e343398cfd07a62e7a09ec4a5187504ee0048013130904e61ba8c02826b07cc0eb843e825b00745c4412b868a18ec12c858880df000c03741238b620004632864707260f4417b82fb05cd046628a80190772040402e842d00f2042e1a1810a82030f8c06d8100822f2e3408acb990d3227f2084c48d0405041608f80fd8ca2198432782ee81b70c3c06d40df884600242d8837702ca17ec31180de81f30fac02e40b18a2a088c1f580b081e7357426940e3885e0d7a070c4a5173d03662da85a281af002400989788167047c05940bb8006123a057c11f1aa61984057401b80d6006a059c6710cc20c146a38d4f07a20d4c31a40af86360e9c6e3401b8036129c057814d0166129c00381f919f60624194832d092630fa059c317017625ca057c0af003702cc038801d062e02ec4cf801b154d03261d482ce81672ed4038c0710bb602cc00e85230a3e150c5708add1462142c6958da30ad2188c1948069070902ce00e851f062e02ec4ba4071862e02ec4d985db14da111c5604053831e033a00dc1f3075612742b785e50036047a00ec01f172a01c4029801d062e02ec00f80c901ae02cc0df8361144a01d426540d7803e280418b80bb1336035c001803f14ad035e0e88aa2819300ec00e40a1803e28942c58a2680e3014c0508071003e03241b884a703e60da4054c58b15a902860298071003e02840f98371175e03845e040a195460c9c5684071862e02ec00f83c71335014e035805280d30a5c119405380a601a40388447022e0362038c01f15ad01a600f80690a8606440918aba80d3014c00f8ad1088e01c2010c18f0245007618b801f00b6008400e8b61003e0c5c05d8993000e09ac2a3862b149e2bc42c78b92803b0c5c02d8021003a035c029825700d2007c182849b1402063c05080a881af007c071857304d6035c07940e384ae2f0408280a183e62a8a029c317017602ca00ec31700b6008402980a104ae0074034c007071d007600f831700b6008412b8053014201a40718aa303e607a43188d0d003a2be41b3857881c7007c5d781bf0b163042050c3170176007c4cd8355094e270c2c589c480a70c5c02d8021003e02840298bc104d6035a029c37b032215cc5e18053175d035e00f8bc114ea151c2c78b1a8143007c07983750ae6188c2968bae80430084050831700b6007c05d89930c2e09e452740a180420c5c02d80d70142058412b801f0b5e063c182849b1451035e050816104ae0c5c05d801f01c609b430b8a750072035c2d740e3803e27040c8812312e1036600f8a768167007c4e34021862e016c05d801f0042264c5ba80b3171e185c08b8a4e8167095c19680b31ad60fea010c31700b602ec01085430ae2036418b805b04ae00842b88d69065202840b081e30b5d) (ReplayFast.packedGroup 6 0x160138b71004e0014529405184ae037a002c02700a60144002811d00b6003c5bd8b8d06ae00ec34289fc80a30164028803b004e014c037800500b60ed41bc86310cc22e340408b9d083e2a72043c3391b8a090c17083bd073605a2037c06f004e2e52037c051007a0014013803b013e2e32028c087000a0d5c0078027014a27f44ca806f1b8a06dc02840a58b5a187c08a409f856a016a043c027171a014e09d802700862cca013c09f14ce029404f808700a6031c53680bb004e00ec28a8a73051a045c6e289d0818f029419080bb813e031c00240a5813e299c052809f000a02ec53b40c7894a2a0205dc1351461029604f808714d9027e02980bb014a0014007808717b6047c32784bb02ea099c3e7850b0c4e026407f829505f608fc6b2809f02ad02ee052808700a6001405d800f076a047c311864f02ea1f3c28e80fe8177003c1db8ac0814b02ec0028053014a2ff205dc00502a60ed43058631039607cc56e40af86ae1a62052c191076a188c21d8182810f016402940819ada0ca42634069959a162c5654065868e0542029c05314ce014c0028081014a01941ab806900aa021c06582fd01fa1834627832906e612945ff849303121e2c55a408786e60752034c00500ca0d5c052805300d2021c17e8c4f056e0ca425280af1416050c5fa40af800a014c0348065010e0d5c17e83b080d302040298bda80cb0294002805300d2039c0528081000a014c03280af017619ec5f340bb814a014c002863f0292029431f800500a602ea057cbd10c7e0752052c081000a003c02980a506ae031c06a80af020a2f52057c00500d2014c04080a501aa0d5c0be80af0076281206ac00f134226a419684c70cae191c34584a5135a0f0c4d582a912dd031e1ab800f018e03545ea839f17e103560be8bda818f26844d489a7065a129426389ad0cae191c3458d8b07860ea44d540bb894a0ba455a40a580d2014c0218bee810f269c174896e8103001402980870102162c3294081800a02941ab808700a602041e0835f083604e40704081800a0294029865317ee2ff40408311160d0296043800500a601a405283c101c6042415f40a5810e02942c5800500d2014c02182be814b021c029800505c602943c6862917ce2fa40c88461160203546b782030ce203d2052c00500a60afc002805307ae001402980c6810f02ec0298005010e02941b98357001e19dc25d84a501f6142c1a540cb86e60f5a052c00500a6003c05d80ed00d20d5c00780cb00760292065c0af034611da052c0cb014903b64d4819101d903ee1c08ab481db26ac1c0896e817701a4043800500a602ec073c04306e60afa05dc05300d2001405d804317d2003c0c88043090102ee0218bea810f0014007805300d202ec5f9803b1416063c07340638382018c04340e787022aba05dc00500ca014c03480bb1b8a145c0408b07007611840c78a12817712940408c03160e088c01d816c8103003c2d8888518ca0ca4076406580a601a400280650086371428b80811602118401d818f141102065f3808117d50196002800f00a601a4032803b0346029610c8c4880cb014c0348065014a00ec05d8a0a814b014c002813717d606440408b0108c20afa040c2a5155901964d7805380a600144b5800901f61012029c05300d2001404080e702060d5c0c98513001e047c32d841b0aee0e941dd83d10566129417d83b700aa02941f180650a1a08d209cc5650a2614cc12c85848103001402980e70102003c1db8ad68103003c08f84a506ae349c1948671076e0b3456080ed15c62a0c288878d0102088c27940ed87aa2104354818681cf001402983b5001e0b8c073858b01da00f4252848f076e2772073c60b0c4614146178629094a30fa029c00500d204e453f80e700a600ec4a64139800a106400280690076003c2478a2c826f010c034c069026e0014521800f00b600f424789e8826f01a4533813700d200140aa814702be04e40b2805517f905965ed835d17dd057e1e084a50212300a09cc13900aa059a09cc3b50c4604e20aac00500d2057c0a3c13700d218a432980048273129409c413780d200140aa816b14ba257c004816514be051c2528a650a2a16b462280010c0a298c45e88bf026e3714530417d86ae0bf469e4173894a05f20b5c16b00d200141da860b180212940b98bfd02fb0dcc601417383221e2c55b416b82aa01a4002815f88da120c5f7415580d2299c034800502be26bc01e83b50c16003c60081550312063c10c8a0506ca09ca0afc00500d2003c1da860b02be30040b5815582aa31220b5c189031e00f40b58a0c82bf0ed4305800f03220a2460081558f1606720a9c00f0ca904de0c88289030a060c09b822d03f609540e486ac82a30a1417040c7894a00f405d8a1080d3031c526800500d217f2063c005018e047402d413b823a0012063c005023a031c002841703e612fc3c684a51515031e08e80c7082d04761da857081f707cc51840e786ee0732072c9bf05fa303a036c00912ad01a6007800912d50146031815e800b00145c3800516e2014400f8005172a008c0a8803b166501460a9801f000a294c5ca89fd132a000c2d98023171a05441fe839900b60934010817f19e601441978b7a80a302cc00e40218836000c00085c70b56173c03d806f00da0c6407d805101ce)))) (q (q (ReplayFast.packedGroup 6 0xdc006804d00ae0b8c02f8269111607b4253809b010200e404e800d0ac6057c0a383ab01e200042d8833f084210742ef8c650656023c049839307fe0f3a04ec01f0b1630ea04dc4a7009a00342c58c0280bf00dc006804d00ae129c03c805f01020eac167858b145d02062c58c1a80bf129c006801f0a3202844e383c91825013601b805700be01e402680810136001c04e83ab028619e401d81b0813b050c12b80c0813726cc01c817d12d502064d7800717b60eac33c8bfc809b129c00f800d138e3454327868f182601341e18c3a80f301ac01b405f806e015c035801f00f202044d98a1700be3052040c3ab059e062a03cc9c71452017c61b404d803e30da01bc037015501260bc809b01da05140bb84e2806f01e4254804d0952020403c81c7006a00340bc8037111607b410084a701c629bc613826b0ac62d2c58981650222088405640378176003401b8048810300d415d84a9006a01e40e3800d04d2042c4dc8a6f013e34ac2888565025602fc31880f3013901e601c80348093301c6118c2101c207fa01bc513180e126461140358952307c2548035001a027c0b380e1001a047c327868f02aa028a01ac0350952301a01ac035001a12a461184a70b16309a01ac0330952287460f84a900be26e2010ca1900ae2542006c00d0046003401e80dd038e0504006c037001a00840558c0f003e29cc61680a5186100860068037004200d4024807700f202040bf8ad715822b841d48679026a2b72040c13500ee02040638c19187a0eac0a38678818f01dc0fb83ad03a603040a381ff014a29ea060c03b168d02060848c131872124461b4079956e04d403b807901022f6c0528a6681032fe44d5834117ad01e65e9810917e612445f8404989522b1c6038c210092309201ac01f095200d4026c28303120f2c53740358952129c0a9804c801b00dc010800d00d612a456384a904d22f9401a84a9094e02ec53781bb018e30941d681f71372308c68a83cb000231cc3518195031a177c12980ee801b00dc01084a70952003400f810b00f229bc051801f0a2a04641f185930252156c1078246801b007c52d8be3001a06ec08c812918e5013600f84a9158e007c2548c07184630940708490806f00e40104035806a00da010c0c10042037406584a7095202045108acf094e02ac04a80c900990256003837d01aa163c4de404d981e30c400085df0b6618c431181f707660aa468f8095029e01340c140c980d602ae2548c1e810328245568beb17da2f745f389a51b8a01ac1d680070bee2f4409d8a5c8043008403b801f05c60364035813901b6020457080c9158102060758077003e30644d980ab03ee02040038a6d04ee17c40dd80f481b7277c50b8a2d12a60eb4003813681b301ac55b801f00ee284c0c389a717e605d45e940218182037425484a70042054c063405f8952001c68a86610d1e00042e38331032e03642568da500be0c72060c0c100ae05a405140c1818205ac06d8c2d144230c44df8c0f185e0ea4003845c81b712a406d81390316064c16783ab07522b820c9cc151366065c05583cb14d9062e4ef895314560d0450b4139895228a409c8c12830f284c6008bdb03c20b3a0b5c0c1003e12a406dca1d158e309461180e102d6301a060c033018212a40358c1f0043008456340c1806612a4060806b1841030600f80e1003e028c25485150032007c563801f0b6618c43508c25074e007c06d855d0182083c68f8be481b714840fb8be48183145425180c10aae134c06d4185894e12a46024015802a0044589417f801a001c4aa40e1802a03820bec00d03fe2722024c135184607fc024800d071600fc5374175865e001c1544021937228746128007010216cc1c58623007e29bc0dd8d35004105b60038011130905ae1d9845c808f05ec1a782828067011c0bd828306261f640ee803282d3059c06ec17b050607ac3ec80dd040e091404c416782f60a0c2b287d907b21a72055c01f000e304c08f8671158230640558d5682cb092c27a802d0131057e2c5894882af0ccc19f4155943a209c17d8565078613d46114153803e054a065c01f06e6032a0a9c373184d052628a83c4828f0034003896a828312a40208141004602ea0a0c0230282050e13b81ed09aa05120a0c043025104f600a8007136904d60d38135111504ee6b8845d07960ca40f1818a82730cbc610805719f6001c4e3413789a2287209ac4bb01bd04b6326865f065e0ae428d411d80ae269208ac62701120262084c00d060103fe0118c0881f700f402b40f5849a0082076c09b0281039e25380231819038e03e824e81c3001c4dc40df8a161aaa06ac00d000e258a05dc00d0175032e2548666818f12a461040bb802a06aa01ac17b0069028e25384a9184d027e2538c268017004c005401b825e006a014c0290009025e051800480ef0c5c04b406f825e001202dc13d0009014e529805b00a601bc5bf8023025901be0028b6500a62e1c03b806f013e003405d84a70b162e7a05dcb7b173207fc54e40a5801a141a04fc00d016501be029806f170d020668a8671092d01be037805b010208145bd800d013e2e641498d70813f13745bd4081801a047c6a38b9d153a19c421e406f80a62e340118b8680b7014c00f8b8680a700142548b64804f0dcc00f802705362d72013c4a904bd) (q (ReplayFast.packedGroup 6 0x7c5dc899f00a22ed40048afd02062f2c28a8aa7003202e46af83a70bc20bfc5d5400980022efc001801f1772267c0288bb500ba2964017804c8007003c034800316ca003c0008bbf0066267c5e280490012296401f82af166d000e0078001177e000c5dc804914b200e45018aa7002e063c0324017954e003c0008bbf00062ee40248a590072280c4cf800900c1000e553800f002e29640018083133d005e13c800f978a2a9c5da800f05d22ee2007cbb5178a2a9c1d58001177e01fc0544001807a280c55380b30086010459b8a5901d201141bc800f176a19c42d885e1011600045e4808705c22f141d384a5002e37140488bcd15fa02dc2888393114202d41134001954e010c59b80b300822964007803d140601145da808b0002171c0748197009e01ec656899e811700f45018329067236ac0cb8bc880ff03ec045807f003e02945e24085812a04f2040c131006d01fe0a380f680fb007c07f407581ce0612035c0750009011e0068bbe806700cc0418bb88067012452c803900650116007804500c22d9403582fb05fa267c0bd8627096e143c023406b80fa116c5e2803b80762f22030c1d11755014617e80090b66047c311864f1a322f240288353071209ca028c009023e0bf407e83151789000e030806b1772000c0288a0301021b0a001c003003e2f145da808d024501ae0358bbf000601241ab8bb500fe04145e2406b80d62eaa03fc2fd00f901ae0f98003086e010c59b4051815a007c52c8083133e0c146ba805106522efc361833b140501464cf8bc500a2296407b804918da33e45dc4051978a00e4501806b0cc2066c1a98d4f177201445d5406b823e0024034c06b1771019618b803f195a2cdc2c38329090a311a024c05d06ae003c6938329195a267c0248b6501762f241bf8a0301622eaa024c4a5179a2a9c1ab800f0092028c5e581910b162f2202ec357094a2f3428a83731792170418f80af0836280c02e8101074501260248a59001e07f40348a03014214640324069801e01a2024c1fd062e00e450181270c16197c18f8699179200fc2c3803b894a0dcc5e64017802600ec00b8b65094a2f342888dc5154e2f240c880a2802f005c501803b175609a42528049179900ee5e582a5154d005e00b899f07aa004c6a68d92802f005c5b2860f002621041d3847706ee12940f6860b179a16fc5d5807f1795005e1ea860f002e0e341cb8841074e0b840428bc9067200ec2c340858c1e21041d382e1098202142528bcd0c762f2c2208aa68077267c0358bb9007600fc0218a0314b22efc1ab837f179202ee00480bb1a4e0ca40a840bb8b160132059c023177102c65e28d2f015b00ec59b40ab801e00e452c40a9859e280a045c08b01522ed2045c01f178a00ec59b803d011502a6553801f09d62f12052c4ed154d028e62481f3175502861448bc8813b2f9c0f98ac8813700345c3409989522efa049c00d15f901b60148afc80b702f402d400b801601b2047cb03003e2bfa046cbc507562ed2005c061001e002c001897e81170abc5df4035806a2dfa044c0bd012d02061948d7480ff07d4093407d87560b1a031c21f02b9012e002816f0976012c3c68063000a012c03e819f087101f609f8239040d018e00284bb034a023406f813e809701fc25d80050946018c04c86271076022403e808d009501fe0e18159043e0c2203cc463016501d606180b080db002c0368a3a80e70eac2f940719a420344076406983fa11da033c16f013220ec08a4031801a00c402fc02116f500c60068053003e2e5467483d1000e047c338807f0725001e0068023000e00c402b8994806300c40118057028d00c6003802300ae26fc0b689af0b1e006a010c4a7001a008403a8031004630ca018c30500be003401080750036300a010c30500be0084570808312ea06fc55b40218062001c010802318620c1400f8067187100860108031860a017c04189cb03fa01a4062803080d3020c4c28563135d0086182805f02c60084218846e8043007c041830500be2b5c61c8021138d017e0068d0700a501362528bcc806f129c60181c7006e01340c081f9031206445098bfd0692034a026c071038d00de0e3801f001a014c5b68d070b4e09e417d898f16ce2a3c1d58d1504c100d6029801f04f22dd2017c61d07d603e4089802f021e36da010c1fd06e10036010802301460084314800c804300d401b8021001a14642538068806b00dc00680351116069c6e284bb0a4e022a01ac035001a00dc02b801f0042129c03c80a9016602042ff89de806f008401b8ace8093159428880490b2a02fc09585bb0aaa07b41d385a4806f017c01b8021009a015c0068049007205fc2538ae3011e003202fc02115ba013402f80570042277c0398079894e001c008817f12da163c4b94073866233ec560405f80d6013601084a9158d00de55b8021894e0034026805f094e0134619800d006e0134010807900e6015c04a8049011f14442b280bf0b2a07b420a855480e7007c08e8be717da2f441d58367017e041c5804021809a0034253802100bf162c619402180f200dc02b804d094e025400f8c2d181e0eac010845d185d008601b801f009a129c02f8c2d00f2303c1d582e3001a008450f836713c605c4039405f806e015c02684a7012a007c5048be917ce01ac0ab8c0e809b) (ReplayFast.packedGroup 5 0x26c45b981f302c60a9c1158b09041e0d9c3eb8c0b016e0bc2005c0210001001e0008077001e006c00382790015001e000800f00ee26cc56080070645003e006805e8017139c03c4009801e001602d8003800a12a4008801f14de0014005858d0006007c0048c22802300e400f801100122872008c00b03020012005c005001a007c5c38009895200160008009007202240098009001600140b784950b3d002600a8d09001205bc0144009802a3424402823b0112004c008801f002e00245e74017803e02240098011140e00540208bdd1a12045c0b78b68802b02f40024009802600441c6808f0a2a000c00f810300b202f40048015134608240e78aab04de068200ac40f0199002601c800480070dcc00f80030012027c5dc400980120dcc04b40098012012a001c173000600a4008801300aa019a009c0d700d5000e0098003004d004e254812f00520002005c03d0015004600a801700260a1c3118011005205bc6d6820f1b3206dc0c181890b7a04fa00bc0170022007c05e8b86802f005c0f981a8802f009402a8011025e005c04b8515003e00642268127180e04a4611860b025a0ccc3268c1f05ae10bc6c740258022007c00c818f19ee083c6778c24803300440378039003e287200bc0110032058400b4019820604bc00f81cf002201bc01c8103002a007c02c8895129e063c099860b1a1a033c4db40179a1201ba008c015002e000400780190022007c040803d045201044e74019801a01040294017800200540088211001a003c00f85b30c62005c68f81251525005e00f800b1849005600b80930029005e05e8015802a12a40368015803e2c4a005c00b017a000c005c00b003e005c5c38019002e144c00f80250056005424c84a702a6308a015c01f1771009600c8017000a025c6848805022e05841078025003e0f92012c01f02b500660818017003e301a00bc029001f12a4000400b803e307c04c800b003e00a460f400b8206007c02380c3001e002c58c8c0f159e040c02380c300aa007c60f8c2f137e039453980b908b612940cc8a21186605840318070801f011c004c1c51b31000e006800180122ed4001801f177200045df800f15fa004c00b8a03007229642d6861f060600ea00bc003003e2ee40078afd002600245da8001177e12940a48bcc801f000c00f8bb9001e1454026400f80122ed4001801f177200045df800f140602ac08f80250075003e0048bb50006007c5dc8001177e0cbc015804c8013000c00f8bb900022efc02e810314b22f2c01f8039166e280c004800f16c90026004800100662efa007c45717550026001801f177201340018001177e))) (q (ReplayFast.packedGroup 3 0x2a0c5708641054d003e000800700160034001801d00ee135c23183510002001c0058003003601dc2318d7103be0cb4090400b86b207d4005800300360d9c570400b8006006c06282fb001a00740f983ab099e046c318800a8007000c253802300ae02141388ace8007000c0118057094e00344c88053152a2e2c674858f0ade0f4457785eb0422029a005c14b03cd000e01180030596129c0068b891856015c564809d1376058c153822b162a083c1b380c50fae04341048073005a20a2003c0030002129c0068009000e007401a807d004630ac02b809d09ce26ec1538b14800f0004003800b004601d40068ab900ae) (q (ReplayFast.packedGroup 1 0x140004003800a001c00080030012053456340078012000c04d8000800700040188001029a0004003800b0006006c03b800d003a003c1d383a912ea) (ReplayFast.packedGroup 0 0x3006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21418 : (runProg 6 (evenMask 217) (s21418,get4 s21418 0) p21418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h61 h67 h69 h74 h85 h89 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s21418 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z5266,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1351,Z6964,Z1351,Z1351⟩,⟨(R u48 Z2254 48),(R (R (R Z7731 u61 61) u89 89) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3456⟩,⟨⟨Z379,Z5974,Z379,Z379⟩,⟨Z1570,(R (R Z7172 u61 61) u125 125),Z1570,Z1570⟩,(R u48 Z2466 48),Z3760⟩,⟨⟨Z737,Z6394,Z737,Z737⟩,⟨(R Z1844 u52 52),(R Z7345 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u119 (R Z2839 u115 115) 119),Z4774⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6771,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u112 Z2061 112),Z7534,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3203,Z5083⟩⟩,⟨⟨⟨Z159,Z5303,Z159,Z159⟩,⟨Z1405,(R (R Z7015 u61 61) u125 125),Z1405,Z1405⟩,⟨Z2306,(R (R Z7781 u61 61) u125 125),Z2306,Z2306⟩,Z3522⟩,⟨⟨Z530,Z6052,Z530,Z530⟩,⟨(R u32 Z1629 32),(R Z7219 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2515 113),Z3848⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6536,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,(R (R Z7391 u61 61) u125 125),Z1899,Z1899⟩,(R (R Z2970 u50 50) u57 57),Z4816⟩,⟨⟨Z1137,(R Z6829 u89 89),Z1137,Z1137⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7578 u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u112 (R u96 Z3300 96) 112),Z5139⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5499,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u96 Z1450 96),Z7069,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),(R (R Z7852 u61 61) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3618⟩,⟨⟨Z588,Z6134,Z588,Z588⟩,⟨(R u96 Z1654 96),(R (R (R Z7256 u61 61) u74 74) u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2734,Z3878⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6688 u61 61) u125 125),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1960,(R (R (R Z7443 u61 61) u89 89) u125 125),Z1960,Z1960⟩,Z3028,Z4925⟩,⟨⟨(R u119 Z1181 119),Z6864,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2170,Z7613,Z2170,Z2170⟩,Z3339,Z5185⟩⟩,⟨⟨⟨Z300,Z5746,Z300,Z300⟩,⟨(R (R Z1516 u85 85) u125 125),(R Z7123 u89 89),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u48 Z2409 48),Z3670⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z6282,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z7291 u61 61) u74 74) u125 125),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R Z2782 u114 114),Z4752⟩,⟨⟨Z989,Z6739,Z989,Z989⟩,⟨(R u119 Z2015 119),Z7494,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3077 u52 52),Z5058⟩,⟨⟨(R u96 Z1245 96),Z6918,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2226,(R Z7702 u89 89),Z2226,Z2226⟩,Z3417,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5277,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6984 u89 89),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),Z7741,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3493⟩,⟨⟨Z472,Z5994,Z472,Z472⟩,⟨(R u32 Z1576 32),(R Z7199 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2473 112),Z3764⟩,⟨⟨Z741,Z6412,Z741,Z741⟩,⟨(R u116 Z1850 116),Z7354,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2866 u52 52),Z4778⟩,⟨⟨Z1095,Z6790,Z1095,Z1095⟩,⟨(R u112 Z2073 112),Z7539,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3208 u125 125),Z5097⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5345,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R Z1409 u89 89),(R (R Z7021 u61 61) u125 125),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2328,Z7800,Z2328,Z2328⟩,Z3540⟩,⟨⟨(R Z538 u9 9),Z6066,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1638 32),(R (R Z7238 u74 74) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u51 (R u49 Z2591 49) 51),Z3859⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6570,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1924,(R Z7400 u89 89),Z1924,Z1924⟩,Z2982,Z4860⟩,⟨⟨Z1141,(R Z6834 u89 89),Z1141,Z1141⟩,⟨Z2144,(R Z7586 u89 89),Z2144,Z2144⟩,Z3317,Z5144⟩⟩,⟨⟨⟨Z262,Z5582,Z262,Z262⟩,⟨(R u96 Z1457 96),Z7079,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2375 112),Z3633⟩,⟨⟨(R Z613 u74 74),(R (R Z6168 u61 61) u125 125),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1658 96),(R Z7265 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2754,Z3883⟩,⟨⟨(R u51 Z943 51),(R (R Z6711 u61 61) u125 125),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1970,Z7458,Z1970,Z1970⟩,Z3035,Z4931⟩,⟨⟨(R u32 Z1206 32),(R (R Z6877 u61 61) u125 125),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2185 u74 74),(R (R Z7626 u61 61) u125 125),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3375,Z5211⟩⟩,⟨⟨⟨Z310,Z5809,Z310,Z310⟩,⟨(R u32 Z1521 32),Z7132,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2429 112),Z3697⟩,⟨⟨Z676,Z6310,Z676,Z676⟩,⟨(R u51 Z1775 51),Z7302,(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u119 Z2816 119),Z4756⟩,⟨⟨Z1016,Z6746,Z1016,Z1016⟩,⟨(R u119 Z2020 119),(R Z7513 u89 89),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u116 Z3092 116),Z5062⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6935 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2230,(R Z7707 u89 89),Z2230,Z2230⟩,Z3427,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5293,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1374,(R Z6990 u89 89),Z1374,Z1374⟩,⟨(R u112 Z2279 112),Z7751,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3505⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6022,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1581 32),(R Z7205 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2477 112),Z3823⟩,⟨⟨Z762,Z6432,Z762,Z762⟩,⟨(R u116 Z1858 116),Z7362,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u113 Z2921 113),Z4799⟩,⟨⟨(R u21 Z1102 21),Z6798,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7549,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,(R Z3236 u55 55),Z5106⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5429,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1426 32),(R (R (R Z7052 u61 61) u74 74) u125 125),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u125 125),(R (R Z7816 u61 61) u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3560⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6098 u61 61) u125 125),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),(R (R Z7243 u74 74) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u116 Z2674 116),Z3864⟩,⟨⟨Z894,Z6594,Z894,Z894⟩,⟨Z1934,Z7408,Z1934,Z1934⟩,Z2991,Z4875⟩,⟨⟨(R Z1145 u85 85),Z6840,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2153,Z7594,Z2153,Z2153⟩,Z3323,Z5152⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5658,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u21 Z1474 21),Z7093,(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u112 Z2386 112),Z3651⟩,⟨⟨Z618,(R Z6194 u74 74),Z618,Z618⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7273 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z2763,Z4733⟩,⟨⟨(R u51 Z955 51),Z6723,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1976,(R (R Z7473 u61 61) u125 125),Z1976,Z1976⟩,Z3044,Z4935⟩,⟨⟨(R u32 Z1215 32),Z6896,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R Z7689 u89 89),Z2189,Z2189⟩,Z3385,Z5224⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5883,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u32 Z1531 32),Z7150,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2434 112),Z3706⟩,⟨⟨Z694,(R (R Z6348 u61 61) u125 125),Z694,Z694⟩,⟨Z1796,Z7313,Z1796,Z1796⟩,(R u119 Z2827 119),Z4760⟩,⟨⟨(R u116 Z1022 116),(R Z6757 u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u48 Z2035 48),(R (R (R Z7521 u61 61) u89 89) u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3176,Z5066⟩,⟨⟨Z1312,(R (R Z6945 u61 61) u125 125),Z1312,Z1312⟩,⟨Z2235,(R Z7713 u89 89),Z2235,Z2235⟩,Z3434,Z5258⟩⟩⟩,⟨⟨⟨⟨Z146,Z5298,Z146,Z146⟩,⟨Z1394,Z7001,Z1394,Z1394⟩,⟨(R u112 Z2287 112),(R (R Z7767 u61 61) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3515⟩,⟨⟨Z517,(R Z6034 u74 74),Z517,Z517⟩,⟨(R u96 Z1605 96),(R Z7212 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2483 112),Z3830⟩,⟨⟨Z774,(R Z6498 u89 89),Z774,Z774⟩,⟨Z1873,(R (R Z7376 u61 61) u125 125),Z1873,Z1873⟩,Z2946,Z4805⟩,⟨⟨Z1114,Z6810,Z1114,Z1114⟩,⟨Z2110,(R (R Z7560 u61 61) u125 125),Z2110,Z2110⟩,(R u48 (R u32 Z3274 32) 48),Z5122⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5473,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u96 Z1440 96),(R Z7057 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R (R Z7831 u61 61) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3614⟩,⟨⟨Z567,Z6116,Z567,Z567⟩,⟨(R u96 Z1650 96),(R Z7249 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3874⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6626 u61 61) u125 125),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1956,(R Z7434 u89 89),Z1956,Z1956⟩,(R Z2998 u114 114),Z4912⟩,⟨⟨(R u21 Z1151 21),(R (R Z6855 u61 61) u125 125),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2164,(R (R Z7604 u61 61) u125 125),Z2164,Z2164⟩,Z3328,Z5173⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5733,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R Z1489 u61 61),(R (R Z7106 u61 61) u125 125),(R Z1489 u61 61),(R Z1489 u61 61)⟩,(R u48 Z2403 48),Z3663⟩,⟨⟨Z634,(R Z6226 u74 74),Z634,Z634⟩,⟨Z1749,(R Z7284 u74 74),Z1749,Z1749⟩,Z2775,Z4743⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6733,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1999,(R (R Z7487 u61 61) u125 125),Z1999,Z1999⟩,(R Z3050 u115 115),Z4979⟩,⟨⟨(R u96 Z1232 96),(R Z6908 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2214,(R Z7695 u89 89),Z2214,Z2214⟩,Z3395,Z5233⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5954,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1535 32),Z7165,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2457 48),Z3733⟩,⟨⟨(R Z720 u74 74),Z6368,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7325,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u119 (R Z2834 u115 115) 119),Z4767⟩,⟨⟨(R u116 Z1030 116),Z6765,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u48 Z2045 48),Z7529,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3182 u61 61),Z5070⟩,⟨⟨Z1324,Z6952,Z1324,Z1324⟩,⟨Z2240,(R Z7724 u89 89),Z2240,Z2240⟩,Z3445,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5267,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6970 u61 61) u125 125),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2255 48),(R (R (R Z7732 u61 61) u89 89) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3465⟩,⟨⟨Z403,Z5978,Z403,Z403⟩,⟨(R u32 Z1573 32),(R (R (R Z7187 u61 61) u74 74) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2468 48),Z3761⟩,⟨⟨Z738,Z6396,Z738,Z738⟩,⟨Z1846,(R Z7346 u89 89),Z1846,Z1846⟩,Z2840,Z4775⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z6777,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2064 112),Z7536,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3204,Z5091⟩⟩,⟨⟨⟨Z160,Z5304,Z160,Z160⟩,⟨Z1406,Z7017,Z1406,Z1406⟩,⟨Z2313,(R (R Z7790 u61 61) u125 125),Z2313,Z2313⟩,Z3524⟩,⟨⟨Z531,(R Z6058 u89 89),Z531,Z531⟩,⟨(R u32 Z1632 32),(R Z7220 u74 74),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z3849⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6558,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u69 Z1906 69),Z7395,(R u69 Z1906 69),(R u69 Z1906 69)⟩,(R (R Z2971 u50 50) u57 57),Z4817⟩,⟨⟨Z1138,(R Z6830 u89 89),Z1138,Z1138⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z7580 u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u112 (R u96 Z3306 96) 112),Z5140⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5501,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u96 Z1451 96),(R Z7071 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2362 48),Z3619⟩,⟨⟨Z590,Z6138,Z590,Z590⟩,⟨(R u96 Z1655 96),(R Z7257 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2748,Z3879⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R Z6706 u61 61) u125 125),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1963,Z7448,Z1963,Z1963⟩,Z3029,Z4926⟩,⟨⟨(R u119 Z1192 119),Z6866,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2176,Z7615,Z2176,Z2176⟩,Z3351,Z5186⟩⟩,⟨⟨⟨Z305,Z5757,Z305,Z305⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R Z7125 u89 89),(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R u48 Z2410 48),Z3677⟩,⟨⟨(R u69 Z658 69),(R (R Z6290 u61 61) u125 125),(R u69 Z658 69),(R u69 Z658 69)⟩,⟨Z1765,(R (R (R Z7292 u61 61) u74 74) u125 125),Z1765,Z1765⟩,(R Z2783 u114 114),Z4753⟩,⟨⟨Z992,Z6740,Z992,Z992⟩,⟨Z2016,Z7499,Z2016,Z2016⟩,(R Z3078 u52 52),Z5059⟩,⟨⟨(R u96 Z1247 96),Z6924,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2227,(R Z7703 u89 89),Z2227,Z2227⟩,Z3418,Z5241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5280,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6985 u89 89),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),Z7745,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3495⟩,⟨⟨Z475,Z5996,Z475,Z475⟩,⟨(R u32 Z1577 32),(R Z7200 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2474 112),Z3810⟩,⟨⟨Z742,Z6414,Z742,Z742⟩,⟨(R u116 Z1852 116),Z7357,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u119 (R u116 Z2867 116) 119),Z4779⟩,⟨⟨(R u21 Z1098 21),Z6791,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u112 Z2076 112),Z7544,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3210,Z5100⟩⟩,⟨⟨⟨Z186,Z5368,Z186,Z186⟩,⟨(R u32 Z1419 32),(R (R Z7030 u61 61) u125 125),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2332,Z7801,Z2332,Z2332⟩,Z3553⟩,⟨⟨Z557,Z6070,Z557,Z557⟩,⟨(R u32 Z1642 32),(R (R Z7239 u74 74) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u116 Z2671 116),Z3860⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6574,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1925,Z7401,Z1925,Z1925⟩,Z2984,Z4868⟩,⟨⟨(R Z1142 u85 85),(R Z6836 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2145,(R (R (R Z7587 u61 61) u89 89) u125 125),Z2145,Z2145⟩,Z3319,Z5145⟩⟩,⟨⟨⟨Z263,Z5592,Z263,Z263⟩,⟨(R u96 Z1458 96),Z7080,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2376 112),Z3635⟩,⟨⟨(R Z614 u74 74),(R Z6170 u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1712,(R Z7269 u74 74),Z1712,Z1712⟩,(R (R Z2755 u50 50) u53 53),Z3884⟩,⟨⟨(R u51 Z945 51),(R (R Z6712 u61 61) u125 125),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1971,(R (R Z7460 u61 61) u125 125),Z1971,Z1971⟩,Z3037,Z4932⟩,⟨⟨(R u32 Z1209 32),(R (R Z6882 u61 61) u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2186 u74 74),(R (R Z7631 u61 61) u125 125),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3378,Z5213⟩⟩,⟨⟨⟨Z320,Z5864,Z320,Z320⟩,⟨(R u32 Z1522 32),Z7135,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2430 112),Z3701⟩,⟨⟨Z678,Z6314,Z678,Z678⟩,⟨(R u51 Z1782 51),Z7304,(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R u119 Z2821 119),Z4757⟩,⟨⟨Z1017,(R (R Z6747 u61 61) u125 125),Z1017,Z1017⟩,⟨(R u119 Z2022 119),(R Z7514 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,Z3101,Z5063⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6936,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2231,(R Z7709 u89 89),Z2231,Z2231⟩,Z3430,Z5254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5294,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1375,(R (R (R Z6991 u61 61) u89 89) u125 125),Z1375,Z1375⟩,⟨(R u112 Z2281 112),(R (R Z7753 u61 61) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3510⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z6026 u61 61) u125 125),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R Z7206 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2479 112),Z3826⟩,⟨⟨Z768,Z6442,Z768,Z768⟩,⟨(R u116 Z1860 116),(R (R Z7369 u61 61) u125 125),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u113 Z2927 113),Z4801⟩,⟨⟨(R u21 Z1103 21),Z6799,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7550,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u119 Z3254 119),Z5107⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5455,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1430 32),Z7053,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2344 u125 125),(R (R Z7817 u61 61) u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3561⟩,⟨⟨(R Z563 u67 67),(R (R Z6100 u61 61) u125 125),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1647 96),(R (R Z7245 u74 74) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3866⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R Z6598 u61 61) u125 125),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1943,(R (R Z7410 u61 61) u125 125),Z1943,Z1943⟩,(R Z2993 u114 114),Z4904⟩,⟨⟨(R Z1146 u85 85),(R (R Z6847 u61 61) u125 125),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2156,Z7595,Z2156,Z2156⟩,Z3325,Z5157⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5712,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1477 21),(R (R Z7094 u61 61) u125 125),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u112 Z2388 112),Z3654⟩,⟨⟨Z621,(R Z6198 u74 74),Z621,Z621⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7275 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2769,Z4734⟩,⟨⟨(R u51 Z956 51),(R (R Z6730 u61 61) u125 125),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1977,Z7480,Z1977,Z1977⟩,(R Z3046 u115 115),Z4953⟩,⟨⟨(R u32 Z1218 32),(R (R Z6900 u61 61) u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2203,(R Z7690 u89 89),Z2203,Z2203⟩,Z3392,Z5225⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5919,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨(R u32 Z1532 32),(R (R Z7151 u61 61) u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2435 112),Z3708⟩,⟨⟨Z695,Z6352,Z695,Z695⟩,⟨(R (R Z1812 u97 97) u115 115),Z7318,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u119 Z2828 119),Z4762⟩,⟨⟨(R u116 Z1024 116),(R Z6762 u74 74),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2038 48),Z7523,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R Z3179 u61 61),Z5067⟩,⟨⟨Z1315,(R Z6948 u89 89),Z1315,Z1315⟩,⟨Z2237,(R Z7715 u89 89),Z2237,Z2237⟩,Z3436,Z5259⟩⟩⟩,⟨⟨⟨⟨Z149,Z5299,Z149,Z149⟩,⟨Z1395,Z7004,Z1395,Z1395⟩,⟨Z2295,(R (R Z7768 u61 61) u125 125),Z2295,Z2295⟩,Z3517⟩,⟨⟨Z518,Z6038,Z518,Z518⟩,⟨(R u96 Z1606 96),(R Z7213 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2484 112),Z3831⟩,⟨⟨Z775,(R Z6526 u89 89),Z775,Z775⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7378,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2958,Z4807⟩,⟨⟨Z1121,Z6811,Z1121,Z1121⟩,⟨Z2115,Z7564,Z2115,Z2115⟩,(R u48 (R u32 Z3280 32) 48),Z5127⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5476,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u96 Z1444 96),Z7059,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),(R (R Z7832 u61 61) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3615⟩,⟨⟨Z568,Z6118,Z568,Z568⟩,⟨(R u96 Z1651 96),(R Z7250 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u119 (R u113 Z2708 113) 119),Z3875⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6628 u61 61) u125 125),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1957,(R Z7435 u89 89),Z1957,Z1957⟩,Z2999,Z4916⟩,⟨⟨(R u21 Z1160 21),Z6856,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2165,Z7605,Z2165,Z2165⟩,Z3333,Z5178⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5743,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7119 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2404 48),Z3665⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R (R (R Z6230 u61 61) u74 74) u125 125),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7285 u74 74),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2776,Z4745⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6734,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z2002 u55 55),(R (R Z7488 u61 61) u125 125),(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R Z3051 u115 115),Z4985⟩,⟨⟨(R u96 Z1235 96),(R Z6914 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2217,(R (R (R Z7696 u61 61) u89 89) u125 125),Z2217,Z2217⟩,Z3397,Z5235⟩⟩,⟨⟨⟨Z354,Z5958,Z354,Z354⟩,⟨(R u96 Z1556 96),(R (R Z7166 u61 61) u125 125),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2458 48),Z3756⟩,⟨⟨Z724,Z6370,Z724,Z724⟩,⟨Z1818,Z7330,Z1818,Z1818⟩,(R u119 (R Z2835 u115 115) 119),Z4769⟩,⟨⟨(R u116 Z1031 116),Z6766,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2048 48),(R (R Z7530 u61 61) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3184,Z5071⟩,⟨⟨Z1325,Z6956,Z1325,Z1325⟩,⟨Z2241,(R Z7725 u89 89),Z2241,Z2241⟩,Z3446,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5269,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1355 u89 89),(R Z6982 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),Z7739,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3488⟩,⟨⟨Z404,Z5980,Z404,Z404⟩,⟨(R u32 Z1574 32),(R Z7188 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2471 48),Z3762⟩,⟨⟨Z739,(R (R Z6398 u61 61) u125 125),Z739,Z739⟩,⟨(R u116 Z1847 116),(R Z7351 u89 89),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2864 u55 55),Z4776⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z6778 u61 61) u125 125),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2067 112),Z7537,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3206 u125 125),Z5092⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5305,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R Z1407 u89 89),Z7019,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2318 u61 61),(R (R Z7795 u61 61) u125 125),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3525⟩,⟨⟨(R Z533 u9 9),Z6062,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1633 32),(R Z7224 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u51 (R u49 Z2589 49) 51),Z3854⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6566 u61 61) u125 125),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u69 Z1917 69),(R (R Z7396 u61 61) u125 125),(R u69 Z1917 69),(R u69 Z1917 69)⟩,Z2978,Z4840⟩,⟨⟨Z1139,(R Z6831 u89 89),Z1139,Z1139⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7581 u89 89),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u112 (R u96 Z3309 96) 112),Z5141⟩⟩,⟨⟨⟨Z247,Z5537,Z247,Z247⟩,⟨(R u96 Z1452 96),Z7072,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2363 48),Z3620⟩,⟨⟨Z591,Z6150,Z591,Z591⟩,⟨(R u96 Z1656 96),(R Z7262 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2749,Z3880⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6709 u61 61) u125 125),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1968,Z7451,Z1968,Z1968⟩,Z3031,Z4929⟩,⟨⟨(R u119 Z1193 119),Z6867,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2179,(R (R Z7617 u61 61) u125 125),Z2179,Z2179⟩,Z3352,Z5197⟩⟩,⟨⟨⟨Z308,Z5759,Z308,Z308⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R Z7126 u89 89),(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u48 Z2411 48),Z3680⟩,⟨⟨(R Z667 u73 73),(R (R Z6292 u61 61) u125 125),(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1770,Z7293,Z1770,Z1770⟩,(R Z2785 u114 114),Z4754⟩,⟨⟨(R Z1014 u52 52),Z6741,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u119 Z2017 119),(R (R Z7500 u61 61) u125 125),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R u116 Z3080 116),Z5060⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6929,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2228,(R (R (R Z7704 u61 61) u89 89) u125 125),Z2228,Z2228⟩,Z3420,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5287,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1359 u74 74),(R Z6987 u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2274 112),Z7746,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3496⟩,⟨⟨Z478,Z5998,Z478,Z478⟩,⟨(R u32 Z1578 32),(R (R (R Z7201 u61 61) u74 74) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2475 112),Z3813⟩,⟨⟨Z749,Z6416,Z749,Z749⟩,⟨(R u116 Z1854 116),Z7360,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u119 (R u116 Z2872 116) 119),Z4784⟩,⟨⟨(R u21 Z1099 21),(R (R Z6792 u61 61) u125 125),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2083,(R (R Z7545 u61 61) u125 125),Z2083,Z2083⟩,(R (R Z3233 u55 55) u61 61),Z5101⟩⟩,⟨⟨⟨Z187,Z5422,Z187,Z187⟩,⟨(R u32 Z1424 32),(R (R Z7035 u61 61) u125 125),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2334,(R (R Z7802 u61 61) u125 125),Z2334,Z2334⟩,Z3557⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6084,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z7240 u74 74) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u116 Z2672 116),Z3861⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6584,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1930,Z7402,Z1930,Z1930⟩,Z2985,Z4870⟩,⟨⟨(R Z1143 u85 85),(R Z6837 u89 89),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2146,Z7589,Z2146,Z2146⟩,Z3321,Z5146⟩⟩,⟨⟨⟨Z267,Z5601,Z267,Z267⟩,⟨Z1466,(R (R Z7081 u61 61) u125 125),Z1466,Z1466⟩,(R u112 Z2377 112),Z3639⟩,⟨⟨Z616,(R Z6174 u74 74),Z616,Z616⟩,⟨Z1723,(R Z7270 u74 74),Z1723,Z1723⟩,(R (R Z2757 u50 50) u53 53),Z3885⟩,⟨⟨(R u51 Z946 51),Z6713,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1972,Z7466,Z1972,Z1972⟩,Z3038,Z4933⟩,⟨⟨(R u32 Z1210 32),(R (R Z6883 u61 61) u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2187 u74 74),(R (R Z7632 u61 61) u125 125),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3380,Z5214⟩⟩,⟨⟨⟨(R Z321 u5 5),Z5875,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u32 Z1523 32),(R (R Z7136 u61 61) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2432 112),Z3703⟩,⟨⟨Z679,Z6338,Z679,Z679⟩,⟨(R u51 Z1785 51),(R (R Z7306 u61 61) u125 125),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R u119 Z2822 119),Z4758⟩,⟨⟨Z1018,(R Z6748 u74 74),Z1018,Z1018⟩,⟨Z2025,(R Z7515 u89 89),Z2025,Z2025⟩,Z3158,Z5064⟩,⟨⟨Z1307,Z6941,Z1307,Z1307⟩,⟨Z2232,(R Z7710 u89 89),Z2232,Z2232⟩,Z3432,Z5255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5295,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1376,Z6996,Z1376,Z1376⟩,⟨(R u112 Z2285 112),(R (R Z7762 u61 61) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3512⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z6028 u61 61) u125 125),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1603 96),(R Z7207 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2480 112),Z3827⟩,⟨⟨Z772,(R (R Z6446 u61 61) u125 125),Z772,Z772⟩,⟨Z1866,Z7370,Z1866,Z1866⟩,(R u113 Z2933 113),Z4803⟩,⟨⟨(R u21 Z1104 21),(R (R Z6805 u61 61) u125 125),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7551 u61 61) u125 125),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u119 Z3255 119),Z5110⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5459,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1431 32),Z7054,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2345 u125 125),Z7825,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3589⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z6102 u74 74),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R (R Z7246 u74 74) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3868⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z6600 u61 61) u125 125),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1950,Z7413,Z1950,Z1950⟩,(R Z2994 u114 114),Z4906⟩,⟨⟨Z1147,Z6848,Z1147,Z1147⟩,⟨Z2159,(R (R Z7596 u61 61) u125 125),Z2159,Z2159⟩,Z3326,Z5160⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5720,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1480 21),Z7099,(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u112 Z2389 112),Z3658⟩,⟨⟨Z622,(R Z6202 u74 74),Z622,Z622⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7276 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2770,Z4736⟩,⟨⟨(R Z957 u17 17),(R Z6731 u74 74),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1981,Z7481,Z1981,Z1981⟩,(R Z3047 u115 115),Z4957⟩,⟨⟨(R u32 Z1221 32),(R Z6903 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,(R Z7692 u89 89),Z2204,Z2204⟩,Z3393,Z5230⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5943,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨(R u32 Z1533 32),Z7153,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2436 112),Z3715⟩,⟨⟨Z697,Z6364,Z697,Z697⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7319 u61 61) u125 125),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u119 Z2829 119),Z4763⟩,⟨⟨(R u116 Z1025 116),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u48 Z2039 48),Z7524,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3180 u61 61),Z5068⟩,⟨⟨Z1316,Z6949,Z1316,Z1316⟩,⟨Z2238,(R Z7716 u89 89),Z2238,Z2238⟩,Z3437,Z5260⟩⟩⟩,⟨⟨⟨⟨Z150,Z5300,Z150,Z150⟩,⟨Z1403,(R (R Z7008 u61 61) u125 125),Z1403,Z1403⟩,⟨Z2300,Z7774,Z2300,Z2300⟩,Z3519⟩,⟨⟨Z519,Z6042,Z519,Z519⟩,⟨(R u96 Z1607 96),(R (R (R Z7214 u61 61) u74 74) u125 125),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2485 112),Z3832⟩,⟨⟨Z777,(R (R (R Z6530 u61 61) u89 89) u125 125),Z777,Z777⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7382 u61 61) u125 125),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2959,Z4810⟩,⟨⟨Z1133,Z6816,Z1133,Z1133⟩,⟨Z2121,(R (R Z7565 u61 61) u125 125),Z2121,Z2121⟩,(R u48 (R u32 Z3283 32) 48),Z5133⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5484,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u96 Z1445 96),Z7066,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),(R (R Z7847 u61 61) u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3616⟩,⟨⟨Z569,(R Z6125 u89 89),Z569,Z569⟩,⟨(R u96 Z1652 96),(R Z7252 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2713 113),Z3876⟩,⟨⟨Z920,Z6684,Z920,Z920⟩,⟨Z1958,(R Z7439 u89 89),Z1958,Z1958⟩,(R u51 Z3004 51),Z4923⟩,⟨⟨(R u21 Z1162 21),Z6861,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2167,Z7610,Z2167,Z2167⟩,Z3335,Z5183⟩⟩,⟨⟨⟨Z289,Z5744,Z289,Z289⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z7120 u89 89),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R u48 Z2405 48),Z3666⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6238,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z7286 u61 61) u74 74) u125 125),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2780,Z4746⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6735,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2006 119),Z7492,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3052,Z5007⟩,⟨⟨(R u96 Z1241 96),(R Z6915 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2223,(R Z7697 u89 89),Z2223,Z2223⟩,Z3399,Z5236⟩⟩,⟨⟨⟨Z377,Z5966,Z377,Z377⟩,⟨(R u96 Z1558 96),Z7170,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2461 48),Z3758⟩,⟨⟨Z735,Z6384,Z735,Z735⟩,⟨Z1822,(R (R Z7331 u61 61) u125 125),Z1822,Z1822⟩,(R u119 (R Z2836 u115 115) 119),Z4771⟩,⟨⟨Z1036,(R Z6768 u89 89),Z1036,Z1036⟩,⟨(R u48 Z2050 48),Z7531,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3201,Z5072⟩,⟨⟨Z1327,(R (R Z6958 u61 61) u125 125),Z1327,Z1327⟩,⟨(R u48 Z2248 48),(R (R (R Z7726 u61 61) u89 89) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3452,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z5272,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6983 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z7740 u61 61) u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3491⟩,⟨⟨Z471,(R Z5986 u89 89),Z471,Z471⟩,⟨(R u32 Z1575 32),(R Z7197 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2472 112),Z3763⟩,⟨⟨Z740,(R (R Z6400 u61 61) u125 125),Z740,Z740⟩,⟨Z1848,(R (R (R Z7352 u61 61) u89 89) u125 125),Z1848,Z1848⟩,(R (R Z2865 u52 52) u55 55),Z4777⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z6783,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2071 112),(R (R Z7538 u61 61) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3207 u125 125),Z5094⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5306,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z1408 u89 89),Z7020,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2326,(R (R Z7796 u61 61) u125 125),Z2326,Z2326⟩,Z3533⟩,⟨⟨(R Z536 u9 9),Z6064,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1636 32),(R (R (R Z7226 u61 61) u74 74) u125 125),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u51 (R u49 Z2590 49) 51),Z3858⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6568 u61 61) u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1918 u97 97),(R (R Z7397 u61 61) u125 125),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2979,Z4854⟩,⟨⟨Z1140,(R Z6832 u89 89),Z1140,Z1140⟩,⟨Z2136,(R Z7583 u89 89),Z2136,Z2136⟩,(R u112 (R u96 Z3310 96) 112),Z5143⟩⟩,⟨⟨⟨Z261,Z5543,Z261,Z261⟩,⟨(R u96 Z1456 96),Z7077,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2364 48),Z3632⟩,⟨⟨Z600,(R (R Z6166 u61 61) u125 125),Z600,Z600⟩,⟨(R u96 Z1657 96),(R (R (R Z7264 u61 61) u74 74) u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2750,Z3881⟩,⟨⟨Z936,(R (R Z6710 u61 61) u125 125),Z936,Z936⟩,⟨Z1969,(R (R Z7452 u61 61) u125 125),Z1969,Z1969⟩,Z3032,Z4930⟩,⟨⟨(R Z1195 u85 85),(R (R Z6868 u61 61) u125 125),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2184 u74 74),Z7625,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3372,Z5203⟩⟩,⟨⟨⟨Z309,Z5807,Z309,Z309⟩,⟨(R u32 Z1520 32),(R (R (R Z7127 u61 61) u89 89) u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2428 112),Z3684⟩,⟨⟨Z671,Z6298,Z671,Z671⟩,⟨(R u51 Z1773 51),Z7294,(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u119 Z2815 119),Z4755⟩,⟨⟨(R Z1015 u52 52),Z6745,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u119 Z2019 119),(R Z7512 u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u116 Z3087 116),Z5061⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6932,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2229,(R Z7705 u89 89),Z2229,Z2229⟩,Z3424,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5292,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,(R Z6989 u89 89),Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R (R Z7747 u61 61) u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3500⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z6018,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z7204 u74 74) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2476 112),Z3817⟩,⟨⟨Z761,Z6418,Z761,Z761⟩,⟨(R u116 Z1856 116),(R (R Z7361 u61 61) u125 125),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u119 (R u116 Z2873 116) 119),Z4790⟩,⟨⟨(R u21 Z1101 21),(R Z6795 u89 89),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2084,Z7547,Z2084,Z2084⟩,(R (R Z3235 u55 55) u61 61),Z5104⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5427,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),(R (R Z7036 u61 61) u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2339,(R (R Z7811 u61 61) u125 125),Z2339,Z2339⟩,Z3559⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6090,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z7241 u74 74) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u116 Z2673 116),Z3863⟩,⟨⟨Z883,Z6590,Z883,Z883⟩,⟨Z1931,Z7406,Z1931,Z1931⟩,Z2988,Z4873⟩,⟨⟨(R Z1144 u85 85),(R (R (R Z6838 u61 61) u89 89) u125 125),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2150,Z7590,Z2150,Z2150⟩,Z3322,Z5147⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5603,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1472,Z7088,Z1472,Z1472⟩,(R u112 Z2385 112),Z3641⟩,⟨⟨(R Z617 u74 74),(R (R Z6190 u74 74) u89 89),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z7271 u61 61) u74 74) u125 125),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z2759 u50 50) u53 53),Z3886⟩,⟨⟨(R u51 Z954 51),Z6722,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1974,(R (R Z7467 u61 61) u125 125),Z1974,Z1974⟩,Z3041,Z4934⟩,⟨⟨(R u32 Z1212 32),Z6892,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2188 u74 74),(R Z7688 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3384,Z5217⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5879,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u32 Z1530 32),(R (R Z7144 u61 61) u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2433 112),Z3704⟩,⟨⟨Z680,(R (R Z6346 u61 61) u125 125),Z680,Z680⟩,⟨(R Z1787 u33 33),Z7312,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u119 Z2823 119),Z4759⟩,⟨⟨(R u116 Z1019 116),(R (R Z6753 u74 74) u89 89),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u48 Z2032 48),(R Z7520 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3175,Z5065⟩,⟨⟨Z1309,Z6943,Z1309,Z1309⟩,⟨Z2233,(R (R (R Z7711 u61 61) u89 89) u125 125),Z2233,Z2233⟩,Z3433,Z5256⟩⟩⟩,⟨⟨⟨⟨Z141,Z5296,Z141,Z141⟩,⟨Z1380,(R (R Z7000 u61 61) u125 125),Z1380,Z1380⟩,⟨(R u112 Z2286 112),Z7766,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3514⟩,⟨⟨Z512,Z6030,Z512,Z512⟩,⟨(R u96 Z1604 96),(R Z7208 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2482 112),Z3829⟩,⟨⟨Z773,(R (R Z6448 u61 61) u125 125),Z773,Z773⟩,⟨Z1871,Z7375,Z1871,Z1871⟩,(R (R Z2942 u89 89) u125 125),Z4804⟩,⟨⟨(R u21 Z1105 21),(R Z6807 u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7559,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3260 u125 125),Z5116⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5464,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1432 32),Z7055,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),(R (R Z7826 u61 61) u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3613⟩,⟨⟨Z565,Z6114,Z565,Z565⟩,⟨(R u96 Z1649 96),(R (R (R (R Z7247 u61 61) u74 74) u89 89) u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3873⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6622,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1954,(R (R Z7422 u61 61) u125 125),Z1954,Z1954⟩,(R Z2996 u114 114),Z4910⟩,⟨⟨Z1148,Z6853,Z1148,Z1148⟩,⟨Z2162,Z7602,Z2162,Z2162⟩,Z3327,Z5167⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5727,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u21 Z1483 21),Z7100,(R u21 Z1483 21),(R u21 Z1483 21)⟩,(R u48 Z2402 48),Z3661⟩,⟨⟨Z628,(R Z6222 u74 74),Z628,Z628⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7277 u61 61) u74 74) u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2774,Z4742⟩,⟨⟨Z967,Z6732,Z967,Z967⟩,⟨Z1990,(R (R Z7482 u61 61) u125 125),Z1990,Z1990⟩,(R Z3049 u115 115),Z4961⟩,⟨⟨(R u96 Z1229 96),(R (R Z6906 u74 74) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,(R Z7694 u89 89),Z2205,Z2205⟩,Z3394,Z5231⟩⟩,⟨⟨⟨Z346,(R (R Z5951 u61 61) u125 125),Z346,Z346⟩,⟨(R u32 Z1534 32),(R (R Z7157 u61 61) u125 125),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2456 48),Z3716⟩,⟨⟨Z707,Z6366,Z707,Z707⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7321 u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u119 Z2833 119),Z4765⟩,⟨⟨(R u116 Z1028 116),Z6764,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u48 Z2041 48),Z7528,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3181 u61 61),Z5069⟩,⟨⟨Z1317,Z6950,Z1317,Z1317⟩,⟨Z2239,(R (R (R Z7717 u61 61) u89 89) u125 125),Z2239,Z2239⟩,Z3439,Z5261⟩⟩⟩,⟨⟨⟨⟨Z158,Z5301,Z158,Z158⟩,⟨Z1404,Z7014,Z1404,Z1404⟩,⟨Z2304,(R (R Z7775 u61 61) u125 125),Z2304,Z2304⟩,Z3521⟩,⟨⟨Z522,Z6048,Z522,Z522⟩,⟨(R u32 Z1628 32),(R Z7217 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2487 112),Z3842⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6532 u61 61) u89 89) u125 125),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7390,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2965,Z4812⟩,⟨⟨Z1134,(R (R Z6817 u61 61) u125 125),Z1134,Z1134⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7566 u61 61) u125 125),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u48 (R u32 Z3284 32) 48),Z5138⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5486,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u96 Z1446 96),(R (R Z7067 u61 61) u125 125),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),(R (R Z7848 u61 61) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3617⟩,⟨⟨Z586,(R Z6127 u89 89),Z586,Z586⟩,⟨(R u96 Z1653 96),(R Z7255 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u119 (R u113 Z2719 113) 119),Z3877⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z6686 u61 61) u125 125),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1959,(R Z7441 u89 89),Z1959,Z1959⟩,Z3026,Z4924⟩,⟨⟨(R Z1173 u55 55),(R (R Z6862 u61 61) u125 125),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2168,(R (R Z7611 u61 61) u125 125),Z2168,Z2168⟩,Z3337,Z5184⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5745,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z7121 u89 89),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R u48 Z2407 48),Z3668⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6266,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7290 u74 74),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R Z2781 u114 114),Z4751⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6737 u89 89),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u119 Z2009 119),Z7493,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3075,Z5057⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z6916 u61 61) u74 74) u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2224,(R Z7700 u89 89),Z2224,Z2224⟩,Z3412,Z5239⟩⟩,⟨⟨⟨Z378,Z5970,Z378,Z378⟩,⟨(R u96 Z1560 96),(R (R Z7171 u61 61) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2462 48),Z3759⟩,⟨⟨Z736,Z6390,Z736,Z736⟩,⟨(R Z1843 u52 52),(R Z7344 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u119 (R Z2838 u115 115) 119),Z4773⟩,⟨⟨(R u21 Z1044 21),Z6770,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2058 112),Z7532,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3202,Z5077⟩,⟨⟨Z1348,Z6963,Z1348,Z1348⟩,⟨(R u48 Z2249 48),(R Z7730 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3455,Z5265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21418 ok21418)
