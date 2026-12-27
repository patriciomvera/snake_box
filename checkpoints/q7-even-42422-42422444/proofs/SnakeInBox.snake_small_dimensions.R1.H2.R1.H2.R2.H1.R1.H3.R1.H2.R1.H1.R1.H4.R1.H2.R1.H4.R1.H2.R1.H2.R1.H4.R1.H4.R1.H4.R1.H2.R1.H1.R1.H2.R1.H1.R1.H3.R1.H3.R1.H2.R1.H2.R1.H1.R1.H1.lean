import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29274 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 125906229502117) (lf 9371864816135868874792) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 1126029660020228204) (lf 14564270277) (lf 14564270277)) (node (lf 1135039063399366860) (lf 747687701452734500) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 42334217805837) (lf 981891933365026870) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702671) (lf 9298239979323086733370) (lf 11879702671) (lf 11879702671)) (node (lf 5436448841) (lf 1062924286232985608) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445950812216) (lf 111055641034802) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 18522275864) (lf 7895963151853741735960) (lf 18522275864) (lf 18522275864)) (node (lf 1107989974287311014) (lf 1157554856002420748) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626206978075) (lf 693632415322816526) (lf 67626206978075) (lf 67626206978075)) (lf 3195139)) (node (node (lf 120407194820755) (lf 9371783744745506291740) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325111) (lf 141298250596388) (lf 12819325111) (lf 12819325111)) (node (lf 1056849) (lf 9076545764274534137878) (lf 1056849) (lf 1056849)) (lf 3457321))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 9297969756748374245422) (lf 1384489) (lf 1384489)) (node (lf 119860593516738) (lf 7231763262812585050120) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175177905) (lf 909817289648947236) (lf 16175177905) (lf 16175177905))) (node (node (lf 918828891648401540) (lf 1144052856904466556) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702697) (lf 9150566958536455831630) (lf 11879702697) (lf 11879702697)) (node (lf 22683533398) (lf 693631313126834188) (lf 22683533398) (lf 22683533398)) (node (lf 1702429936633724986) (lf 1062957271447289924) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10256777044239291965446) (lf 1080980469002928152) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 909815644944941070) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 909805195020877838) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211529)) (node (node (lf 121506572230797) (lf 7379454321087469649950) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788214909369626001440) (lf 1062940782329954342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 82470754631702) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424567))) (node (node (node (lf 9740205143287027277830) (lf 3391869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11342766217) (lf 9371873829932193398836) (lf 11342766217) (lf 11342766217)) (node (lf 112713566560397) (lf 6125057697579801018376) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641074869) (lf 91264163135526) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 43433863667727) (lf 7379508356586416799760) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074931) (lf 141303082745889) (lf 4094074931) (lf 4094074931)) (node (lf 7986667591) (lf 882782497342373900) (lf 7986667591) (lf 7986667591)) (node (lf 114852675792889672658419772) (lf 1098989367538040902) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910025) (lf 8855148809891132719132) (lf 1677910025) (lf 1677910025)) (node (lf 12685107355) (lf 88520752775190) (lf 12685107355) (lf 12685107355)) (node (lf 14832803997) (lf 1107963581578133518) (lf 14832803997) (lf 14832803997)) (lf 3227925)) (node (node (lf 87421577519247) (lf 8043600158137004769310) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445588753034933305504) (lf 141303619682354) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 909383) (lf 9002749782979330211866) (lf 909383) (lf 909383)) (lf 3227973))) (node (node (node (lf 900812294652559497) (lf 116561320050716) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11068532865974057410572) (lf 9371909859828724056118) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 43435743043599) (lf 909801896485994504) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 909818391576526886) (lf 7986667575) (lf 7986667575))) (node (node (lf 82208726765350394861289480) (lf 6862891440528599253016) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 34638307680295) (lf 1098966828892192776) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973286937) (lf 9076861010750892507148) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 9224434997425697816650) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 50031738724379) (lf 954862087518453788) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 747686059164614682) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 693636813369327638) (lf 17114587355) (lf 17114587355)) (lf 3326235)) (node (node (lf 270353) (lf 7896134291938117009438) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 141303082745926) (lf 47834058006599) (lf 47834058006599)) (node (lf 136354744303784) (lf 882790194058133530) (lf 136354744303784) (lf 136354744303784)) (lf 3490125)))) (node (node (node (node (lf 1597587) (lf 3260781) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 9371765739143089799212) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564270217) (lf 1126035157578367094) (lf 14564270217) (lf 14564270217)) (node (lf 1135037413527748780) (lf 747687705479266340) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 9887797121271134789642) (lf 1144026468625399884) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 105015105872015) (lf 9372081006510169096264) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 5682236762817187397644) (lf 5436416017) (lf 5436416017)) (node (lf 16712130777) (lf 135247849635890) (lf 16712130777) (lf 16712130777))) (node (node (lf 17044108140551) (lf 954862087250018328) (lf 17044108140551) (lf 17044108140551)) (node (lf 1107989974220062870) (lf 1125988426924900364) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8255135819) (lf 738668408912248846) (lf 8255135819) (lf 8255135819)) (lf 3318163)) (node (node (lf 981871590655615122) (lf 9371864809538799108124) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819292335) (lf 1098968479837356068) (lf 12819292335) (lf 12819292335)) (node (lf 1827025) (lf 909809593067388950) (lf 1827025) (lf 1827025)) (lf 3391789))) (node (node (node (lf 4764917767) (lf 3375481) (lf 4764917767) (lf 4764917767)) (node (lf 26940786647049) (lf 7896026217641687826484) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 9002650693891923230728) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846348531) (lf 1107975676206039076) (lf 16846348531) (lf 16846348531))) (node (node (lf 1171471) (lf 5829873768000938803216) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 1144046260975550576) (lf 11879686289) (lf 11879686289)) (node (lf 134704738771141) (lf 7453223273088327909388) (lf 134704738771141) (lf 134704738771141)) (node (lf 138005018534075) (lf 1126007667170000964) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 118208171548823) (lf 9372080980121890029592) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 1062938032275816462) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 1107963581577969678) (lf 6241869901) (lf 6241869901)) (lf 3260685)) (node (node (lf 990895282853224588) (lf 8043555122140730982430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564833) (lf 1098969579348983846) (lf 1564833) (lf 1564833)) (node (lf 16242213058) (lf 909809595483504662) (lf 16242213058) (lf 16242213058)) (lf 3359035))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416524453) (lf 1135023666410520628) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 738665113061720072) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298276040563618513076) (lf 1098969576328544294) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 81605370723245044522893318) (lf 8043618164838932889616) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 7852171301) (lf 1157502079175065608) (lf 7852171301) (lf 7852171301)) (node (lf 135804250415255) (lf 882782497476739084) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067245805) (lf 1099008059235991622) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715094462601) (lf 6862945485923151052828) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845856923) (lf 909815645481811990) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 9224281842053018107918) (lf 1826911) (lf 1826911)) (lf 3162391)) (node (node (lf 122608365592731) (lf 7600896314765679738910) (lf 122608365592731) (lf 122608365592731)) (node (lf 178125984563269) (lf 107762944622660) (lf 178125984563269) (lf 178125984563269)) (node (lf 581671) (lf 7231871359099246788634) (lf 581671) (lf 581671)) (lf 3162439))) (node (node (node (lf 1812062219) (lf 981891931754414110) (lf 1812062219) (lf 1812062219)) (node (lf 15906250925) (lf 8043681238323460374586) (lf 15906250925) (lf 15906250925)) (node (lf 61029271330831) (lf 7453367386077380771848) (lf 61029271330831) (lf 61029271330831)) (node (lf 140204444672215) (lf 9003074048749571244070) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 82209907429036952849055752) (lf 6198817661073102192664) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258007) (lf 725162012774154252) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885015) (lf 675618012786769934) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118423230) (lf 9076897073632771997770) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 50031738707979) (lf 7896026204447548293148) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058205) (lf 909815645750247450) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 738672806958759958) (lf 14967038111) (lf 14967038111)) (lf 3359007)) (node (node (lf 1319057) (lf 8855419026968287068190) (lf 1319057) (lf 1319057)) (node (lf 4899528711) (lf 141303619682374) (lf 4899528711) (lf 4899528711)) (node (lf 68727060930605) (lf 909811792090808346) (lf 68727060930605) (lf 68727060930605)) (lf 3227987)))) (node (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 3691372583) (lf 9298077842039919706156) (lf 3691372583) (lf 3691372583)) (node (lf 50032947060747) (lf 630578717978099720) (lf 50032947060747) (lf 50032947060747)) (node (lf 8523735119) (lf 882795691481907236) (lf 8523735119) (lf 8523735119))) (node (node (lf 112710479126669) (lf 131955624009840) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288703017) (lf 9371927886321861476428) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 7453124193896525578252) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 1107996566926999602) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47830433718279) (lf 954865385784950808) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825639449) (lf 738678859104550926) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357895706) (lf 9002749776382260445198) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3449251)) (node (node (lf 1286173) (lf 8855419025868775440412) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 141298384650278) (lf 17114325167) (lf 17114325167)) (node (lf 1810641) (lf 1107967979624480790) (lf 1810641) (lf 1810641)) (lf 3211569))) (node (node (node (lf 13745036271623) (lf 3473785) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318121824421) (lf 8043618184630142189620) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551661581) (lf 675614714251886600) (lf 59928551661581) (lf 59928551661581)) (node (lf 204517485248629) (lf 9002920925262728740900) (lf 204517485248629) (lf 204517485248629))) (node (node (lf 17043571204103) (lf 6346391609265000529936) (lf 17043571204103) (lf 17043571204103)) (node (lf 8855234388183685070992) (lf 9298239996915272777818) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134155184308437) (lf 747674507313201164) (lf 134155184308437) (lf 134155184308437)) (node (lf 1135045111048782010) (lf 9224434994127162933316) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 118209782145171) (lf 6715326497336932417564) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 141296774529038) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 882783599672721422) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 52228882915351) (lf 6862999530218191224862) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 107762944606258) (lf 1548449) (lf 1548449)) (node (lf 1876133) (lf 9224480004834669281302) (lf 1876133) (lf 1876133)) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 3441023) (lf 92919001391241) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 9372026952319524274228) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707800064226900869260) (lf 7231871349203642138632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298276040562678857908) (lf 9076680881059448520742) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 113260302041231) (lf 8043681215233716191248) (lf 113260302041231) (lf 113260302041231)) (node (lf 103366442524836) (lf 747686057956655112) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108007568621101206) (lf 76973196492812) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445872513900345000124) (lf 135247849963590) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878685320454294) (lf 7895981168451274506268) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124061) (lf 141297311399958) (lf 4094124061) (lf 4094124061)) (node (lf 6376054863) (lf 1098956382189502478) (lf 6376054863) (lf 6376054863)) (lf 3408153)) (node (node (lf 8191075032088930599054) (lf 8855274911780210950174) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 107762944950340) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369576617) (lf 9224119719063502241818) (lf 15369576617) (lf 15369576617)) (lf 3424585))) (node (node (node (lf 15944059559947) (lf 878301994975412276) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684992653) (lf 8043708259921224646714) (lf 12684992653) (lf 12684992653)) (node (lf 122059751022794) (lf 1062924286098456584) (lf 122059751022794) (lf 122059751022794)) (node (lf 135805995245751) (lf 1125991174495911974) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6493974569610265067656) (lf 7379409281792660979736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 101717107859607) (lf 1157515273583230988) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 675618016813301774) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 1126034055449444462) (lf 1056893) (lf 1056893))) (node (node (lf 10404369013426501148682) (lf 7527109337371195686940) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341815) (lf 1107974029354909722) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 9002749780780306956310) (lf 778333) (lf 778333)) (lf 3522847)) (node (node (lf 1315079681447624741) (lf 9372026940224896368670) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12027664488512367419398) (lf 137447611514950) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1639378441399271468) (lf 1107970178647900186) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3359063)))) (node (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 100067236446375) (lf 9372026947921477763116) (lf 100067236446375) (lf 100067236446375)) (node (lf 1486237360290619402) (lf 5534662808028219293704) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 62129856946257) (lf 882795691616272420) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552835717) (lf 1080983770423492698) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703081) (lf 8043744299713359953998) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 7231799293808627335180) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 134148204118066) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 47832447049751) (lf 8043699234030272217112) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639513) (lf 1157532865903755278) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 7453232281387094294542) (lf 138003407790235) (lf 138003407790235)) (lf 3358983)) (node (node (lf 33537051025421) (lf 9372026939125384740892) (lf 33537051025421) (lf 33537051025421)) (node (lf 516145) (lf 91270270205990) (lf 516145) (lf 516145)) (node (lf 2105561) (lf 882787997719232534) (lf 2105561) (lf 2105561)) (lf 3309875))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 9371864822732938641460) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 693629112761401352) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104664576181) (lf 1098968476817408036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43432789794827) (lf 7600770206279531741200) (lf 43432789794827) (lf 43432789794827)) (node (lf 168229171789875) (lf 9372081028500401651824) (lf 168229171789875) (lf 168229171789875)) (node (lf 1761367) (lf 8707610877302113878028) (lf 1761367) (lf 1761367)) (node (lf 68727732084829) (lf 9076897070334237114436) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 963870386017198226) (lf 7600770212876601507868) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 67624193450035) (lf 738678859641421846) (lf 67624193450035) (lf 67624193450035)) (node (lf 16980353243) (lf 909805195021041678) (lf 16980353243) (lf 16980353243)) (lf 3457297)) (node (node (lf 86441664234464075638292494) (lf 8043591150937750011934) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105529) (lf 129753177489458) (lf 2105529) (lf 2105529)) (node (lf 16443547845) (lf 738675005982015514) (lf 16443547845) (lf 16443547845)) (lf 3522881))) (node (node (node (lf 756688309946753156) (lf 918841536568459288) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1523884) (lf 9371864823832450269238) (lf 1523884) (lf 1523884)) (node (lf 1695823) (lf 747672312316477448) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 1098969576328708134) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 9372026932528314974224) (lf 1187857) (lf 1187857)) (node (lf 134153036538020) (lf 909815644542287880) (lf 134153036538020) (lf 134153036538020)) (node (lf 5973401673) (lf 909804097925365772) (lf 5973401673) (lf 5973401673)) (node (lf 69827243729007) (lf 1126035154961088582) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 17044376608779) (lf 8043564128240474112028) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094009373) (lf 1157560354231730198) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 9224470993237368012814) (lf 8523603999) (lf 8523603999)) (lf 3195163)) (node (node (lf 1318945) (lf 8043681222930297585694) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 111061479538758) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711753897) (lf 84669777723418) (lf 16711753897) (lf 16711753897)) (lf 3293515))) (node (node (node (lf 42334217674763) (lf 981891933230809140) (lf 42334217674763) (lf 42334217674763)) (node (lf 8707709976289488437388) (lf 8855419042361449857082) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122059751022734) (lf 1125974681821167624) (lf 122059751022734) (lf 122059751022734)) (node (lf 1117028513516011702) (lf 909834881834975282) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10403111059) (lf 7895918115857467949080) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 882794047046451212) (lf 135802505322663) (lf 135802505322663)) (node (lf 9150562459341049888920) (lf 693632411296284686) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 2105597)) (node (node (lf 102814874558611) (lf 8043618171436002656284) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 1157516374705487908) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 747680006213517334) (lf 761937) (lf 761937)) (lf 3309861)) (node (node (lf 99517413531813) (lf 9371765736944066543656) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 1107996569813041226) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057627309) (lf 1098962979259269146) (lf 132507057627309) (lf 132507057627309)) (lf 3375457))))) (node (node (node (node (node (lf 17314168838) (lf 3514795) (lf 17314168838) (lf 17314168838)) (node (lf 1026919682631073957) (lf 9372026945722454507560) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 119310502109321) (lf 141303619682414) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135039063399366828) (lf 747687702794911780) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9887652997286160605194) (lf 981891933633462330) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819226791) (lf 9372026955618059157562) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 1098953083654619144) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070710259286072) (lf 129749620408370) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 18522472472) (lf 7895990173451506008088) (lf 18522472472) (lf 18522472472)) (node (lf 1107989974287310998) (lf 88520082178060) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6376087627) (lf 9076491716680959082510) (lf 6376087627) (lf 6376087627)) (lf 3227907)) (node (node (lf 120409073901723) (lf 954873082634895388) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 909817295487451172) (lf 12819325103) (lf 12819325103)) (node (lf 106390194915959185433296928) (lf 9224119716864478986262) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506473))) (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 9371756733043346669614) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 639585918575034376) (lf 1679437) (lf 1679437)) (node (lf 1153054011597390000) (lf 1062939679261245476) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 918828892453732493) (lf 5829855753602429288464) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702673) (lf 9298140911126400680014) (lf 11879702673) (lf 11879702673)) (node (lf 2768982) (lf 693631315811188748) (lf 2768982) (lf 2768982)) (node (lf 140204713140467) (lf 107759522070596) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 87421443301523) (lf 1144030863786229784) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622761) (lf 909805198712061966) (lf 12416622761) (lf 12416622761)) (node (lf 1126020867820175514) (lf 1062927584633176078) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3293449)) (node (node (lf 846764701413228684) (lf 7895963155152276619294) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564861) (lf 1157554857747251238) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1098960780235685910) (lf 1990885) (lf 1990885)) (lf 3473719))) (node (node (node (lf 9740205152083120300038) (lf 3416479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318121808009) (lf 963886880570130484) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629963) (lf 738665109035188232) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104664461525) (lf 909818389160411174) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81604190059559036492267526) (lf 7600878292670588829712) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3557187621) (lf 134151224172660) (lf 3557187621) (lf 3557187621)) (node (lf 5839052823) (lf 76970511974412) (lf 5839052823) (lf 5839052823)) (node (lf 114852675792889672658288700) (lf 1107996566926999622) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3825410071) (lf 9150296715071022415900) (lf 3825410071) (lf 3825410071)) (node (lf 16845873339) (lf 882794047717539862) (lf 16845873339) (lf 16845873339)) (node (lf 16980353229) (lf 1125977980356050958) (lf 16980353229) (lf 16980353229)) (lf 3277077)) (node (node (lf 105014032031895) (lf 9371765731446508404766) (lf 105014032031895) (lf 105014032031895)) (node (lf 1614019) (lf 135250735710258) (lf 1614019) (lf 1614019)) (node (lf 909351) (lf 9076536759274302636058) (lf 909351) (lf 909351)) (lf 3260741))) (node (node (node (lf 1006739467) (lf 981891931620196380) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 9372026953419035902006) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232104534031) (lf 74774173073416) (lf 52232104534031) (lf 52232104534031)) (node (lf 140204444672243) (lf 9002920926362240368678) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 82209907356971112272592904) (lf 7379400274593406222360) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 34638307680279) (lf 1107974028146950152) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901657) (lf 1098955282677874700) (lf 8120901657) (lf 8120901657)) (node (lf 140204578693311) (lf 1098989367538335818) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 32437673615371) (lf 8043591149838238384156) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107357) (lf 88521021210650) (lf 12685107357) (lf 12685107357)) (node (lf 14967070879) (lf 6125057705276382412822) (lf 14967070879) (lf 14967070879)) (lf 3375389)) (node (node (lf 1319071) (lf 8043708244528061857822) (lf 1319071) (lf 1319071)) (node (lf 5302198343) (lf 10805428294) (lf 5302198343) (lf 5302198343)) (node (lf 136355549610152) (lf 7453367395972985421850) (lf 136355549610152) (lf 136355549610152)) (lf 3539279)))) (node (node (node (node (lf 13020315780) (lf 3309933) (lf 13020315780) (lf 13020315780)) (node (lf 1368103) (lf 7527109346167288709164) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 1157562559697469558) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8523751535) (lf 9002758795676143108132) (lf 8523751535) (lf 8523751535))) (node (node (lf 86321394720901) (lf 981897981551394894) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780697969049742) (lf 8043708269816829296716) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965201) (lf 6051171644292049518604) (lf 7583965201) (lf 7583965201)) (node (lf 16712130745) (lf 137447141326898) (lf 16712130745) (lf 16712130745))) (node (node (lf 30238650343447) (lf 7896017195049270280216) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655861) (lf 1157562552583929868) (lf 3825655861) (lf 3825655861)) (node (lf 6107521051) (lf 7453223274187839537166) (lf 6107521051) (lf 6107521051)) (lf 3326211)) (node (node (lf 981886983952629915) (lf 8043708243428550230044) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 1157559255659610148) (lf 12819292319) (lf 12819292319)) (node (lf 2105567) (lf 1062931982679687190) (lf 2105567) (lf 2105567)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3408249) (lf 4765048839) (lf 4765048839)) (node (lf 10920724715757726105608) (lf 9371765743541136310324) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59928551710733) (lf 9076437670186895654920) (lf 59928551710733) (lf 59928551710733)) (node (lf 137455464251635) (lf 1125990074983956516) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 17043571204107) (lf 6862891436130552741904) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686381) (lf 1144052858045317244) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206597) (lf 738667312084975628) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144052860663513306) (lf 909834884250943556) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 118209782161559) (lf 6198817663272125448220) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622825) (lf 1062927586042937358) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 1125977980355887118) (lf 8389369947) (lf 8389369947)) (lf 3293453)) (node (node (lf 1302559) (lf 6715398556030482104350) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 1157559255793827878) (lf 2105535) (lf 2105535)) (node (lf 1941733) (lf 9076707893861119770646) (lf 1941733) (lf 1941733)) (lf 3522875))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342749833) (lf 8043744285419708792884) (lf 11342749833) (lf 11342749833)) (node (lf 130305886822541) (lf 9002749773083725561864) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040563618382004) (lf 1125991174495420454) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 113811198713999) (lf 9297996761853464100880) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593337380) (lf 725157614459142152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 882782500161093644) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067245757) (lf 1108015258624950342) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119307280507017) (lf 7379454319987958022172) (lf 119307280507017) (lf 119307280507017)) (node (lf 1126004373065261210) (lf 1062938032812687382) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087639) (lf 1062927584767868942) (lf 6376087639) (lf 6376087639)) (lf 3211543)) (node (node (lf 105014031999119) (lf 954865386187603998) (lf 105014031999119) (lf 105014031999119)) (node (lf 178125984563269) (lf 909834887673495620) (lf 178125984563269) (lf 178125984563269)) (node (lf 16175112393) (lf 747682205236772890) (lf 16175112393) (lf 16175112393)) (lf 3211591))) (node (node (node (lf 5033287691) (lf 116561320149032) (lf 5033287691) (lf 5033287691)) (node (lf 12684992677) (lf 8043699252721969889338) (lf 12684992677) (lf 12684992677)) (node (lf 100949364644900102929465358) (lf 882780301137838088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204444672183) (lf 9076861025044543668262) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 79724190736521) (lf 6420178589958019465240) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 1157507577001721868) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384921) (lf 7231799294908138962958) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708849987774) (lf 1099008059236008044) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10404224882845128286218) (lf 8043600157037493141532) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16980091061) (lf 1062938033081122842) (lf 16980091061) (lf 16980091061)) (node (lf 17114587343) (lf 7453223278585886048278) (lf 17114587343) (lf 17114587343)) (lf 3408159)) (node (node (lf 1351717) (lf 9150566932148176764958) (lf 1351717) (lf 1351717)) (node (lf 5839118407) (lf 135250735710278) (lf 5839118407) (lf 5839118407)) (node (lf 62129722466349) (lf 1062934181703106586) (lf 62129722466349) (lf 62129722466349)) (lf 3277139)))) (node (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 3691307015) (lf 9371864818334892130348) (lf 3691307015) (lf 3691307015)) (node (lf 1486237360290627659) (lf 630578719320277000) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8523735087) (lf 90164651507748) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552868493) (lf 136353670520952) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288702993) (lf 9372026965513663807564) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 639588120282644492) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 1126010965704917042) (lf 2056315) (lf 2056315))) (node (node (lf 47832447000599) (lf 8043618169236979400728) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120639541) (lf 747686058359308302) (lf 8120639541) (lf 8120639541)) (node (lf 121510733373595) (lf 9224110705267177717774) (lf 121510733373595) (lf 121510733373595)) (lf 3482023)) (node (node (lf 1946378253) (lf 9150566931048665137180) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 882796797234806822) (lf 17114325151) (lf 17114325151)) (node (lf 2105565) (lf 1125982378402398230) (lf 2105565) (lf 2105565)) (lf 3162419))) (node (node (node (lf 40133852209159) (lf 3506553) (lf 40133852209159) (lf 40133852209159)) (node (lf 101716168335525) (lf 954873084245508148) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344237589254090412032012) (lf 7231799291609604079624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 204517216788532) (lf 9076707901557701165092) (lf 204517216788532) (lf 204517216788532))) (node (node (lf 25840603766799) (lf 6715326490739862650896) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 9372026973210245202010) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154915848388) (lf 7231871351402665394188) (lf 134154915848388) (lf 134154915848388)) (node (lf 1144052310303523002) (lf 1098986069003452484) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 118209782210711) (lf 6862900449926877265948) (lf 118209782210711) (lf 118209782210711)) (node (lf 33539064487963) (lf 1098966829294845966) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369885) (lf 9002893891570336563214) (lf 8389369885) (lf 8389369885)) (lf 3375377)) (node (node (lf 34636696870927) (lf 7379508364282998194206) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 10805100594) (lf 2105533) (lf 2105533)) (node (lf 16443613413) (lf 6125057707475405668378) (lf 16443613413) (lf 16443613413)) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550791341) (lf 9372080995515052818484) (lf 12550791341) (lf 12550791341)) (node (lf 8707854109071898132620) (lf 747672309632122888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 909818389160575014) (lf 2023543) (lf 2023543))) (node (node (lf 113261375783055) (lf 8043699229632225706000) (lf 113261375783055) (lf 113261375783055)) (node (lf 1098981675520925860) (lf 88519813251080) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135254427492502) (lf 1098955282677547020) (lf 135254427492502) (lf 135254427492502)) (node (lf 9445872513899808129212) (lf 137447141654598) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7969822190145161576584) (lf 8043555121041219354652) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 1098966829831716886) (lf 8389107771) (lf 8389107771)) (node (lf 8523604055) (lf 1107963581578461198) (lf 8523604055) (lf 8523604055)) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 9150422816960100646942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 1098986072023400516) (lf 112713432342661) (lf 112713432342661)) (node (lf 16712081609) (lf 882790193923768346) (lf 16712081609) (lf 16712081609)) (lf 3490121))) (node (node (node (lf 24740152582155) (lf 878304193998700596) (lf 24740152582155) (lf 24740152582155)) (node (lf 15906349229) (lf 9298086856935755857978) (lf 15906349229) (lf 15906349229)) (node (lf 999913480378728590) (lf 74774173237256) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140204310192311) (lf 9076897053841562697766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850316) (lf 7526983234382605828120) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 747686058225090572) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 9002686725987477143566) (lf 16711885001) (lf 16711885001)) (lf 1056889)) (node (node (lf 87421711769747) (lf 7600896313666168111132) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341807) (lf 1157560354500165658) (lf 4228341807) (lf 4228341807)) (node (lf 778329) (lf 9224110709665224228886) (lf 778329) (lf 778329)) (lf 3178789)) (node (node (lf 160531650773029) (lf 9372080983420424912926) (lf 160531650773029) (lf 160531650773029)) (node (lf 1646665) (lf 141304022384710) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 1125984577425817626) (lf 139104396091621) (lf 139104396091621)) (lf 3391835)))) (node (node (node (node (lf 1543577607) (lf 3506545) (lf 1543577607) (lf 1543577607)) (node (lf 11678318759) (lf 9372080991117006307372) (lf 11678318759) (lf 11678318759)) (node (lf 120410416455883) (lf 5682236760618164142088) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279995991998988336) (lf 7453367401470543560740) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 112711552966797) (lf 1135026965952036954) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 8855401038958056620110) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 675616914617319436) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 135247849963570) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10256632915856673923078) (lf 9371864807339775852568) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12416639157) (lf 88520216068110) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967399051466) (lf 747675610851360782) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3383707)) (node (node (lf 51129237069837) (lf 9372080982320913285148) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 91268122722342) (lf 499769) (lf 499769)) (node (lf 1777825) (lf 9002893895968383074326) (lf 1777825) (lf 1777825)) (lf 3326259))) (node (node (node (lf 40134926016521) (lf 3244411) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879653543) (lf 954876382780440628) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 693629114103578632) (lf 114912724082829) (lf 114912724082829)) (node (lf 134706483601589) (lf 1107975676206366756) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 43433863536651) (lf 7895918111459421437968) (lf 43433863536651) (lf 43433863536651)) (node (lf 168229171806259) (lf 9372081032898448162936) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973401671) (lf 747674511339733004) (lf 5973401671) (lf 5973401671)) (node (lf 68727329366109) (lf 9224480030123436720196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963870386419859607) (lf 954849992890368028) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624193450011) (lf 1157515274254319638) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853149) (lf 1062927584633339918) (lf 14832853149) (lf 14832853149)) (lf 3490065)) (node (node (lf 86441664369572614550798358) (lf 6863008537417445982238) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 10805428274) (lf 1450145) (lf 1450145)) (node (lf 16443547813) (lf 7453223280784909303834) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 900803498022609028) (lf 116561320017944) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1523886) (lf 7896134305132256542774) (lf 1523886) (lf 1523886)) (node (lf 44535523139655) (lf 9076545756577952743432) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 1107976775717666854) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 9372080975723843518480) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675520925860) (lf 1062938031873163272) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901719) (lf 9002920912068589207564) (lf 8120901719) (lf 8120901719)) (node (lf 69826975227999) (lf 1062960570116702282) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 32437673631771) (lf 6862999529118679597084) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 1125988427595989014) (lf 8389107757) (lf 8389107757)) (node (lf 105785658223678075989245982) (lf 9224480000436622770190) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244315)) (node (node (lf 270367) (lf 954875281792401438) (lf 270367) (lf 270367)) (node (lf 8412634141899923931268) (lf 111059332055110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355549839560) (lf 1098962979258777626) (lf 136355549839560) (lf 136355549839560)) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 1135014320561684532) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 9150566947541339553850) (lf 1433647) (lf 1433647)) (node (lf 122059683872910) (lf 909801898902110216) (lf 122059683872910) (lf 122059683872910)) (node (lf 1144050661371592886) (lf 1062957271447273522) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10335994003) (lf 8043492068447412797464) (lf 10335994003) (lf 10335994003)) (node (lf 135802505322647) (lf 1157532865769537548) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7231817309306648477710) (lf 1794139) (lf 1794139)) (lf 2105593)) (node (node (lf 120407060603027) (lf 8855274910680699322396) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 90170758414372) (lf 8523341879) (lf 8523341879)) (node (lf 1056861) (lf 7453232285785140805654) (lf 1056861) (lf 1056861)) (lf 3326245)) (node (node (lf 125905692598437) (lf 8043618178033072422952) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460473106039095304) (lf 1126010968322555978) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104127590605) (lf 1107970178648227866) (lf 139104127590605) (lf 139104127590605)) (lf 3408225))))) (node (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 1026915284316102788) (lf 9372080988917983051816) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13490495625) (lf 141303753916526) (lf 13490495625) (lf 13490495625)) (node (lf 1080994217999302828) (lf 7453232293481722200100) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9887797112474236461066) (lf 116561924350028) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11745419407) (lf 9371864833728054919240) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 9224470989938833129480) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710125068344) (lf 7382548530) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 18522472476) (lf 6715425574329711493144) (lf 18522472476) (lf 18522472476)) (node (lf 1107986675685179542) (lf 1098966829160628236) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8255168603) (lf 9224065669270903930894) (lf 8255168603) (lf 8255168603)) (lf 3260675)) (node (node (lf 120409073868947) (lf 8043681221830785957916) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 1062939682818326564) (lf 12819325087) (lf 12819325087)) (node (lf 1827037) (lf 882787994900512790) (lf 1827037) (lf 1827037)) (lf 3522857))) (node (node (node (lf 4764852231) (lf 3342709) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 7600878309163263246382) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921925) (lf 7453124191697502322696) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577896691) (lf 90167336026148) (lf 16577896691) (lf 16577896691))) (node (node (lf 918828892453707908) (lf 6715299469142098378768) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16174686383) (lf 9371927887421373104206) (lf 16174686383) (lf 16174686383)) (node (lf 2768986) (lf 6125057699778824273932) (lf 2768986) (lf 2768986)) (node (lf 139105067229371) (lf 1098986069003124804) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 100615582834835) (lf 8043744270026546003992) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 1157536164438687758) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331803290) (lf 78072707956750) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178765)) (node (node (lf 990895282853224602) (lf 8043537107742221467678) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564857) (lf 91270270533670) (lf 1564857) (lf 1564857)) (node (lf 1876163) (lf 1107967979624644630) (lf 1876163) (lf 1876163)) (lf 3506487))) (node (node (node (lf 9740205152083657170950) (lf 3441021) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879653541) (lf 981901279079645236) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 738665110377365512) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664330421) (lf 1062940778772709414) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 81605370651179753903570950) (lf 7896026197850478526480) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64324987412517) (lf 137449759055994) (lf 64324987412517) (lf 64324987412517)) (node (lf 7986667543) (lf 76973196328972) (lf 7986667543) (lf 7986667543)) (node (lf 114852675792889672121417788) (lf 1126010965704917062) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5972893719) (lf 9297870667660967264284) (lf 5972893719) (lf 5972893719)) (node (lf 12819325083) (lf 88520752939030) (lf 12819325083) (lf 12819325083)) (node (lf 14832738461) (lf 909805197436993550) (lf 14832738461) (lf 14832738461)) (lf 3293461)) (node (node (lf 122606218076311) (lf 7379535385880762466334) (lf 122606218076311) (lf 122606218076311)) (node (lf 1663171) (lf 141303753916466) (lf 1663171) (lf 1663171)) (node (lf 974919) (lf 9224110711864247484442) (lf 974919) (lf 974919)) (lf 3293509))) (node (node (node (lf 1812045835) (lf 878304192522305566) (lf 1812045835) (lf 1812045835)) (node (lf 11879686309) (lf 9372062982216054931510) (lf 11879686309) (lf 11879686309)) (node (lf 61028197556239) (lf 1098953083654127624) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905775538391) (lf 9076707902657212792870) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 82209907429036952849072140) (lf 7895909108658213191704) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 1125988426656464904) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 1107962482066833420) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 1107996566927294538) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50029859659787) (lf 6863008536317934354460) (lf 50029859659787) (lf 50029859659787)) (node (lf 16980091067) (lf 882794047985975322) (lf 16980091067) (lf 16980091067)) (node (lf 14967038159) (lf 738672805616582678) (lf 14967038159) (lf 14967038159)) (lf 3391773)) (node (node (lf 1319069) (lf 981901277603250206) (lf 1319069) (lf 1319069)) (node (lf 5839069255) (lf 17247879238) (lf 5839069255) (lf 5839069255)) (node (lf 1941613) (lf 882790196742488090) (lf 1941613) (lf 1941613)) (lf 3162451)))) (node (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (node (lf 3691323431) (lf 8043618180232095678508) (lf 3691323431) (lf 3691323431)) (node (lf 1663051) (lf 5534653800828964536328) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 9076545771971115532324) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 95117487743109) (lf 1135020368882270286) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 9371909871923351961676) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 639588116256112652) (lf 14027448525) (lf 14027448525)) (node (lf 16712114393) (lf 1062960569982206002) (lf 16712114393) (lf 16712114393))) (node (node (lf 47830836387863) (lf 7896026202248525037592) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 725162012908371982) (lf 3825655833) (lf 3825655833)) (node (lf 8255135771) (lf 8707601871202370748430) (lf 8255135771) (lf 8255135771)) (lf 3350935)) (node (node (lf 981886983818403986) (lf 981901277469032476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 17114325175) (lf 1157560355171254308) (lf 17114325175) (lf 17114325175)) (node (lf 1826977) (lf 82470754467862) (lf 1826977) (lf 1826977)) (lf 3506477))) (node (node (node (lf 79187223900077411688054791) (lf 3424633) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10920724719606218145800) (lf 7600896326860307644468) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928820162629) (lf 9224011622776840503304) (lf 59928820162629) (lf 59928820162629)) (node (lf 2007157) (lf 8707773020082839044132) (lf 2007157) (lf 2007157))) (node (node (lf 25839664226315) (lf 7379400270195359711248) (lf 25839664226315) (lf 25839664226315)) (node (lf 16174686377) (lf 9372026971011221946454) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716100) (lf 9002749775282748817420) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1144052860663513274) (lf 9224281871739832057924) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 100615985488019) (lf 6346391615862070296604) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622809) (lf 1157554856136638478) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 882783596988366862) (lf 6241869853) (lf 6241869853)) (lf 3326221)) (node (node (lf 17044242358287) (lf 7895990176750040891422) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 1107976778603741222) (lf 1548473) (lf 1548473)) (node (lf 2007269) (lf 1098960780236013590) (lf 2007269) (lf 2007269)) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 3359103) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879653513) (lf 9298122882434240004148) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898132676) (lf 9076536749378697986056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150688575524852891828) (lf 882796791127900198) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 113811198828687) (lf 9371783738148436525072) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025317) (lf 725164211529007112) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254830153943) (lf 909804095509413900) (lf 135254830153943) (lf 135254830153943)) (node (lf 9445872513900345131228) (lf 1126029657402867782) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119309428007049) (lf 8043537106642709839900) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124085) (lf 1157554856673509398) (lf 4094124085) (lf 4094124085)) (node (lf 8523604059) (lf 9076861011850404134926) (lf 8523604059) (lf 8523604059)) (lf 3277079)) (node (node (lf 122606218043535) (lf 7896044219945569435678) (lf 122606218043535) (lf 122606218043535)) (node (lf 21743861829) (lf 1062957275004371012) (lf 21743861829) (lf 21743861829)) (node (lf 16711983305) (lf 7453232287984164061210) (lf 16711983305) (lf 16711983305)) (lf 3342663))) (node (node (node (lf 5033385995) (lf 878300895061114926) (lf 5033385995) (lf 5033385995)) (node (lf 11611185293) (lf 9298077849736501100602) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 9224254817156718952456) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775308983) (lf 1098969576329035814) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 97316510998665) (lf 6641539518842936737816) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104703966975552176150) (lf 725164211797442572) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564368585) (lf 675618014128947214) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 9224471044914414518380) (lf 2105473) (lf 2105473))) (node (node (lf 10404368998033204142090) (lf 9371765730346996776988) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 88521021702170) (lf 12684992669) (lf 12684992669)) (node (lf 14966972575) (lf 8707601875600417259542) (lf 14966972575) (lf 14966972575)) (lf 3473695)) (node (node (lf 29140078370853) (lf 9298140884738121613342) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302181895) (lf 141303753916486) (lf 5302181895) (lf 5302181895)) (node (lf 68726792233005) (lf 84669777887258) (lf 68726792233005) (lf 68726792233005)) (lf 3293523)))) (node (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012546469894) (lf 8043708252224643252268) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486230763086635018) (lf 8707493781512778776584) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826438094895) (lf 1062939679261081636) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95118293049477) (lf 138552693776508) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703085) (lf 9372062994310682837068) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 9002650696090946486284) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 129749754937394) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30238650327047) (lf 954873082366459928) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825541145) (lf 88520215904270) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356811) (lf 7231871352502177021966) (lf 138003676356811) (lf 138003676356811)) (lf 3514795)) (node (node (lf 4093878299) (lf 9298140883638609985564) (lf 4093878299) (lf 4093878299)) (node (lf 9371806279240076607646) (lf 1157532867514368038) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810593) (lf 882787995034877974) (lf 1810593) (lf 1810593)) (lf 3195187))) (node (node (node (lf 40134925950983) (lf 3539321) (lf 40134925950983) (lf 40134925950983)) (node (lf 92919941079177) (lf 7600977391653600460852) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 675614715594063880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 204517485223988) (lf 1062939679395774500) (lf 204517485223988) (lf 204517485223988))) (node (node (lf 43432789811215) (lf 6862900443329807499280) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378133375436881971) (lf 9372081016405773746266) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134155184283844) (lf 747674508655378444) (lf 134155184283844) (lf 134155184283844)) (node (lf 2072701) (lf 1107993268392411204) (lf 2072701) (lf 2072701))) (node (node (lf 819742003801809042) (lf 7379409283991684235292) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 67624059232283) (lf 1107974028549603342) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853205) (lf 9076680867865308987406) (lf 14832853205) (lf 14832853205)) (lf 3408145)) (node (node (lf 52228882915343) (lf 954862087652671518) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 17247551538) (lf 1515697) (lf 1515697)) (node (lf 15906676933) (lf 738675004639838234) (lf 15906676933) (lf 15906676933)) (lf 3473729))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483674284) (lf 8043618185729653817398) (lf 12483674284) (lf 12483674284)) (node (lf 8707854107422429315212) (lf 7453232278088559411208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 1062940778772873254) (lf 8523817079) (lf 8523817079))) (node (node (lf 927837191354318991) (lf 9371864802941729341456) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134153036562613) (lf 882794046778015752) (lf 134153036562613) (lf 134153036562613)) (node (lf 135254830145686) (lf 1107962482066505740) (lf 135254830145686) (lf 135254830145686)) (node (lf 9445872510601273245884) (lf 1108019656671526982) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 972878685320454280) (lf 9297933718055750565916) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074909) (lf 1157559254720086038) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1125977980356378638) (lf 6376054815) (lf 6376054815)) (lf 3473689)) (node (node (lf 8191210140627843104910) (lf 9297996769550045495326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 1126007669787672644) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712081577) (lf 84667093368858) (lf 16712081577) (lf 16712081577)) (lf 3162443))) (node (node (node (lf 24740957888523) (lf 927848737702264884) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906218125) (lf 9371873833230728282170) (lf 15906218125) (lf 15906218125)) (node (lf 114363102478478) (lf 1098953083654291464) (lf 114363102478478) (lf 114363102478478)) (node (lf 1144050661371822294) (lf 9224480013630762303526) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 7674638256168252850312) (lf 7600770210677578252312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802102669463) (lf 1157516373094875148) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564270233) (lf 9076473702282449567758) (lf 14564270233) (lf 14564270233)) (lf 1056881)) (node (node (lf 102815008792731) (lf 954865386053386268) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 1125988427864424474) (lf 4228341791) (lf 4228341791)) (node (lf 778273) (lf 747680004871340054) (lf 778273) (lf 778273)) (lf 3227941)) (node (node (lf 160532187643941) (lf 7379508369780556333096) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535120453701) (lf 141300801060938) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091597) (lf 909811794506760218) (lf 139104396091597) (lf 139104396091597)) (lf 3211615)))) (node (node (node (node (lf 2617319431) (lf 3539313) (lf 2617319431) (lf 2617319431)) (node (lf 12215189671) (lf 7379508373079091216430) (lf 12215189671) (lf 12215189671)) (node (lf 113263389532354) (lf 6051171642093026263048) (lf 113263389532354) (lf 113263389532354)) (node (lf 13577380161132323012656) (lf 882795694300626980) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 774704907479523460) (lf 1144034165206794330) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 91882494582086001678942224) (lf 9298122896727891165262) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027399313) (lf 9002686724887965515788) (lf 14027399313) (lf 14027399313)) (node (lf 13946306041455445753914) (lf 137447141654578) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 10256777031044749778950) (lf 7896134288639582126104) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416639145) (lf 141296774201358) (lf 12416639145) (lf 12416639145)) (node (lf 999920078253801626) (lf 882783596854001678) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408135)) (node (node (lf 85837127663781805736280076) (lf 6715371534432717832222) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 141298384814118) (lf 499761) (lf 499761)) (node (lf 2105553) (lf 909809593067552790) (lf 2105553) (lf 2105553)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3309947) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 8043708256622689763380) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793849541) (lf 693629116787933192) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028053) (lf 1125990074984284196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 43432789794823) (lf 8043492064049366286352) (lf 43432789794823) (lf 43432789794823)) (node (lf 1482805) (lf 141296371245064) (lf 1482805) (lf 1482805)) (node (lf 5973401623) (lf 9002758782482003574796) (lf 5973401623) (lf 5973401623)) (node (lf 68727329366077) (lf 1062960569982206022) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 963870386419851410) (lf 7895918118056491204636) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 67623924949019) (lf 747686058896179222) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832804045) (lf 78072708120590) (lf 14832804045) (lf 14832804045)) (lf 3522833)) (node (node (lf 86441664369572614550798350) (lf 7600878300367170224158) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105521) (lf 17247879218) (lf 2105521) (lf 2105521)) (node (lf 15369543845) (lf 8707601877799440515098) (lf 15369543845) (lf 15369543845)) (lf 3178821))) (node (node (node (lf 900812294115631236) (lf 878288799225069596) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1417261) (lf 1144030865799495734) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 9224119709167897591816) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528440148023) (lf 1125991174495584294) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 26939175854093) (lf 5829873772398985314328) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 1157554855733985288) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1062926485256241164) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634616894) (lf 9003074068540780544074) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50029859676187) (lf 7379508363183486566428) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 1157562553255018518) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 693636809342795798) (lf 14967070935) (lf 14967070935)) (lf 3277083)) (node (node (lf 270365) (lf 8043699237328807100446) (lf 270365) (lf 270365)) (node (lf 8412670170696942895236) (lf 141300800766022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355549839528) (lf 1107970178647736346) (lf 136355549839528) (lf 136355549839528)) (lf 3391821))) (node (node (node (lf 42333143965709) (lf 1144021519816441908) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594819598) (lf 9298140900131284402234) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465225) (lf 9002920909869565952008) (lf 5436465225) (lf 5436465225)) (node (lf 1144050111280234678) (lf 107759522054194) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3557007385) (lf 6715371531134182948888) (lf 3557007385) (lf 3557007385)) (node (lf 135801968320663) (lf 88520081850380) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869899) (lf 693632412638461966) (lf 6241869899) (lf 6241869899)) (lf 2105585)) (node (node (lf 120409073885339) (lf 9150422815860589019164) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 882795697723179044) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 747680008897871894) (lf 1056857) (lf 1056857)) (lf 3309863)) (node (node (lf 99517145063557) (lf 954873083440201768) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101460473106039078920) (lf 1157559260491448428) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104127590573) (lf 1125984577426145306) (lf 139104127590573) (lf 139104127590573)) (lf 3440993))))) (node (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 1026919682362613892) (lf 954862088592195628) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399305) (lf 141304022384750) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399170220) (lf 8707610890496253411364) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 9887797121270329483274) (lf 981896882039767116) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819226767) (lf 9372026963314640552008) (lf 12819226767) (lf 12819226767)) (node (lf 7583965257) (lf 9224479997138087886856) (lf 7583965257) (lf 7583965257)) (node (lf 16712130805) (lf 134148203790386) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237015) (lf 7379508360984463310872) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1107974028415385612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087579) (lf 7231862345302922264590) (lf 6376087579) (lf 6376087579)) (lf 3293443)) (node (node (lf 837756402579759250) (lf 8043699236229295472668) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325179) (lf 141298250924068) (lf 17114325179) (lf 17114325179)) (node (lf 1827033) (lf 82468070113302) (lf 1827033) (lf 1827033)) (lf 3375405))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 7896134300734210031662) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 639585921259388936) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 1098968476817080356) (lf 16846332147) (lf 16846332147))) (node (node (lf 7527046286980976582788) (lf 7895891089861657165840) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686313) (lf 1135024768069632086) (lf 11879686313) (lf 11879686313)) (node (lf 22683533398) (lf 738667309400621068) (lf 22683533398) (lf 22683533398)) (node (lf 139105067032763) (lf 1107993268392083524) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 118207768879251) (lf 9372026936926361485336) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622837) (lf 1062927584633036814) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1098956382189010958) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 8117414157133615939724) (lf 6862963501421172195358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564849) (lf 141298385141798) (lf 1564849) (lf 1564849)) (node (lf 1990851) (lf 1125982378402562070) (lf 1990851) (lf 1990851)) (lf 3522871))) (node (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 1080980470881976372) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871693) (lf 7453223270889304653832) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298276040563618513108) (lf 91266847490086) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 81605370723237347941498886) (lf 9371765723749927010320) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7852171315) (lf 725156514947497992) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038939215052822) (lf 1098955282677383180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792886373586534460) (lf 129749754937414) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210760) (lf 9371657643955939688476) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 141297311072278) (lf 16845889723) (lf 16845889723)) (node (lf 9298154428528259072156) (lf 9002920913168100835342) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326229)) (node (node (lf 105014032031887) (lf 7527109338470707314718) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 137449758998578) (lf 1613893) (lf 1613893)) (node (lf 974887) (lf 747682203894595610) (lf 974887) (lf 974887)) (lf 3342661))) (node (node (node (lf 5033271307) (lf 918841536971112478) (lf 5033271307) (lf 5033271307)) (node (lf 11879686285) (lf 9372080996614564446262) (lf 11879686285) (lf 11879686285)) (node (lf 61028197523471) (lf 882780298453483528) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905775538359) (lf 1062940778907402278) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 82209907429036952849072136) (lf 8043483061248158040088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424633258023) (lf 725157614727577612) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384969) (lf 1125976880844750860) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 1126010965705211978) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 50031738740763) (lf 7379517370382741323804) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 88521021374490) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 7231862349700968775702) (lf 17114587351) (lf 17114587351)) (lf 3490077)) (node (node (lf 1319065) (lf 8043744273325080887326) (lf 1319065) (lf 1319065)) (node (lf 47833655336967) (lf 134151224066118) (lf 47833655336967) (lf 47833655336967)) (node (lf 68727060930637) (lf 9224254827052323602458) (lf 68727060930637) (lf 68727060930637)) (lf 3195219)))) (node (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 2751782919) (lf 8043699245025388494892) (lf 2751782919) (lf 2751782919)) (node (lf 43435877294091) (lf 6124949611188743929864) (lf 43435877294091) (lf 43435877294091)) (node (lf 69826572574767) (lf 9224119724561060380708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293082253) (lf 1144027568137027662) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 9298140910026889052236) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 639588117598289932) (lf 14027448521) (lf 14027448521)) (node (lf 16712114361) (lf 111058056986674) (lf 16712114361) (lf 16712114361))) (node (node (lf 30238247673863) (lf 9371765728147973521432) (lf 30238247673863) (lf 30238247673863)) (node (lf 8120639543) (lf 725164211931660302) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 738668411596603406) (lf 67626072629275) (lf 67626072629275)) (lf 3416479)) (node (node (lf 981886983952621714) (lf 8043744272225569259548) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819226783) (lf 91270270042150) (lf 12819226783) (lf 12819226783)) (node (lf 1810649) (lf 1098960780235522070) (lf 1810649) (lf 1810649)) (lf 3457327))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218129416) (lf 954865387663999028) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 51132458639373) (lf 5682272789415183171592) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 909817292064899108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43431850270731) (lf 8043483056850111528976) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686353) (lf 9372081014206750490710) (lf 16174686353) (lf 16174686353)) (node (lf 120960776315076) (lf 9224110704167666089996) (lf 120960776315076) (lf 120960776315076)) (node (lf 1144052860663316666) (lf 1062957271581818948) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 118208171532435) (lf 6641539521041959993372) (lf 118208171532435) (lf 118208171532435)) (node (lf 9150418326558640242840) (lf 88520216395790) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369933) (lf 8707745986390446866446) (lf 8389369933) (lf 8389369933)) (lf 3211535)) (node (node (lf 34636696870935) (lf 6715425577628246376478) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 1157560355305472038) (lf 1548465) (lf 1548465)) (node (lf 1876165) (lf 1107967979624972310) (lf 1876165) (lf 1876165)) (lf 3375425))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416524425) (lf 9298239976024551850036) (lf 12416524425) (lf 12416524425)) (node (lf 8117504253868195217548) (lf 9224110701968642834440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298262528114529304756) (lf 882796793812254758) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 95668115996815) (lf 954873081829589008) (lf 95668115996815) (lf 95668115996815)) (node (lf 134702859460773) (lf 738678858701897736) (lf 134702859460773) (lf 134702859460773)) (node (lf 122060287959190) (lf 1062926485121712140) (lf 122060287959190) (lf 122060287959190)) (node (lf 9445872513900345131196) (lf 134148204118086) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828750302635278472) (lf 6862963500321660567580) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124077) (lf 88520753266710) (lf 4094124077) (lf 4094124077)) (node (lf 6376087583) (lf 9224434964440348983310) (lf 6376087583) (lf 6376087583)) (lf 3326231)) (node (node (lf 7010483411371519295630) (lf 8043618172535514284062) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 21743894597) (lf 1157554859760517188) (lf 21743894597) (lf 21743894597)) (node (lf 16711983273) (lf 747682207921127450) (lf 16711983273) (lf 16711983273)) (lf 3375433))) (node (node (node (lf 1155085) (lf 981891932828155950) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 9371864826031473524794) (lf 15906218149) (lf 15906218149)) (node (lf 122609439694991) (lf 909801896486158344) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204310421687) (lf 1107976775717994534) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 114908697043081) (lf 6862900447727854010392) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407757334) (lf 738678858970333196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 8707538820807587446798) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 1108019656671527022) (lf 1056895) (lf 1056895))) (node (node (lf 10404369013426366930954) (lf 7379535384781250838556) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091053) (lf 1098966830100152346) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 738672809643114518) (lf 17114587295) (lf 17114587295)) (lf 3490079)) (node (node (lf 1315079681447624741) (lf 9371927861033094037534) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 5839052807) (lf 137449758998598) (lf 5839052807) (lf 5839052807)) (node (lf 13429788193594314162220) (lf 1098962979258941466) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3342675)))) (node (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 9298140892434703007788) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360156401674) (lf 630578722004631560) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1974385) (lf 90167335862308) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 981902379597906006) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288670225) (lf 9372081008709192351820) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 9076437672385918910476) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 1099008059235991602) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 47830836371463) (lf 954875281389748248) (lf 47830836371463) (lf 47830836371463)) (node (lf 8120639529) (lf 882794047180668942) (lf 8120639529) (lf 8120639529)) (node (lf 122610245001371) (lf 747675608167006222) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 6241361947) (lf 9371927859933582409756) (lf 6241361947) (lf 6241361947)) (node (lf 516153) (lf 91264163037217) (lf 516153) (lf 516153)) (node (lf 1777873) (lf 7453367393773962166294) (lf 1777873) (lf 1777873)) (lf 3277107))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766245) (lf 954875283268796468) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114897932) (lf 9224047651573859532808) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664576213) (lf 9003074047650059616292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 25840603750411) (lf 7379409277394614468624) (lf 25840603750411) (lf 25840603750411)) (node (lf 168228903354419) (lf 9372063014101892137072) (lf 168228903354419) (lf 168228903354419)) (node (lf 1098999269854716100) (lf 7453232280287582666764) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727732084845) (lf 1126007667170328644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 963857191877664914) (lf 7526983236581629083676) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 34638576115739) (lf 1125988427059118094) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853197) (lf 9224254820455253835790) (lf 14832853197) (lf 14832853197)) (lf 3440913)) (node (node (lf 52231030431771) (lf 7896017198347805163550) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 111061479538738) (lf 1515681) (lf 1515681)) (node (lf 15906676901) (lf 7231862351899992031258) (lf 15906676901) (lf 15906676901)) (lf 3506497))) (node (node (node (lf 110512261243017) (lf 981891930814890000) (lf 110512261243017) (lf 110512261243017)) (node (lf 1425580) (lf 9371846809433940754486) (lf 1425580) (lf 1425580)) (node (lf 8707854109071898083468) (lf 8707610875103090622472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69827109511223) (lf 91266847653926) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 113261375897743) (lf 8043708236831480463376) (lf 113261375897743) (lf 113261375897743)) (node (lf 134152768102564) (lf 88519813414920) (lf 134152768102564) (lf 134152768102564)) (node (lf 1777753) (lf 1125976880844423180) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 1126034055449444422) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 7379481341585722294300) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 1107974029086474262) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 9076897040647423164430) (lf 6375989279) (lf 6375989279)) (lf 3490073)) (node (node (lf 8191210140627843072142) (lf 9371783745845017919518) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172896167502018) (lf 111055641034785) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16174882985) (lf 1062934181702942746) (lf 16174882985) (lf 16174882985)) (lf 3244363))) (node (node (node (lf 42333143932939) (lf 116561320247348) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739076749) (lf 981901279482298426) (lf 130303739076749) (lf 130303739076749)) (node (lf 999913480378728590) (lf 1107960283043250184) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1144050661371822262) (lf 107756837699634) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7674638256168252833928) (lf 954849992621932568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 88520081686540) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711884953) (lf 6051225688587089690638) (lf 16711884953) (lf 16711884953)) (lf 2105599)) (node (node (lf 120407194837147) (lf 7896044218846057807900) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 747687708901818404) (lf 8523341883) (lf 8523341883)) (node (lf 761945) (lf 7231871356900223533078) (lf 761945) (lf 761945)) (lf 3260709)) (node (node (lf 160532187676709) (lf 7896026211044618059816) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 1098989370558283850) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091565) (lf 1062934181837635610) (lf 139104396091565) (lf 139104396091565)) (lf 3318163)))) (node (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 12215238823) (lf 8043591159733843034158) (lf 12215238823) (lf 12215238823)) (node (lf 119860459299010) (lf 639585917232857096) (lf 119860459299010) (lf 119860459299010)) (node (lf 13577380161132188794928) (lf 9002893903664964468772) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 918820095555379332) (lf 1144046259834699888) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702701) (lf 9371909873022863589454) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 6051225687487578062860) (lf 16174948497) (lf 16174948497)) (node (lf 1702428837122097210) (lf 909834881834991684) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10256777044238889312262) (lf 981901277200597016) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639129) (lf 909805195020738574) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967399051418) (lf 78070023602190) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3178761)) (node (node (lf 103914386186381) (lf 6862945487022662680606) (lf 103914386186381) (lf 103914386186381)) (node (lf 466993) (lf 909818394999078950) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 1062931982679851030) (lf 1712289) (lf 1712289)) (lf 3359031))) (node (node (node (lf 9740061028098951421958) (lf 3375485) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12416524455) (lf 9298086853637220974644) (lf 12416524455) (lf 12416524455)) (node (lf 130305886871749) (lf 9076491713382424199176) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028021) (lf 9224471005331995918372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 43433863536647) (lf 6715398548333900709904) (lf 43433863536647) (lf 43433863536647)) (node (lf 3825639475) (lf 88520082333708) (lf 3825639475) (lf 3825639475)) (node (lf 6376054807) (lf 9076545758776975998988) (lf 6376054807) (lf 6376054807)) (node (lf 114852675792889672658419804) (lf 111058056986694) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1253401) (lf 8043492070646436053020) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 1157516373765963798) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16980353237) (lf 1098956382189174798) (lf 16980353237) (lf 16980353237)) (lf 3178773)) (node (node (lf 86441664369572614550765582) (lf 7896026205547059920926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 134151224066098) (lf 2105505) (lf 2105505)) (node (lf 974959) (lf 738675008666370074) (lf 974959) (lf 974959)) (lf 3195205))) (node (node (node (lf 900812294652502148) (lf 878304192388087836) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926403915789) (lf 8043744286519220420662) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 74771488718856) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826975031351) (lf 8707773021182350671910) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175854089) (lf 6346382606463792283672) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772796951) (lf 88519813742600) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901705) (lf 9003074034455920082956) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 9076861044835752968266) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50029725442059) (lf 7527082315773431414812) (lf 50029725442059) (lf 50029725442059)) (node (lf 12685107381) (lf 738678859909857306) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 693636810684973078) (lf 14967070927) (lf 14967070927)) (lf 3293467)) (node (node (lf 270361) (lf 9371864810638310735902) (lf 270361) (lf 270361)) (node (lf 8412670172895966150788) (lf 129753177489478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131956697792680) (lf 1125984577425653786) (lf 131956697792680) (lf 131956697792680)) (lf 3457357))) (node (node (node (lf 42334217707533) (lf 963877534855512118) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702695) (lf 9371927876426256826426) (lf 11879702695) (lf 11879702695)) (node (lf 5436465169) (lf 9224281838754483224584) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 1098986069003108402) (lf 2039929) (lf 2039929))) (node (node (lf 151736094523416) (lf 7379454317788934766616) (lf 151736094523416) (lf 151736094523416)) (node (lf 855785096552431766) (lf 909815644810723340) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6241869851) (lf 7453178238191565750286) (lf 6241869851) (lf 6241869851)) (lf 3162371)) (node (node (lf 102815008776339) (lf 9297996768450533867548) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 90170758578212) (lf 8523341855) (lf 8523341855)) (node (lf 729121) (lf 9002758787979561713686) (lf 729121) (lf 729121)) (lf 3424553)) (node (node (lf 99517413499013) (lf 8043699242826365239336) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399365) (lf 1157560360003092588) (lf 14027399365) (lf 14027399365)) (node (lf 139104127393965) (lf 9076897047244492931098) (lf 139104127393965) (lf 139104127393965)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p29274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d0e0aa891a814f1bdc7a18a3914ca1be454b86fd152616741df83bd03f207f41258a1301ee029c46a4fb78b621bf437d82370bb93d0e37d86f7152a0c4c37c8a9706ae0af42d886fd152616741df83bd07720eac7db86490c4a1774125823701ee0c0446a843703c20a6c245865b178a2ebc2e182e11e853ede37b86f9152e1bec54a862f0b621bf437d85dd046e2eac2e18c029f6308042ee4fab9f1229ba7d0c6fb0dee2a5437c8a9707720ecc316862f1f1b0b6c51c48178e26205a5ffc62d05b52ff65378699152129962d58f9283ff0ef41d9800b03fe298e0068278814f064412e85e900f6029c5804a618dfa1bec2ee80570bb5194637d86f70ced192e32885a30c952976006800a94b3003c0054a0994120ff2515c1eb05b528261e384b68f0b1c5c3c24437886e3efc2cc85930961231e1258204886f1bf437d8437118d27e637e86fb118f16b42ed44378dee10dc52e46018df61be41dc83b30b7219441ef801705a110de4b683c70dee1bf4531860114b2120c37c8a670bce14bc37d8a650dda0ee41d988c700de10dc3ee87df0e1e1c4c40988470c3e0e7414a82990d8e28244fc862d0c5e28ac4e1c1f905b5231e37b860114b23ec4017859d077e0ef407b8fa1118d25b62cc8593095d180637e86fb0b32164c3008fbf07a217742d684b6921f03e40054601921e18044b68bfd0ba2270c30086f70df61be42cc858b0c8e18945ff8be1099a130453049c38b32164c7db496d8dee16642c9862d14ba0f4425b490f9f6200bc30086f70dfa298c37c8a670b3a16642c985e91f7a28247d588c71f82115c037809b12da29744878fb91385243e7d8802f0dee1bec5328599077e0ee4271890e93871be437b8a6706ba14cc37e8a6309160a6c0f086fb14ca1bb41df8685105620b438787110eca1cdc3fe819d01ca160c0ab81b501523e344e14fc18dee0f4452e4fa18dee1bf453186f914ce179c3008b0100fa3e844b64fb18b32164c7df8fb1095d3ef637b86fb14ca16641df83b906323ef4487c155121d3efe37b8a5c9f7b0c5c18c89f900ae243a7ddc6851f7318b425b4fb18c021bdc37e8a630df2299c1e88a590bce101456e4a578536122c07446018b561bdc37d8a650dfa1be42cc85930c023ec426f8a5d14ae3ede1e884ae9f6b0a6c245861e9f670d5c3634fb18dfa1be430086030dee164c1df83b31f623ecc4b6809b03513ece2f286f70df6299437e8a630df2299c3768599077e0ee4299835d0d8e3ebc420839f062e0c6438789f9121e204c0aa861f00ae121c52b4fb18dee16642c9862d096229727d7c35d0a661a14363882b1f5b210c4204fab8b3a0efc1de809301ed3ea61e787c70e1a07da7d3c7791f4b1fdc3e2404f809e002a7cfc62f17173e7c5c54fa39e8a20aa7d0c593077e0ecc0d44f9f85862f027cec3b307561ef41a54f9b80d610527ccc4a70fd7000c3f5880f0e091c7e00180450dfe20dc38f4f97859207da7cac50909493e4e37e86f90c013e4637b856b0b413e3e15381f904a125567c78353069e25527c7c94f06b625fa7c6c3ab0b1607527c5c1e503493e260bc800a9f0f16c41024f838b063e0c3fe4f858b061b7442687f89f071c4441686829f03085c1454f7f8b62081a7bec6270b513dee27684b09ee70f0c247855f1eee3dcc2d0841b09da0f7a57dcaf915f60f027bcc58b0b1a0f027bbc5350a6e0f7a7bac7b107413dce24784729ee30f0c1ee4f6f85d224327b6c6250ced3dae38b88049e37085c17f474b9e361d2a7b4c71110593d9e2c1876510861fea400c8430f111c5638a88010b051e3629785ed04c610dc3c687e190061f827b2c78b1032211a426c84f10993d8e41c874a9ec3087c1284f5f894a3d760b88f5b8fd21d6e413875a95e316bc1ee4aef95e22bbc1e04f598c5216a27abc1f906ce0b4a7aac5ab0b51053e0f3814e839f078c0e748e983c6079c4744ef59dea1d2a7a9c5b50b51054e0f381529ea3105c7a7c7d70fd13d3641387309e970f1421047a9909e1ea27a4c6fd0bf2125c15586229e8f1a1c33c46df8dde1b7a7a2c8430ec93d0e37a861d1e830e8440b88190f693cfe42188129e7b1fa441dc82710753cee136809c9e7316ec2d447f1909e1fc279bc4a50fdb1fb431a870910451d36407874c9e6b16742c9800b00223c6600684569e1b3c3420c47038e06000a383c0030e121c1a3acc1ad02e203243ac872f90721cba77fc01100153bd641c87e68faf209c3eb47bd8df21bdc77f8ef50d551dee3de88370f251c36386877a9dff3bfc78c4f338dfa1be47914f31878a005422083de9e5f3c0c3f24ef780ca3bda77dc0031df607da39fc8370e7d05be032819302dd3cb63178f2b85723ca678e84a49e4f1fdc3f64f25901e1faa77fceff1deb18a477a4f23887e180277fc4fb0df61be437b86ad06623c8c16e8efe9e473bd437d86f70cea3c8625c8f1f894e0aec78ec7ed0fee1e6278dc8390f293c662e18bbc9e2f00540054f1583260412789c7930ee720dc3b94f11858a0ae2392c8370e491e5e40787969e1f105c786c0030fae3c2e41387029e133c141e547d98fee1f62783c427082d3c163ea8f03906e1ef2780c0eb01a53bfe33b8ef49dfb07d40018efb8ee620dc37f4ef980da097c2158ef7832602223e5c8390f953bd62e385c318093bce2e485c317c9) (q (ReplayFast.packedGroup 6 0xc1c32e8aad025e1342183c6f70dfa246c49385990b160c1c07c8b5909a22a32183c58b077e0eac18381d282e7164c1df83b302e60692183c10702ea082c37b86fb0dfa2adc48d89270632138c37c8ab90dda164c1df83b307560b2c0d2862d13321a04299835d105220ac38d870f0f3e210417786c306e21a4c1a58a8282eb1bf437b889f0df62adc5378175001603e418389f1025a04bc21b8aad0cf619745b98baf178a1ef47ce8c0b067a2a0a183c6f70dfa246c49382cb0c5a1bec55b831909c61bb4183870f10561a12183c6f90dee1bf455c83b302ea29bc44f800b01f2164c1df81a513320d74299891b124e0b2c31681df00de1bb42c5876510820674361815d0d26147c55942cb8dee1bf42cc859309622aa20bac6f70dfa246c49383b9076628e4165817505aa1bf437b85990b160ee41d5830705fe10dc0898aad0ca213420bac6fd0df61be437b8a5102ea16ec183864882eb1be437b86fd15721bec55b862f02e90b2e37b86fd0df22ae437d8ab7059629443178175123628e437b86fd124e0b2c37d86f90f120c1e37e86f70b32162c1dc83ab0c4a0c1c2688a00951b044c5564a8587720ecc16d4a6f8dee1bf437d85990b260ef41dc8013001a005412885dd0b5a12dc5544a6581fa266251ccb3f0b922d1a509c753105e1cda500caad022610da4efc50f1565246e444891b11ab041c37e86f70df22ae437d8ab70dda048c46a8127024a03e44f88999155a10dc33d84db0cba0c3c1bc8b73178a05740ad8f2d15061a047ce87a7906a0bbc38b87a69237246c37e86f7113e002a4c4c84f0f3d246e2cc83bf077200340aa48d58b260efc1d9888901f20692444c3bf077216640a847c59ece06723cec62f1f6505d65e08bab07720eac5aa82ff02e91ce62c18753105e1ff2389c7130e711e2e42787688f1316b4324478789463c7415b45eb87ce0f32176c6fd0df21bdc17685eb15711cf67d383cc8e2316ec10347098df61be437b8abb0cba2aba2f5c5eb1435192e2d98f9285db1bf437b82ec86731bf437d85e285db179c2f68a18814f1bf437d859d0b32102c2ed408b867216b437e86fb0bba022c37b88890016192c19c85ad0c5a029c37b86f907660ef404588890df62a5437685990b160efc1dc82d11472192414a86250c4e0f6c20284cd04a20554546820b1236136c34288290e361e7c3848437022619745c682c305d91c261dc83b307560c0c10b80f90696096a325c0a70dee1bec54a83b907660c4c1688a3886731bdc37c8a97014e1bec54a83b907660b4c7cf8a3885970ee41d982d083f710141ed41b9879e069e7d381f482ef1bf437d82410bb905d61728436811b0a1410d408b814e299437b86f9152e1bf454986fb0b260efc1de83b30116023413c8a130bd22c0456e81a9131201ec46a80470092178a046c08b014e299437d86f7152a1be454b86fd15261bb42cc83bf077201bc0068fa115ba2af40aa85e91236284c2718319011a1a1446a88350536122c07480958e2e1cf2045c0a70df61bdc54a86f9152e1bf454986ed0b320efc1dc83b3005e05d40aa891b09c60c6404a88d5011a022c50989890bd23ebc07e862d1f19025637d86f7152a0efc1dc802f0b3205d40aa891b0632138c00a806f02ee299437c8a970dfa2a4c14d848b0072069c5098095131206e407e8a3883730ecc05383b905a1069e37685e90372187c5e7881507961c443e2882d0e121a143bc862f03e905d601783b9077a029c37b81771402094453286f9152e1bf4549859d0b260efc1d9827901ee284c46a85e9160201ec06d8989165a069c142825502ea033a0bbc02f0dee16742cc83bf077a0ee40bb80f711aa00dc7a141778df61bdc54a8317044200bc05386f9152e1bf454986ed0b320efc1dc83b302aa246c2ee84e3006e16b446a82db011a022c51c8a13131218bc2f48fae814f029c00981771f0e07ec0bb86fb0dfa3ec20fdc177014e004c7bf4177814e01bc0f586f70df61be454b86fd15261bb40bb8a85090e06e450981fb0bb50a5637d86f90b32164c131c4af0c9506e614a85e906b6098c30f8f3f0f1105de053806f03d61bdc37c8a970dfa2a4c0dc802f00aa23540f0829b091603a439a870f0f1205dc51c81f9142617a41ad826282ef1bdc0dc80571236015446a86fb152a1be454b862f02ed06e637b86fb152a1be454b83b9076606e4316862f05aa28e20dcc0a700261bdc2cc83bf07720b2c46a81b9131202940fc8a3901fa3d0a0dcc59d077a0efc07a80a9014e01bc0f58a650dee1be454b86fd15261bb42cc859307720ecc0478a13052a17a41ad8ac115ba098c3c3878b0e361c4c3b4884702aa0694363891b0282055c2b88b4d037207044ef42cb814e004c06c82cb03f20282165c6f70b320efc1dc8a391e8605de37d86f7152a0c4c37c8a9706ae1bf4549829b03c2029c00981eb11121bb42c983bf07720ecc1d584e301fa26240d28fbd0e1e1e7442082cb02ee0e843d98711105a1a043298f89001629bc07c82b3060610da0bbc6f70df22a5c3768fab13be05d40bb8a6f15220ce429586c29f571bdc44483751f553ef637d86f7152a0c4c37c8a9706ae1bf4549829b03c2222437687b107423e240058a6f02e60dd44ef4fb98b3a0efc1de805501ed029e37b85b10df61bf42c983bf076606a44c480a70bb9) (ReplayFast.packedGroup 6 0x1bdc37d8abb1142014437e86ed077e164c1d980050022003414a81a9133607740248a890bc6121c26f804b008e24a446d831905361a14416882f0e6e20540748fb500f617940ff8a1a80931be437b83b30b260efc00681a913360774007802f0c5a1bec55d80510dda0ef402680491252236c18c84e30536122c342882d105e1cdc40a80e91f6a015e03d85e504f2286a029c0530dee1be42cc8593095e2aaa029c6f90dee1bec55d83bf077216640aa892909c60c6431686ed0d0a20cc401875703be054c083814713f220b441787fd1056210c3ee88a10b3a164c1de83b3078e0bb418983d1152e06940d480f71336236c07e803700fa294c502805300ad069602884830df21bdc45086ed077e164c2c583b300de243c0d2899b0a62160c219840d0a3a140c55a43138df21bdc55542ed87a60f5430041538df21bdc1df83b90b32055449485990b16133c37d86f702a6189433a41538df21bdc1dc83ab0606054c53342cb8c4a098e2d685a881170a1406b40578dfa1be402b808a82a71be437b870902a62aba0ddc84910061d9a0bac6250b51054e0898b58825f16e42d44127824e265c4c08167128d049e09389d702ba29fa096c3d108ad04ae38b877082533d0430f412782c2056c4f740dd867a3c7a028c6fd0dee164c1df83b3025a01440d4899880af181c1768b0080a70ef41d981f90ba23e4c13c405180a2041c37e86f7113e16641df83b90766054449380fd14a22aa416882d50b7618ec2d440518df21bdc37e8ab906ba14cc37d8ab70dda0ee41d980510e1e210402980570bca1e743638bff14a1015e06e812d0dfa1bdc44f859d0b26115c09381291e6a015c55483d1150d04a637b86fd025a2bac02983b90766235449382d101fa2942093c1270dee1bf409683b3077a014c13c8a190b3a037444f83bf00f6097c46c8b3b01e603dc79a825704b203e41428f9d16f1049e37b86fd00a6014438788410df22ae41ae85330df62adc376879d0d8e29443168a8481bb014c09686fd0dee0ef41d9808b01ba09e450c82ed01022c0206ec05300a21c3c42086f90dee1bf455c85330df62adc37683b907661794325879d05b62942029c05312da049a029c053080a0372093c6f70dfa2aa206fc5bd07b90376029824b0671014e37e86f71552014c37b86fd077e0ee42cc8155124e03f4528859d077a04b407b88d9150e0ce402b81f900f6286202bc6f70dfa16741de83bf025a03dc46c859907722b2401c8155124d014e7db86f70dfa16741de83bf025a03dc46c80510e1e1f743b286f915720d7429981dd0b26162c4b683c707a2022c03e8485033a2bd421981570f7a1034585852113bd014637c86f70dfa2ae41ae81dd025a1bec55b86ed0b3a16642c983bf077a1d4441580dd14a2014449384e30632051c01780f71552236401b803914062a1c02981eb03f2286403d8fbb05260f1c1e8808b090a1e32029c6ed07720ecc09440518b320efc1dc8151025a1bdc37d86fd0b3a0efc1de805711b203dc02880530bc5015e37b86fb0dfa2adc06f8aad024e0c5c02b8a02824f1bdc37e80dd14a2037c55686f70dfa1bb441586fb156e136c2cc83bf07720ecc0aa8127001e04a616d862d0d09049e1dc86f70df61bf455b84db113e1bb41d9800b025e0b54316868080af0efc1dc859902aa1bdc37d86fd156e136c3fd86f9157214cc0ee889f0dda015c0258a870912160c2aa89f10246002a06fc6f70dfa1ec437c8ab906ba077437d8ab70dda04a4093812b13e210dc187837907421bdc37e86fb0b320efc1dc815501be054c46c80510bc5054e37e86f7113e0a5c501804b0015037e37e86f700a6015c46c8297140503763d8876b0df21bdc37e8ab906ba077409686fb156e1bb42ce83bf077a0c4c07e892702ea15cc26d84df155a2a1c4448129025627c421b8379074206fc05480f311b2037c37e86f70b320ee41cc829701ba280c0df805713e204a40a940df8dee1bf437d8ab702ea137c54384db155a15cc07e892706261ec43b586f915720d740ee812d0dda2bac094812b13e210dc1bc83a1037e0a5c06f8a0300ae2b220bac6f70dfa1bec55b83130df22ae4317882b0dda1a12097c6f70df61bf455b8127024a2ab432e8436825b1bdc37e891b124e05d45288a6504c604bc37b86fd025a27c448d892703be227c2c983bf076606940ab8f890596002c541883f02f60dd438d8ab30ed2153c0dd42cb8df21bdc37e8ab90df62adc0ba8a510c5e0d5c097889f0dda3e240058a8302f62acc29586990d85098e37c86f70dfa1bec0ba812d13e2246c49383b90756041c086810b155a10dc18186710596098c2dc86488f0320643c0417582ea0ee41d98fb705a11d4e37d86f71ed90c1e1d081470f6605ce4178752825f1bdc37e8306825b1bf437b86f91572227c37d8ab707720ecc1d5812f02e60c0c096800b002600541688a510c5e0a545c541738dee1bf444f83b9076605cc0058f1700260b44131c6fb0df216642c98263059505ce37b86fd0756162c1df812f02ea0bf40e981570ca61bec55b891b124e0c6427181df00de1be455c86ed02e62664165853306ba18b40ce8fa30d0104be37b86fb025e19dc31282ca825f04bc21b46518f660e82097c6fd0dee227c097800b060f00542cc8593095e2aa2097c6f70df61bf455b85990b16))) (q (q (ReplayFast.packedGroup 6 0x16f400b83de8ecb005c104476189463cbc1e7475f8c4e3ce23a5c2b70e96047a3aec50b094d1d5e40b86d48ea71bc47d741ff8de207fa3a7c6f30f391b7618e8f1a8d0b1bcc34246838de61a0a0cec1dd0339078637786dc81c3078407040e383c2038a340c6f30d011b0637886c081d3078407440e583c2039230fc6f50c3d051e0ef81468d871bc436146c78de21b1a35fc6f10d7d1b1637886c48c371bd430d47478f761eaa3a2c8030fa51d0e401876e8d231eb4348473b8f5a1e6a398c7ad0ec11cb63d6874e8e571eb43a347278f5a1cb2391c7f70ebd1c863fb87448e3b1fdc39547198fee1c8a38bc8190fbd1c3e40c878e8e1720bc3e84705905e1e82380c8430fe51bfe42187dc8d9b213c36646fd901e208237dc80f0eb91be640787428def209c40346eb904e1c9a2adc8390ab50a7641c829c8dd320e439046e7906e207a2c1c8050b051b563ff85828da71fec2c146d18ff2160a2adc7f50ab50e863db83a08d9f1ed41d0429d8f220a72016c71d00591b3638c802c80071bfc00146918e16000a325c7010005076e1e18f16837b076c0de40e783c2039a0dfc1db037d0ce637b833881e707a407942ed83d20bb2028c01500a1037e00b80de834b0f0c0d2404983c20122321c6f51f69188e1e18f768c030c8c7c7459d80263cea2ccc3c315e1164e1918f5681ef07a407b40f183d203c207ac1e901e90f6e1e183da834707940d1441d878a10720ebc1e303ad074e0f181d28b171bf431143d987860f621efc3c307bd0f5e1e183d682ab079c0aa415183ce054220fc3c5083d155637c86d48a431bdc37544838df61a420e8c1e303a107560f181d488f71bdc37444758dee1b9a210c6f90da50f5637c86d087a71be436743bd8df21b32157c1e9055d07ee1e181fa877308b41d087b3076720bc3bf43ab8742160c7b587b882ff1ebc1d0417787421eec3dc413181d60282053c0f90382063a02bc47b0b1211d2023c6fb0df21bdc2cc85930b16011c053862900ae1ef435586750cee0d24267851d05fa0f1409840a78e2e029a027c44104f1011e37e86f90b3a162c1dc83b3009e2f945f98177176a0ef47db8b8102fe0eac23c83c5083a0b2c1e98be905a62f8416286b7008e293c3068a3e8757013c0bf8b1d02ee2ed45f98be50df61be42ce85930b1611c45ee851b0a120eac30083d515422a8c1988f2d05962fa20bfc3bd02fe05da1dec04f17ca170c5ce43ab8dfa1bdc325889d0c1a22620bbc04f014f2f942df8bec809f1bf437d86f70b3a164c2c587170e1e05fc23c8483078a1074210851f014e0bf407c8677043a002c2d1804f0bb5029e1e98fb70dfa1bec37b85990b160ef41dc83b30756133c33a867b0b4617740bb80a71e36110413c82568907190c38b870f09060bf47db87530b26162c28d859d02fe11e42e083b307720b4c5de8bf51662300c5c3850908c20b1451e44838b26162c28d859d0e2e1c3c0bf84790dfa1bec37b859907720eac26786750cf6168c2ee8f1b0a42301c5ae87050986120a290c5990b16133c2ce84790b822fd459885210aa905fe7db86fd0df61bdc2ce85990b160ef41d983ab050a10cc02a821b04ae0bf41a58241099e19d42d185a70bb6029c0bf84711e6609e42208f17030a107a0bfc2850436022c069817f1e2e3ee238dc2dd05751c5e2e085c518090f4e37e86fb0b3a16642d5843f0bb605dc205404f8b3a166402783d28e1f3bcc2e08ba68e1309d412c47058c02117c59246ed850a10da338c705000510ce142821e87bb04d4338813680af1be437b805687ab0f5421983dc8c971be437b888b111a1a5444746438b82301a1eec6f90dee0f7230ec0db018d0f4e1e9840a8c1f0034487413185962eac5c886fb0dee16642c983b907660eac2d486770cea16c42d585af05fe04c45bc82d3174618745ca84ad0016183c162800d146e10c457a439980d20e6230ec6fd0df616742cc83bd0772094420585e28c1f0ef41dc860f1e6a0942307c6fd0df616742cc85e30bba16ac2d78f350815181e4df80b511891806303860117c9181e232846717b9155623085548c0311845fa45558df21bdc54e8a9f0d2a2a62290c4c316a1143e36c86a089bf01b4287841889b7064c04144838dfa1bdc2418a26893f1a8479e84a6890f03e40e0813c89072a7c3078a9a886f070406b44338d361a6402343dd87aa2a9434b8aa287ab1be437b8a7114ea1a5453943bf941a1a5c50b4399835a008406480031e161cc21abc6370c8616a2079c2a901e50ce62b086ea855f127c15780f486271bd430e42ed893a03ca14ac6f9064e18fc34841a983ca06a20ffc35d0d8907ee00885af03f506962da83da82a7139c2b2848f0b41015e31486ac80ab0a1412d4053862e08ba028c441013d011e02386f90dee16642c984b115550136401873a80930a6c24580e4808f16b431686f90dee1bec55d86fd0dda0efc2c983b300a6011c4fc80490352266c02689290632138c342882d105e1cdc40a80511f721772028c1dd005e014437c86f70dda0ef41d988db00b20a6c2458fb50496015c074404d80a616b4530404980a616b437c86f700922984494404980de014c017862d0df21bdc37d8abb00a21bb40ef831909c61a14416882f0e6e012452b88da80931bec02989f90b5a1bf402a85dc808f014c017862d0df2) (ReplayFast.packedGroup 6 0x13941e04769802e16f43b4841f14ea13b42af8535091e0f027c2c26f0b6e1822537c56914dd3d9e009826d155a3d9c7c282089f270d7c16c4f8f8d6e18d2420c50910813e3613d82569f0f096412b820504123dcc1af8f869f0b0d7c7c24f89869206327c3c3831f0b0a8416c4f7f8a8a06a27bbc7bf07993dce104832304093db6007824704093dae0078247040d3d9e1368013155a0c8c1044f578e621f6a7a1c00f046a3cfa7a0c53d07813cfe1028367040d1156135825888a311542c884509e7715ac23d404f887e013a79cc3f707953cd62b585209e6705040224cc18a12330278ec25b06c2095a78dc27f055a086a785c24104353bce2328418998310647a784a6981709cc603c34304b130163e08c038fae3e6a0bec2750e12028c1b1817d1f152ffe12d821b04ae0e045fac31d054d2fce12d82a704ad04ce1c581330ad2075a153c2a706c20b625f6c2370bc12fa62528be58e561fba5f0c1e903ce003c11a805897bb07a40f18bbc979f2dec1e74bbd850a033a48ec1e903ca247404e80a3002a108c1e78bb0923b24740f481e5002a014404f8bb7084601ac38187d717792f0621183ce923b01bc0f181e7123a001409b84b909461fbc34887ab84ba07a40f181e517822c54035806300d22edc57b8b6304da01443d58253030e062c00284fb123a2dee79784a48f572dec0f481e500d62edc0318af700a22ec41e2806916c61eac00280f9013e2d04211891d0ec21f1c262870d17863e5c1658bbe8f572dec0f2806b176e018c57b83c500d22d8c0f1818909f6002c0068ad3094a1f943b9881903e61eac5c74bc197820a145c78bc58b862eea5e0c1e903c6033a5decf9b08ca2eea48ec1e903ca2ec457b83cf0846027a47cc1e903c6079c48e88a7016a23e20e8c56903a12ed609f82dd02712ebe1c285630306074a098c0eb001a04c404f836d1f152eae07b82a304ad294e46c86671ea915fe2bb857d0afe1a5c1bb8a52974f20041304ba38ace0e343398474973b10fc20e4085800200c40424b9586de17fc21044f789ee05422e8c5d10b512e464178554971b16c41014b8b8b4a1772450c44b11412e1e12b838304b12e06052809f055203d251ec23f05e60872023c047147920de023883682a7011c0a945a1808e3dca1e0c0470b410b6602383c085af0b641d682d696f309a412b4b73808e095c10d821f04d20c741e047fb8ff60f325aecb0113d92d660ae897e96ab3e944114b519e4e208a5a6c1f70f431e8425241a7834e0f325a3c221040d2cfe2ac837f1f092cee446874d0235239649e810b11c92cc616e84b90f3526a64c389dd02b629aa4d3c2d5041124b649689a902c2269a596c25d04b12c96075805a948f0d2412c4a07940e291a4fbc0170409267679384a491fb26744fb810d11f92c7617282b696333e941e64b0b85a61adc1628a48960329f40ad8994940f17a45034131801a04c257ac50b09492bc63eb8aeb80da106256ec797056d2b2625c84a29583096420f833109f61a7a06ec50d01b92af63cc8f2709452aee3b981f68eb301a40108758956f27344dd811311dd275e34a89d69567110420e4aaf80b2174402d4aad84da004c1024aab85ba10ca554c65303c12a86007823500bd1f160078aa0810307741ac80810f892a8611a8204953f0b240fa4a9d84ea113a54dc5b30b512a661a48708952b3c0c1e64a9388460f2a548c0690e0d2a3613a825695133eb43694a238a12129a510c34904b5287e5118a1f0d2a28823c8c0630f212a1e11a821a950b111c20e4a8389861d8253fc81b0c3d29d600b83da94e70a942c54a6f871e0752533cb1716321682532c13f00bd298611b8999043a081c18d83890605295e39387da94a71b0c7d68f7494a30b7410e4a4f846e087251fc19301121bac381416d8ce21bec0b64a3d86ce0a7c1e04a39899a04da513c42b084e330250dc4f102a10aae155858a94333da43424a17863a081a502c6bd0a560eaa501c01d0d2128063eb841693f31fec3d749f18492277e1668710937f13ec25240f3893203ca3fbc4c50fed1fd626287f4933308dc10d47f785d21fda4cbcf6104312056202881493033e941e7496d80361c0a444c01f1111251e15d89278f2e19c219cc6b10d5a0e3419c491b8d661aac1b2855491b30c84241430985d20aea182c309074a0c1246ac7fb079d203e2e3880e914300541ed489f8ff60f2a447c23f05e20872446c01b0ce1222600c8d08909f125c2c548438922162a420c4191e9e129211dc23b043520e600c8cea906f06240f281a10b4120be31382628f5b142c3d6482d85d21ff2413c4050b3120863f584a2903f1c9c3e34819844e07ca40ac0110b31203e2e285bf1cad201e7b18120900b3c9425348038e860e823ffc3c30b5e16a23fec2c5056d1fee78180028ff3088410e47f78282006c08f874d0ce11fd6174879a8fe7006438347df8e0e1e6415b47dd8d6a17c23e9c1c1019d1f4618e83028f7b0b1c15b47bb8b7a1d923dcc49901e91ede35185a88f6b08c410d47b38dce1e4a3d8c42707951ebe21383ce8f5b10647a7875c8f57088410d47a19e4e1de23cfc36f0aa91e76161878c8f370b1c3c347918032036c38186eb010d1e3e162878d856e1e2678981f68eff1f0437b85f08ee30f0c097c627025d1dbe15e825d04111da62de83de8ecf)) (q (ReplayFast.packedGroup 6 0xf744fe4a1d979e2ec21eec1e303ce03e41ee49fd8b3616540f481e500a212b41d883d50b1a133c2ce89fd179e2f4c5ea8b43179a130c35b8aa693fb2f9c5f78bdf16fe0b1447cc6b71e6d02ee2cd858d03c602ec0458983134227d426788f900c62ccc58684c30f3623960f481e303ca079c47248f993422b9c58288f915d127d60f181e701f226ce17e813491f3166c2c681e903c6079c08384c3099e23e43cd88bb021602bc4f049a195fa018c58d40bb8176241a45cc5c317c502ee0f481e30b922bcc03180d1162502de26182e50f3502b60f481e3016e02ec05688b893072bdc0318b1491cb239403888ba92d3167c2ca87ff0b5216ac22b496783d2078c068495d95fa17145834957918a01c44b446078c0e296a4a5c6b7059218d248ac5c90b822e92483cbe30b862e62460c1e903c6079400288c091ff17245b048cf96ce0fdc56648c1813e106c06847fb87ee04223b1c2c305710ad63438648842f1e2c3b141fd96ce17145b8410983d223040848ff1119d069e1ae86c282133fcc084800d0026230400281fd034e2b5401881411686085c15a82c317610ad60f381e3026a0b743ef8bb0842f00140f381e3034e2304084800d15aa05045a18135006e004c0fe859b0b1a0edc0f483b10b3e16544fe8bb105a20b0c4d989f50156085c0678a66834f00140848013001a069c01b82b501fa23fc3fd890711e323c456848ff83c6042400983b70762245405888fe922b00dc14b831501c21cdc1d9820f0459241e0f481e3120e2ef45654907876e078c1d880ab11ff0b444d948f18b862b7a471c5ad0d0e178215ac0050212004c00681a7006e0ad40fe48b795a2171c57142b5876e07941d882b515a522b63e383cc84a309740fb41a783fa0edc0f181e507620eec0f381a7126a252c12888ad042e04d44b3810b05a207944ae82c3168122b60f281e3126a07f41db81e90762033c4ab80b3162a0ad616882c312b907f61db81e903c607941dd81e7159e050401b8b39026a07f449a894b04a2085c06782b512ad07f60f381e3159e050459c8135006e0edc0f483bb01fa07f44fa89b304a2085c0678a1d056b02cc58841fd876e0ec4168410991820edc0f481e303ca0ec41dd83a915f23fcc08488b7126a24544d080fd034e26cc0fe8aee821300147f982b502122ba457b81e703c604d416e88ad05761e647d288c1079a2be2456c8c103ca23fc7f88982856b230457c800503c6079415a8331030e2bb40b187fa856b3fcc4608af903d2079447188ad11e22bdc15a8b190f31238e7f78ff3122a230457c83b703d20ec41dd83a903ce238c5638be100c22bbc0d38907042e2bea471cff311c623c454a8ff50f312a5657b82b581fa0ad248ac1e903ce088401b8061158d1f2654a87c891ff00140f181e50662056c0c38aec91e33fbc00281e303ce0b7409a8ae911e21fe447f48f183c6079c08a810f11e123fe00281e703c60b7409a8ae911fe3fbc4608af9122a08d45638141008a1ba47bb491583ce230457c83b707620eec1d48aef034e24527fac70701562f7457341a781fa069a47fc1e303ce268408588fe9fe7079c4608915922a3fc62cd8595095d3fbe57985c915f9238e4608af903d207940f388ad11c600c401b894b120e09ec57d82dd042e2bcc10a8b190ef92bee0f381e511c6078c49a8005026a259c0858ae8920f07940f1893503d2241c45648c1800a0edc0f481e303ca0eec0f380170022005456388c1115a24d44718141006e2ba44a5813504a2085c483c0cf1fde255a460c011002a2b1c460822115f523060088015158e005c00283b703d2078c1d883bb03ce241c0a080fd15d204d416888c1136627d41288217019e28747f7c0b315cd241e00a8017120d2bee00a801715f63fbc483c3a907760edc1d88aef03ce0b4457b82c3120d3fbe1db81e9076203f401b82d111812bee1db83b103ce2bea4fec3b703ca0ec41dd83a903ce27f400b801515de09445638af3044e252c57dc8ff01fa0b444fa49fd8b360edc1d8859507760ea457d8b9315aa004c5be8251044e12bc4fe4fed86460c6c10e4feb8e423e94383810300660f327f4c50d094d3f9e0c3853b035122ee45d810b114d300e6018702893b017c02c84e7093a0f025c5c2a1054a2e2a509c29b09160c4a26ac31909c6051c50980e689a713542c384d29fcb139c2664fe387860f142a186c908991a0618c86809fc315bc0eb4fdf804600646294fdd8a1a12927edc4a31fb33cbc1e642f785ee087a7ebc4c309453f5639587c69fa7127407a4fd1846a003c2d88999040e1f147e7c21d07120c6c0234fcd8b7a081a176c00f05da3f2e18f821c954309b412c42ed80b20bb45504fc987a615542c285390a421aca7ddcfbb1f8f3f1c23284671d013f1e74784611d093f161c9856f03a93f0e24980f69f8307f410d4f9384fe094c7c94fbf84b2096c13582651f7b0a0c16c4fbb9a4a347c22f8d20864308dc190821c9f73094c4cc4f93846e095c12c8a4f171a0a0c18d8f929f6709b47d94fb784de16dc3024fb58b623d627d9c25704b22e1c7b34b958a862e527d8c391070e096a7d7c4f309de037a7d5c3890702096a7d3c3911e693e8635786b30c4e15527cfc0170b7a3e1a5cacb9508423e761b282588ed31da420e4a758aba0f0427384e501bd054e0a9856501be) (ReplayFast.packedGroup 6 0xea40bb88350d06194c29046bb83ca078c1df858d075230048018475024e078c0f2893f0ab21bc40f488af03b240144c8829b091605dc1d588350d761a12802c59f0776162a801c6f103ca07a445781d90b3e194c341883502ee3ffe149829b12a60aac4c84f198d6a3fd47ff86af1e314006320898c9e330efc60081e503d222bc0f190011322179c2f489a912a6298c5728039006e26142ec894c94c707a42cf859503ce298c2ec84051e320162531c1e907620eec0f3806100b6092c531500183ca07a445781e70baa174c4a68061006e2b927ffc58d0752148435a81e303ca24fc7fa83bf03ce198c335866912d604ec08586b116b50efe2c683a90d2611ec1df4ffd83d2078c45a829b13a13fee0f181e513a605744be4b5983c607945ac48e183c607940f388e102ba23ba024c19300913fe64c9815b13d53fde0ad853313d93fd60f181e503ce23ec0ad88e69f071bcc18c84e31f050efe2ca83b10d2610840f481e303ca167c0938ff11fde23247fa8ff705260a6c1df82ab14f13fde0f289790b2a0ec4349842114fa14cc1ae81e3139e15641bf81e7122607a446486ef03b23fdc0bb88550dbe3fe453c865514f6174c534848909c20eaa7fcc1d902ee20740f48a1311913fde0f189cf0ab2079c48981e911921bbc0ec8315063227ec53d85d514f2122c2ec831314d2206c27087149feb078c0f281270b2a0ec434984211fe23fbc2cf83bb0b16182c53c4ff393120bba401c10b061a200c0df4ff183c6079434d869716b93fbe0f181e50d2a2d665ac89d49fb307a40f283b1077609e400a809e9f632da4576842b16d53dde120821d00be178418f84f69ebb13ec7a54f3d853e09e2790c10717eb055c07d4af195e21fa25f1c55d099d2f3627881549753026c7bf4b7b855203da255c0690d2112a625484ab07812d5e21f841e969b00ac34847ad80da1eb2585c06b16152d0e1b382d09537189454d4b418c521aca3e4c7c907e12ce67f4850d1eb92cbe20f848d1e952c6631386c90d612c3633886f90f2e04140b082b8961700642328f0c96071f6c20c4085810a040257dcb7b07992bbe79284a495d315bc23a4ac7850e0a0416c4179800a05e40524aa78f8e1fbc54ac4a508220f3a533c2c313c307dc4dec2b9130709744b3c33104b11c461c0820917ea1c4206fc3c301bd255e37c87769247129479e869e92432e742af841e8c0f0e8c1a38fb11f4102be0578607123b078c2c681e90b3e11c406848f5800a027a303c0af0b2a163428e851b148e22cc0f481e50b3a1eac12e84fb11ea01ac3038b1091eb181c5c148b39166018c0358afe91672c840338ae687bb0cc479540af815e0f743b3c1e903c61bb62e485c1177a2e92057c59f0b1a11e405743dd83c6079427d89070dda2f742688983116612943f7873b07ba061c19882bb05ba293a1eec9070dda2f7426888b3015e106c1ee876717c214642cd858d0b3e16540f3818501f2096413788f500c6299c5658b0d16520504218891691eb167c1dd858b0b1a0ea423d81e716062ba456381411246182c49043dd920e1bb45ee83c509a222cc2cd8595096212bc2dc80170b52002c31280f907ba2572459c6ed120e2f744598983118713ec460c2c3094a3cac3f287ef06621dcc39d8259056e097416e87f903dd22ce1db83b107760ea4577806316211bb6057841b03d2079427d80a3013e09740098b7f1766181e1618b4c89a31344031806915d913465738065161d127e19882b887bb018c4ab40bb9fb21282057c3c501760f7426886ed09f6127c057841d084620bc30385c514b5181e27d80af0c0e22cc17485c5176522ce2e28b448c0f16542c6851f03d20794028859b03c6167c27d86071166061c4608a67161a22ee2628760916707a40f18331177a2c5458684c51e3d1bb61db83a9060513461ee83c50b1a078c2ca81e70dda0b7426846ed917604d2268c0bb093e0f741e2858d0b2a22ec46188b303ca078c27d818706620edc0f183a903ce0c0437684d11629230e2ca858d078a22ec0f181e503ce000427d882f026e147c25c8187094e0cc43f28f1f1e06247245dc0f9116720bc28f40af83c607940f38967166a01a45b88bc3152a02ba268cf1f097204da057c59b0b1a0edc0f481e30752079c268830316ae181c46188b3015e22ec08988a2918707a40f181e70156046445d48b383c6079c47a811313c1181e0f481e30c0e230c05589bc8c0f07a40f180af017222ca24fc1e903c603442cd858d076e07a40f183a909f6127c0318069160e2bb457b8aa709a20c0c57484c505d2181a553c1e303ca079c54ac0f9030e0cc409a813705ba3c8224fc1e303ca13ec5738b3500ca2c3c28c8b3712ae03e424f818692af2c5459a859b0b1a0edc0f481e5075213445868303098a0ba44ab449f86622cbc36c849f09822c6a1eec0bb07ba10740f481e301a20f144b48aa715ce01a454a8aec954f01940318b0f152b14643154a5b8b8e2e6250ec5c90b8a2eb21eec41d08460f724fec5c917510f7654281e903ca01442ce896707b902ee20e8423078a07a40f182cb01761ffc2d485b10b5603441eec4fb07ba2f3c5e943dd8b2a0ec42aa859b095a16341db859f09f62f3c5338bcd16fa01a45b2851917aa2c2c50e40bb89f6107421181e903ca16542c686290a3e02ec0288a1d150a)))) (q (q (q (ReplayFast.packedGroup 6 0x14c04c816703d2078c0b088a9200a2504245829b0dea079c46e83bf03b218b409689450a560d4c36188490e2a1374271893b127a250c3208669125e049c188857e825b014c04c816702c207940f1885d06ae24ea04cc1e903c6167c1dd8195116a0264245858b13a102662cf83bb0b16014c47080991ff6138c0ec81e303ca0654499852d025a0ecc093854d0e2a206c0f488b513a2182c50943b380a6238404c8ffb03c607940ca89330a5a16340ec83a9034e14843298f828627025480341a78a0e014a04cc12d03c6065402981e50bd202640d3854b0a9a27343348126825b078c0ca886503ca0ec42ca86ef0de2049c80889d48133078c0ca81e500a623841df84dd09c2272c4e689c50cd2049c09685d31ffa078c4e886690bd207a445a858d0762167c2ca83bb03ce17644cf8037062a03a439b804d0766206c117831303d618344e4847104b23e8420f827915ca026402c412d83c607a445a81e51266167c2ca806f00fa04b44e345e983c607a445a81b7891612244e885d31389069e02981e303ca0654499852d03d222d447081d90e2a160c4248095034e27442ea85d3133e271414b9008834f014c0f181e5032a24cc29681e9116a23841df83b10b2a185c14d81a70c5a15545ac81ff0bce17a44e3892d139606dc2bec0fd136106de0f181e9116a0edc1d881b700de03a401b82db03f2267a0dbc3b10b3e16541dd827908ae16c40fc83d10bbd069e0f181e512660ec42ca81a713aa155431e89ca836718f44ba4195836616541d881951f4210820cac1e903ca014c0ae88ab200a25ec245829b03c606cc09386ef032a153c47083bf03b22d64357852b180217a42f3894f12e206dc7fd831909c60eac38a86bd10661a120dbc1e903ca22ac5318ae5007200dc4b785d9129106ce0f2805302ba167c1dd81b30b1625ea0d9c19500a605742c683a90a42194c0db8ffb0366014c47081e903ca0574455848b0a9e07647c141b78b1a0ea429081e903ca0574455848b05361bd42a788e103c607641d8859503ce19ac3348965027625dc085830d16961374343855516a628145ac41b383ca217c1d885950a5625fc4ba83570aa906560f2805302ba217c0f1837f202d014e029859f077606542c58a78832b079c02989130afa29ec27183190d7607944bc81e91192078c4e781d9076216540d98b010aaa06dc0ca8048836f220c0f189cf03ca0dfc4c9812680930124245829b032e0eaa024c29b009106ce14d831906ba06cc024c1b7036a0e84026804883670d74299848b0536138c18c83ab0b0606cc04a80488afb1aec02981e7122607944bc81e91192078c4e783bf0b360edc0ec83b10b2a15f418a830d062227ec52a8a310baa19ac53c812709162e442aa84830bb22c043298a690a66138459f4b918c8229da35dc0531106078c4e783bf03ca0ec42ca86f1158a2e44580457d80a6402c604857d03ce244c0f2897903d223240f189cf077e07641d8859507760e847ba8651009a27ac7d683b314d2400c4fd803714ee1aec2aa8b010ba614cc0ff822f14f207ac24585e901d228340378278a007014c8058c090afa400a805c1e3139e07941bf8379024e19ac52a4c0983ca014c4bc81e3139e0ec42ca835506ba28c46048b00a007079c48981e512f207a446481d9074227ac2ec8a6893d7013480446bb8c5a18f458085330d8515f60f488c9052e0a6c4fd85d514f1014e1df81e903c607640f28ff50d76056c1a888bd00a615cc2be857709ba138427189e513ce27644f586450cd2049c4298a2b02ee0a5c14d89a50bae27a2515c1e3062a17644d248538b360edc0f188551096078432984830c5a18f480546698b1a0ea433485208c8b078c0f2837106ee2704335812680a7078c35d815b03d222f41a88ff5076e07640f283b10c8a269401b8297062a214c093900513d21bd42458f1906e2270433589eb032603a407e873713723da41d9868500a618b45154f19862a0a5c01b83a1009a401a429cff5062a07a40f1815b117a0a5c01b835103b2167c1dd86ef06ee0e840c9804d01d2122c78c464583c61aec0ad81e9117a3fd41df81d903ca0ec42ca90030c8a0e5c1868319062227044f589b90baa27a4245866b024e1b6c329866d13ce154c0f088530e2a3fdc604c63f0aa91b6e0f181e502b619ac09381e9117a122c1a8859b03b20a5446c8ff713da1abc3168c090d86211c42488170e2a1b6c509466b8b1a0ea433585208c8b1aec0ad81e310d207943228377202f049c80990158b1a0ea4807501387621654808c9930aa9403e290847b201b18a435846458d76056c0f481e3117a167c1dd864505363c62322c6bb02b6400c0f481e3117a0d447fa81d90742013480489d90c8a17644f5500b8d8627b2322c6bb02b6078c80689b91fea07a445e81d920060d441d0804d201227642eb89e902ee212c1d885952016155432289e4a01b1aec07e8ff4a0171aec1a8815b077e078c0f28ff713da07fc361862f0bd218b44dc85931259402601c8489200f064c074500383c61bd437989e90baa27aa78cc58b13d1265631e898c8d77079435d8f1913293ffe32a81e09e3307942ca83b10842155431388630d66264e2c683a90596148235dc1e303ca24fc1ba81e9115e3fd42cf83531e32264c18c84e30d763ffc35a86af09c60c64378858d03b2) (ReplayFast.packedGroup 6 0x244c18c83110a0e28c45c881e712260c64283830d095a220c029859b14a507c6316819983ce244c0cc80fd146106661db83b105a905660d381e3139e05640f488c903ce244c029839d06b206641aa835d141a28c453e85f714f218e401b81f113f618b42c9463983d2232424580530bca03a40268a7e83e3283451881e91192079c4898883006e00e401889fb14d21c1c0fc877903e2174431c8b888fdb1b1c2428a8882530a6c24581288eaf07940f488af12f2069c02982930536254c2fb86c28c6f079431b898c8db317d47f746bf89161d5c32141b3834e1fb40298b190c5a17940f181e50c2e049c0d981e303ca24cc1bf854f03d222ac47081e716b23fbc29586bf107e211c426881703c2194c321897b0baa174c36c89488fdb014c58c862d034e17940f481e303ca079c0b081671152237430b81270d3615341bb87ed128a0d4c360883f108e213440b81e10ca6190c4a085d50ba61b6449547ed83c6079431e893a8f6f078c0f281a700a62c6430b8127132a3fc2361c1e303ca26440ad89e888eb078c0f281a70b1a0ea423a81271fea07a40f385d50ba601843db86c3006e00f446847b783c607944a6815b13491d1e34381e91192079c48985d50ba627ec36cc061006e1b0e5728ae30db22b7a283c1a70a0e29ea35ec1a703c607945ae46bb86ee0782318c59b076e0ec42ca80fd05aa12c4517457f82b6258a283c1e303ca3fe2256c1a703c6079452a89bb02ba25920d3c05303c607940c584ad15da069c28386290d6218640f481e5000e15fa30cc6291ea917ee16287ed094515fe04e85ff013d12b60f181e5031618640d384ad0b3e1654037844f078615fa256c1e303ca062c30c8b6900a6069c58c84ad0bf618c2256c59b0b2a0f0c5b284ad08522212318cf5500a5186620f83c503c607940c581a70aff15fc2fdc62903f915fe02986b10d6614b62fd87b685a71ac435786291e69098e3a3884a834f078c0f2818b03fa014c0f181e50316069c12c826f04c62da41e28b5703c607940c58b5f00a6166c1db83b10b2a2a6c5b784ad16c60b4c1628a4484c7078c0f2818b16da16341d4847b034e14b42cf840d04c611da296c1e303ca062c029870915da2dd40f48f4b16d215fc232852c8aff014c0f481e511ae2a94538898b0d2e01ec03e8aa3142a17fc54541a783c607940c581a7161e078c0f2818b16da098e02a85c316c1069e0f181e503162dd40d3858d075211ec5b6825b00a61c2457683b703d20ec42ca83bb01520a2c54d8b6307aa2dbc13180db159a2f845af82d3058a15fc5b48259083e2d5c12e84231f522d922f4c9810ef115fe054858d0b3e1034232847714821a6c516450783c607940c581fc834f0f140d34357888e107a131c2630d321a54466426391961a6c46d412d821a042c462410983d2079c202805a81332d942cd859f119e102c0844053965a04b40f181e50316014c5b5826316d215fc04c81e906ae2d7c2ce8aed00ce141c5ba86b10d6a17c4405871d0fb21054043845903d2078c05a852d81a22c3a283c1e303ca062c029850704c615fc2c683b10b2a0ea434984210a5a11ec3188a8f0d362a5a296c6930b1a0ea4536847b0c610d5e09681e303ca062c0298b6b04c615fc1d8859506ae07ac283812d03c607940c5805304c615fc29686b116ea17a45b28fd9141e284434c8a0a8bd3014c0f181e5031604b429686b116ea141c5b5826316d215fc2f486190be218c65fe86950d2e29aa30cc12d0a5a1ac430bc58d075211ea306c5ad0d0e176a305c5ad0d0e17722f4c80b1f4a1eba296c1e303ca062c0298b6b04c615fc1d885950d6a10842f8880b1f4a1dc41e78b648a0f1654131859f089a141c2dc83c3025a16a2283c1e50b3e16541318453089a00540f4809d04ba078c0c5805316d616745af812d0afe0ec41abc55516de1ac45ba86b70be220343868f96825b078c0f2818b00a6098c5b48b6d025a2db42cf83bb0b162dac2c683b10b2a0ea4314862508422dd423d8b6f0d6e1424558860b1569098e04c81e303ca062c0298b6b0762167c2ca83bb07520f147a58259083e0974211858b16da098c2aa8b6f06ae141c329862916ea3cec35b85f110121bf4296860b15021a6c558452d8d6e07640f281e713362ae455a89290a5a18642a78f830c61141e0f181e50316014c0fe435783c607940c5805316d61ac45ba86b70be2203438685a90b623e5c5af426396da0f141318625025b16fc5b84099825a02641ab83c520250d5e2ca83b101321554096835703c607940c580530b3e15fc28389928aff2da45b581e903ca108c7d88427014616747ec8b648a0f3f8c4334099825a0d5c2c683a9013104b6096835780a6078c0f2818b0b1a0ea45ba8357077f11ec1d9c3b30d321a5c4f743b393ae273a1abc1e303ca062c0298b750b2a0ec4210858d075227b44ea869b08f627ca0d3c50916d104b61d885951f410266806852080a7069c0f280530132059c0f481e302c222a4802894109160a6c37a885d03ce23741df859b076e0ec42ca812d0aaa2514295835306ae049c1bb83b309ba1384271893d126a250c24185cd0cca16a21d9c1e303ce079446e859b03b21b441d5884d061a0c640f089311286194c46c43578b2a0ec42aa9014832b07940f181e711ba1374271893d0cd2250a096c1a703ca)) (q (ReplayFast.packedGroup 6 0x22bc05a898b066a049c3778311036a06b44bc837503ce239c2cd83b703b20a541838507061a05fc42681e10ca62654241430789c60c6418343358b1a167c1d4847b08ee14b420f42958622079402481e3127e07a445781b1016625640d381b501520c4c4bc837503ce239c43181d9006e00e44a689850bb2141c379831902fe19444268f69052a0cd41a88126866b07941dd83a903c2195c19d431183ca01240f1893f034e0c4c4bc837503ce239c0ec83b10b2a0c420d8c31303ca01244bc81a703c624fc1ba81e711ce07641d8859503620c46349833507aa18b430b81270dde1edc28384e30632286432841b183ca01244bc81a703c624fc0b181e711ce07a445781b1005e00dc018894d0e0e1de4188834f069a254c0f989630c0207e402a8b108623079c0f2804911ce0c4c0f488af036200dc4a68039130a176428383190de625e40f1893f06ea218c0ec83a10ca21d0c7b4829506220d4635185d086230794024897903c624fc1ba81e711ce069c1db81d90752049c5a08559037e200c0838310852b079c0f2804911ce25344c285d90a0e0c6427183b10b2a0f54316868483630c4c0cd81e5009225e40f1893f06ea07a445780530b360edc0ec80e7009a06c41a8850709060c3414a8b1912c62b141a683a086a307940f48049115e066c0f1893f03ce239c1db83a909aa041c0858311860625aa0d8c1e503d20124457819b01ce1ccc426804d12f2078c49f837503ce239c0d386530622141c26a810b021a06c44b5898f03c219cc093431186260794024897903c624fc1ba886300a60764186831107420d3c1a6895312c617f40cc86630b510c460f2804912f2218c0d3805303c61bd43778ac50d86049c35185f30b510c360f381e50092239c186831112d6258c33581988627066c0f2804912f2069c0f1893f02c60dd40f488af0d7a0c4c2b8852f135226340ac9015024e1abc1a883ab01ce1ccc1b9884d15510eae0f381e511ce07a445780390062261444f839787a22f521b9c15903ca01244bc86bd06a61bc40f1893f06ea079c47380530bca166c1db81d90e6a01347d683a10d820c6431684830a0d0d460f181e5034e0c4c02486bd131a14bc4d4893f03d222bc029859b0b1a167c2ca80a9016a262c23b843f095d0cee7c0896a86271af418981598d2616341d481e303ca069c35e804902b225e2189c1e5009225e41a986f103c624fc1ba81e711ce069c02985e50b360edc0ec86c5107e212c4268177061a0c64188896b0a0e258c33581270ab2078432990010905066e0f2804912f2078c49f837503ce239c0f488af034e014c2f281d90b0215e4242848b13521b0c2fc85f50d7a25540cd86c5109605dc18a8319129a07c62ea85068337069c2c681e303ca0ea434981598d2e038623d81268093069c02985e503d2078c0248ff502b622f40cd81f102b20e5c19d83730c8a141c27183510d7a3fdc0ff8845108e212c0b9871307560c4c0a3819308fe0e6407043ab834e01240ad81e303d222f47fa819b03e2056402985e506760d447fb86bd03fe21244f589d9108e205c01b89a50bae190c3614351834e01247fa815b033607c40ac86450a0e138c0f181e506ee049c0f488bd06a2014c2f2858d03b2167c1d586c309160efc49685ff13ba01f42988469103601343f0871501ca10d423180a9081a11dc4f1446983d2078c45e848b0c3d0efe245807b04c22004409861e8757078c434858d075217cc23d8f590a4107c60f481e3034e01240ad88bd00a6079437a86f10d8627b42fa85f713ba028c03e8abe833707a40f181a70092056c45e80530b1a07941d48293053624b436185f7201e07a40f181a70092056c45e829b0d86014c0f28293125a17e44ee807d0bee1af435783b30e122c220acc1e3034e01240ad83511fea07640f283b10b2a05642b9857709ba138c27089e713ca141c4ec86691456049c0bb88530d263fc431e83d482b3078c0d3804902b63fd402985e503ca056418683190622270428389b90cd6049c0cc86bd1fee1abc7f881ff109220fc426819b0aa6279c33684750db61b0a0cdc1e903c6069c024815b117a076438a848b03c21b0c32984748333166c1d88595052a18fc5a083d482b307a40f181a70092056c45e83511fea014c2f281d903ca1b3c7ba83a1102e27ac0ac8f190332066c1d58ff70a6226a42fa81290d85066e0d3804902b6078c4d289d900a617940cd861b0bae1b0a0cdc0a903c6069c024815b0b1a167c234847913c506660ec804906a23dd40ac817710961b3c38981e903c6069c0ad88bd00a617942c681e50752066c072857100f601f449689a90bfe1af43628693077d05660f481e3034e01240ad88bd06a2014c2f281e5090a122c4d486c30bf224b403d8ba68093069c02981e903c607640f281e7139e244c464815903e212b42c985070de6138c0cc8b190c2e049c1bf80490c7229e20cdc6cf07561c4c0cd80e48d8f14cc36346398de617943a9868514fa20d42fb8177052628322c9c4ad03e205640f488c903ce244c0d380530bca07648058593158604a453c85d50ba627ec030803715c1164e0d3900b095a07c40ac81e91192078c4e780530bca07640f28b190c2e049c377859314f20a6c02481770aee212c53b86c70c7a29f22c9c1e303ca069c0298b190c2e1d1c09344ad83ce) (ReplayFast.packedGroup 6 0xf6c1ec85b90961039e220805102f6107a070c5250b0a148a04ac2fd043d01fe29c83d480f70d9435283d480a7004c13b820480930c643414039815211e2018c58d03c607941d481a70072049c80781e303ca069c01c8127009200c40b3816100a6217430b86a30b5217f412c403980f6069c024803102c2078c0f381e502ce237418c84e303d222a437980530bca076434d854d06ee00e44a2852b06a61b14424884b0e2a05dc242848b052624dc4a085f9125900e60188377009201ec0d3816103c6079c0f2816711ba0c640f488a90de6014c2f281d9007214a449b85f50bfe2504496834f025100e602981a7009200c40b0816700720ddc2a6869b00f6078c0f381e511ba138c37981d90da221347ff403983ca07a40f188a9090a122c49b85f5128100c602481a7006205740f1805300fe16cc43288e101fa26c42d4863b139500c6029807f1632069c02488e103d2078c0f288ab1266059404a8039006225bc07085290a0225c444f839712e9038602481a703c6079449981e911562384029807f1632185c093837f0a9e18b403d831909c61bcc0ec80e101ce20cc41a871502ee1214245897112f617e42fa895481cf138c32a868081c307940f488ab034e01244708095007225bc01b89490536175c4bd409583c607940d3805300fe2c6430b8127009224cc2a781e9115618b403d88e10632138c37985e503b20254070897b01ce0e74149894f0bf217dc4b887ed16b1039e0f281d911c207a445581e31266153c070897b06fe039c24281950db225c2070c29b0916039a04ac1e5034e014c024852b0a522d644b885ff04b101fe02481a709fe07a40f28049034e05640ae88ab00fe25ec2a7807b11c2138c37980530bca076435f407f83ca01240d3815902ba153c03d88e109c61bcc029858d03c607641d4819b02e625240d785830e2a025442480e9129e01fc4b885f5036203845ac40e9833607942f283b7076217dc5ac874f1386256a03fc1e903ca22ac149807f01d200e40cc41b1833617940f285f90bea25543628b58835f01240d3815902ba07940b9894903d222ac24481998bae25ba0b9c053034e01240ae819b03d20794455854f00f6238418c84e30de616340f181d90752066424289710bea2d640b980e18d261a54070417382ba07940f488ab03b223842a7819b033212144b885f516b217e44aa8037052e17940ca86c5035e21140b9814683370794295852916b217d44b84199806e0a5c073c1b10b060254073419583d2079445585e503b215e424289710bf217d44aa8b5902ee212c3624159834e01240f181e5126618c4470407b8092069c02985e503d2078c0f3815902ba058445a88ef13a601ec2ec85d5138a27447fe864313d6206a03dc049034e05640ae81e302c2274c0f388ef133e01ec4e586410af901ee0d3804902b205840f381e302ba23bc0f488b5006e0a5c4e9886500a617942cd83b703ca120c0db819501d201bc03d807d125a271c2ff896916b2198c33386650c520ecc55b813b16b506560f181e9116a166c0db81e711de00dc14b85950e6e0134385881b0c3e272c4e885d3138a138450441598092069c02985e503d207940cd81b302b2065447088ab036a0664245848912f6174c4b7419983d207944558949006e0a5c0cc80e6836b07a40f288ab03c624cc05480b512e616342cf8478833307a40f288ab129200dc14b859b0b2a1cdc026870b1036187c4bd85d312de13841fe83c7096e25d20cac3b7009206cc0cc8653034e07a40f181e50762079c0b388a911ba06d44958315052e00dc0ca89410ba6018449a8adf15c207843c1822f03d60b2416d892e83c307940f481e3115212240f388dd09c216342cf804d0e8a039c1fd80a908ce11e449c419583c6079c0f281a70092059c46e81e9115200dc14b831502d2014c2f281d90dea122c321881110362074426804d0f0a039c074822f045a008c33887030df21bac0f08195024e1a6c35d41e18e2a14a478a81ed011105660d380490336014c2f281590bb207840f481e303b2079447088ab126625ec4b781650a9e1bd414d848b0c86138401c881b009a1d1438a80e707fa14a405888d483c301240d380530bca07a40f181d903ca079c0b48167115223744a089350dea0a6c245864309c200e440d8817009a1d1407383fb07fa009434887c7036a1b5429483ce836b01240d381e303ca15342a581270cd224f20cdc1e303ca3fec0b38942833301242cd83b70366120a0acc1e502b217544be41598092069c0f181e502ce17544a14049834e07a40f2804912f222bc0cc82970536253436181f1009206640d381e512f207a4457829b0d86066c14b894d051e25641cf81e3127e079c47383a909c605640a3810702161b744b54159809206643ab86bd03ca07a4457829312a6014c0d3897905361b0c2fc89870a5e0e742f287511f5a056436241b1835a06d439c8146833707940f488af052e25340f388e70072175c4c2419983c60794024893f03ce239c0f488af12f2218c0d38053076e0ec418981b1015206b405a898b066a07841cd834f069a254c4b181990a0e138c0cd8147006e00e44a6898503f20b6c31b85d08337014c0f28049062625e40f081a7069e254c2fb86c3033617943aa88170c3d07860f181e5034e014c0248863062606c4054893f03d2))) (q (q (ReplayFast.packedGroup 6 0x1ce616487388f0b0b5c3c28d711506387a3c2c7851c22359c16384c314851e163b083cf09861f1c6b2872b0f070b1c0814181883606040684757800a107c0bd809e8d3f01bc34f8783024603e42d785cd80de050c34f8d1d1a6633ac2618fd70f363c9c17285cd1a29048e03781230eae34243c1cd3f028634b422086d88247048c07d47758d6e29223abc06f01f6048c0a1869f0b5e03ec09185d105ae0dfc68e8d33162e33ec36c8313088a34dc3a28751005634543a9c88f04751d46348874f961a1d1e3f784a48e8b33ec1898d3706a213fc7c584a502be2582091c0eb02621b6c0f3812302960344237834c8db70014557413181d6001420f86db02611d0e285806d084e1a8c3d747398206255c54f473787ee0f3239acd6b188e11dc70d47338052130c1df447787ee11dc1e6417381d600140b947158a1601b4167471185923f5c5f28102896701b4259417383da05cc02e470b8b82130c6b744718b0a164423846f38592040c36ecfd5079d1a1634280588db714ec04f46d9883e13ec25287e50e7e1dcc176c00505920bb236acfa300911b3e2e08eb28d87057c08246c186a20b6235fcbdd0d7b0a140fc46bb80521a9e3f58fd68d4b3f2419c46a394021f0234fc06f028616bc683469b9f16026c34d40919f16024434dc53b083d1a160a7815109ea0172340c4e5095d19ce2c2858f099d19b604e80a10a8a3e2a335c2d91ef2166c2674669813a1ee4052414385ae050a0bec44702fa2a12332c1e503d20272331cb551295195e28488f88cab109c541417d8abe05f42c884788ca30d9c1af8258847707e4141823a8c8b1adc34f45f183ee17c437b87748c8712e433c463f8b9235022e6c5d10ef21e641bb85cc8c7b249c15c463b8b82340231cc7db07c6105231bc3910ced18c6141821e8c3f0e0416c434d88760d3230dc241043915fe30d857f125e05844dc457f82ce15fa30dc95b146205744d846178d4e0d941ea4601856e044c08145fd85b20bcc2fdc23d043917e651489af021a241222fccff1a02117c67e45f58be626dc085890a8be7046408988ec8baf0e3c0eb45d3854603d22e8c2c90586349a2e6c1f5024e0b24693459383ea2b743bb423b86a20b6413f823a8b07347c2c0c5c11a4915f61c8847a8af30644052417d8abe05f42bbc49308f115ce2e08d4a8ae317042e28d528aa72cd42e28b1a8a9f1b5c33b454d829e050448444b58e1a1cec25a454984822992296c2c5096914963d986348a47142c20b4507862a14063bc84d58f3212d61bb81f488ef1f0c7928fd688d3108c20f84fb094a3cdc3f285ed15750d6616284a30bf61f943b98f0303ee17b41e743159f4a3c9c23b414388d212341e3837f028614042d582c9062a0d6469c8d3b1a3e109c1ec81b90f260dde1108a51056d0d6616485c5090a1c3439d8a9f0442087416e82fd06b10c5616485ab062a34e469d8ced084e1ebc1ec87610f8e1e4c39581031a3e044c15b4315859212143868f9704ba0c5425a84d4862b121439581050322040c2e287610946108c29887e501463c0c37383cd0c660f8c240829b147615242498472828711a424685ab02860c5469f8d270b8a12141618d570e1a0bf43fc81f4862b082c164831506ee3c0c1ec83cd07ca34ea1bbc7930fca129427d841f08460f3c0dc87c304421bf410e863305ba0bf432c8359856e34a218ac2c90ec2128c21187e5083e1cfc3b98f030dce0ddc27d810502062a7c7cb83cd0c6a18cc5958b271a4600f418a829106b23cb43cd83710771050e1e3837f0286140669f84d78b8235420a1c5ab0b460b240a184b909aa135c25a8ced1a3e0f643c982b705ba044c33c8199121111d67a58b2f08ea0c4227fc7e50fde1dcc27bc73b14cd135e69d84c319dd135626a8ced098a350226ac5c5098633d225ac4b9090a130c39d848919d1050e16485ab081a1d842518a4308461f94269841f0e7e3c0c37383770ca62f8c0828103079a18cc69d8cef09ae14c40a183f50d0610d438b88308967109c4fc83ef0ec112b6120805e891b34242e08d0e89170c1c1e744898b460b1c52182b707ca0b7451985cd0cf112163f787c708ef128c1f283cc88eb15ac23c446988c617242e18d3c88c7346c2e08d1687fb14d429e841e87b33c0c1bb83ce87a3109c20943bf877e1fbc3ae43bf80da1a421d9c50b15d50eae2e38d40874304fc022439f84ba3e321cec213056d0e6e10682b6872f0b1458e437f896a163c259437785921dcc3738f970bda18d21bac509084e2f3a1b9c4b905ba19fc33c431186ae168c188841e86a309c4603434d888a0f0219dc51f00610cd61628313867a14347954311888a246a186c41d1e96108c27d8bce860f13ec211841e85db04147cb819104ba029216dc3f3113d0b3e3f584a4810314c4040429b83be3e0a14ac23505d90a4e2dd8710851f0f0c53a427787063d9a0a9c3c302a503a624680e8846310fc490422f8506086a0ffcb7b175507e65ff821e83e309fc3da41ed801a2c92024c4e3009107860128fde83b316c45f641b78a6607fa029c5b700a506d61b68ba883670e4c57441b187263f820d7cbe11fa1069e1e18fae833716d44504199865a13da0cac3c50b5105de10e821f046608c47de4173865205420acc36f0a7e1082094c5bb059e080a093c2c303e903a62c88597091e) (ReplayFast.packedGroup 6 0x7740ef80fe87cf170447741438b5624c40a183e7114216c424648ad92361c52246c48d1ada03e46de8715004a2412246c0b70d76381c03586bf09190f9e49881430b6224cc49a84ff07ce22b249ac4f7100e2a9c38349338b5a38da131c263067d24c60a18039126222842d585b11c5924c62d585ad1db91b56036850b1ea22bd20a1c6d50966050a497c4310dbb1b7478a49278b8233620a1c5b1125e18b436a81570bca0f1c01c814308a20b1c16b81a3124e32a4218819312bd249e163803910961c8432185c90b823c544938cb6828724bc36a8039028622842e48e04828701bc31680390d7e050c32185c1109638ba38ec71d0ef124be01c85ad1213170477146d58b621b520bcc26d02f22a8236ac0390daa22ac4978dbb193e109c03389090c73227c3488638921300940158908925f0f1c2f2803908a203e44978427126218b41bf862d05ae0b1c51b4931807203e449784270ec216b42618d70925f32a46b5843115051cd6035892e8dab22ac36a870b8b8236fa36ac8ab00de0f1c01c80f90e160b1c39a87af0f8e1f0c39586fd0206041431a86330b8a14cc1ae86d503391cd639a8d6b098602dc3cd81231c091c2e07c88ab007224c4213870b0ec124c62d68e30915b13dc456492f8d22207e3e387db084e10541f183ca8113207c044492d8b5616b474b492b8e0e212a494c56d03a5249e35f8c9291f3019446cc25f1df501de164810500ee0f3a244c065147d00e62d780390912232e2e08e7c9193168c52383491442146479e836f0d6123161648e9690631704662482b9236200634884848073122401c47118e2203e46e386bf19f11c466ba86bf19d10c5603288d480f30194348404999621afc64640398b82172403c80390b5a1214395870d062a23e448d869100ca018c02482c91f2e01d4082431580f200e42d885ad090a1c342e085c908621d841f788d500ca018c0248809045b097c7cb4049919603e46ed40398b8a17042e4803911b22314242831505921cac3868823020a040c31a863303ee07d4299835d00920c64148882b10623d144008781033a098411683d9003e0fdc001815f15f501e62e084c300521c442d68761086223e418a8fd70ef21fbc34880791f2e2322388c029098617042e48039000a23642d5830d1fae11643f287c907e60fdc462871107b204fc60a84ad1971248639f879292370fbc1f48fda9227064c4b041a383460d8c485c36d04b124266d986bf19ed24160158d0d0d7e381a244c5c1012216c42d78e1d0122170401c85ad11f2236421885af06fe122247cc5ab11df16c471a44898b620c543cc82d70b8a1d8425c84c307de2354032848891cf235434888e188461fbc46ec9bf083d236e031869091b316c465548d78b82332a468cf13057123361628500919733cc35f8d7e919316ac77548c58b5a338a1f3c3e7094522f60328706812316bc04848b589ee13fc3e3848b89161292048c1eb116a03ec4558090916b03e42e088ab09fe3f5c6cc48ab89ee1212450c3151095219e39780c490cb16ac73d4863858e0ae242fc3f30a912176383883290a717046f2484d88462602425c2c5106911d628c8474909314647a548478b923822422c2c31df520fe1108a64906b1de43cc89e08f0b0014222841f0a76029227bc70d09ed190e0128a90812317142e085a30f6e1fb475a8e7d05fa20cc10e8f270b9e190c2514039812216f42208ab3083e157c00280e900721e12048c5b1012108ee70e88071cf9024604885c10b8a1edc3f68bd11d6a16ac2d682d7147a3abc1bf8eb304760b2436c8eb7172a1dd2419c2c30a0120762d68bd2900f1e643bc8a668f2b201c3ca4813867a2ce2406c025095515de075809c812316c4406841f083a157c04880a90aee1a6a406c5ad0846024401283c710261d8416b837f079e235425c84c109861f1c034873b101a12262e08d6f01f237042448dc2903709043ab4817827e047a409c813004a1704242870d0e761a44034881701f2299c6ec481794ce3632409c42315052046179821e901b20446da4359827e040a073cdd901f23632048c5ad101a1e1404880e706b20c323f5c70d0e7627821acc46f08b2111c21185c90b8217141ac87eb07961f1c39d870d10261afc7364813858a27823f5c5a31776318c7238e9b069a11dc00f86890f92363425c87ea86b317041fb83e5190632041ac8c62902303e46b2480d8122202e2e485c10d7e3822404cd6f01f236fa401c28515191e162d687848fdb17243dcc5c11c9d1e1607387850f721eda3f5c2fd0cf11ee63c285c10b5e1b6475947b78b821ed62d78e1c8f0b107c27d87850b82107c27d869f0db2320a3c2c5c118921a7e1fb8afa812316b4048806f0d3d1d163f38f1f0b9b3d8c0b1c163024102462d6806f0286039c04884411a0e308469982c9003e347422282d706fe173407c8cfb0e8a1d420bdc37f14910246002841f083a1a6c24980f517020ebc0bd80908eaf0bf410e469b800a1d5c050809f06da1a6a39cc5c11b591a7e0a185af1a5906062e08d308247090452840e7800a048c07c869f01d6039c3ab84230db604fc0f381811e9611bc1a6840909d6017411082410f0a1ecc39c8ea51d0e06e616181b88f6738942e18e028f0b0dfc16b87850e721ecc6cd8e7f09860b0c52147b38ec206e426182c31b1d)) (q (ReplayFast.packedGroup 6 0x3ecc65f49a59bba03e46c8499f8a32131420f84230ec1266e3a68120932b2b447d98c0e932732dc5cf8fb28113051c0028065011126465b684f8931b2b8427c4987898a2af418446d997c21b623a9c0050ea526166b980f91b892156312864c837f1b7c0df812b10a926066c980f91bbd1dbe67880f91a010226497876f011125fe032806919251936343864c92fb06845c0497b9d3625e60048f58842b0af45a3821492ef1894343867492df18940ca4959858e18024a6c10701f5056632681590c91251616c8ac7106b0d1412a47dd833217823a9c23709f2087410382051e7e0ea42cf83b705aa0aac30583028db33d0c54382350f8a0874103829f07123fb416c45cb858e3e3a2bcc171022a0aea27cc999046e081c7e7820489c73fb402344698b7e399221dc6ab070e1482216c01b1e650f9e7d9826d0cc90f662328f9a86330064255431188b2108c20e41478072051c18c831101f225ba188c039085a0c4418cc039028e0c6407c8dd50b620f646dc4319807210b46c385b1063235a21ecc2c30072051c41a88b51f4a1ebc6f44319858600e42168835116a3e943d78d9c862316ac6cf414780720f1c0a38bb3128a18b42d585b106fe0b5c7418e130e860b241ec8e81125e1f94186894d0caa330c25284a31d161de441186d908d213ec25c8f970c6a18cc21d84450de60c4412e867f027e3e44100ca070b9613e20a3c03909c60c644ac8201058e10b441a84ff0e42129457a810502be05840a3431986320b0c01c84f7106a22d427f87c70e4212943d7810502c20fb478883d90f250c662d8803906320b1c189892f16fe329c715875300721eca18cc5b107cd080601c8319081a055c21683c70fba16dc2dd8ec906fe0b1c2bc8ccf0346064c0328961028e08044b347dd80721f72425c2c71c4d0c6601c83190b6e16ec75e8ec9058e1b742bc8cce863300e47118e210b66389c16386dd0632329a414c7431c41138e21680390b5616c42d68d9f1ad2368c27187558b86368238bc25d148d0c66002870904ea0c622bcc00504da2a8418cc33105721e643908fa5020a15e41e7419785e217ea0a3c2c705721e643c987211f4a3fac3738f15020604141e683cf0c66065c27084810632051c21a87170ea9196e19882ba89c70b1c216895f10961f1c4128721079e18cc31a810309c60c642f68f970f3a1ddc32d87970d063c4441483371fe525d617287de92e70d7c16a494785ca251a4b8c2c90db925a60a0896911191b7621486dc92df16ac6f5496b8282040a4b4c6f90205194632889659fda0b422bcc4230af11c7612f8ef90e3a07da4acc5ab12b1256e28c835692ab0b743ce442d8b5610b249acfa51e4e2a52351c6a3079d10b62d8842c925b142c57884a4885b10b401c8e231d0600e4216892d1a76255400282c30c02108c2148ccf126a009c00d8e5518e214040758721013e06440824935926a2552496c955085a00e44ad85bb1d9201ac0108e830d221c1c33882c70fde1e6437c892d056d256e216803912aa01ac0108e230e0e1e6421680391d060b0c419895b056d25562d8895492c7146420f45fd84fe17f24afc2c50fd525564af8039085a25524afc42d0b5600e47118e831d8e170c72a89330b5a0b14764495b85ca39524acc5ad1d9125562d58ebc8fbb16ac711447580ca3242216c95908ea10b408387dc9287097c4aa47dd81f6250c21387af0f821f0c37b8f25094a13ec28487dd1a561afc72585c31d39250e4a18d208bfb0a0c2fe4959807210b423a80211d02255e03589f892ab0194044c431032602241e74953800a2bdc3d58664929f10c403188d488eb041c21684749293170c66848c9804e235223ac5e5007203ec4a4862d1d0a170c72085b10d7e384c4a68e8b08ea23224a6c6551046252a4a4c039128b16b474348e191c223524a1c6bf1c8625062e18e8e927b170c742442d820e10b421387af0c0203ec3e087c305860b1c37b8f25094a13ec28484270fba16c42d68e3e8fbb168c1a48a470d6209743ee493b82e2046415d46018ec20f3c3e3872b0e761802216c5b1085924e60d68f5e926337b42e18dca885b24c401c842d1c4115362a68c44926719542804931916a041c07d803916fe38942e18e030b7e1afc0fc8e291a120a0c13f8a3d00420b64473834100c609641388ca6925b040c08984a2885b0b0c08380fb02ae00e440384ff0e423e94251810502060f3c25e84bf022610b4482c79d115b2f6c04048658b8638923d6c5bf1c511cd62df8dc28cab3e94793848a8a47008425543ed8b5a3b021f3c5ad1c4d08ee12f8790807316c401c409180da142c783404980da148a01cc039047616ac1f340398476012404880390e6a19542da83ec8e6b16ac0488d8b01f2375c0488039115a3a3232ac0910b5e39ea024c23b0caa00a4048892d0b5e21945418fd7084610a43f287ef0b921cfc3b9869105da01ac02446558072024411d85ab1d1908ee2d7823a87df01b4230880d160508ee0488039047619541f6ce790e221c541f783ed0f591c466c280f91ba5195648284270daa02442e4891b0e6a1c4211dc6551fae3c9c2e0823a8cab1954482c5c1012200e474747b79ace03e46db41439ad603e46dd4091920a16f404881430f6d241604881430b8216c470e441988c21062477c795057522862308398891b) (ReplayFast.packedGroup 6 0x39ac5d689c8853712f42618fd70fde17143f28f03079a0fcc3b08477020e051c002850509ee0a6c1f183f593a23ddc62643e3828e38345d689cd139210c4735429b88ee130c3b08fd70fde1f9478183cd07e613dc08380fb028e0024002865305360f8c0ba83f50db226321facf7718950f8e00482cb0a9a382a14dcfd70fca3c0c1e683f50fde1cec373873f0fce130c16385310c6a18cc15c81030d321a5c35c829b02160f8c2ad454d8846051c4b681791cd210c465e45058b9212f608380fb028e12f4282854d0b061a6e4e885ed9c5216fc71245838bda22ec72d454d85861fac3f782bf094a128c28484c51d85141652a84bd805a160c25e8583028e00240ba8653020e03ec0a38005078e0dfc28282c712b214c416e85ed043a08dc2a645ed8846051c7018a4902f210c465a454d820e0b5c51e82410a99141634d8e58897b0b0c30085ed096a20cc3f787c7057e1c8425284a3079a041408185090a0a12f4240811312090206040879c8bdb0b0c3f587ef057e12942848e528b070b9432985310012170c5214531858e1e6c4ac87bd097e1e643c987211f4a1b9c0828103079a18cc2988481053515d624b82c08a5f087c33b86790ace15f221ac22f05b10dee2f082c1855a162a14ec02b169a238201ac1311a2500b614e803502ae00b4160880d09090bbe2e08e9c858317040988d54857f1f1c3f7848a853b00d401680e30b9200d2071c5c11ce100d60168bef02ae051c0718e2b006a3b340448fb319ad09f60ab8523045704c46a140e3805a3a2c0718e5d10663e94793848b14661292071c02d009b170c769402d81c60134016822b009a00b428684a50fde20342c185c50b820a1474d80951b1908ae0ab84c31fd21fbc40681310b05038e026802d0b921704723404d939627a40168f21067a143425283130fce1fa43f287ef057e0b043ad883b1e061cec406816f0d420aec1bd833d0a1a248c37885c5079a0f3c17785c112360fdc1fa852f0f4a1e8c4c487050e2a01343f087810e1e21440718435045609f436f85ed0bce15d414e817e93d3172401649cd935238324a3c5c11cde25bc73047cf928e397a03dc7cf0e120d5c29c807a905317243c2480f93d238223e7c275140d1e162e08e6c8dff189434386468d9b171c74445278a4e3b3a34dce2717ce13e2293c5c31cb1147e6d289391a8104c61428f1d026105f60be8356826301542198381069500ce4078a551cb500b6016850d094a1f947818147000a00cc09887af1d022f6451b89cb09f220a2098c147000a2f7c2938ec709f2170c72a40338a1a12943f28f03079e108c0ab814700120014186841f0abe147c2ca86cd0596295437f843100663ecc27c8cb48067143425287e51e060f3c0048423083e055c186855f0a3e1b3416586ff0862164423c83cd07e6051c019869b02621e1413380cb04e20aac12d85df0bb60d2c1958fab1ec11bfe76585bf1d8d1b362ca850d094a1f9478183cf028e1b347d986ff0862330c4e18cd28dff3a0c4e18ec88d9b143425287e51e060f3c293843100661e1412e86cd1c26270c71346cd8a1a12943f287730d9a07da293ce831396388a016c02d0012051c0ab803501c21bfc16585e50a4d1bfe28683c706fe0b5c52286cd1096384a366c9cb05923a1a293c14709c2272c71285bf1461138674283fb8b7e3a2201ac9c904de2732016c40d0bca143425287e51e061dcc39f87e90eb61bac0ab80fb020e051c00283cd079e0c341f98423083e157c28f85270b22165429c89c90c12097413a8479015200cc5098065032605bc016808302020cf400e80d9027e016c62f40339986272c653402d805a00cc01a810103e6064c653402d890200b436686ff0f9e10d41fd819309c2040252ac5c30b8e3b42529cb671bd627246dc4a499caa2e644e48e0294632fac5188eca94873b3c1658ed094833b642df8ed2947f37cc1ba8dea946f3afc2e18e52946714342858ec4946327247144a2f9a8217046a94a2d84820232515c50d1d8928a66f887151d8528662e18ed0942b239c5098069192d284e03288e68e6b1cd46df4a119c9238041768cb0941f09cc1a08258941b00145dc8e4509f23852505c021141301ac383464f8d92193a503c4470c1127ee2e389fa87370e6c0934a0587261482500c33d127527ee2e18e3a93e72f0430449bf898a2af4416464f8c9e19241fe89be93df131417486711f321d343cb812102ce0c223c3c2e9098a1e1a4f6c0091ef927ae3138f5493d32e944e48e668ef70f3c3bd87bc93cb3d6c0b7443b8d9210ec58c49e38d92193a4f0c34105b1277607c8009139209bc4b683a9076209643af834a93b32fe44e48ede93af006c0a0811e93ab248408249d39b9a03e46bd49d1800a29824e7c237040927361d483b1069609624d3c2c309691936312864c92db00144e4826f07620edc4d34947973e2724702493b804e251a3f8c01b12da19c47cc875b0f2e24ea263c7f1098d272e1618312939300141378f8686770ea42ca83b106960cea4e3c509161527165ad800509f235ca4e1c2c7062527060a38978937f13bc25749bb8ace11ea234c4691373170c2e38ee488d311a4730464d8d0e1934324853f095d26de6be80f91b9d045e08b817093631c6c219499b80d200840d6899b0ce126be286833d127301a449c49a9975a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138603483978042239a15ac73b1cba38ac1cb8ed683bf3e4c7df414594a2037203dc4a30fd220ec0ab82cb0b5201ec09881451c56143419e86a10c22184c3ac8d110c8a34320a2c4a30fde1fac29185d080f7128c0ab807b026205140ef8069004206b45098813195d077e3f7873b0fd21d6c0ab80351916143419e80650af2284a0a2c4a30fde1cec3f4875b0ec21fac2918423058a325420f8d5900ca284c27d8089867a15e203bc625056900b6044814503be01dc0168089028a1382016c145011201dc01684bd028e1e943d1855a8f4b001427c89d101f22d9a3d1c145011201dc2e384108cb31b24304402d81120514161802d028e01dc20885c70ab6269c3f78825094627b432c86330f01077e0ef802d138217144d247819b4603e46f7475f801200143af89d089c317142e08dfb01f236ba208cda501f237c2044c02d01121384208469b89823f6a208c08908210f8e2e08e8e853b1b2413a860882bf0f9c6664089800a00240a3802d02ae03ec0af875f053a057c34d83e301121d0c0a386df8b92264a1f1c02d028e00247ac869b053a057c0f58147000a0f9c1f184c10b921d843e7842919722bcc4e443e383d60f8c015871513b10a760af815701f600b40a38009000a1d7c016829d02be02243c081eb028e00247ac86de853b00b40af815701f6051c0048005053a1d7e27c8237111e0ec4103875f05a90a7601681470f0200247ac85c5000a051c0af83e70f0207ac1f1829d00ca338458389c88f03057c34d87810112051c00283e715fa13e23c0c69b02be055c07d81470f011e5613786c90c051e0600284f913ba2f7a327c6270c9d1d4e1668f6a8d37057c0f581470d361d4c04485c70d711d4e0f585c714911a6e016815f03d6051c34d808900ee2fac7d98cd48d3700247ac8a308c03342c5168c4682bf18040af802d028e00242e285c10bd73d6471d415f8586057c3f587ef0f8e17ac25146018d361804016814700120b0c3f587ef094a142c7ac87519d8616fc75f469b916a18060048147005a17b67ac85ec82bf0b0c3f587510fde12940b4815f13aa0ae2153cbdd050a01540468257068e08fc15344358d6a097430443f59e862f8411a87c504ca10d20a2c14507ea00b4270c1470b8a17044bd43f580ee05142618107005a051c2e285c908ee12143b080fb1fae108c3f28f03079a0fcc27089630c02109c1fa46019c66274473244e18e1a1cac00282c3134e049c081883f18b505160a2841180ee13820a2c14500ee104401944bf9c521fd47134411820e051c34d414580ee0b0c0a28799056e20cc17482e51cb5051616186010ea63c843908fa51e4e040c08283cd094612940a28481097e044408987070f3a104445647538ea601dc790802d1baa267c7444753805a041c07d8519083e108c0a380090b523d644ac87610c4e131476a474d8b8239823a2c5c11db50cbe127832e82cf1d340b381208e1f00a426182e913de1c140b481650f2a0c22382c02909861d1425345cd8b9a1f9a378c5c50b9220bc73946df8b8a17244e646b99c062e647d98cb48b07395c2df8e5a8a933b542df8ece85df28b463a41439c4e2f9c7d98cd281cf3df476a40818b8e3b0a03bc9c1005b00b403b808101ce051c1778985000a17240a189c501f22dd427c433f8f520cfa177c02d00ee020407389810b9212144d381439b0603e46e840e79be603e46d3408180ee02041778e8a810302040838077028e00142e484771fae1f947938f03079a0fcc07381430a923ddc62745498db22b9427c41439c1e317412587dd00bd039e2e480771066038a040c077028e00140408e2b1da62fbc2e184f91cb9020603b802d17e20b0c300804d1cba20cc3908fa51e4e040c08283cd094a128c0a281130902152c0404077805a01dc0a181df0b82039a0efcdd501f2361a0eec1dd03bd13fe2e089b683bf077c08044bd9b7203e46b441438a9212f42c18077005a051c00286b901f213fc1ba814316d213e42e48dcc8d7301dc0168147000a13fc1ba8143169213e42e489d289ff17242e084fe8b070b0c25e87eb0909152625e88b500ee00b40a385c90b8213fc2a485e5028e20243a989b689ff13fc2a4c0f9000a373c4c8880889ff0014404880f169e13e225ec077005a13fc25e854c89ff051c2848375094a13fc2a4454d9b3a03e46f444bd805a051c45a85490bca12f400285c30ab6153407c8b6709f236e22adcd7901f2372a2a6c7531ad115262a48a5301f235a45a289c88a93367c07c8dea897b368407c8dec8537139433c428985f20a2410f41798b863b1a03bc54d097a3f5c01487ef0d22130c03b829b020e03ec0a380090ec216a40bc862505d905e62e08e170846051c002817912da2834218895309f232c225ec0770536384c5d98147000a24f427c8e4080ef0a6c08381470a9a12f4261802908ee3f5c3b087e50fde108c39f87731e061a441e683f300ee156c176c5c50b823a6a03bc3cd07e607ac002862d05920bb403b810318221524508455b801200142ad81751eee31922adc0090596392225ec54d053639042708009028e05d474382c91766041c07d8a3d0ab612f43bc8823153e3e5c319822104ba19fc11785dd04b23c6c4f0455b8042006c68f8a2d18bd153614d85058b9224f225ec6550e0e24d474043f587c600141fa43e39c1a) (ReplayFast.packedGroup 6 0x374029870f016e00a40168241011a002c0068a1481bb051402980b702c611dc06e416780d2351206ec7330986037463f82a702cd03764d780dd155630920b3c6bb00d230920b1c14500a61ccc05b84c3005e06bc120821b0c36023416e899b01ba18045908d490bfa058c2d686870c16178424d8c0b0556301a0b1c73316462c7c2e480290986351c7eb86bb058a058c3f74145878a02dc02984c302ce06bc11b8fb5011a11dc27081451859059e1e280b70596014c0b486bf02ce11dc1154169878a02dc0298029098600b4120861b011a002c16e800d13363f5c50987ef09ee322a01ac0b700a600a42618157026200d416e861b02d211dc15a822b89c230720b4c16900d230a46ac81f587ee0ab47f441699f3209f428683f71909059e15a84c309c23f6c1fb8c28806b055c4cd80dd006a0ad46ac40b7816e014c39985c90e1e399401481671c1a16c450989a882cf02dc02987330b921c3c73284c3056a13dc1e287ef1fd21bc473a41638e5a1c3439d81f503ee058c15c829105be0b8c19983b8816f014c0b380b70b5a1ccc329894682cf00a426182e502ce1c140b4816511dd059e1728029098619c47cc8167127502de02980b705de1ccc01484c31fae11dc35d87e70fde08ac62a42ef816e014c01485c905de11dc50982b5188216c44ca42ef9052014a156c7e70fca1f2c78183f106220f2a13ecf99060e227a115cf630e760b940b1c163057502de0298733045609f4156800d196e02dc66d42ad80a608ac13e87330052130c01682ad1fae1aec3f387e50fde01a47b18f0312be0f341f982ef0016169436f8e0519520b9440b81ec85df172468c42ad8e661724731427d80ca1aea115c053005a0f140058029001e0034509822b194a02dc656422b856a172465e41518b6213e2044c3c5105d014e0a8805302ae09f426282e913360374044822b055a0efc76282a71a710ab626282e901ba006c15682a70b7e34f2156cd43145a31e2115c3c5105e08aa044c4c505d2266c04482ad00360efc7608d39137e023411b8e20855b0ab44df89870662015461181af1a11022626282e9133602244f789870b9a128a044c3c5005a006c00582ad137e261c044833100aa308a156c2ef1a7d09f60a8805302ae041c156827d1daa16b45148157078a3df476c81310a1a0cf428f427d80a60544156815704fa28a2156c021003635045168c7684fb054402982b509c238a408b8d40842b03744cd8d5a83bf16c40ca415180a600ca044c00f097d01ee34385ad0482086c30585e1093629ca029c07b00a6006c38a405380a6022403d81510e8631c41208715011a15e20a8c6291eaa28f4605815115ae0a2413e871482a3001c120821b0bfa079c0f4805880a7041c03d80530e2a006c01080270d0e16b40ef8e031a2e314c125800f040e277c2f082bd0812054436e805901d632d20efc053011201ec08380270e8614c472a405380f6077c3a18af50e2a1f94013801b1e06380c72a8c53079e092c21480531969077e285806d03be2bd416287150fca3cac1f6801b0ee61b9c19b8333172e2e6c0fa81f70c660c5c14883b883bf39640138714822f08dc046408980f6045c0ef850b00da2bd438a87e90fde006c3ad873b0112156a0efc50b00da2bd438a87e90fde009c3ad873b0112397208bc07b00da142c10a82ad03be045a13ec02100362c6c61185fd1e15077e2d681df094a09f43f742ad8a160cd416287151e56008419880551a85045e76b833d0fe231d4120821d05ba037415d87990e46045c383421580da0dcc10a85ad05590fb60138974855b077c1564373866a0ab638a80271cb9085676b8a011cb10666125800f040d057e16182b680f701ec293862917b2057c2d883ed1c4228dc35e8d3900d2008429186710fde20943cb837282bf01ec2938bd9055a38840af8e531eb2001c27c415f85ca009c7ac800702be066445e83310efa1e6412d82b704f60852156c07b0a4e2f6431481070a9e28f41448d3900d2008429186710fde1f1c412879706e63b043438bd9147a0a2469c86290a620f342518ebd07e612e44a7860d0bc219e466682ad05f21b021b9c2c50c66128c1b982b685130234142828917e518462e18ebe8a9f01ec51b8527878a20bc29345318d0e16b431486c90dfe01dc15e853105ba19dc33c86e109ca133a298c2b70f1a1e6412e8fa513e5149e0fc85b10a4e153c2984579804234ea2a7c2b516fe1af42708d088a632f9c35e84e11a7d149e29387b3056b0b143f582be83f30f147ac41df8d0e189419e850d1fba0c4c3f487ef057a20ec39d807705761ad416e854f0d390666032893a80f7077c03d8ec50b5a16c40cc82b5057d077e03d85ad0b620c4c4e5884a80f701ec769807b03be0cf47ee89af0fde34f439d89b083bf0cf47ee87ef0e760aec1728e5682870f14005407b80f63b140a1819982ae0afc09884e10e1a1cec5338d13166e07e451e81de8287194c15f81950e1a1cec3128a671cba009c17280790a62050a03dc107078e143419e8fdd0626248c3f487ef057a1ad441d873b0d420aec36b82dd00ee0dfc03d84b90226046433d8199123e24445d788f680f70c4c15e850d067a248c35a80771fba1fa43ad816f0b860b1c4e5807b1c621844731407b878a15e403d8611846e05122bcc5c30d71156e71581af18f1)) (q (ReplayFast.packedGroup 6 0x7a40f280a304ea191412e800700761a845908b111652109c41786b88d4306943fa870500d206b449c864b09f63d8c01886c105ba046c285870e807707a40f280a304ea069412e80b10e0a078c0f3880f00d206b400187730ff600ec5c18acf084e0504479403b80d21c1401d86a115a500ee02788190076109c5cf480f809e2c845888b29159601b4213803a8ebb0cc43ae80308ff72b6c5c2881917411fd605887dc8a9f003c2a747dd8e0a00840148b1a8ecf006c0108aca8677094c067416d959e1d9c5bf4115804206b40b6410f8b1a167c08783310fea1f72087c33b0fa21fc405784fb0e0a07a40f1810f094a1fbc348802700422e3c5de8b14821f166c2ca84af0e0a078c0f384a50fde1cec34882bb021e045447b47f5883a02c423c47f183c607943f846c183d2079405185270c3e094c36047f1805a06223f0cbc70a12105a3eec58d0b2a146c01847d197a217045e442ef85de1c0a36bc1e903c62ef436b47cf804a1c1a382c04f0e0919160f481e50c89187e006861f03491f1600386648f530f0c7a947a784ba3bea3d2c5ab0c111c165a285c1169d191604f861f8c9e1992293c1e503d2167228ec26f0a4d02c60f481e3177a187c32240438e0a010a027c04f01620f145d9851d01f200e419d85c51eb22f0a28ec04f1766078c0f385c50b922f0c4d98b8e834b07a40f2800d013d02c602781e903ca2edc0588af7123a2c540358bb3004a11840d2809f0846300a0d2caf7001a00545698767176102c60278bb70b1a07a40f181e50b2a019c0d280f916c614740c9850b006222bc49f83310f1a02c448e8b14834b013c0d286d316c506960d2875d8b1a16540ab851c834b013c5db81e903c6079c0d28b630f4a2e3c5de8137162a12e43ae87e90fae2eec1d9c46507651e960278bc48213004408447a396ce064c57e478d8ce21bec0b740b583d2078c05a477d89f63e623b3c59b0b3e102c3fd47598846227a37fc5b1139d1af623c8f4a834b078c0f2818882b710fc0d2412f85862c42027c04f025e056c00480f900721aa67ac833a82b71d640ad465b9f321c1c27d87990cb600c20adc12f0dfe013c0ad89f513f9056e02786ff025e0cec4fe81e303ce1af417e813500723d62027c15b0d52013a3afc4fb00611aa62c681e903c6167c2d4cbbd08f1013e097815b03ce078c2cd858d099a04ec3be80f9067600e416e86bd005a1d9c3af841d1e9616a427d86a9094a1fbc39d82b70e82013c12c4767825e079c0f1859b0b1a133409d877d0b2a03e416e851d00620cc415d87991e4e12942e28b710a162fe237fc6ff01f21df437f812f13ea245237fc33b0ece1df419d876703c6079c09a82fd06761d9c2d68627032a16342ca851d00620cc40f381e3026e12e409a82dd025e172437f8f1e8ecf04bc01c89ec82b7166c2c683b703c60ea40f384cd060204ea097c76701f2056c016833b001218b4097881d1efa0cea3bec59b0b1a078c0f38a388ecf166c2c681e303ce04d409b84cd05fa241a3a0c2c316f9056e0ad874101f2078c0f281e7026a04dc16e84b9056e1e6479384a709f606223acc1e303ce04d4598813682b72d9c0ad8741858e2f9a0adc3b1076e0b542ca859b0962078c0f28961136a05740ad8f2a8677163419d4733976e0b1c5fb472d8b8a2b8a387c14115b11c16374864a8daf1b5c5c947018226046447540b5944a22fc05a89aa8dff2e7c2858b608de307a40f288f48dc3001c2d446df88ca2f4236bc5c917911b4e2c681e303ca16540c481870692146a360c3b70776265a35ec59b0b1a078c0f38009026a04dc17e84cc809f0ec41dd804e86ef0ddc0f746a1804201a4422464f8c9e167c2c681e903c61a840188f4b04a6033c23c46b9966617a62f48f968d43193c20d830c807707a40f181e7113e000c3b9881903e62c4c59e803b007a06b4451469d89863e62341cb1b12722d12327c3c70c27167c2ca86128c8b1d9c5cc461f8b9222e230ec1470015184e54e844c8c0313ec19880308bf31e9c34145f58a7a12c22e6c5af0bc115e639f896a8ab70874150821e8a9f16c4463453f89ca14fc1e045358a6228ac6f445318a1614246f945118da61c0428845278b6e081228fc21b05fd13e65f9821a84870994121820489c31bac3a041998b62066225fc31b0c3d0d6e5f48f1484c31b2458c86ad0ac214d428e41b7953e3e5c78a81050c6a0a441ad82611eca06da204c5f50bf10efe29a856107810ee61dc850b0a1a3ab21dccde70a12378a1b9c0171f990cde485818685530c9409a42798552023c13c40d3819e24a406943358a823e2a199c0670852105a18bc35f05a10c467b883db09ca3d02183c44107b508ae14f822a85df3d3430e42e3857a3caa16fc5b30c9d0ab66a5806319b90a762d9829c852b0ed414a40778b5a01da144c5c914a909f62d686fe8457063c1c7828a842b0b0c2c941f58b8e33520efc02d028506be0d5818e82d313ec0c741638866023402a80dd07021f420a2c27b04b504c636486aa81bb0a145ee88110511014e24d82aa806b037402980350e661c3c05bc5c11dc900d606e80530e1e02dc01484c302ae00d40448131042a0b7430d814500d2356c0fa8c2a828b3e6413e850d07ee321a01ac0dd00a61c3c05b8145006a1aec03482a708ee30aa01ac0dd0c56077c01a4145878a) (ReplayFast.packedGroup 6 0x182039c7dd014600ec01483c30e0a078c0f2807300c213ec0c5841f06622edc383879905720c24399811517f101ce3ee803b0d4e1c12027c6910fb6106201dc1e303ca028c057818900761bc420f891d116500ee05181e303ca02bc0c4800503160cc401483c3009e16341db81e90762167c2ca83a9007601cc04e805108960974089847306921eac136825308420b4403a82dd0606147c15d87ff059608843c9866f0ee601f40f78a1f015a2c4203ec12f00d61cca03ac1e3076e0ec4168804f0b1a166c267870503ce102409780ad00fa02d2039c03b0b3e163405786bd116500ee014891d0882078c0f280a3015e062c0f480cf0052094c084858d07520a141a480b108f600ec478895d0e0a050408c403b805216bc0f181e5014602bc0c48109009e16342cd84cf000a0f0c38287ff059619ec04c8f710bb205ac01d811900ea00dc039807115ae130c4a840758232013c2c6859b099e1c140f4812d03d2078c0f288a900ea22c208cc04f0b1a078c2cd84cf0e0a07a40f38165114e229408c88a282cb07940f3807300e2237a01dc04f0b1a166c267803a8227028c1a48bfb00d6019c05181e903c607941a48b09166e0cec04e406180c2059405780310662044c79482bb1765044e38281e303ce046408988fa82cb1fd416741158b7205d2087c5bd13ed02c602783b703d2078c1d48bbd05fd018603087f5005207940f480510e0a013c1db83b107760ea43358afd1f32239405789a117ba0bfc52f40618e0a02c40308021163501860518061069200c40578f9882171fe401f4061809e166c2c684cf0b1a165428d803106621c1402783b703c607941d883a903ce24944f3898f0216297c17f814101fa292c0308be105a1028e0b281fd0162028a086c0110285028e086802903ca07a4028810f014617140b640a3805207940f4810d00a2043c0b280a2821b05940148185002a043421180b10aa61c140d281650a461f6c08a8bf917d611847cd41158e0a00840d280690e0e1e6408a85230fb617145ec841702c20c245d941a582ca07f20c2c16503fa043c0b2818501621714051cb0701462cd20c2c10f016205b65b387a3022a2c6a0b5c16d02d61c120b6c70503c6079c47e416b82d6046408988e882d71c140f181e71202042c4d1407d8e0a078c0f3807d0e0a078c0f3870082cb00a42d7802907861aa204cc59b0b2a189425840619e562b4a01dcb050e0a013c1db81e307620ea40f38af705fe0b541638408805300a401687d0805300a40f181e5031200ec04c841b061a1f42014c16500761f4421187050b3e165403084570c3e05ac01488d482d71f4401d84230e0a2b5c00d88d481ff050444686f901fd01860b6806108162fac52d809900761f44327804f0b1a07a40f1859f04b22ef4198868308f23d72030c70502ca07a40f380290d221f1c0b5840b030a0fcc0308241143906163e88a93007505ae04c8165078a05ac16581850fa105ae0d2870500521f440b287070f32102c0b583f715c62b84567882d15a5102e04c85ab078a1aa20d2c165013216ac1e281a50d52167c2cd840b0fa20edc241816b03b20fdc45b41a58fa202641e282cb030b05ac1fb872c82db1f4401d870516ce00a40b2842303d2079c0b688ff04820b6c030416d8fa22d9c0b288cf02d71c1401487d10eb200ea0b2c10f02ca02bc018809900761f4421187050c3e149c5668b5f02821bcc5b783b1075202241a5416581320f1401d87d10c9e108c382806500d2043c30f86650a4e05b40588acb02821bcc59982cb0aa5043e05884d0813305ac0c280af021e06943e885950b3e00ec22785270b36026431684b708461c140f181e702821bcc48f88f702ca2d7a0d2cacd00da2b620c2c7d102d600ec211818511a902662ca859f0076113c0d2844d0132043a0d2c03b0fa2193c2ca859f089e1f1422681a51ea90e662848bce830b1c140f481e3004e006c0c28bbd15a106962cf85950076113422787090fa20ec41d4834b0e0a189c5df803516dd06163b3870482d7167c2ca803b089e187c3e8410f8076166c2c681e903c607942cf8595089e184c41b80050139026636981850e1101f64d6810b120500ee382810f007601f44b18b6502d62c5c20f841d09f6116404c416b80761b5a051c193022901f601d8bcb021e1c140518af900ce02c458b802100fa0d2401884fb059d01f601d80b1162e028c57c870503c607945b281ad0d421c1401d80b1162e2d940d680211796028c57c80670c961cbc08a807d02d5045638280210ce21bec08a416b8dbe0312051c03b17621c141db81e903c607940f386f101460434009800d01621b4c5a1874115aa2c5c5b28141035a23b2086c1e903ca027a01dc10f0076258c382841f016213ec057810d161e00d458a410d8e0a0084167409992720e641988144807700ec086860115da19140d28098821b00ec0b5810d08522da4300c02d0da505ae05780670fe22da2086c0b10e0a043c01d816b00421a443f7859b03c616540f384af0946245c08689da82d7078c0f28b0f069200b40c3403b8fea00ec03287030eb602c40b58429062905ae03287051642064c08ac1ad02d6180408a46a1832624da32cc5b30cb100ee3ae870503d20794058803b0b3a1a8201dc0b10eba1c1401d86a195fe2b9c28589388077043c058875d0fea))) (q (q (ReplayFast.packedGroup 6 0x108c05c8141020225ac07280051cc20c1c65d40e5857a01c401f822106e638241618e4681731fbc34887e90fae019c036806b082613f428187e50e7e1f9c7b18141020225ac08f811d06aa0de40de82170339010600f87ef0d22130c3f38f630dd200e422c85c10172019c036840f00d6116c22e85c90282047c08e8379037a1dac3b6878b1e8a1c4c07b83f3085a010414b80e481ef05043f2873f000a0f6c080896b03ba0c2c1aa835d033a15ec0bf80f701a2346a07bc28d02821f9439f87e90dee1f9c374802f01b21264028803f01ee14fc14882290532066c2f78e068173170400f87ef0d22130c08387e71ec61ba400f8141023e04742ab80b9025611ac1fc847f008104ae1bc87e302562fd40de45618c3e32aa263c42b00ce142478742a385462e1c145437b86f6176a127c2c7098d049612781248aa3113c74382c91c25131e1618e388877154421d433789863a22184c309098a130c72d42eb85ce0bac19b447d9b9e17046e5433f867e05fa227c2c3109510ee26c83e108fa0c5e26386d083ab0e441c186ac8307158c1c2818303a909f635885610d5909a62c78597089d04c631386c90c2616cc323832702620d9c1348073068e1ab412d8391008d079e06b80d105460ec2098c6590b661b2430184970c4e191c098827d0d1a10ec29b807c826327ac00385b30d92180c31386470c260c9c2ea8621040a04c42b083170d5904c60988b190dc6079a292c5250571100e162825f0f123c4206fc40301be13c402d40af814610e421e80b5015e3d2a17cc50b16150bce17c82f300e5056e21f85b502b613b41ef465b8a1a27947ee44358be610d43d08f96816316dc38480b11519193e6bc85c11af90f962148bce85270a4c0fb83e50ef23c9c250464581d6034a25fc3ad04e212fa2a1c2590d5e150c3cf437d827604e407c81d481830df4060423d847a080a317cea70056394230fc01702a118762c48597099d185621c807c8c27189c2d989e28263189c09846018462054c2368b9c8bfb19e433b8387137517ce1648f368be301943c645d9820a064424f818c8ba73dc4306849702a516a626484cb00f9032e24980ca8b431704631459f9832307c01a8c1a87cf0f9c2d2861c81eb03d42c88f8a8b3717046a2459980d63bca2cac0630032036c433864a8b1b06ac25c813c830b0d7c0c244f389e6120a1d3c2a1076a0e9c08444ef8cba18ca14dc4ef0535156615b892112d501861e1840500222054030800a8aa7112c0fd453f8b7a1d9415e896a8a67063c0c483631efd149e2188f388197032c2e9452388ca10a47cd451f8636096c12c8fab008d147602f8a1b01bd13e6137851d04b2095c1048f7305420ec2271c60706991346218825f0be112fe12c8257068a0d0425f44c18a323e2225fc27f00e512de28b81c503110ede032867087270a8c7e941bf87260eda060c559018218540df435d8a660d740ce44ad86960e0c12b44a987a60dbc7ce449d89ce01f2239c36500e5115e164887688370f142b0851a826f00242b68565026d10661b0840b868e01ca204c8770c5e224a1e0c34b07062a321dfc35d0d8d0eee2008598876f15bc0e94051893201421d8c35f070601ca1d4cb9d0b6a2d5c04c815a869b212428c834905a509561d783a305160952066c1cb0382033412d8f1d06950cee73682c51c8d0cde2608d8686230ba41728c5a861b15a426643099af213046c042998dea0a640bf42d98b923692149c73d03ed0a3e16188c484ef172429a423d875e0ed416a4031826e04f4278803084730d0419b41fd847208f403941ef83de310c1638c4a83df0b0c1648c6483d301ac2308cc083cf0d7c03940298052138a0f2c0290621078e014853e834b00a41df4185805212fa0bbc02909f10546014815082eb00a44a2416d80523eca0b5c0290bf90596014834c82a700a4254412f805205da096c0291f7d0496014849c823300a4563411580520a4a089c0291f2504260148bf2816b00a414740b1805209da057c02902a502b60148f9e814700a43b4409f80522dca023c029008d026601485a080fb00a41e0407380520b62030c61b095a049418f8a1a80a3024c5bd403b826e00c618f815480531fd4051802903ca07a40398051002a027c211803b0d221f6c030807d069200c427d8417176d018601481e503d201cc00a809d04da1c1404c806105ca02b41618b7680c300ec3fa87070f321c1432d82bb09860cc43af8060815b028c01481e503d201cc00a809d03c60b74056806109f6087c129818a813300a40f281e900e6005404e803b0fea1c1c3cc83b704da2d0c38281e303ce1f7c15c85f3013101ce056807281330cc404c40ad8e0a00ec35d407d807601f204cc77d006101d61e1811480e71fd405181e303ca018427d818b066201cc01d802907861c142cf859500ea114c2da87070f322f645d9850906122fbc7ac8bea80fb1f845db407580c213ec7a581e303ca028c03084fb03160cc401d87050b1a07a42cf8bb3127616a45cc407380e601f403084fb00e901f60f481e30dda01ca03ac41f123901ce01d87050fba01cc03a80a303c6079427d818b083e0d245908509166d01ce3ee80a303c60794039807d00c213ec0c583490a122fba03ec0a300761a443e6840d0da600140148705007211841ed83f309860fc203acf990986) (ReplayFast.packedGroup 6 0x191a0dccc3b1bda14c45858cfc8187030c2d1809e8187167404f85d30156185c3b882a700c206e416285f91a0630fc03580c2837306e46ff46179baa17146ee45ff850607f22cec09f0b461cd2297c2dd08bf1894343852e878337cc0ddc5c11bf906e62e28dee813f17fc2fa85d30372027c06e8616813f18c4070859d0372174c05585e5013e1974035806719f2341425685090e120f04198836506c6015c22f8593154606ec4c5465d8b8234046fe84610c9b0094323c5091e1918c60dc85f50ba603743188617815618042e08df71a02109c30b459d8e1606e605581b9147e174c2fa81b901c236e4055809f0a6237542ce8def0c8e2a6a2cecbcf0b2610a42ce464799fa02ac6f6805708ca222a31cc7db066506e66dc85f50ba602ac31880dd19fa01ac6f58dd50372357c01089f88373109c3ab8221037118c62fa86130ba5188e211829c813f0a142198f1d1f56027a30bc0250c71185616280c28c27302c08f8a3d00e60bcc318460180d618ea2ffc8531bc117d62fa85f98b7e17146f645f59be217046fd45ef80361f7a2edcb8b16f117562d78f588ba715e423e4491892207ea2e7cf251119168e2d783c31eb113c620284f08b3b0cc43848ca08b270b14795457b841e084c2c9420d9dfa08343ef45798b92170c6f64371884e0dc47d486b5057a01da2bac023141115be21488d4826b04d45378138874304e411083a08ad715e43f244f18022017c0a5828689db0fdc34d438d8d0e0e344bb40ab815637a21dfc22705ca164a1c6c679071a27c417f435d878a0b2a10dc21b14e6182a02dc4f109da016a0ddc35d03760efa0d8c2e705ca36aa099c133036219d224ec55d0939159e2e485508ac33f9c0c7455b8b823162248c42308db105c7a78f94881f12445ce428d802a029203fc5b5051a2d5c03f860486df11b4207407f86de01fa2acc41d0132107a01dc03b0279060e0c18f4a8aaf0b1c17285588a7f1eec7b989728a7300540a1451d8026050a27cc00500723dc2247c43d0c290f5e1eb848f083913ae0d880708793129479783c8894f129c77a89d689ab171c69a43d180321c7a0adc43f02b62d5c1ef86230c0212c2143cf710bea0f6a140c4271e120f42023c281050e011c1d88258895b01b40358c8883eb12b42e481f4895b32fc2e28cb48957171464b44998072169452c43718f5e109c3bf41ad804600ac6474121835a130c090430f8c660dc418785f888ff10a403388d488e700340a1446b8a162f3a22ec38308e5116e138825481e7024c079445386de17fc79e44439a9e3b342308ee080f31cac0c9808500f10ff6559846d07f910b627384ce88272cbc20f844300f90ff601c8f3104862acc1fe84ed081f11bc03e40398b5e00e21f3c3e7029d100e034801909561d3a1f8c4eb03d90f9e1948fca8403142c2868e9282cf01b40b340c38032030a08dc01910b900e601c811a82cb018c33841478586234409340c380061c1c3b984d48073051c01c80c30b86393208dc14700723a8a061c1470186046c10081650e2108061f38147007239da08dc5b1028e1edc1f38e10818716c40a380391c32030c0a3803902ca39da061c5b1028e0f9c70880c304f6086c11083e70b5a051c73f86bf153e1de41f88d1c81870f9c06181470d7e3472061c147007200840d680690c96000c3978f630ee6030c06c8201043a0b7408d813f02821b6c63342018b5a051c01c8221153e3a920b2c5ad0b5616c40a380390b4636547508ea501f20b146f082d706fe270c75487eb0fde209425284a30c6618d427d850b097219fc35a8e9f0d561ac47a5841f0ad60cc42018f1119921e643c981650e421dcc3c181f7027e097410043f180422a421f3c14707ce0fc417282dd028e00e4207861b1c99103e1f882e905ca0b7408381470072168c2098c671d4e393400d8a3d043a087c2ad81631256173c1418d2d00c619dc095807319920d442be43f187e216ac0a38039129a104c2078ea0882716b40a380391d49103e0a38039058a1ff43c986e70f3a18d412e86b7148e3aa21fcc2c30ab10fc60a383e78b6200e470c437988461b521b9c2f3025d0dae2f085750bb50d56256825886171144229853d104d098e34c82630d890c1e35b85248583004428e426184c204c214cc5ad0c990a5e00983e681bf004406f42918b6e13e2146c5b51e45090e00a83068453003c1214217801e1b620eec5ad10a906f629c8616833b15bc502417f8d0e18942d6864706d62152095c6790ace19da08fc27f16f104761ed85d30c1a1a1c2c482c10b99042e2e08dd881ef170465140cb805a214a055c5c11be901c633e86770ce618742b484e900f901062e08dce807f007c3f384c31ec600fc0d58141023900fe02080f7007e05043f2873f12d61f9c7b1801f0986047c3f78691023a0b742e0801f0dd2042c06c80ab01a2187c69282c31a1d00fe07b8041003e1fbc34887e709861f943b9873f1ec61ba401780050b820504080811f023a064416e821d043e0884065803f015601c4095809d04ba07cc2ce84331a1d04ae2b08127198903de02084c3005a17043f3801f0fca1dcc7b180050282047c16e821d0442054470e81271cf9039601687b88083010401687ec817317147284041803e1fbc34887e70f96130c3f2873f0dd200e4002804107e20fcc2e085c907b6)) (q (ReplayFast.packedGroup 6 0x14e4021ccab01b617140218e3a818f170470e827d1892111c3418cab00c6036c2e28e3b108e010e3388f250e063d3413e8c49012a1d5c13d8221018e010c1f084a28d33171406e8e3a8a87223c256440f8a86189c3594393969a1d1a0cdc0150896066c13a8a8d0726028203fcb9d046201fc20784788d070054341468f80c60bba346c1db0382029c11c8fe688a7114c1a646838786243a2dcc7ff0b7218aa332c41d1e96145c24741af835e032232dc6e909720e8617e83a10ead192600f8649007f130c01f84a28c931c5440446178b6a3d622e7c5cf1fad163616e858c888f007c223461186de3d2a2acc33d0ab116e62dc859708021a341bd45b3867a14340b7459d85fa117a2cac5c10b8a38ea008c5af002210140fd822306d61a2414343a98d0e17f20adc00502b60ea2223c10d18910d5e384844706ae09d40de87a48ab314342f84449802a11244be425198420084128453f89e6201a295c06b003213cc3ef8821104613ba294c06b0c29140616189351fd513ce00c8a0882d3019c00c859502d23c3226fc7d90a01135608c825a833b0d245108a4703aa3cf411c86cb0339134619e865a895b01cc14182f687bb0f7431c43db85860f6a250c4291e120cca0e7cfc5039e0e2c33e4497858a1adc268446989e617721fac33d0ec50f6e1638e0a8797109c1e540bd817a137a1e5cc0507950f5e2de853e8617125c18542638a56098a1d5c55907b501fe21f807e82b716d40ad439d88720f5a1cdc5b30f290db624c83f4868f019c256427986da09e2040c1eb010104762d6811c853b00844954261941220ca128c839186505ce0b98c1f004230c20b9c019003633a202dc00500b5058e38b809e8103020401c800902c5016e02d8172833b0674356408181020f0c2d781639eb20a22040c5050102058c523825d0cf60e6c109879c82c7055c21986930b92058a0f7c8e300a6182a0b1ce9f17b62f5c0b14031897200c20dcc20b0b9228da048c53d095d02060488433013e020412882610b9206e400e827d03de2bd43f7873b073906e603685af078624ac7ac81b884c31dc40404251810210cc10585a308d102062e4829d012210cc04f808104c209442e18ece84a3142c1628af50b261f94198877304a20962171c2c30db9098628582610cf61d0c0bc42618c4e09841a3833105c50a762e4829c868f16b431386c904c219241a3868f0c2d0a762198610844716b4202801102390246219809f0cca0244111806d169a142c3a342239cee0f0c2d78f590d990246285806d0e86024411185ab1d05088e5e784290846330c741829d086a3a1a048c02b169a3c343f787c709420f841e64081844600b40408039001213542e483aa810310cc11180390012024403585c901010246111868301221672073c063199902462198091013e172407385288d0700e40048f590cd51676011802d007200247ac892b0b8e20bc75c45758b5e0f0c7ac8c768a97168c6a040e78b8e01ac01185af078624ac7ac80e68a53008c2d783c30d060b142e38f590ee23ba2288c213041e0852260c4290c610e6e16184c1126a1de43cc839a890315d4403422580d62112111c4330122027c2ce82c3148e09740fb87791e4e082c25284fb0455058e16184810ef21e6409381f7044a088c0b144819f4a3c9c2404163856e0ae4170816282d306ac0b444d989ee1fbc3e38481894a128c1e783cd0a9614a426c84810a211a0e3d38a468cf7170c2e48ea28cdf13ec786459d8b9219942198091013e082c11584fb1a3e3eec011859c8a433c141e7422b869228841158a4684fb0f0c77f41d58d92189c1a48a2104fa1ab40ea85208cd7171c2e18e9a83ab189c36481d48ccb10cc4a04605807225e2048c5c9012210cc30886650c0a007438a4605805a308c696837986f207ea048c5c901210fbe1338072855f171474841ad8a160fba048c2af012206b42198d391a761d0c0ed8d2c855f10cc0d680910b5609d469c850b0cd634b400a844b0aa6028415786048cd7347c38483310b2634fc14e8423179d02463358433004602441e185af0e2a02067ac8080812301a401186910fb618441d98ec701223a8a335c433035a01a401186910fb61c1c3cc861107661c2419887631d0906b633281ad0757168c1d546658866184401187148c73189c13041ad835a18e469644d59eb2135231cc1ad086611d401186910fb63a7c1d98ea286b70b241ad447f8d2218e20d6c43308fe008c0d68d390cbb10a4235447f886611d4001873f08fe142c6668f1505863a0223fc47508fe1306161820c88eb01b4034847488ff11fc01181ad07ca34e223fce8108fe330a121c5af0802090a229c9630982026c523434d8a32258c1a48a21148e114c1a683910d5d18c61618fa8886717242194617981601cc08c8b788c031dc422745f99c3200d46b444338866219202dc0eb00b5174e36184a48867172421942a38546095a23dc01d1845026600a84411566107c2d7809907b510ce1e2882f0b86295431487ff1d9e3a1415a8ea287831c8478a434f804e365219fc01d18cd06e62e38ed482c70d3c19f40c38b0e11ea04fc0c30ba6027c21980610156058c0dc83c10c0214242e08c3d1ac2007c34e404f80d6013a219c09f0ba601842fa80c301560bf421981b90c7601ac32e459d80d63c32298c06b08ca) (ReplayFast.packedGroup 6 0x28843138ccd033a1ebc0b58a0f199d02fe1618157034600341a88a5d12ca015c43a83dd1a7213dc4038069118221dc3e387210e0e0cd41e78105017e108c0b0886d014a094c43943dd8a1623020d1c157199a142c3a183dd199d01be2a882d719a60dfc43b8a5c805310bc037802908a6068c044855105ae0dfc4898dee805301bc21784570c4e122c6968e9f0586127c04f8a21148e0a0c02b8ea3033a11940b58029141e1144750842b1469127e1618e9f02ae142c1ee871d1d41122e313806f0916027c5108349033a05ac36588c30d61122e0ab82e305863c544a187211d7a1e6424f863888af15447528ec108521b740b1c1630c6110be31682d7085e114c23981a308ae0ad46644457858a12d43f787c708ae122c6f044578c5a0dfc16b82c5122510be316837f085e34b469c845714ba323c4b88429013e1c5c2f4442f858a18b41bf842f0abe333422b8a5c8abf015c43b8a5d19a210ee2328a3a885f18b41bf82c50abe3a7c02b8a3b17b62f5c03182c5096a11a442e87ef0f8e194c01084a3079a0f3c217843a8abf0b1425a87db0abe027c523825d02461e3a2afc3b312e23a8a2acc0991941148e03180650a4634e22a5c2f91d9d14ce69e85bf0a9514a66668c8f182613cc00c87790a52334c3138715013e291c12e819d07fa07ca291c45319f9148621485210a45143e69e85bf1a8112f62e08d8c894f1714238c5c11ddd11a605b8750889f13ec21a44478b82171475a43fd84421d5a1bbc2c306ed0fee2e08c7a87e7145430843d18aa224ca1e4c5c11d5d0e7e2e08e94872f33442df8cd483a731cc2df8c7681bb037475140e981d217041fd409788e2025a045c1d3011503a60748e8486f700d411543398036050459d433380ce217205bc5c5016d0c662e28daa862703ac006805885df130c25342a782d23792115c03b1c49086e23485de82d30b0c28340e98b8a3a6a06ec5bf1d4d02562d780950b7103267bf818c812b165c344804f88020dea01dc03b009e00d470980951c3200b406480e91a1201ac232892d1b720374701822b004619ba06ec03508ca24b46dc83490482186c0b48e23153203742148ca682d3255c2df80211c521d5c6b440e9806a086a06ec2dd006a03743bd8e2681bb189c3648b19067213ec47183f30791032670c802d1c2638842198e0308e6329c2298db90d7e342415f872b1e2a0af422782df05de388a04ac03501ba00ee02780351c2603a401a8c45111234240648db905f20c6471087ef094a13ec04a8b2f1e9638642fc8479005a00ea064c3490192386401684531c4211944ab81691c462a6465340c9944209ec1a4815707860a9c710806b08ca2c2c32584fb0e5e03240d5818f007212f47ac87f71c510a9e28c809484370a9c3d94045823a0fcc1ff80450442086a17ecf5702dd093e18c87ef1fb9013e01a8e131c56013c6dc89c31c4e143419e84a50626248c3f482bd0d6a20ec28780771c51013e02780351c5600d41278e210f6614240308e19094a0dd43f48e230fae0ccc2cc8ca710063422127c035049e38643d9802d078a297465386bf1a12018c1778e23141e0bdc1cb8d6885df253c2df80211c52206c6b4424f806a037603087b2809f013c01a8e2b0f6631142848b0b01ba342209fc0190d1d025e2af851a809f00d47098e2b1c42013c0748035188a222468483c5012e13ec25287e51e4a1b9c0b28ca702fa388c2df85cb1c520b2c7134097806a3864016841f1e962cbc23c856d031214cc04b814281d300d43d980dd81ba1eb2027c035188a013c6848889012a145c074813f194d03a600a8ab301d211e209fc0351a12222404a84fb026b2bbc0b24095883e3d2c211844108b2329c0318791073e0bba027c0350d7e1eca025c53b0a35010e3d980358b82211c2e080351c5e171471d804b01ba343c035802500861a4440f86131c69012e2e080351c5e38f428485c51c7603746878025009d00d602185c1005a385c2e28e3b049e10cc2298e091b7e037401a8d0f1ade01a404a875705fa050c09a8221009604fc62483f707a1093e2e088470b82171471d80dd1a1e009471e8e1700860f1c1fe8e39057e1a440318cab02fa19441bf8e350952093c3ba43fd8b8217141ae8e3a87270bcc2fe42f7823e150a01dc5870aca15b401d4177911e0bdc0bb427d84ce095a063c9bb0ced010e02180390b8238741e18e17018e38bc1c98d6f0986202c68781e904f90e4e2e080c71c5e010c70e8107101219241bc8c48818f010c01c80050b8238740638d6f0b92382434c8d0f07561104655806300c2173c62440c7808600e400285c11c3a0f0c0838809018e343c1d58025088232ac2ac827d872638f2063c5c10086202470e83fd1956165406e8e09005610cc2ac8e3c8087170470e83c3018e38bc0218d6f098609f468781e91c7a1ed41c9c5c50bd509f6423827d189235bc70b81db1956019c06e87f71c75010e2e080c71c3a0e4c6878e2f108e09f4624806b004a076c02143938b82031c7178e1d04fa076c6248cab003e019c3388f2507262bd46df43939c5e076c65586bf1c12019c34683491c7a14241c940c78b82387440580c71ade0f0c77f8c491a1e026465583e180c6173a063c5c11016343c70e84471c2e031c6df83e11c1210cc71e8539067a14342f88caa87c301a413e8c49088e)))) (q (q (q (ReplayFast.packedGroup 6 0xb0c012819c817b00a405e85c10bea168c15340bd817a0cc432187990ef2096412e837681bb009409040bd8c861e643b14029805208aa01ec191031100a601e80291a3e3a2c05e8e8100d63f1c42040bd81ba00f468f83c501ce018473b802d14ba0afc661870d00c61a440108d87027e3a1c1168e83141e02f2073c03d18be0f1406e80291a3e3a2c07384fb0a2604d466184bf02fa02640914135803204d2073c03d00523a2c06e83c51a3e107c21180e7198612fc0be8099088a048e2108e83024604fe16580e882473a1c16b855106fe1dd2073c01900c608ec46a8e8316ae39da06ec03d0052375468f80dd1d023f1c49640dd9d16375428680dd18be048c0738cc282470f1404c8a5d005a39da073c3c501ce018473b40e786b63a1c4a180e915363a0a06ece8b049e347a05fc6fb0f2e058a01ec029007a02fc69c816f1a8502fe014803d1a8622d469684f70fde209469e81931a76172c2df87ff1a7e18946a040bd823e065a022c3d91da500f605f80bd01ba00f4006816f058620cc3908fa502f60f3442f8102807b037401e82c30a1214fc63984df0b3100f606e80bd017e00a46378019049e027c022819b0079011675e809f18de07dc7608045007b3a7c403802d05861c847d28f27020604141e684a5032200f427d818d0662051a022c2c3008a1e6415b852f08d1011638c801507863c5c234854d0282011206ec0bd017e00a476280dd18f200a405f8ec5058620cc02b8ed30fb2282c23283b31b4e027c3078875097e259206ec06b0586006406e87df1dae0b7476985bf08be3b6205ec0bf005204fc07380bd0246283c0b8417b80c23a7a0b8c12302de333441980630e0e008417b8d9c8247048c0b7c5091181048e0bd81230f3902f604f853500d20cf41fa87990e461f64383816f02e202f466640e7827e02fc40387d901ce31bc284859918e505ee666825f1d790516284899d100d039e00c870709e6039a09fc0bf0052335c762813f18f2018475485211da504fe76282c309e61e6415c83311da611940a2813e81bb0b0c00c852b12d23bf476c83fd1b4d02fe0bd80bf013203720d1c015048616bc1438f3107fe11247bd417b805202fc0d18029013205f425481af058a0ad475086b705ae05ea0d7c8b51d49068e76b8099056a3aa205fc1a300c202fc0d181af00c203761e282cb116a03720d7c063034601840d7881b07a23a9414e8d94835f01841e880dc834706bc1e281a305960e5a0d1c1a319a60ad466485af03fa0b8e21f844f16ad07f666781f7858a12d441285ca83a70b0c0ce41af834606bc03188b5100e1fcc63341af80c60f140d782cb100e1fcc0e941af900e13dc79387f3104a064c63a85cb18e1068e01481a300c222d475441a380520f1463c801919ae018c4958ed7059629020cec7071df61e644de4197832e12b20c9c43f11b9058e792833d0a1a3fa415d858d02e1058613d868e82370d8c334408388523a82037c43f12c500a6014806f001200e47ac80e880df00a40418e771a3e046c740806f18be05846ea8a2102c60d440b580e882c73a142908cc282c30584740806b0a1619746618e8507661f5478187af0d46188c74141619d02058462f81631baa28845238349050609fc742852119860d4452e827502d601cc2d386a50bf5058e28587430e2a0f9474180211986361c1a882f682c33a04037c0190e2a01ba08dce771a3e114c6ea808900d20afc39586910032317c23985511e2a330a041c0290106018462f8e811a3e046c037cdd514420d2413d806f1d09046e68f8e8105f23a12041c7710052347c1e18eff18be00642298dd500d2000c39f87f310461de43498e870786384c78b8cc30aa223e40db40298052002401c85ed0052020c00480391eb200b406e408380c200a4041800900723d64287800900723d64417846900d605842df811b1d9d05862ba86151da9046e30a8c72810701843b8800500720eac220842300123d640ad850f069a020c61d8ca1047637aa041c34d00d2154408d8163182500a6014822a80df006403587031e9a2c2c23284fb035d00a6014806f0106058429c8c8e82c30b0c229816119f9020e30083c31dfe114c041855900d202640448c130c2a334a041c3c31dfe114c20685230112058c00c80db0fe6185438187991bde1bac15c81931306020a0b1cc3b02c30f04403406f80520f0c037816300c20f0c2d78f5902c23c5c66641618ee201ac0b086150a9101be01480610a6618043b8806300de027c5108a4704f609740ce8c751d9e006434784651d8106763c784b502361fbc412857509de128a037c06f080631ba037c06f0a9631d20b1cf17191d05861e18f17182501be285835a805300a40378453116a34b46338de100d21fcc403406f805201bc6968e9f0a7e319a037c0290d260b0c0378bd717b634e4637840309b101be037802902c601ac0b0819d0a7e31d427b87c70f5e0f3c3118c70833b0b0c609852912d2326a0b0c02902c618b416b837f02c1058e6118501100d0586161806b1256006402b843b18e501be014806f1a7231bc291811a80df10a41718162805300a40378473017f22d4664406f805201bc6968e9f19920b0c1a88a5d12ca015c751846510e901be217802900de0b0c05f809f1442291c141825d03ee1de47d2816106a207f44aa821c82c3) (ReplayFast.packedGroup 6 0x192c7b182ed1036031445084bc8177022403d802900c201bc08583c5004a01a404a827304b20d9446582ed0482186c2d58f550c12199c21182db0bc1025608f80bb05d90226044807b0052009403788331e4e2824321809f023e283c04a819705e63f5c18c40bb85e6025610e85ff043d01ee030807b005201bc04a80bb00d60f8a05dc02900de018403d8095004a1a4405e839f0052207c1f14095812a018c465802d08e620c204ac0250d22036a03dc08900c201bc014807b00d6170404a8eab058a141a03dc02900de009403087cf0ef21e642e0852d1002111c03d8eb2812b1704234807b1dc50226030806f0052022401285c110ba018c04a8473097e00b4223816b1e15025645a8cca811301840378029004a074c03480890196050a044c06300d2003407b406180c201be01480890b0200a4044806f012a01ac0128104812b025403780890052051c05e802505da0f8c1fb85c1005a1cdc23b87bf1b1a1ba41d084b90992132c05d84fb082502f64658028812b01bc0148089012a16841cf840d0b82037204ac095011200a42e08e8f0b5a17144b78e9a812b01bc04480bd0052039c2d0809508ce39f474c8e9502463a7204ac5a1004a0bb42e08e7d005a0fdc39b84770f7e1f2432d8d8c80ff1184035864c80df01bc044802900ea0bb2037c07f005201bc04480bd012a283c2e080e905ee3632074c06b004a1a9a04ac5c11d3a3a5474c86b70a1217ca03fc08907861754074406f811202f4014809500de01fc1f1406f8b6a0f0c7ac806f055d02661dd848e812b042401480bd011216841f180250132170466280950cca11641f08d8d02c205da084c089017a00a4073c16307c502260738089021202f4014813502ae04842e085c5145e355469886870c4a14241fb84a1192605746a58f55141e176c1c9870882bb0fdc3d882810f860fac40241578b8a17045178d3102ae291c6a5825d06e104d601481090112039c3b881210b8a17045178d550b3a117c2848cf105ba0bba073c089021200a42e08d45078a0b2c2b84089805204d404440b7858625aa044c0290212022407380b707f617042ce845f1b520b741fc40e7821200a40738063078a0b2c2e085c519ca026445a8eb4811300a408480bd011205740318a21050609fc2e080b719b228f41a8807282bb291c12e87cf0ef207cc110815703de11a2044c0890211055e30981d4826b009413041238cc61cda084c0290212135c10585c1184e048c0c98d30824700a405e810902ba166c2e08c27003e048c1e181570ede3c5c1998c9282470424014815d09ae166c2e084c3184e17141e1801f1aa616bc7ac8d550a123e640338c93033607dc6a54109805205740848025026a059c03585c1024504d6484820b0b823aac0c98c7a82130424014802502ce04d4084815d005205c40cd80290e8a00a42e081f71dcd05c62e285c1078617547724135821200a40ae8025026a059e50488cc826b00944958063124d042605e83c302120054487802902ba04d4484817d0e7104d60128a4704ba08944844109817a00a40ae813502f6059c0b88025141e047c48484610b8a05f423882f3021209ec141868f00e6223c64e410984b608641a2823f021105f62e084c303d23bc20b8c0251dba05c4776417b804a31f4642817180d611843234135878604d40b88617094d05c601281671dba337c23081611441059e0b8823b085624220aec15d0052059c26b895f057e06020b3c17b056a00a40ae816702f605f44af8357079220942e085cb1d6d05f615a817c83270fdc162873708ee13b47ed87c70f8612ec39d86fd1e220c3c3fe417d804a24ac03188d682f700a40ae88b50d9d05be46d82be82cf02f40b1c16312b60d320b1c34d12c61114424851906a20d24303855505a505760ae8029017a058c03f8573005202f40b1815d09ae00a44af88250b82172c6aa415d805202f40b3816300fe007c0b7815d058a02640ce85c1055905760b78029017a059c0d18029003e0b140ae81630052257c41285c10b96339a0b7c029017a058c03f816f0b823baa0b7c16702de068c0b8c5c119c505be00f806304be21120b3c121013200942e08167000619c43b987970a5a320a0b3c063182d058e4b184410699057603188d8828f168401440dd9cfa3a3c23083f70795031606e8d88817b02f4062810b0051031606280bd027f160401440c5817a00a406281ad07c504162e088011cf903160628029017a0f1416582ec818b00a405e80c5101a036e15f88ca818b03142da8231173a11e42c8859709620e72062c029017a01a401280c50e0e1de4411880d0ce21fbc37c8e97051e129428681b6818b00a405e85a101b60094034864b0e5e19c437c880d0fde1c1c3bc84a3094a0b2454f83eb020a040c0ae80370189036e012806900061c9406d8099198d036e03480db04be136a09ac5c11905048e01288011d6502f605e8029024604fc31d80bd005204d41fa87930dce00a41e285c10b8a25fc517817d0596352c4a58d50827f01ac031806901560f1416184b50b8217d44128ca3059605f46fc894b1bed048e0738122817b02f4014813f028e01a40dd413f817a00a409f81478b82355209fc0290f9e20ca09ac5c102cd02f605e80290c7604d416188070e423c9c2e94135817a00a4091c85d003e04862e08c2681cf)) (q (ReplayFast.packedGroup 6 0x3954213840d03d61d0c04f8a4704ba0dc472c82c51f51005609f8045028a395c6be80b7002a39c409f8509098605dc5118cbb02e21fbc38486250e760cc438d83a8816f35f4738813f1cce05d472784c314461f9439f8179044602dc62c41759cce39c42618a230fca3c0c3d74045828a395c09f8175008a005672783c31ce20b2c73680151976019c03d8c59003e24aa022ce710a1201140b8c33b1cda0a4c4c18592808b04fc738807f1a3614243438a9b0bb605dc65d870904ea05c4022835506ca01da0bbc06709420fa423f4175828a395c0ba8e4f1cce39c409f817702f30cec32b8e6c82ef399c73881070446316400f84c71976076c38a89b682eb051473383751ce105c650786870596176c312870904ea0ea417a8174828b17040a28e5c82a70b0c79583e506621c2465a41319cb204c472e413f83d60254087c0331cae1714737410b9966018c68a40338b8200ca074c4351cb1036603d8c5e81ab0d8c2bb409981020246011837a809f09bc056825904ae0e6c16f82a5059a0ec2011c2890046013c2dd896e80a310e40a98098804f02b41358265002e27c403980a3087a10e408c802704b601441c280d508de0dbc0a983ba810f16ec16682490405000e16780030ce2235428184fd0e7e3c94212848d0206128c26e831681070e2431b40458c4a06141d44023809e16ec0b68022804f153c1258199102a10141558170804706e4013804f0046011401385c9009e06b4041867b010e05ec144408780ce170c0d74023809e008c14485bb0c4a1b8414840238b92008c2e1808708520e64769408799ae0dd46674023804e17240278cc91d523a8403380830a12131c20b8023032606043ea8d2d001e048c2a7872504ba09ac77b80870232378406c87d2808b09bc0488130805709ac0944027802e0a442e481790372172408785e50786013c2dd810b004e03a401580670856131c34887db1efa01146a1402b8786323c60985c719aa33447da89c719ad009e00b804f13e20f0c2dd8949085604fc0ca801d004e00ac0bb8509067a0bf40244195898e0132085c017021505c632085e2827f011c13283a70409011e023826b027d011e02382088247091c4ef410f8bca0f0c02785bb0b923df40b88e808217092c0cc81fb102a1014320830b0bc50426114800f04ae09647b683b1041102261258199080a048c19385cc809f013c04480bd82da00e428e404f8b8617240278ecf011209bc12c833102d217242e1867b018a3a12027c5c90b863b3c2e485c3009e3a1416381ad017a19ec763892f0af102f60d685c30b92013c742867b021e3b1a027c0890b92170c05180ad0846097428282c719a204246f68089015a028c21e879f0b62065405e862b009e00446d0855718e5013e05180ad036a10f400b80f9009d032e056826b0146042c06581a7891e048612481a70802178a027c4b7009d043e21881ce82133bdc2708f14818b0b1c0e840bd8a32138a044c1b9017a031404483c706fe17246698067085215bc0db88c908d6083c007824b10d606ea062c0890b92170c6688067085215bc1e782130f8e1cec3de8e848113022405ec5b102d902262e180891d6617242e383c30b7a02f47ac8ed4817b03142e48cd31d923b5c03384c700f6007463a40898112141416380c50bca172466481cb00ce02f2062c26f0189022628282c7011204241bf84510b9233240908083110a3ed2084c3c30b7a3d6400b85c90b8e082c08481f500ce10ac1f686d50822002a044c505058e17240448ea90cae3a82044c5c9021e333c76680670a1201ec0448c70821f0b1c2e485c30cae3b4a062c10f0f760314191845505a905c666181711d16019c03d41d18a4a0ae435a8799109a3e120e7c2c7005a0f3c5e787c709f61cac39d85d8839706040e4c00f052106ee3c0800a817b1c543ef86910c7a0b3c1708825017a18d20d7c1af18e506de63a81af803a23520d6c5c91291020e215808283470b1c183417198be330c00e8170833b0a84145404f8b62067403e81a7009d06762cb83ff050d066e30e842d03c9065e016867a8243171c2e48ea6805700ac090419380560d3a0c0c02b067d05f62b58fd682cf059c1db417b849607bc2a74091812219620bbcc35121e30ea0b8ce8b1d06131c740416b8c4a1c1c3cc863d05760af416e81dd05360a620b4c43f014502461348090817f02fc33841678df23c520b1c843109e107206bc11900e6072c06b416184d60d0412a415d84222202055c475068e02aa025c395031e061c372804a8197046406540d781ae033c24981fe8197096c065825682af0f5430141478a120f9209fc41909a904d62c383f2824703740824121803a31e208fc265048a08f206dc1c901b5042e2c3846f0cc9011e023825681d3008c07441098b9205e2082c24b080a0b0207bc3450386063a074c02b08f5039e2e3863e81bb16f412584f081b7145c1a2818e819709941a28072818b005c1eb40bd86a6098a05dc2950049025635f8024807700ec704408994061d1a03dc509092101be0e881ce80d30d0422d40158b6a0054225870904ea0f7c14686090a820d8c1ea4061804a010a014c56303ad00960148035004a04fc0308169005101860148061030200960448029004a01ec0378a0f01290096044802900de02ec04f8f0b04f6186c16e802500d2) (ReplayFast.packedGroup 6 0x2dc01d4003809600340018043010200d4709404380b20354030814900ad000e006804b0006010c030c0eb0b4e016406a82f502921a2c030857d0ced01660758f01019a033a021c1d50102010a001c00d01d6012c0ea80570292052c034806f061a01640e083c5013e041c00483c300da000c04c81b301c20ee444b889d1102197c31780bf1d75000e04c83c5013e01b40d989fb078a03842e485351102227417386ef0a220b0c001406f8012034409e85650999015e07581d500120c4c0f680611fca04e402b806983ba0c02030c1cd026e0342006c00d00b219ac030848101cd01661e289b880af00240a4831d0271003600683a3074a0b440068b870096003417d819d00c200241e2805900d201dc04f80e100de01c41c1838500ae04f407785a880e3096c1c7807080ef00240e18345030d01be1d1819d04ea0f4c1e1837f00c20f1404f80e10a8e024c02b838f070601c202bc3c5033a038402b4069833a012c00682fb00b209d4030809b011e01a42c8853b034201bc02bc25b070a015c43c885710de21a405985d080df0e8c1e983c306fe29cc037406985f60e8c004808301ee3e2a02cc5a70b4a1a1c03b81590bee05c2006c04b00b201a4006807f1e3a01ca006c069033a0f0c006809d00e60d9c1b480a505ae025c0bf409d833a012c00485a705ea052434580c7027101fe17a814900fd025e29e8681095e030c4bb407f8d160cba034c24d001a0164076805d04ce01a2038c5670afd01a61e183c50562028404e849b0a8a18842264059833a0f0c2d283c5001a01641d780ed053e0a84152805d014202742a284950c16055c226405983aa0a2a02bc19d03dd012e0ea85a7001a012c1d283b5075a015c034819d0d16025c18d831f063a01fc02c80ef00e219d407e828b018103f620d858f078a038420d81a50342218443b80fd10b503060ce800904b62a3412b834b04f20622038c04b001a015c0348097063e0c7402f805901de1a2c18d819d075a139c2e48070812f1a2c2d38679025619cc267814d024901fe2d3813280e32e8c339849d07861a0414c83d50aa221ec43c887d08121a5476b40698b4e01a40f286790256133c21683f080d30cac196831280af171c16c81d5060a134c02585c91d1238a4172887f0182078c161887080970754025830500ae01a42e382d9078a17247448ed91d860b94284888101aa025c78040698096015c0ea830509a60184038887f023201a4262807e8233171c060c2d9078a130c6a08ec31416201a038c3c500e219ac17381b105ca369467a81e91b6101fe2e28d8680e30f14175806903620b946d28cf500fe36c2034c3371b21015e040837a809707542d3805700d2012c03080eb1e02033c0e382ff00e2288479d404b80d2015c0ea85a70102012c0758f01019e071c17f8f3b00e1012e02b81eb010201a402b85a7001a13ac02580c104fa01ca041c5a7078a020a060c0090b4e0f140cf818703120d8405285370107146c20d855d0cf9012e2d384eb010201a402b8009078a0d14025406f90ee221444a88910bce0a3a034c05700de0674034406f8b4e03ac32280cf03ba06fc038406980ae01a42d3806f078a038432981eb04b63c741a583870cee19f427484cf0aca09dc43788691102227444582e5018101a61e280e1013e080443781eb02b9015e0ea800d01aa067402b80690106096415181950d09020e00485a7053e094c0398389071e0e4404140d5801a046413880d504b1015e1e280e10786169c0f9829f04ea094c138807307120e4402b867d0c3a19cc2c58421089a07bc441889b1116226444e88870d2e179c22141f384b20d541af836500c20f14070809f03e6080443c85c900ee15420f9c3c501c207bc161887883df0f1413b4083810619f40c784e917c507ae12d8f1d04ae0e041f741e5863e0c7418941e3864a0c8c18941dd87120e2c06741d78e9a394a0eac5a5042e02520e9c48303b107462638c8e839716dc0d741b7898a06da0ddc00502a106de174874a836b019c23f41af846e07c413781ad84b2293c0c28202804b16c4012419d80460204030419984663fb41014195870606720c9c28504ad060600f80191a7105ee1928329040d05e618d82a882ef10dc7e187d282eb165c2c4848f014505c6312868703ba01dc306812b0cf2101c0f140bb846a12641b6800f040e02ec18d82850431054e0118432828b04b41a1840a827f02b4051825d0846122203ac25b1e9610f421f8607081e0b4c7d380750f3d03a60f58095016f0054022ce470b82390200ac045002a02dc730813f01d2393c2da8b57087e13ec21a835d1cd9011600a80b71cc204fc02286290ffe0f1472782cb056a39b2022c0b71cce005473083c5027e39c416580451cd903a605b88ab1cad02de00a80b70b82394a05bc3c5027e02dc31485c105961ffc72c82b51c9902de00a813f016e170472985ab06ba396415a8e4d16ae10fc27d80e8816f005409f85c11ca6395472e83c505963964022c5cb09ee209200ac13f002a18a40228e57016e22ac3d48e4e816f011472b813f002a18a405b87ff1c9d02de733813f084e12cc6e78a4704ba0dc419d8fa8808b04fc00a8629008a170405b87a91c9902de09f8015008a170405b8a47153209742608cb4816f10340f5809f0a16054a022c5c10c5201143ff8e4c808b))) (q (q (ReplayFast.packedGroup 6 0x41c01c83050612396c26982e9036e243402e817b029d002600a8005005a026c202800900ee047403840098136009c02c801d009200447eb87ef0e7600540048035105a00fc2e086191cdd00d601a8074807f00b4202801d009200447eb87e50dce07ec01c82c50c6619fc1b54011806a00b42028015004e026c024801d0012380c01f8059058a1e1c72d8619002100fe00a8005005a009c04d8077023a160a01ac015005a1dc40444015805a009c04d8015005e00d401f8e030112314a01fc09b004e00bc02c805f002a00b4024801d00720014261803f03ae056c02181fb080a2054044843d050e381c1ed82d7077a139435b8a4c808700b4013809b007e075c0ad8035005e016402f8049003a315c7eb8b510b9500fe00e84c3006a026c013802f00b2017c02481e91446118c3f286e7007e010c2e58c56808700bc02f8015005a009c04d801d020e101440a808900f6016c021403f805e017c00a802d004e026c01f808900f6154c021c067194900fe01a8015004e026c0028291188100d600e803f0136009c017805900be00b4024801d02821e0c390873f10461f942e58f951caa056c0eb402f800a00b4013809b00920074083806b005e01f44f8806d0126050401a83050612010c72d4035803a0504083802d000a27c407d809b0072011c01a84b9033619cc30e80b50ad20b7417f89d707021d240c5873f00c1024e00e803f00d501f600a8075804e026c01d406b802a009c04d803b000a00b4013809b003a041c4f881050ab6314a02fc09b004e01fa016c09b005a1fb4013809b005a393200ac027013600540244027832e008c1bd8049003a1724172815f058608543cc83bf04421c842e1802718e5017602482c306f501262828049013602dc70040498136008c02240478c4a00740838005071900d600e81070072001431286870256066c33c4027800a10141ac805e803b012407480490136007401687b9008e012404d802703ae007438a801f06f2156a013c01d006a012400e809b004e01ac07280390212001405180f30496101402e406b803a026c0248005013a00e407280af015a09ac1328075074a05ec035828b06fa04ec12d856d030501d60398fab00da04ec1c2838f04b501b65e6815509ea13e2013c01d005a026c01387ed013a00e40b68005052202bc05680a302ea09ac13282ab01ae05ec035813b039a069a035c039000a024c50b402780920074016809b0f7202740028291004e0372024c5c90039011e00e85c9003a026c27f401d8136027407c8931005a026c00e81971c99007604d8039000a00740ad80490046390405680a304ba09b41328175084610f465a8ef7027e1ca437d87970b6639740358135008e01f47a4812080d7028c21e8175015a09941358023000a118c07981e101be01f428a860700ea01cc198812310c60162024c09b06f602dc1bd8505003a272c0a9804c803b026c00e81b903ad0076024806b06f601b40408715003a029c06c8e8a814f144438a406b8136023a024c09b0072001401181d71c820a4472a806b0f32012410482bd12ce0ae2024c02304ba09b465a842b1dee295c02440a583e20512050c1f106e5027e1358372813b027404f80a1000a054432740a1812a358a04fc0e9013b17243aa409b8376025204cc01f18a100860548019004205cc61b8c0d09a230ba049c1850a3d01e60f885b1035e08dc0b181ad046e17747dc8321025901ae7938af48067390402b8e53078a0afc393809300b20ad432a8e03107a00cc0e4826f1cba314c037806b00f2372a049c0571ca60f144178e5d028e024c7294057881a015c3ea84291e060f3a02bc1d70852012402b8dca812f02dc0588e0281270d74038408f81d2380a042c585035100ce72b8619006501de042809500ed021630f807787861864038403d80ee32d4218802d007a2f3c12c84fb04d6032420f40778026077a037c259066201bc72a80770b76068c02c407784b205b465a8431007901be12c83310b6e01bc211803c80df182420f86b509f6248a035c423086239542db86090d6a2b0202bc429006100f61e787c70e760cc401e87610972390415d82dd0cc2396c3128f46806300c401ec059039e3902018ce410062118c03580571c8200c4231803d0b7600b472e816102da291c51083490ac232d412e8265071e1e44039875318a500c60188297007b380c3188399007900c665a80311c0618c40a3803d84ba291c72e4031996a019c206802d078e023c62980311af201dc3fb81b51cb613ec037816a806332d40478c53007a395431681c1005a051c3b08031026100f6033802d0f5e27e41f287c10f8e006c27d86eb0e5635e404281c10079023e033840d001e07240918e550f5e27e41f287610f8201dc27d84b90fae193c24384150382029c08a845903cd01de0eb808f1b96041c01683c70036314c0018cb5085201dc701800f001639040e780590392048c22888850ec2286c088885880ef10a43b083cf02221f1c39580770205023e016846b0e2a10a400d8cb50006314a041c3210bb901fe0718e5c80ef0b0c72040718512043a037c331031a063c0c881ab01fe0acc19c40698b8232ea030c191020101663c28e5880af1424236404b8ce21be43ef8bb50205000e0018a5c8087134c7b74029831a00a40c340038b4a05b400181d5001b) (ReplayFast.packedGroup 5 0x240058001022e02aa00dc00b0012000405283a50466004455680bb0156064c142821905e2034c5bd85890926022a008c009075a002c0f880010d7e1264055826d002619a407a866c80170024005834900aa2a8405283ad074a28840198011000a02142eb400b801207c40e582370b622ab4005826b1f720034039828304320e2c019400d8b62006c190805303b1002e0048237011a16c40e581f100022e340058a4f0dfe3f040c2831b00e604a41b48027000a00340e28757043629cc2c8851a80170a0c41a4009816e00ec00580290012010400081d70a1600c4014800103ae170465d83e51c9d0026014800103ae02c402080090b82393c3a18e66801700d41e180b7001600ea01ac0350002075c033802910561fb40144035806a01a40144035816e00a4004803b016209b4523807f0b8200040eb8e4f06ea399a014c08f00523934018c3c3001500a600081d70052395404b8057196900a621387430062372a005c017001500160028028806700142b0402f800a0e82016c0050219000e0028002804f00140c3400b800a002a006c005031900060068000803708cc0414011875a0bc4097400d80f20252000c045004e00342d8816d0022006c0008cb5005e00b4056817504ba099401a808918a61e44231858b019600ca01ac005015a09941358017014616c40b68cb513e2014403980db006704fc6e5402f801a16c40b68011003632d40138e55000200f418a8dca804f00342d8816d003609bc0b48259005a0cc465a80c500b2013c03f806f09a2372a008c423083e00342d8801104de18247db825704b2188422e80870379004600685b102da108c051802d083e13ec00080270022118c017816f0d3e303a013ccb50862395200dc005001a006c013802c8037004400d402f800a0f1452c800c8037118c00d882b00c601a200dc0bd001900461e2801100660014006801b006a0f1452c85b102da00b441585c1197635f4032802f08f900d600283c5001a2964008802d08ee156a019c2cb00e1004600283c500220032016c0051c9a050c0028001001a004c0078cb318a200b402c82c702fa059c6bb8dc9003600bc231810b02ca012c7928ac8805f00142d881c102ee08e42b080d704a609240bc8202805b0f1416580b8800300140068143001e005c00080991c990006000882b000a003428e8cb500e20afc2d8803303f21cc472a807f0b6600f423e4027878a004200ec265013d006e2d8811e802b04b404a4011802e002a004c1db000b0024013809b00920074083802f00b200441848005058e1e6c0be83108023181400a4005803a009c04d8009000a314c0a0801b0092)) (q (ReplayFast.packedGroup 4 0x1144004800f003607c400582371332293c0068025011a08bc3ab811305ba0294050801d01e20f9c5c682bd06d2001407083b9003e008473c85ef1b2d0086010842b144e17bc64c40219a5e3ac44e38eae803f27fc46980371231006600380090022003c00b801b000231a46358237001a00940468757014a3084128853118d9001e0128019001200440078013000e006c00580011eb2028400e83a3046e26645278b8d011a1d5c08982dd057a0da4002859f00421a443ef87ef18722bd463040198032006c0038f59004900660048011022e0024008801b03e2002c0008019003e0b3c11b8999149e0034012822f02260b74039801d171a0af41b487df12d200141008d5c804b002400d8011046e00341178024803f002c00c80090022004c000801e804b00240088025149d007e32586e90d221f1c3f782cf094612e400f8485004e3af44a78ccc804f14243d78ecc803f007c1fb85c5005e12ac2938d4c803f350c69d81d11a7100660008019003e06046a183751a7500960088009046e072c00d81f10606009c10d80250b1500360068198804f002400881f1046e00ac2a140258b2e126c0e9401b80121afc012401582a20022008c0950011002e0048095001200040f8800b0036009c35f849900220054055826d0026046c1aa402782da) (ReplayFast.packedGroup 3 0x2141400180070001000e00080090102170c0028ed30586002c284806719a2000c63982270f42049a005c009000215ec106400981220002003c1b90002008c1bd80010a0a001c0048001116a0f142e485c30cf62a6c2d782e31d9d00261448000800f0014000802306f600040a98007001201341e28001041601c42e182cb1d8e31cc767802d000619ec24b8cd080131414000400780021414000822702a60f142e381270eee1bf400382cb0b863b1c76785cb1da5001e50c8000800b1724000c001002a0042000c0090022006c0d78019000e004400b80130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29274 : (runProg 6 (evenMask 217) (s29274,get4 s29274 0) p29274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h41 h42 h50 h51 h57 h67 h69 h74 h85 h89 h99 h105 h116 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s29274 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z927,Z5389,Z927,Z927⟩,⟨(R u116 Z1858 116),Z6686,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2781 u117 117),(R Z7490 u89 89),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z267,Z4496,Z267,Z267⟩,⟨(R u85 Z1177 85),Z5748,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2041 48),(R Z6874 u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3075,(R (R Z7697 u89 89) u99 99),Z3075,Z3075⟩⟩,⟨⟨(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),Z4946,(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z481 u2 2) u9 9) 10) u42 42)⟩,⟨(R Z1408 u89 89),Z6084,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2305,(R Z7078 u119 119),Z2305,Z2305⟩,Z3319⟩,⟨⟨Z657,Z5147,Z657,Z657⟩,⟨(R u96 Z1599 96),(R Z6368 u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2468 48),Z7330,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,Z5519,Z989,Z989⟩,⟨(R (R Z1923 u69 69) u117 117),Z6738,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 Z2879 116),(R Z7531 u99 99),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R Z296 u69 69),Z4732,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1232 96),Z5829,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R Z6937 u99 99),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u42 42)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7736 u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),(R Z5038 u42 42),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1446 96),Z6138,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R Z7120 u89 89),Z2345,Z2345⟩,Z3352⟩,⟨⟨Z706,Z5198,Z706,Z706⟩,⟨(R u32 Z1642 32),Z6430,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),(R (R Z7366 u99 99) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3575⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3874,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u116 Z1025 116),Z5631,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1957,Z6793,Z1957,Z1957⟩,⟨Z2988,(R (R Z7579 u89 89) u99 99),Z2988,Z2988⟩⟩,⟨⟨Z320,Z4828,Z320,Z320⟩,⟨(R u10 Z1313 10),Z5934,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u41 Z2203 41),(R Z6982 u89 89),(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3180,(R Z7773 u99 99),Z3180,Z3180⟩⟩,⟨⟨(R u10 Z567 10),Z5069,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u85 Z1500 85),(R Z6250 u89 89),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2387 112),(R Z7143 u99 99),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3415⟩,⟨⟨Z761,Z5253,Z761,Z761⟩,⟨(R u96 Z1658 96),(R Z6524 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7408,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3635⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z4164 u42 42),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1119 u21 21),Z5697,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1990,(R Z6831 u89 89),Z1990,Z1990⟩,⟨(R u51 Z3019 51),(R Z7608 u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z374,Z4910,Z374,Z374⟩,⟨Z1371,Z6018,Z1371,Z1371⟩,⟨(R u48 Z2260 48),Z7029,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,Z7811,Z3249,Z3249⟩⟩,⟨⟨Z628,(R Z5120 u42 42),Z628,Z628⟩,⟨(R u96 Z1547 96),Z6298,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2430 112),(R Z7303 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3449⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5286,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,(R Z6584 u99 99),Z1770,Z1770⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7444 u99 99),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z934 u81 81),Z5453,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u116 Z1864 116),Z6710,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2785 u117 117),(R Z7497 u119 119),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨(R Z272 u2 2),Z4620,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1191,Z5788,Z1191,Z1191⟩,⟨(R u48 Z2048 48),Z6886,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z3086 116),(R (R Z7703 u89 89) u99 99),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z517,(R Z4984 u42 42),Z517,Z517⟩,⟨(R Z1412 u89 89),Z6098,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u41 Z2312 41),(R Z7086 u99 99),(R u41 Z2312 41),(R u41 Z2312 41)⟩,Z3326⟩,⟨⟨(R Z666 u69 69),Z5164,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1603 96),Z6390,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2474 112),(R Z7345 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1001,Z5592,Z1001,Z1001⟩,⟨Z1931,Z6745,Z1931,Z1931⟩,⟨(R u113 Z2930 113),(R Z7537 u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z300,Z4751,Z300,Z300⟩,⟨(R u96 Z1241 96),(R Z5849 u42 42),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2176,Z6951,Z2176,Z2176⟩,⟨Z3150,(R Z7740 u99 99),Z3150,Z3150⟩⟩,⟨⟨Z545,Z5056,Z545,Z545⟩,⟨(R u96 Z1456 96),Z6150,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R Z7126 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3376⟩,⟨⟨(R Z723 u74 74),Z5217,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),Z6438,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R Z7373 u119 119),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3589⟩⟩,⟨⟨⟨Z180,Z3878,Z180,Z180⟩,⟨(R u116 Z1030 116),(R Z5636 u42 42),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1968,(R Z6802 u119 119),Z1968,Z1968⟩,⟨Z2994,(R Z7585 u89 89),Z2994,Z2994⟩⟩,⟨⟨Z326,Z4854,Z326,Z326⟩,⟨(R u10 Z1327 10),Z5956,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2225,(R Z6992 u99 99),Z2225,Z2225⟩,⟨Z3189,(R Z7788 u99 99),Z3189,Z3189⟩⟩,⟨⟨Z599,Z5077,Z599,Z599⟩,⟨(R u85 Z1512 85),Z6262,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2401,Z7151,Z2401,Z2401⟩,Z3422⟩,⟨⟨Z766,Z5260,Z766,Z766⟩,⟨(R (R (R Z1734 u2 2) u33 33) u42 42),(R Z6534 u99 99),(R (R (R Z1734 u2 2) u33 33) u42 42),(R (R (R Z1734 u2 2) u33 33) u42 42)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7413,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4236,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1125 85),Z5712,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1997,Z6840,Z1997,Z1997⟩,⟨Z3031,Z7624,Z3031,Z3031⟩⟩,⟨⟨Z379,Z4921,Z379,Z379⟩,⟨Z1376,Z6038,Z1376,Z1376⟩,⟨(R u112 Z2274 112),(R Z7057 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3261 u119 119),Z7815,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z638,Z5132,Z638,Z638⟩,⟨(R u96 Z1557 96),Z6318,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2434 112),(R Z7311 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3460⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5303,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1775 51),(R Z6592 u99 99),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2749,(R Z7453 u99 99),Z2749,Z2749⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u51 Z954 51),Z5479,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1880,(R Z6720 u89 89),Z1880,Z1880⟩,⟨(R u51 Z2804 51),(R Z7512 u89 89),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z288,(R Z4660 u42 42),Z288,Z288⟩,⟨(R u32 Z1212 32),Z5810,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z6893,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3101,(R Z7710 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z521,(R Z5005 u42 42),Z521,Z521⟩,⟨(R u32 Z1425 32),Z6114,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2319,Z7092,Z2319,Z2319⟩,Z3333⟩,⟨⟨Z671,Z5183,Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z6408 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2478 112),(R Z7351 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3546⟩⟩,⟨⟨⟨Z146,Z3862,Z146,Z146⟩,⟨Z1016,Z5603,Z1016,Z1016⟩,⟨Z1943,(R Z6768 u89 89),Z1943,Z1943⟩,⟨(R (R (R Z2967 u42 42) u50 50) u57 57),Z7543,(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z2967 u42 42) u50 50) u57 57)⟩⟩,⟨⟨Z305,Z4769,Z305,Z305⟩,⟨Z1250,Z5864,Z1250,Z1250⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6960 u89 89),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨(R Z3156 u117 117),Z7762,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z554,Z5061,Z554,Z554⟩,⟨Z1466,(R Z6156 u119 119),Z1466,Z1466⟩,⟨(R u48 Z2363 48),(R Z7133 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3385⟩,⟨⟨Z737,Z5236,Z737,Z737⟩,⟨(R u96 Z1650 96),(R Z6494 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7397,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3615⟩⟩,⟨⟨⟨Z184,Z3883,Z184,Z184⟩,⟨Z1036,Z5649,Z1036,Z1036⟩,⟨Z1973,Z6808,Z1973,Z1973⟩,⟨Z2998,Z7595,Z2998,Z2998⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4863,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5978,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2238 u105 105),(R (R Z7005 u99 99) u119 119),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3207,(R (R Z7792 u99 99) u119 119),Z3207,Z3207⟩⟩,⟨⟨(R Z614 u74 74),Z5096,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1522 32),(R Z6280 u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2406 48),(R Z7167 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3433⟩,⟨⟨Z772,Z5264,Z772,Z772⟩,⟨Z1749,(R Z6554 u119 119),Z1749,Z1749⟩,⟨(R u116 Z2670 116),Z7422,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3654⟩⟩,⟨⟨⟨Z249,Z4424,Z249,Z249⟩,⟨(R u85 Z1129 85),Z5727,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6851 u99 99),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z3041,(R Z7629 u119 119),Z3041,Z3041⟩⟩,⟨⟨Z400,Z4927,Z400,Z400⟩,⟨Z1394,Z6048,Z1394,Z1394⟩,⟨(R u112 Z2281 112),(R Z7064 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7850 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z644 u9 9),Z5139,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1573 32),Z6342,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),Z7317,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3467⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5309,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1787 u33 33),(R Z6599 u99 99),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7459 u99 99),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z5505,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6732,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2843,(R Z7522 u99 99),Z2843,Z2843⟩⟩,⟨⟨Z292,Z4696,Z292,Z292⟩,⟨(R u32 Z1219 32),Z5823,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z6922,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,(R (R Z7727 u89 89) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z531,Z5024,Z531,Z531⟩,⟨(R u32 Z1432 32),Z6132,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,Z7099,Z2341,Z2341⟩,Z3340⟩,⟨⟨Z679,Z5189,Z679,Z679⟩,⟨(R u32 Z1629 32),(R Z6414 u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2482 112),(R Z7358 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3560⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,⟨Z1021,Z5624,Z1021,Z1021⟩,⟨Z1951,(R Z6782 u89 89),Z1951,Z1951⟩,⟨Z2979,(R Z7561 u119 119),Z2979,Z2979⟩⟩,⟨⟨Z315,Z4776,Z315,Z315⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5871,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2189,Z6966,Z2189,Z2189⟩,⟨Z3164,Z7766,Z3164,Z3164⟩⟩,⟨⟨(R Z562 u67 67),Z5065,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1479,Z6238,Z1479,Z1479⟩,⟨(R u112 Z2377 112),(R Z7137 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3395⟩,⟨⟨Z746,Z5242,Z746,Z746⟩,⟨(R u96 Z1654 96),(R Z6514 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2556 113),(R Z7402 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4088,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5679,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,(R Z6814 u119 119),Z1977,Z1977⟩,⟨(R u51 Z3007 51),(R Z7602 u99 99),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z353,Z4900,Z353,Z353⟩,⟨(R (R Z1358 u74 74) u89 89),Z5998,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2247 48),(R Z7012 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3222,(R Z7796 u99 99),Z3222,Z3222⟩⟩,⟨⟨Z620,Z5110,Z620,Z620⟩,⟨(R u32 Z1533 32),Z6288,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),Z7171,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3443⟩,⟨⟨Z777,Z5272,Z777,Z777⟩,⟨Z1760,(R Z6570 u99 99),Z1760,Z1760⟩,⟨(R u116 Z2674 116),(R (R Z7440 u89 89) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3668⟩⟩,⟨⟨⟨Z257,Z4452,Z257,Z257⟩,⟨Z1147,Z5743,Z1147,Z1147⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6855 u99 99),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R Z3049 u115 115),(R Z7689 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u65 Z443 65),Z4931,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1404,Z6062,Z1404,Z1404⟩,⟨Z2292,(R Z7071 u89 89),Z2292,Z2292⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z650,Z5143,Z650,Z650⟩,⟨(R u32 Z1578 32),Z6352,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),(R Z7323 u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3495⟩,⟨⟨Z920,Z5362,Z920,Z920⟩,⟨Z1825,Z6622,Z1825,Z1825⟩,⟨Z2776,(R Z7483 u119 119),Z2776,Z2776⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3763,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R Z931 u81 81),Z5414,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1859,(R Z6692 u119 119),Z1859,Z1859⟩,⟨(R Z2782 u117 117),(R Z7492 u99 99),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z268 u2 2),Z4536,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u85 Z1185 85),Z5749,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2044 48),(R Z6878 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3077 u52 52),(R (R Z7700 u89 89) u99 99),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),Z4973,(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z483 u2 2) u9 9) 10) u42 42)⟩,⟨(R Z1409 u89 89),(R Z6086 u119 119),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u41 Z2306 41),Z7080,(R u41 Z2306 41),(R u41 Z2306 41)⟩,Z3321⟩,⟨⟨Z660,(R Z5150 u42 42),Z660,Z660⟩,⟨(R u96 Z1600 96),Z6370,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2471 48),Z7331,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,Z5520,Z990,Z990⟩,⟨Z1924,(R Z6739 u99 99),Z1924,Z1924⟩,⟨(R Z2890 u119 119),(R Z7534 u99 99),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R Z297 u69 69),Z4734,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1235 96),Z5830,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R Z6942 u119 119),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3132,(R (R Z7737 u99 99) u119 119),Z3132,Z3132⟩⟩,⟨⟨Z539,(R Z5041 u42 42),Z539,Z539⟩,⟨(R u96 Z1450 96),Z6139,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2346 u105 105),(R Z7123 u89 89),(R Z2346 u105 105),(R Z2346 u105 105)⟩,Z3357⟩,⟨⟨(R Z718 u74 74),Z5202,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1643 96),Z6432,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2508 113),(R Z7367 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3577⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3875,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1027,(R Z5632 u42 42),Z1027,Z1027⟩,⟨Z1958,(R Z6795 u89 89),Z1958,Z1958⟩,⟨Z2989,(R Z7580 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z321,Z4841,Z321,Z321⟩,⟨(R u10 Z1315 10),Z5943,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u41 Z2204 41),(R (R Z6983 u89 89) u99 99),(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3181,(R Z7774 u99 99),Z3181,Z3181⟩⟩,⟨⟨(R u10 Z568 10),Z5070,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u85 Z1501 85),Z6254,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2388 112),(R Z7144 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3417⟩,⟨⟨Z762,Z5257,Z762,Z762⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6526 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7409,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4172,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1121,Z5704,Z1121,Z1121⟩,⟨Z1992,(R (R Z6835 u89 89) u119 119),Z1992,Z1992⟩,⟨Z3026,Z7609,Z3026,Z3026⟩⟩,⟨⟨Z375,Z4911,Z375,Z375⟩,⟨Z1372,Z6022,Z1372,Z1372⟩,⟨(R u48 Z2261 48),(R Z7031 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3253,(R Z7812 u119 119),Z3253,Z3253⟩⟩,⟨⟨Z632,Z5122,Z632,Z632⟩,⟨(R u96 Z1548 96),(R Z6306 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2431 112),Z7307,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3451⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5287,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1771 51),(R (R Z6586 u99 99) u119 119),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7445,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3816,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z936,Z5455,Z936,Z936⟩,⟨(R Z1866 u99 99),Z6712,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u51 Z2792 51),Z7498,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z284,Z4632,Z284,Z284⟩,⟨(R Z1199 u119 119),Z5791,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2050 48),Z6887,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3087 116),(R (R Z7704 u89 89) u99 99),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z518,Z4985,Z518,Z518⟩,⟨(R u32 Z1414 32),Z6100,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u41 Z2313 41),Z7087,(R u41 Z2313 41),(R u41 Z2313 41)⟩,Z3327⟩,⟨⟨(R Z668 u69 69),Z5167,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1604 96),Z6392,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2475 112),(R Z7348 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1013 u52 52),Z5597,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1934,Z6746,Z1934,Z1934⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7538 u99 99),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z302,Z4757,Z302,Z302⟩,⟨(R u96 Z1242 96),(R Z5852 u42 42),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2179,(R Z6955 u119 119),Z2179,Z2179⟩,⟨(R Z3152 u117 117),(R Z7744 u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z548,Z5057,Z548,Z548⟩,⟨(R u96 Z1457 96),Z6151,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),(R Z7127 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3378⟩,⟨⟨Z724,Z5223,Z724,Z724⟩,⟨(R u96 Z1647 96),Z6440,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7375,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3596⟩⟩,⟨⟨⟨Z181,Z3879,Z181,Z181⟩,⟨(R u116 Z1031 116),Z5638,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1969,Z6803,Z1969,Z1969⟩,⟨Z2995,(R Z7587 u89 89),Z2995,Z2995⟩⟩,⟨⟨Z336,Z4857,Z336,Z336⟩,⟨Z1329,Z5958,Z1329,Z1329⟩,⟨Z2234,(R Z6997 u119 119),Z2234,Z2234⟩,⟨Z3191,(R Z7789 u99 99),Z3191,Z3191⟩⟩,⟨⟨Z600,Z5078,Z600,Z600⟩,⟨(R Z1515 u89 89),Z6274,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2402 48),(R Z7163 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3424⟩,⟨⟨Z767,(R Z5261 u42 42),Z767,Z767⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6538,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2666 116),(R Z7414 u99 99),(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4288 u42 42),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1126 85),Z5720,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2001,(R Z6844 u119 119),Z2001,Z2001⟩,⟨Z3032,Z7625,Z3032,Z3032⟩⟩,⟨⟨Z380,Z4923,Z380,Z380⟩,⟨Z1380,Z6040,Z1380,Z1380⟩,⟨(R u112 Z2275 112),Z7058,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3262 u119 119),(R Z7843 u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z639 u9 9),Z5133,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1558 96),Z6330,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2435 112),Z7312,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3462⟩,⟨⟨Z883,Z5304,Z883,Z883⟩,⟨(R u51 Z1782 51),(R Z6594 u99 99),(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨Z2750,(R Z7456 u99 99),Z2750,Z2750⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u51 Z956 51),Z5480,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6722 u99 99),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 Z2805 51),(R (R Z7513 u89 89) u99 99),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z289,(R Z4664 u42 42),Z289,Z289⟩,⟨(R u32 Z1215 32),Z5813,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),(R Z6897 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R Z7711 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z522,Z5007,Z522,Z522⟩,⟨(R u32 Z1426 32),Z6118,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2330,Z7094,Z2330,Z2330⟩,Z3335⟩,⟨⟨(R u10 Z676 10),Z5184,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1608 96),Z6410,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2479 112),(R Z7352 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3553⟩⟩,⟨⟨⟨Z150,Z3863,Z150,Z150⟩,⟨Z1017,(R Z5610 u42 42),Z1017,Z1017⟩,⟨Z1946,Z6769,Z1946,Z1946⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),Z7544,(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩⟩,⟨⟨Z308,Z4772,Z308,Z308⟩,⟨Z1255,Z5865,Z1255,Z1255⟩,⟨(R (R Z2186 u74 74) u105 105),Z6961,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨(R Z3157 u117 117),(R Z7763 u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z557,Z5062,Z557,Z557⟩,⟨Z1472,Z6158,Z1472,Z1472⟩,⟨(R u48 Z2364 48),Z7134,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3392⟩,⟨⟨Z738,Z5237,Z738,Z738⟩,⟨(R u96 Z1651 96),(R (R Z6498 u89 89) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2553 113),Z7398,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩⟩,⟨⟨⟨Z185,Z3885,Z185,Z185⟩,⟨(R u85 Z1070 85),Z5652,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1974,(R Z6809 u99 99),Z1974,Z1974⟩,⟨Z2999,(R Z7597 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4871,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1355 u89 89),(R Z5986 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2239 u99 99) u105 105),(R Z7006 u99 99),(R (R Z2239 u99 99) u105 105),(R (R Z2239 u99 99) u105 105)⟩,⟨Z3208,(R (R Z7793 u99 99) u119 119),Z3208,Z3208⟩⟩,⟨⟨Z616,Z5097,Z616,Z616⟩,⟨(R u32 Z1523 32),Z6282,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2407 48),(R Z7168 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3434⟩,⟨⟨Z773,Z5265,Z773,Z773⟩,⟨Z1751,Z6558,Z1751,Z1751⟩,⟨(R u116 Z2671 116),(R Z7434 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3658⟩⟩,⟨⟨⟨Z250,Z4428,Z250,Z250⟩,⟨(R u85 Z1130 85),Z5730,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z2025 u99 99),(R (R Z6852 u99 99) u119 119),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3044,Z7630,Z3044,Z3044⟩⟩,⟨⟨Z403,Z4928,Z403,Z403⟩,⟨Z1395,Z6050,Z1395,Z1395⟩,⟨(R u112 Z2285 112),Z7065,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z645,Z5140,Z645,Z645⟩,⟨(R u32 Z1574 32),Z6344,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2457 48),Z7319,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3488⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5312,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1818,(R Z6600 u99 99),Z1818,Z1818⟩,⟨Z2771,(R Z7460 u99 99),Z2771,Z2771⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3831,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5508,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1899,Z6733,Z1899,Z1899⟩,⟨Z2864,Z7523,Z2864,Z2864⟩⟩,⟨⟨Z293,Z4704,Z293,Z293⟩,⟨(R u32 Z1221 32),Z5824,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R Z6923 u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,(R (R Z7728 u89 89) u119 119),Z3121,Z3121⟩⟩,⟨⟨(R Z533 u9 9),Z5028,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1440 96),(R Z6134 u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2342 u105 105),(R Z7103 u119 119),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3341⟩,⟨⟨Z680,Z5192,Z680,Z680⟩,⟨(R u32 Z1632 32),(R Z6415 u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2483 112),Z7359,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3561⟩⟩,⟨⟨⟨Z160,Z3869,Z160,Z160⟩,⟨(R u116 Z1022 116),(R Z5625 u42 42),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1954,(R Z6784 u99 99),Z1954,Z1954⟩,⟨Z2982,(R Z7562 u119 119),Z2982,Z2982⟩⟩,⟨⟨Z316,Z4778,Z316,Z316⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5872,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u41 Z2191 41),(R Z6967 u119 119),(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3175,Z7768,Z3175,Z3175⟩⟩,⟨⟨(R Z563 u67 67),(R Z5066 u42 42),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1482,Z6240,Z1482,Z1482⟩,⟨(R u112 Z2378 112),(R Z7140 u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3397⟩,⟨⟨Z747,Z5247,Z747,Z747⟩,⟨(R u96 Z1655 96),(R (R Z6518 u89 89) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2557 113),Z7403,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4096 u42 42),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5681,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1978,Z6816,Z1978,Z1978⟩,⟨(R u51 Z3008 51),(R Z7603 u99 99),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z354,Z4903,Z354,Z354⟩,⟨(R Z1359 u74 74),Z6010,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2248 48),Z7013,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3228,(R Z7808 u119 119),Z3228,Z3228⟩⟩,⟨⟨Z621,Z5116,Z621,Z621⟩,⟨(R u32 Z1534 32),Z6290,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2427,Z7172,Z2427,Z2427⟩,Z3445⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5278 u42 42),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1761,(R Z6571 u99 99),Z1761,Z1761⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7441 u89 89),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3670⟩⟩,⟨⟨⟨Z261,Z4464,Z261,Z261⟩,⟨Z1148,Z5744,Z1148,Z1148⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6859 u119 119),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R Z3050 u115 115),(R Z7692 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4932,(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1405,Z6064,Z1405,Z1405⟩,⟨Z2295,Z7072,Z2295,Z2295⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z651,Z5144,Z651,Z651⟩,⟨(R u32 Z1579 32),(R Z6358 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2463 48),Z7324,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3496⟩,⟨⟨Z922,Z5368,Z922,Z922⟩,⟨(R Z1843 u52 52),Z6626,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2777,(R Z7484 u119 119),Z2777,Z2777⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z932 u81 81),Z5417,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u116 Z1860 116),(R Z6696 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2783 u117 117),Z7493,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R Z269 u2 2),(R Z4596 u42 42),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u85 Z1186 85),Z5760,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2045 48),Z6882,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3078 u52 52),(R (R (R Z7701 u89 89) u99 99) u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),Z4979,(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42),(R (R u10 (R (R Z484 u2 2) u9 9) 10) u42 42)⟩,⟨(R Z1410 u89 89),Z6090,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u41 Z2307 41),Z7081,(R u41 Z2307 41),(R u41 Z2307 41)⟩,Z3323⟩,⟨⟨Z663,Z5152,Z663,Z663⟩,⟨(R u96 Z1601 96),Z6382,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2472 112),(R Z7343 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,Z5524,Z991,Z991⟩,⟨Z1925,Z6740,Z1925,Z1925⟩,⟨(R u113 Z2921 113),(R (R Z7535 u99 99) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z298 u69 69),Z4739,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1236 96),Z5831,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),Z6946,(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u42 42) u57 57)⟩,⟨Z3138,(R Z7738 u99 99),Z3138,Z3138⟩⟩,⟨⟨Z541,Z5042,Z541,Z541⟩,⟨(R u96 Z1451 96),Z6140,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2347 u105 105),(R (R Z7124 u89 89) u119 119),(R Z2347 u105 105),(R Z2347 u105 105)⟩,Z3372⟩,⟨⟨(R Z720 u74 74),Z5203,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),(R Z6434 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2509 113),(R Z7368 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3578⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3876,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R u116 Z1028 116),(R Z5633 u42 42),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1959,(R Z6797 u99 99),Z1959,Z1959⟩,⟨Z2991,(R Z7583 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z322,Z4843,Z322,Z322⟩,⟨Z1316,Z5951,Z1316,Z1316⟩,⟨(R u41 Z2205 41),(R (R Z6988 u89 89) u119 119),(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨Z3182,(R Z7775 u99 99),Z3182,Z3182⟩⟩,⟨⟨(R u10 Z569 10),Z5071,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u85 Z1506 85),(R Z6258 u99 99),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2389 112),(R Z7148 u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3418⟩,⟨⟨Z763,Z5258,Z763,Z763⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6528 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7410,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4212,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1122 85),Z5706,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1993,(R Z6836 u89 89),Z1993,Z1993⟩,⟨Z3028,Z7610,Z3028,Z3028⟩⟩,⟨⟨Z377,Z4915,Z377,Z377⟩,⟨Z1374,Z6026,Z1374,Z1374⟩,⟨(R u112 Z2269 112),(R Z7032 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3256,(R Z7813 u119 119),Z3256,Z3256⟩⟩,⟨⟨Z633,Z5127,Z633,Z633⟩,⟨(R u96 Z1549 96),Z6310,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2432 112),(R Z7309 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3452⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5293 u42 42),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1773 51),(R (R Z6588 u99 99) u119 119),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2734,(R Z7449 u119 119),Z2734,Z2734⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u51 Z945 51),Z5459,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1871,Z6715,Z1871,Z1871⟩,⟨Z2795,Z7499,Z2795,Z2795⟩⟩,⟨⟨Z285,Z4644,Z285,Z285⟩,⟨Z1201,Z5806,Z1201,Z1201⟩,⟨(R u112 Z2058 112),(R Z6890 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z3092 116),(R Z7707 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z519,Z4996,Z519,Z519⟩,⟨(R u32 Z1419 32),Z6106,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u41 Z2314 41),Z7090,(R u41 Z2314 41),(R u41 Z2314 41)⟩,Z3328⟩,⟨⟨(R Z669 u69 69),(R Z5173 u42 42),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1605 96),Z6396,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2476 112),(R (R Z7349 u89 89) u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3533⟩⟩,⟨⟨⟨Z113,Z3860,Z113,Z113⟩,⟨(R Z1014 u52 52),Z5600,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1936,Z6747,Z1936,Z1936⟩,⟨Z2946,Z7541,Z2946,Z2946⟩⟩,⟨⟨Z303,Z4758,Z303,Z303⟩,⟨(R u96 Z1245 96),Z5859,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2183 u105 105),Z6956,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R Z3153 u117 117),Z7747,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z550,Z5058,Z550,Z550⟩,⟨(R u96 Z1458 96),Z6152,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R Z7128 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3380⟩,⟨⟨Z735,Z5229,Z735,Z735⟩,⟨(R u96 Z1648 96),Z6442,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7392 u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3613⟩⟩,⟨⟨⟨Z182,Z3880,Z182,Z182⟩,⟨(R u116 Z1034 116),Z5641,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1971,Z6804,Z1971,Z1971⟩,⟨Z2996,(R Z7588 u99 99),Z2996,Z2996⟩⟩,⟨⟨Z346,Z4858,Z346,Z346⟩,⟨Z1348,Z5970,Z1348,Z1348⟩,⟨(R (R Z2236 u99 99) u105 105),(R Z7001 u99 99),(R (R Z2236 u99 99) u105 105),(R (R Z2236 u99 99) u105 105)⟩,⟨Z3205,(R Z7790 u99 99),Z3205,Z3205⟩⟩,⟨⟨Z611,Z5083,Z611,Z611⟩,⟨(R u32 Z1520 32),Z6276,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2404 48),Z7165,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3427⟩,⟨⟨Z768,Z5262,Z768,Z768⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50),Z6550,(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50),(R (R (R (R Z1736 u2 2) u33 33) u42 42) u50 50)⟩,⟨(R u116 Z2668 116),Z7415,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4372,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u85 Z1127 85),Z5723,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2007,Z6847,Z2007,Z2007⟩,⟨Z3035,(R Z7627 u119 119),Z3035,Z3035⟩⟩,⟨⟨Z391,Z4924,Z391,Z391⟩,⟨Z1384,Z6042,Z1384,Z1384⟩,⟨(R u112 Z2279 112),(R Z7059 u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,Z7847,Z3264,Z3264⟩⟩,⟨⟨(R Z640 u9 9),Z5137,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1559 96),(R Z6334 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2436 112),Z7315,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3464⟩,⟨⟨Z894,Z5305,Z894,Z894⟩,⟨(R u51 Z1784 51),(R Z6596 u99 99),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨Z2754,(R (R Z7457 u99 99) u119 119),Z2754,Z2754⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z957 u17 17),Z5483,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6726,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2807,(R Z7517 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z290,(R Z4668 u42 42),Z290,Z290⟩,⟨(R u32 Z1216 32),Z5815,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z6898,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R (R Z7723 u89 89) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z529,(R Z5014 u42 42),Z529,Z529⟩,⟨(R u32 Z1430 32),(R Z6126 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2335,Z7097,Z2335,Z2335⟩,Z3337⟩,⟨⟨(R u10 Z677 10),Z5185,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1624,Z6412,Z1624,Z1624⟩,⟨(R u112 Z2480 112),(R Z7353 u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3555⟩⟩,⟨⟨⟨Z151,Z3864,Z151,Z151⟩,⟨Z1018,Z5617,Z1018,Z1018⟩,⟨Z1948,(R Z6770 u99 99),Z1948,Z1948⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R Z7557 u119 119),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩⟩,⟨⟨Z309,Z4773,Z309,Z309⟩,⟨(R (R Z1275 u9 9) u17 17),Z5868,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z6962 u99 99),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3158,(R Z7764 u119 119),Z3158,Z3158⟩⟩,⟨⟨(R Z559 u67 67),Z5063,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1476,Z6162,Z1476,Z1476⟩,⟨(R u112 Z2375 112),Z7135,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3393⟩,⟨⟨Z739,(R Z5240 u42 42),Z739,Z739⟩,⟨(R u96 Z1652 96),(R (R Z6500 u89 89) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2554 113),(R Z7400 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5658,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1975,Z6810,Z1975,Z1975⟩,⟨(R u51 Z3004 51),(R Z7600 u99 99),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z351 u67 67),Z4875,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5990,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2241 u99 99) u105 105),(R Z7007 u99 99),(R (R Z2241 u99 99) u105 105),(R (R Z2241 u99 99) u105 105)⟩,⟨Z3210,(R Z7794 u99 99),Z3210,Z3210⟩⟩,⟨⟨(R Z617 u74 74),Z5100,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1531 32),Z6284,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2408 48),(R Z7169 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3436⟩,⟨⟨Z774,Z5266,Z774,Z774⟩,⟨Z1753,Z6566,Z1753,Z1753⟩,⟨(R u116 Z2672 116),(R (R Z7435 u89 89) u99 99),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3661⟩⟩,⟨⟨⟨Z255,Z4440,Z255,Z255⟩,⟨(R u85 Z1131 85),Z5731,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z6853 u99 99),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R Z3046 u115 115),Z7632,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z404,Z4929,Z404,Z404⟩,⟨Z1396,Z6052,Z1396,Z1396⟩,⟨(R u112 Z2286 112),Z7066,(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z647,(R Z5141 u42 42),Z647,Z647⟩,⟨(R u32 Z1575 32),Z6346,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2460 48),(R Z7321 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3491⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5342,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1819,(R Z6616 u119 119),Z1819,Z1819⟩,⟨Z2774,(R Z7464 u119 119),Z2774,Z2774⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3832,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5511,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6734,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2865 u52 52),(R Z7527 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R Z294 u69 69),Z4708,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1224,Z5826,Z1224,Z1224⟩,⟨(R u112 Z2074 112),Z6929,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3128 u57 57),(R (R Z7729 u89 89) u119 119),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z534 u9 9),Z5030,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1444 96),(R Z6136 u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2343 u105 105),(R Z7118 u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3342⟩,⟨⟨Z695,Z5196,Z695,Z695⟩,⟨(R u32 Z1633 32),(R Z6416 u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2484 112),(R Z7362 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z3871,Z161,Z161⟩,⟨Z1023,Z5627,Z1023,Z1023⟩,⟨Z1955,(R Z6789 u119 119),Z1955,Z1955⟩,⟨Z2984,(R Z7563 u119 119),Z2984,Z2984⟩⟩,⟨⟨Z318,Z4779,Z318,Z318⟩,⟨Z1307,Z5874,Z1307,Z1307⟩,⟨(R u41 Z2193 41),Z6968,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3176,(R Z7771 u99 99),Z3176,Z3176⟩⟩,⟨⟨(R Z564 u67 67),Z5067,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1485,Z6242,Z1485,Z1485⟩,⟨(R u112 Z2385 112),(R (R Z7141 u99 99) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3399⟩,⟨⟨Z748,Z5250,Z748,Z748⟩,⟨(R u96 Z1656 96),(R (R Z6520 u89 89) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2558 113),Z7406,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4124,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1095,(R Z5692 u42 42),Z1095,Z1095⟩,⟨Z1988,Z6817,Z1988,Z1988⟩,⟨Z3009,(R Z7604 u99 99),Z3009,Z3009⟩⟩,⟨⟨Z356,Z4904,Z356,Z356⟩,⟨Z1360,Z6012,Z1360,Z1360⟩,⟨(R u48 Z2249 48),(R Z7027 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3234,Z7809,Z3234,Z3234⟩⟩,⟨⟨Z622,Z5117,Z622,Z622⟩,⟨(R u32 Z1535 32),Z6292,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),(R Z7296 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3446⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5280,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1762,(R Z6572 u99 99),Z1762,Z1762⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7442 u89 89),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3672⟩⟩,⟨⟨⟨Z262,Z4468,Z262,Z262⟩,⟨(R Z1174 u21 21),Z5745,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2035 48),Z6860,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3051 u115 115),(R (R Z7693 u89 89) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u10 Z471 10),Z4940,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1406,(R Z6066 u99 99),Z1406,Z1406⟩,⟨(R u41 Z2300 41),(R Z7073 u99 99),(R u41 Z2300 41),(R u41 Z2300 41)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z654,Z5145,Z654,Z654⟩,⟨(R u32 Z1580 32),Z6362,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),(R Z7328 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3505⟩,⟨⟨Z923,(R Z5375 u42 42),Z923,Z923⟩,⟨(R Z1844 u52 52),Z6680,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2778,(R Z7485 u119 119),Z2778,Z2778⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z933 u81 81),(R Z5436 u42 42),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u116 Z1863 116),(R Z6700 u119 119),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2784 u117 117),Z7496,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z270 u2 2),Z4604,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u85 Z1188 85),Z5785,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2047 48),Z6883,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z3080 116),(R (R Z7702 u89 89) u99 99),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z512,Z4981,Z512,Z512⟩,⟨Z1411,Z6094,Z1411,Z1411⟩,⟨(R u41 Z2308 41),Z7085,(R u41 Z2308 41),(R u41 Z2308 41)⟩,Z3325⟩,⟨⟨(R Z665 u69 69),Z5160,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1602 96),(R Z6388 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2473 112),(R (R Z7344 u89 89) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,Z5560,Z992,Z992⟩,⟨Z1930,(R Z6744 u119 119),Z1930,Z1930⟩,⟨(R u113 Z2924 113),(R Z7536 u99 99),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z299,Z4745,Z299,Z299⟩,⟨(R u96 Z1238 96),(R Z5841 u42 42),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R Z6950 u99 99),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,⟨Z3141,(R Z7739 u99 99),Z3141,Z3141⟩⟩,⟨⟨Z542,Z5053,Z542,Z542⟩,⟨(R u96 Z1452 96),Z6149,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2348,(R Z7125 u89 89),Z2348,Z2348⟩,Z3375⟩,⟨⟨Z721,Z5211,Z721,Z721⟩,⟨(R u96 Z1645 96),(R Z6436 u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2518 113),(R Z7369 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3579⟩⟩,⟨⟨⟨Z179,Z3877,Z179,Z179⟩,⟨Z1029,(R Z5634 u42 42),Z1029,Z1029⟩,⟨Z1960,Z6798,Z1960,Z1960⟩,⟨Z2993,(R (R Z7584 u89 89) u119 119),Z2993,Z2993⟩⟩,⟨⟨Z323,Z4848,Z323,Z323⟩,⟨(R u10 Z1317 10),Z5954,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2214,(R Z6989 u89 89),Z2214,Z2214⟩,⟨Z3184,(R (R Z7787 u99 99) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z590,Z5072,Z590,Z590⟩,⟨(R u85 Z1507 85),(R Z6260 u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2399,Z7149,Z2399,Z2399⟩,Z3420⟩,⟨⟨Z764,Z5259,Z764,Z764⟩,⟨Z1712,(R Z6530 u89 89),Z1712,Z1712⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7412 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4220,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1124 85),Z5707,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1996,(R Z6839 u99 99),Z1996,Z1996⟩,⟨Z3029,(R Z7623 u119 119),Z3029,Z3029⟩⟩,⟨⟨Z378,Z4916,Z378,Z378⟩,⟨Z1375,Z6030,Z1375,Z1375⟩,⟨(R u112 Z2273 112),(R Z7033 u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R Z7814 u119 119),Z3260,Z3260⟩⟩,⟨⟨Z634,Z5128,Z634,Z634⟩,⟨(R u96 Z1556 96),(R Z6314 u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2433 112),Z7310,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5298,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1774,(R Z6590 u99 99),Z1774,Z1774⟩,⟨Z2748,Z7452,Z2748,Z2748⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u51 Z946 51),Z5476,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1875,Z6718,Z1875,Z1875⟩,⟨Z2796,Z7500,Z2796,Z2796⟩⟩,⟨⟨Z287,Z4648,Z287,Z287⟩,⟨(R u32 Z1209 32),Z5809,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),(R Z6892 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u116 Z3093 116),(R (R Z7708 u89 89) u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z520,Z5001,Z520,Z520⟩,⟨(R u32 Z1420 32),Z6110,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2315,(R Z7091 u119 119),Z2315,Z2315⟩,Z3331⟩,⟨⟨(R Z670 u69 69),Z5178,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1606 96),(R Z6406 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2477 112),(R Z7350 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3540⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1015 u52 52),(R Z5601 u42 42),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1942,Z6764,Z1942,Z1942⟩,⟨Z2959,(R Z7542 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z304,Z4763,Z304,Z304⟩,⟨(R u96 Z1247 96),Z5862,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2184 u74 74) u105 105),Z6958,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R Z3155 u117 117),(R Z7759 u119 119),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z551,Z5060,Z551,Z551⟩,⟨Z1463,(R Z6154 u119 119),Z1463,Z1463⟩,⟨(R u48 Z2362 48),Z7132,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3384⟩,⟨⟨Z736,Z5235,Z736,Z736⟩,⟨(R u96 Z1649 96),Z6444,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7393 u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3614⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,⟨(R u116 Z1035 116),Z5648,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1972,Z6805,Z1972,Z1972⟩,⟨Z2997,(R Z7593 u119 119),Z2997,Z2997⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z4861 u42 42),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1351,Z5974,Z1351,Z1351⟩,⟨(R (R Z2237 u99 99) u105 105),(R Z7004 u99 99),(R (R Z2237 u99 99) u105 105),(R (R Z2237 u99 99) u105 105)⟩,⟨Z3206,(R (R Z7791 u99 99) u119 119),Z3206,Z3206⟩⟩,⟨⟨(R Z612 u74 74),Z5091,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1521 32),(R Z6278 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2405 48),Z7166,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3430⟩,⟨⟨Z771,Z5263,Z771,Z771⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),Z6552,(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50),(R (R (R (R Z1737 u2 2) u33 33) u42 42) u50 50)⟩,⟨(R u116 Z2669 116),(R Z7419 u119 119),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3652⟩⟩,⟨⟨⟨Z247,Z4404,Z247,Z247⟩,⟨(R u85 Z1128 85),Z5724,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2018,(R Z6848 u99 99),Z2018,Z2018⟩,⟨Z3038,(R Z7628 u119 119),Z3038,Z3038⟩⟩,⟨⟨Z392,Z4926,Z392,Z392⟩,⟨Z1385,Z6046,Z1385,Z1385⟩,⟨(R u112 Z2280 112),Z7063,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7849 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z643 u9 9),Z5138,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1560 96),Z6338,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2437 112),(R Z7316 u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3465⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5306,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u51 Z1785 51),(R Z6598 u99 99),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R Z2758 u53 53),(R Z7458 u99 99),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,Z5501,Z967,Z967⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6727 u119 119),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2840,(R (R Z7518 u89 89) u119 119),Z2840,Z2840⟩⟩,⟨⟨Z291,Z4676,Z291,Z291⟩,⟨(R u32 Z1218 32),Z5816,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6899,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,(R Z7724 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z530,(R Z5022 u42 42),Z530,Z530⟩,⟨(R u32 Z1431 32),Z6130,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2336,(R Z7098 u99 99),Z2336,Z2336⟩,Z3339⟩,⟨⟨(R u10 Z678 10),Z5186,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u32 Z1628 32),(R Z6413 u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2481 112),Z7354,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3559⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,⟨(R u116 Z1019 116),(R Z5618 u42 42),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1950,Z6778,Z1950,Z1950⟩,⟨Z2978,Z7558,Z2978,Z2978⟩⟩,⟨⟨Z314,Z4774,Z314,Z314⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5870,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2188 u74 74),Z6963,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3163,(R Z7765 u119 119),Z3163,Z3163⟩⟩,⟨⟨(R Z560 u67 67),Z5064,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1478,Z6166,Z1478,Z1478⟩,⟨(R u112 Z2376 112),Z7136,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3394⟩,⟨⟨Z740,Z5241,Z740,Z740⟩,⟨(R u96 Z1653 96),(R Z6502 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2555 113),Z7401,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩⟩,⟨⟨⟨Z187,Z4032,Z187,Z187⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5671,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1976,Z6813,Z1976,Z1976⟩,⟨Z3006,(R (R Z7601 u99 99) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4878,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z5994 u99 99),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2242,(R Z7008 u99 99),Z2242,Z2242⟩,⟨Z3211,(R Z7795 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z618,Z5105,Z618,Z618⟩,⟨(R u32 Z1532 32),Z6286,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),Z7170,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3437⟩,⟨⟨Z775,Z5267,Z775,Z775⟩,⟨Z1759,(R Z6569 u99 99),Z1759,Z1759⟩,⟨(R u116 Z2673 116),(R Z7439 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3665⟩⟩,⟨⟨⟨Z256,(R Z4444 u42 42),Z256,Z256⟩,⟨Z1140,(R Z5733 u42 42),Z1140,Z1140⟩,⟨(R Z2027 u119 119),(R Z6854 u99 99),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3047 u115 115),(R (R Z7688 u89 89) u99 99),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z405,(R Z4930 u42 42),Z405,Z405⟩,⟨Z1403,(R Z6058 u89 89),Z1403,Z1403⟩,⟨(R u112 Z2287 112),Z7068,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z648,Z5142,Z648,Z648⟩,⟨(R u32 Z1576 32),Z6350,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2461 48),Z7322,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3493⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5357,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,Z6618,Z1822,Z1822⟩,⟨Z2775,(R Z7479 u119 119),Z2775,Z2775⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5516,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6737 u89 89),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R Z2866 u52 52),Z7528,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z295 u69 69),Z4720,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1229 96),Z5827,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z6932,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7733 u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),(R Z5037 u42 42),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1445 96),Z6137,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2344 u105 105),(R (R Z7119 u89 89) u99 99),(R Z2344 u105 105),(R Z2344 u105 105)⟩,Z3351⟩,⟨⟨Z705,Z5197,Z705,Z705⟩,⟨(R u32 Z1636 32),Z6418,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),(R Z7365 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3572⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3873,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u116 Z1024 116),Z5630,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1956,Z6791,Z1956,Z1956⟩,⟨Z2985,Z7565,Z2985,Z2985⟩⟩,⟨⟨Z319,Z4814,Z319,Z319⟩,⟨(R u10 Z1310 10),Z5879,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u41 Z2202 41),Z6969,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3179,(R (R Z7772 u99 99) u119 119),Z3179,Z3179⟩⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨(R Z1490 u21 21),Z6244,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2386 112),(R Z7142 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3412⟩,⟨⟨Z749,Z5252,Z749,Z749⟩,⟨(R u96 Z1657 96),(R Z6522 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7407 u119 119),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3633⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4148,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1114,Z5693,Z1114,Z1114⟩,⟨Z1989,(R (R Z6830 u89 89) u99 99),Z1989,Z1989⟩,⟨Z3018,Z7607,Z3018,Z3018⟩⟩,⟨⟨Z359,Z4906,Z359,Z359⟩,⟨Z1363,(R Z6014 u119 119),Z1363,Z1363⟩,⟨(R u48 Z2259 48),Z7028,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3236,Z7810,Z3236,Z3236⟩⟩,⟨⟨Z627,Z5118,Z627,Z627⟩,⟨(R u96 Z1546 96),Z6294,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2429 112),(R Z7298 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3447⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5284,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1763,(R Z6582 u99 99),Z1763,Z1763⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z7443 u89 89),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3675⟩⟩,⟨⟨⟨Z263,Z4492,Z263,Z263⟩,⟨(R u85 Z1175 85),Z5746,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2039 48),Z6862,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,(R Z7694 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4942,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R Z1407 u89 89),Z6070,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u41 Z2302 41),Z7074,(R u41 Z2302 41),(R u41 Z2302 41)⟩,Z3317⟩,⟨⟨Z656,Z5146,Z656,Z656⟩,⟨(R u32 Z1582 32),(R Z6366 u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2467 48),Z7329,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3510⟩,⟨⟨Z926,Z5385,Z926,Z926⟩,⟨(R u116 Z1856 116),Z6684,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2780,Z7486,Z2780,Z2780⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29274 ok29274)
