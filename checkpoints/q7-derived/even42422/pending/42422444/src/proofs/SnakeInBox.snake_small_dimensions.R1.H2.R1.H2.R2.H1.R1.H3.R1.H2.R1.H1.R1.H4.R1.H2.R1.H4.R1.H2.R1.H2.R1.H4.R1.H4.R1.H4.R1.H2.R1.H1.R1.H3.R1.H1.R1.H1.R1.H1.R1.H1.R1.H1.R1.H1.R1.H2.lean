import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954852741804097566) (lf 57349) (lf 57349)) (node (lf 61026049810447) (lf 891787497708077064) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965257) (lf 9076870022348193775636) (lf 7583965257) (lf 7583965257)) (node (lf 1153061709118619886) (lf 9224434994127162933316) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 81605370651179753903570950) (lf 963872585778118714) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 135252682399894) (lf 882782497342308364) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711885013) (lf 1125984577425539098) (lf 16711885013) (lf 16711885013)) (lf 3490079)) (node (node (lf 100615985488019) (lf 7822131135164449013776) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 78068681310222) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930637) (lf 135247850012708) (lf 68727060930637) (lf 68727060930637)) (lf 3227987)) (node (node (lf 86441664369572614550798358) (lf 8657453098) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1486230763086635018) (lf 7231799298206673846292) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 68727597867061) (lf 1062960569982205994) (lf 68727597867061) (lf 68727597867061)) (lf 810737552788455440))) (node (node (node (lf 1006706695) (lf 954857689941966892) (lf 1006706695) (lf 1006706695)) (node (lf 7583703057) (lf 1107960283043348488) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 1071939182068547606) (lf 64327135158341) (lf 64327135158341)) (node (lf 3227907) (lf 1126010965704982602) (lf 3227907) (lf 3227907))) (node (node (lf 79724190736521) (lf 927853684363739212) (lf 79724190736521) (lf 79724190736521)) (node (lf 2039993) (lf 1107962482066341900) (lf 2039993) (lf 2039993)) (node (lf 16779010202) (lf 1125984577425653786) (lf 16779010202) (lf 16779010202)) (lf 3244331)) (node (node (lf 101715094462601) (lf 7822131139562495524888) (lf 101715094462601) (lf 101715094462601)) (node (lf 499761) (lf 78068681359374) (lf 499761) (lf 499761)) (node (lf 69826572574799) (lf 107757643005990) (lf 69826572574799) (lf 69826572574799)) (lf 3490145)) (node (node (lf 270353) (lf 111056177938465) (lf 270353) (lf 270353)) (node (lf 100344827939109294114947084) (lf 81369363677204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139654621749430) (lf 909834881834975282) (lf 139654621749430) (lf 139654621749430)) (lf 878288798956634136))) (node (node (node (lf 1006739467) (lf 1080959579020197934) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 666609714020384780) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 1071939182068645910) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178765) (lf 1126035154961088628) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 981901277938794580) (lf 10403094675) (lf 10403094675)) (node (lf 137451705688218) (lf 1062926485658894348) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376054863) (lf 130849266024484) (lf 6376054863) (lf 6376054863)) (lf 3440961)) (node (node (lf 102815008792731) (lf 7527055295275178770462) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734143692805) (lf 1071934784022134798) (lf 46734143692805) (lf 46734143692805)) (node (lf 111225898279995991999184944) (lf 1071984262045827110) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3506545)) (node (node (lf 12349472904) (lf 5682263782215928414216) (lf 12349472904) (lf 12349472904)) (node (lf 1695823) (lf 81371645427732) (lf 1695823) (lf 1695823)) (node (lf 68727731871803) (lf 1071967769371164722) (lf 68727731871803) (lf 68727731871803)) (lf 1116982327987077144))) (node (node (node (lf 42334217707533) (lf 837769597188259894) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772698647) (lf 9224065668171392303116) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270018969750) (lf 1062931982679949334) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3424537)) (node (node (lf 810733705035423890) (lf 1144046257687216240) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685058221) (lf 7305586271203111387150) (lf 12685058221) (lf 12685058221)) (node (lf 1597603) (lf 1107993268392067108) (lf 1597603) (lf 1597603)) (lf 3424585)) (node (node (lf 85837127663781805736280084) (lf 882782497342234636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117661570228418) (lf 909805197839646734) (lf 117661570228418) (lf 117661570228418)) (node (lf 9445818464106941382832) (lf 130849266090026) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3506557)) (node (node (lf 90673421238059478307651596) (lf 74769341120520) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 8781541973183208931348) (lf 113813078204559) (lf 113813078204559)) (node (lf 139105067180221) (lf 130849669234738) (lf 139105067180221) (lf 139105067180221)) (lf 1116982328255512604)))) (node (node (node (node (lf 1597587) (lf 1080953531370700830) (lf 1597587) (lf 1597587)) (node (lf 131403519221903) (lf 1062924286098292744) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948559) (lf 693636809342795798) (lf 16174948559) (lf 16174948559)) (node (lf 1153061708850118846) (lf 8707773038774536716358) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 113810124972175) (lf 1135009371618508858) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 1062926485121482764) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 84665751126042) (lf 1794139) (lf 1794139)) (lf 3227941)) (node (node (lf 963870386017198226) (lf 5829873772398985314328) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819325087) (lf 1071934784022020110) (lf 12819325087) (lf 12819325087)) (node (lf 1639371844329504812) (lf 111055640805414) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3539285)) (node (node (lf 105014032031895) (lf 5503336481) (lf 105014032031895) (lf 105014032031895)) (node (lf 1053955576194228418) (lf 8781325800401094754324) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8121147479) (lf 130849266352170) (lf 8121147479) (lf 8121147479)) (lf 918823943845543952))) (node (node (node (lf 2617368583) (lf 1116987276527599660) (lf 2617368583) (lf 2617368583)) (node (lf 16174686383) (lf 639588115316588556) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 891795194289405974) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 1126029657402867794) (lf 3293443) (lf 3293443))) (node (node (lf 114908697059465) (lf 1080976071694614604) (lf 114908697059465) (lf 114908697059465)) (node (lf 32439015923739) (lf 882782500563746828) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369947) (lf 909811792627712026) (lf 8389369947) (lf 8389369947)) (lf 3457327)) (node (node (lf 6789122479188201341064) (lf 9297996768450533867548) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564857) (lf 78070828843022) (lf 1564857) (lf 1564857)) (node (lf 1648379043718479918) (lf 1126007667169984550) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3211625)) (node (node (lf 1319057) (lf 10805477458) (lf 1319057) (lf 1319057)) (node (lf 114912724082829) (lf 81367216209940) (lf 114912724082829) (lf 114912724082829)) (node (lf 113643749955258445950812216) (lf 1071964470836232242) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878297595049787416))) (node (node (node (lf 1812062219) (lf 819754099167117364) (lf 1812062219) (lf 1812062219)) (node (lf 64324987412517) (lf 8781316788803793485836) (lf 64324987412517) (lf 64324987412517)) (node (lf 65427317907527) (lf 7305793441184017317910) (lf 65427317907527) (lf 65427317907527)) (lf 3293455)) (node (node (lf 29139004497941) (lf 1144030864524427348) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 1107962482066882572) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 108856349179940) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 120409073885339) (lf 7822257243650597011486) (lf 120409073885339) (lf 120409073885339)) (node (lf 1459212463857246212) (lf 7453367389375915655182) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 132507192107241) (lf 130849669234726) (lf 132507192107241) (lf 132507192107241)) (lf 3424633)) (node (node (lf 32438747504683) (lf 666607514997129224) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 909808493555761172) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204713140443) (lf 127550328815666) (lf 140204713140443) (lf 140204713140443)) (lf 774708756574732316))) (node (node (node (lf 112710479126669) (lf 954863187500105782) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424633258023) (lf 909804095509135372) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 8781695096670051434518) (lf 5973401673) (lf 5973401673)) (lf 3244315)) (node (node (lf 1237015) (lf 5756068777307456864272) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 9076473702282449567758) (lf 16980091053) (lf 16980091053)) (node (lf 197920146980969) (lf 108859436351524) (lf 197920146980969) (lf 197920146980969)) (lf 3195211)) (node (node (lf 103914386186389) (lf 882783600947789838) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259987013) (lf 8781695092272004923406) (lf 57729259987013) (lf 57729259987013)) (node (lf 958547) (lf 107757643005994) (lf 958547) (lf 958547)) (lf 3408255)) (node (node (lf 129754989985965) (lf 1107960283042971656) (lf 129754989985965) (lf 129754989985965)) (node (lf 936862535504150670) (lf 8781559987581718446100) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153060609606910140) (lf 137447141703730) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 878296495940796446)))) (node (node (node (node (lf 2483101701) (lf 783720904101576748) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176731410574) (lf 882780299258789896) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948497) (lf 82466727821334) (lf 16174948497) (lf 16174948497)) (node (lf 1056881) (lf 1107994367903809606) (lf 1056881) (lf 1056881))) (node (node (lf 113260302041231) (lf 113260637044808) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416639157) (lf 882782497342373900) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 891797393312727066) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 13745439023113) (lf 6862891440528599253016) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 891790796242862094) (lf 17114325175) (lf 17114325175)) (node (lf 132507057627309) (lf 108856349179942) (lf 132507057627309) (lf 132507057627309)) (lf 3391835)) (node (node (lf 720663361889681550) (lf 10805477426) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 59928551710789) (lf 693635711978651668) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528440148023) (lf 1108013059601661994) (lf 66528440148023) (lf 66528440148023)) (lf 981874338628845584))) (node (node (node (lf 4765048839) (lf 819750800632234030) (lf 4765048839) (lf 4765048839)) (node (lf 1450129) (lf 7305550241306580729868) (lf 1450129) (lf 1450129)) (node (lf 102762974726248130400518164) (lf 82471157055510) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3449251) (lf 137447141703762) (lf 3449251) (lf 3449251))) (node (node (lf 114910844559501) (lf 954876381639639118) (lf 114910844559501) (lf 114910844559501)) (node (lf 94905178124558541550665770) (lf 8781541968785162420236) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820701) (lf 3355754532) (lf 6241820701) (lf 6241820701)) (lf 3473719)) (node (node (lf 1269787) (lf 8043735265026314502172) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 78073110544398) (lf 1515697) (lf 1515697)) (node (lf 140203773255855) (lf 1126008766681628710) (lf 140203773255855) (lf 140203773255855)) (lf 3342701)) (node (node (lf 1315079681447600132) (lf 630578717172793352) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 114912724033677) (lf 1071938082556919828) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905775456441) (lf 108857154650162) (lf 136905775456441) (lf 136905775456441)) (lf 878304192119652376))) (node (node (node (lf 5033385995) (lf 927840490224205876) (lf 5033385995) (lf 5033385995)) (node (lf 64324987297813) (lf 7453160222693544607756) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 9076680872263355498518) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3457297)) (node (node (lf 10182981059645284720644) (lf 1135024764781297750) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8389107765) (lf 8781316789903305113614) (lf 8389107765) (lf 8389107765)) (node (lf 778273) (lf 130849266090020) (lf 778273) (lf 778273)) (lf 3260741)) (node (node (lf 837756402579759250) (lf 9298113870836938735660) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1630279) (lf 882783600075374606) (lf 1630279) (lf 1630279)) (node (lf 132507192074417) (lf 137447141703718) (lf 132507192074417) (lf 132507192074417)) (lf 3539321)) (node (node (lf 1342104577880973322) (lf 9076464691784659927048) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 100949364644900102929432590) (lf 1071938082557018132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144052860663447770) (lf 135247849734194) (lf 1144052860663447770) (lf 1144052860663447770)) (lf 837759151358033948))) (node (node (node (lf 112160656195725) (lf 1080963977066709046) (lf 112160656195725) (lf 112160656195725)) (node (lf 65424633159703) (lf 76973598867468) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 9224443976037650251798) (lf 8120901717) (lf 8120901717)) (lf 3440925)) (node (node (lf 30238650327047) (lf 6862873421732043227152) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228341815) (lf 693632411296284686) (lf 4228341815) (lf 4228341815)) (node (lf 16644964585) (lf 111058459639844) (lf 16644964585) (lf 16644964585)) (lf 3391821)) (node (node (lf 720662262378037388) (lf 81369363652628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99135164195684672269221896) (lf 1071934784425279502) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 974899) (lf 1107993268392067114) (lf 974899) (lf 974899)) (lf 3539327)) (node (node (lf 1433647) (lf 1071931485487153160) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1071938082557280276) (lf 1712209) (lf 1712209)) (node (lf 115457138711704186634747998) (lf 891820486144081988) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 819744752982736926)))) (node (node (node (node (lf 4630618117) (lf 94568939323436) (lf 4630618117) (lf 4630618117)) (node (lf 3288719377) (lf 909801897023062024) (lf 3288719377) (lf 3288719377)) (node (lf 6107603027) (lf 1107967979624366102) (lf 6107603027) (lf 6107603027)) (node (lf 2105585) (lf 1062960569982271562) (lf 2105585) (lf 2105585))) (node (node (lf 9346855575561) (lf 131952334995528) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515701) (lf 1044912086343630860) (lf 1515701) (lf 1515701)) (node (lf 104576584825608357357895706) (lf 1062934181702942746) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309863)) (node (node (lf 84628054252200188107210760) (lf 9371648634557661675544) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9371806279240076607646) (lf 1062927584633077774) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1080994218401956012) (lf 7785037862) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3375457)) (node (node (lf 1318945) (lf 107757643005985) (lf 1318945) (lf 1318945)) (node (lf 59929625468997) (lf 81366679322644) (lf 59929625468997) (lf 59929625468997)) (node (lf 140204444672183) (lf 1108016358136594474) (lf 140204444672183) (lf 140204444672183)) (lf 1144003925214478352))) (node (node (node (lf 9740205138888510980100) (lf 927837191689322542) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 9076437672385918910476) (lf 3691421747) (lf 3691421747)) (node (lf 118761551593620) (lf 909809593067388950) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178761) (lf 1071986461471785068) (lf 3178761) (lf 3178761))) (node (node (lf 7674638256168252850316) (lf 1117005968225271886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528610971) (lf 1062926485121810444) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087639) (lf 135247849373732) (lf 6376087639) (lf 6376087639)) (lf 3506491)) (node (node (lf 50031738740763) (lf 7822194193255813709854) (lf 50031738740763) (lf 50031738740763)) (node (lf 1663171) (lf 909805195020877838) (lf 1663171) (lf 1663171)) (node (lf 1144045712696787118) (lf 129749620506662) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3375473)) (node (node (lf 161631833481222) (lf 639585916427550728) (lf 161631833481222) (lf 161631833481222)) (node (lf 936861435992506508) (lf 81367216242708) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058409375531192) (lf 1107994367903711282) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 954852741401444376))) (node (node (node (lf 42334217674763) (lf 1080962877555081268) (lf 42334217674763) (lf 42334217674763)) (node (lf 12349513876) (lf 693631310845132812) (lf 12349513876) (lf 12349513876)) (node (lf 135804116066455) (lf 9076689879462610255894) (lf 135804116066455) (lf 135804116066455)) (lf 3277079)) (node (node (lf 99516339658901) (lf 1135026963804553306) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107381) (lf 675618011847245838) (lf 12685107381) (lf 12685107381)) (node (lf 1777873) (lf 107757643005988) (lf 1777873) (lf 1777873)) (lf 3211591)) (node (node (lf 1286173) (lf 9298113888429124780108) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 9076689875064563744782) (lf 47834057990151) (lf 47834057990151)) (node (lf 132507057660081) (lf 111055640870954) (lf 132507057660081) (lf 132507057660081)) (lf 3391869)) (node (node (lf 24741897609229) (lf 7453160220494521352200) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 8707745989688981749780) (lf 131405666967751) (lf 131405666967751)) (node (lf 114852675792889672658419772) (lf 1108013059601662002) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 954852741669879836))) (node (node (node (lf 25840603766799) (lf 102265520717882) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168982) (lf 882782497342275596) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901657) (lf 84665214205978) (lf 8120901657) (lf 8120901657)) (lf 3359007)) (node (node (lf 100615582834835) (lf 6641539514444890226704) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309039) (lf 8559982882616152113166) (lf 4228309039) (lf 4228309039)) (node (lf 16846282987) (lf 129750157590564) (lf 16846282987) (lf 16846282987)) (lf 3440975)) (node (node (lf 1302559) (lf 891797397272313882) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 675621310382129172) (lf 1663051) (lf 1663051)) (node (lf 8389566549) (lf 1071965570347876394) (lf 8389566549) (lf 8389566549)) (lf 734173610343907344)) (node (node (lf 61026184060967) (lf 1062924286098227208) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465169) (lf 1044916485195890708) (lf 5436465169) (lf 5436465169)) (node (lf 115457138711701987074490430) (lf 1071964470836346948) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 107212987498526))))) (node (node (node (node (node (lf 90117) (lf 954870333990141982) (lf 90117) (lf 90117)) (node (lf 61027123585063) (lf 909801896485994504) (lf 61027123585063) (lf 61027123585063)) (node (lf 5436416017) (lf 1107966880113393684) (lf 5436416017) (lf 5436416017)) (node (lf 9445881521099734106302) (lf 1071964471239229508) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 81605370723237347941498886) (lf 981886984287633466) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1515577) (lf 891789696731267084) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 84665751093274) (lf 14564368537) (lf 14564368537)) (lf 3522847)) (node (node (lf 118209782210711) (lf 7895918111459421437968) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 909805195020763150) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930605) (lf 3355787302) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 86441664369572614550798350) (lf 17247387690) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1486237360156401674) (lf 7305586274501646270484) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 66528305913909) (lf 1071967769371164714) (lf 66528305913909) (lf 66528305913909)) (lf 819744752043212816))) (node (node (node (lf 2617319431) (lf 963864889196724268) (lf 2617319431) (lf 2617319431)) (node (lf 11879702701) (lf 1071931485890396168) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 1107967979624382486) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 1062960570519355466) (lf 3252619) (lf 3252619))) (node (node (lf 97316511015053) (lf 954875282128011340) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622809) (lf 1125976880844259340) (lf 16711622809) (lf 16711622809)) (node (lf 137453651968154) (lf 882790194863439898) (lf 137453651968154) (lf 137453651968154)) (lf 3309867)) (node (node (lf 119307280507017) (lf 6862963500321660567580) (lf 119307280507017) (lf 119307280507017)) (node (lf 499745) (lf 882783596853936142) (lf 499745) (lf 499745)) (node (lf 69826572574767) (lf 1071964470836232230) (lf 69826572574767) (lf 69826572574767)) (lf 3514795)) (node (node (lf 1319071) (lf 111059332120650) (lf 1319071) (lf 1319071)) (node (lf 100344827939109294114897932) (lf 1062930883167944724) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136356019486902) (lf 107757643006002) (lf 136356019486902) (lf 136356019486902)) (lf 774708756306296856))) (node (node (node (lf 1812045835) (lf 1116988376039227438) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579237) (lf 666609716167868428) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 82471157121046) (lf 65426781003847) (lf 65426781003847)) (lf 3326221)) (node (node (lf 10403111059) (lf 1080980469741125716) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 9076861010750892507148) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 7784972324) (lf 8523604055) (lf 8523604055)) (lf 3473729)) (node (node (lf 120407194837147) (lf 7822203200455068467230) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412128261) (lf 78073110609934) (lf 46734412128261) (lf 46734412128261)) (node (lf 111225898279995991998988336) (lf 1108013059601661990) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3252619)) (node (node (lf 15570763952) (lf 666607514057605128) (lf 15570763952) (lf 15570763952)) (node (lf 44535523139655) (lf 1107966880112787476) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523833435) (lf 111058459639858) (lf 8523833435) (lf 8523833435)) (lf 1134996726496591896))) (node (node (node (lf 42334217805837) (lf 100066497462326) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 76969169682444) (lf 65424767508519) (lf 65424767508519)) (node (lf 135254360244374) (lf 1071939182068908054) (lf 135254360244374) (lf 135254360244374)) (lf 3473689)) (node (node (lf 954848893111279762) (lf 1135043456478969976) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12685058205) (lf 7453160223793056235534) (lf 12685058205) (lf 12685058205)) (node (lf 15705063586) (lf 909835981346619428) (lf 15705063586) (lf 15705063586)) (lf 3457353)) (node (node (lf 85837127663781805736280076) (lf 693632416597884942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13826056386) (lf 1062927584633438222) (lf 13826056386) (lf 13826056386)) (node (lf 9445818463007429755056) (lf 7785037866) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3539325)) (node (node (lf 130304007577741) (lf 74770146426888) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717199) (lf 891794097865015316) (lf 131405532717199) (lf 131405532717199)) (node (lf 140754468946156) (lf 1108016358136594482) (lf 140754468946156) (lf 140754468946156)) (lf 1134996726765027356)))) (node (node (node (node (lf 13020446866) (lf 1116982328389730334) (lf 13020446866) (lf 13020446866)) (node (lf 104465417232526) (lf 1071931485487251464) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448465) (lf 693636811490279446) (lf 14027448465) (lf 14027448465)) (node (lf 1056895) (lf 909835984165224518) (lf 1056895) (lf 1056895))) (node (node (lf 113811198713999) (lf 1144016570873266234) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 1071933684510441484) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278171) (lf 891797393312661530) (lf 51133398278171) (lf 51133398278171)) (lf 3260709)) (node (node (lf 963870386419859607) (lf 6346382606463792283672) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325179) (lf 78073110495246) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441399271468) (lf 5503270950) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3359063)) (node (node (lf 105014032031887) (lf 10805198898) (lf 105014032031887) (lf 105014032031887)) (node (lf 1053962173263995074) (lf 675621315750838292) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8121147447) (lf 7785300010) (lf 8121147447) (lf 8121147447)) (lf 927831143100301328))) (node (node (node (lf 4764852231) (lf 1135001675037114412) (lf 4764852231) (lf 4764852231)) (node (lf 1450157) (lf 639588115450806284) (lf 1450157) (lf 1450157)) (node (lf 64327672045637) (lf 82468875354134) (lf 64327672045637) (lf 64327672045637)) (node (lf 3318163) (lf 130849669234770) (lf 3318163) (lf 3318163))) (node (node (lf 114910844559503) (lf 1117004868713644108) (lf 114910844559503) (lf 114910844559503)) (node (lf 67623924949035) (lf 9076680866765797359628) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869853) (lf 84670180638746) (lf 6241869853) (lf 6241869853)) (lf 3277107)) (node (node (lf 7969822190145161576596) (lf 7822338307344378200092) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564849) (lf 1044913185855193102) (lf 1564849) (lf 1564849)) (node (lf 140203907735759) (lf 108857154650150) (lf 140203907735759) (lf 140203907735759)) (lf 3309929)) (node (node (lf 29140078338053) (lf 17247928402) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713566560397) (lf 882786895388786708) (lf 112713566560397) (lf 112713566560397)) (node (lf 113643749955258445145505848) (lf 107759924707378) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 810737553325326360))) (node (node (node (lf 2885804043) (lf 837768497676632116) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 666609718449569804) (lf 64324987412501) (lf 64324987412501)) (node (lf 52232641372183) (lf 882787995840184342) (lf 52232641372183) (lf 52232641372183)) (lf 3375377)) (node (node (lf 46731190542357) (lf 981902377450422358) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 666610813532012558) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 111055640870948) (lf 8523603999) (lf 8523603999)) (lf 3178821)) (node (node (lf 102815008776339) (lf 6862999537914772619308) (lf 102815008776339) (lf 102815008776339)) (node (lf 13691822274) (lf 882783597793673230) (lf 13691822274) (lf 13691822274)) (node (lf 132507192107217) (lf 1108016358136594470) (lf 132507192107217) (lf 132507192107217)) (lf 3449251)) (node (node (lf 25841543503883) (lf 7231790284410349322248) (lf 25841543503883) (lf 25841543503883)) (node (lf 61028197556239) (lf 81369363791892) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204713140411) (lf 129749620506674) (lf 140204713140411) (lf 140204713140411)) (lf 783715955829489692))) (node (node (node (lf 112711552868493) (lf 963870386754863158) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258007) (lf 76971317166092) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901719) (lf 9076861016248450646038) (lf 8120901719) (lf 8120901719)) (lf 3277083)) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 693632410356760590) (lf 16980091037) (lf 16980091037)) (node (lf 197919610052680) (lf 1107994367903711268) (lf 197919610052680) (lf 197919610052680)) (lf 3244363)) (node (node (lf 103914386186381) (lf 1071934785297694734) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 1044913186661007374) (lf 40136939708425) (lf 40136939708425)) (node (lf 958515) (lf 1062957271447273514) (lf 958515) (lf 958515)) (lf 3441023)) (node (node (lf 129754184654988) (lf 74770146443272) (lf 129754184654988) (lf 129754184654988)) (node (lf 1071971074416656526) (lf 909808496374530068) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 140754468831420) (lf 1126035154961088562) (lf 140754468831420) (lf 140754468831420)) (lf 783715955963707422)))) (node (node (node (node (lf 4630585349) (lf 810742501865848876) (lf 4630585349) (lf 4630585349)) (node (lf 130854635823246) (lf 8707745983091911983112) (lf 130854635823246) (lf 130854635823246)) (node (lf 1080978823360118928) (lf 82468875304982) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2105599) (lf 8781713137456840015942) (lf 2105599) (lf 2105599))) (node (node (lf 113261375783055) (lf 116559171977288) (lf 113261375783055) (lf 113261375783055)) (node (lf 1515703) (lf 891789696731332620) (lf 1515703) (lf 1515703)) (node (lf 67626072694811) (lf 909811792090644506) (lf 67626072694811) (lf 67626072694811)) (lf 3211559)) (node (node (lf 84626873552489231146975240) (lf 8043483061248158040088) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819226783) (lf 909805195020779534) (lf 12819226783) (lf 12819226783)) (node (lf 139104127393965) (lf 111055640870950) (lf 139104127393965) (lf 139104127393965)) (lf 3440987)) (node (node (lf 855771900802187414) (lf 17247928370) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 42336231399437) (lf 693635714260353044) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 1071986461069115434) (lf 8523800631) (lf 8523800631)) (lf 1080953530431176720))) (node (node (node (lf 1122313) (lf 837765199141748782) (lf 1122313) (lf 1122313)) (node (lf 1974449) (lf 8707502790911056789516) (lf 1974449) (lf 1974449)) (node (lf 119311307415701) (lf 1107967979624415254) (lf 119311307415701) (lf 119311307415701)) (node (lf 3482023) (lf 1126035154961088594) (lf 3482023) (lf 3482023))) (node (node (lf 114910844559497) (lf 963883580894396494) (lf 114910844559497) (lf 114910844559497)) (node (lf 94905178124558541550665754) (lf 891789699818504204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369933) (lf 111055640772644) (lf 8389369933) (lf 8389369933)) (lf 3506487)) (node (node (lf 32437673631771) (lf 9298113862040845713436) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445588753034933305504) (lf 1125977980355821582) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1144046262788374734) (lf 111056177938470) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3244399)) (node (node (lf 30239724199943) (lf 630578717978099720) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306155323533) (lf 81371645394964) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153058410315186360) (lf 1062958370958917682) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 89620398800920))) (node (node (node (lf 5033517067) (lf 954862087988478004) (lf 5033517067) (lf 5033517067)) (node (lf 93091568025198314593222676) (lf 675616915422625804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 891795195094941718) (lf 135804250415303) (lf 135804250415303)) (lf 3490065)) (node (node (lf 10182981059645553156100) (lf 1144031964036055126) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094009373) (lf 666610817961197582) (lf 4094009373) (lf 4094009373)) (node (lf 761889) (lf 7785037860) (lf 761889) (lf 761889)) (lf 3293509)) (node (node (lf 981871590655615122) (lf 9297996781644673400884) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 47834058006599) (lf 891790797048430606) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507191877809) (lf 1126035154961088550) (lf 132507191877809) (lf 132507191877809)) (lf 3187075)) (node (node (lf 1417261) (lf 675614713446580232) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 81371645493268) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144052860663447738) (lf 137447141425202) (lf 1144052860663447738) (lf 1144052860663447738)) (lf 89620667236380))) (node (node (node (lf 112161729937549) (lf 1116992774085738550) (lf 112161729937549) (lf 112161729937549)) (node (lf 93696104730989123407855638) (lf 1107962482066227212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 1107967979625021462) (lf 5973385241) (lf 5973385241)) (lf 3473693)) (node (node (lf 47832447049751) (lf 5829873768000938803216) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341807) (lf 7305604285601620901902) (lf 4228341807) (lf 4228341807)) (node (lf 16040960235) (lf 130849266352164) (lf 16040960235) (lf 16040960235)) (lf 3440973)) (node (node (lf 846764701413228692) (lf 81371645354004) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 99135754527523827993837576) (lf 9076870019049658892302) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1007699) (lf 909835981346619434) (lf 1007699) (lf 1007699)) (lf 734170311808974864)) (node (node (lf 26941189349415) (lf 1107960283042988040) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 81371645755412) (lf 5436465229) (lf 5436465229)) (node (lf 115457138711704186634747966) (lf 909834882371895364) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 837759151492251678)))) (node (node (node (node (lf 2483200005) (lf 918828892922937388) (lf 2483200005) (lf 2483200005)) (node (lf 7583703087) (lf 909801899304763400) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 82466727837718) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 1071967769371230282) (lf 3162371) (lf 3162371))) (node (node (lf 82209907429036952849072140) (lf 136350381572168) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 1062926485121548300) (lf 12416622745) (lf 12416622745)) (node (lf 138003407790235) (lf 1071941381091901466) (lf 138003407790235) (lf 138003407790235)) (lf 3326247)) (node (node (lf 84628054252200188107194376) (lf 6346391613663047041048) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516157) (lf 1071934784022036494) (lf 516157) (lf 516157)) (node (lf 1135037413930401964) (lf 135247849472038) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3408225)) (node (node (lf 270367) (lf 107759924707361) (lf 270367) (lf 270367)) (node (lf 59928551661581) (lf 81367216193556) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775308983) (lf 1126030756914511914) (lf 136905775308983) (lf 136905775308983)) (lf 734172511369134104))) (node (node (node (lf 9740205143286557491204) (lf 954858789453594670) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3959857203) (lf 666609713080860684) (lf 3959857203) (lf 3959857203)) (node (lf 14295793812) (lf 82468875419670) (lf 14295793812) (lf 14295793812)) (node (lf 3211529) (lf 1108015258625015916) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252850312) (lf 1135020366734786638) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104466222637210) (lf 1107962482066604044) (lf 104466222637210) (lf 104466222637210)) (node (lf 6376087631) (lf 3355787300) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 10404368998033204142090) (lf 7895981169550786134046) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1613893) (lf 78070828908558) (lf 1613893) (lf 1613893)) (node (lf 1974385) (lf 130849266352166) (lf 1974385) (lf 1974385)) (lf 3441009)) (node (node (lf 1324087980348203014) (lf 639585916695986184) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1062963875027697804) (lf 882786895388819476) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056315) (lf 1126008766681628722) (lf 2056315) (lf 2056315)) (lf 963859940656201752))) (node (node (node (lf 15944059559941) (lf 1116991674574110772) (lf 15944059559941) (lf 15944059559941)) (node (lf 12617949332) (lf 693631311247785996) (lf 12617949332) (lf 12617949332)) (node (lf 135254427492550) (lf 9224263832052555104278) (lf 135254427492550) (lf 135254427492550)) (lf 3293463)) (node (node (lf 117108525703317) (lf 1144034163059310682) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107373) (lf 675618011981463566) (lf 12685107373) (lf 12685107373)) (node (lf 140751985574048) (lf 1062957271447273508) (lf 140751985574048) (lf 140751985574048)) (lf 3227975)) (node (node (lf 15944730714125) (lf 630578723279699976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468216364308684806) (lf 909805195557945358) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 132506789224625) (lf 5503336490) (lf 132506789224625) (lf 132506789224625)) (lf 3416479)) (node (node (lf 59926403964965) (lf 675614716399370248) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 8781532965983954173972) (lf 114912858267791) (lf 114912858267791)) (node (lf 114852675792889672658288700) (lf 1071986461069115442) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963859940924637212))) (node (node (node (lf 43432789811215) (lf 918836589504331834) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682408119) (lf 1062926485121449996) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384981) (lf 84665751076890) (lf 14564384981) (lf 14564384981)) (lf 3408159)) (node (node (lf 100615985504407) (lf 6862900443329807499280) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309023) (lf 8781343811501069385742) (lf 4228309023) (lf 4228309023)) (node (lf 16040943819) (lf 1126029657402867748) (lf 16040943819) (lf 16040943819)) (lf 3490127)) (node (node (lf 17044242358287) (lf 107756703219745) (lf 17044242358287) (lf 17044242358287)) (node (lf 50033081294923) (lf 675621310516346900) (lf 50033081294923) (lf 50033081294923)) (node (lf 8389566517) (lf 108859436351530) (lf 8389566517) (lf 8389566517)) (lf 878288798419763216)) (node (node (lf 34637770743847) (lf 1071931485487185928) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436448841) (lf 8781713109969049321492) (lf 5436448841) (lf 5436448841)) (node (lf 140204578889967) (lf 107759924822084) (lf 140204578889967) (lf 140204578889967)) (lf 918823944785068062))))) (node (node (node (node (node (lf 141837671120900) (lf 963859941058854942) (lf 141837671120900) (lf 141837671120900)) (node (lf 61026049777679) (lf 74772294025224) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 1125981278891311124) (lf 7583965201) (lf 7583965201)) (node (lf 1153061709118619838) (lf 9076870048736472842308) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 81605370723245044522893318) (lf 1080966176089964602) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825655861) (lf 909804095509184524) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 84667898576922) (lf 16711884953) (lf 16711884953)) (lf 3178789)) (node (node (lf 819742003801809042) (lf 8043492064049366286352) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819325111) (lf 1044913185855143950) (lf 12819325111) (lf 12819325111)) (node (lf 62129722466349) (lf 107756703268902) (lf 62129722466349) (lf 62129722466349)) (lf 3342675)) (node (node (lf 86441664369572614550765582) (lf 7784972321) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1486237360290619402) (lf 7453160227091591118868) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 68727329169461) (lf 111058459639850) (lf 68727329169461) (lf 68727329169461)) (lf 837759150552727568))) (node (node (node (lf 4764803079) (lf 981879287706239020) (lf 4764803079) (lf 4764803079)) (node (lf 1450159) (lf 9224443968341068857352) (lf 1450159) (lf 1450159)) (node (lf 64327135158293) (lf 1125982378402299926) (lf 64327135158293) (lf 64327135158293)) (node (lf 3260675) (lf 127551134302290) (lf 3260675) (lf 3260675))) (node (node (lf 114908697059469) (lf 963882481382768716) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 882782498282045452) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 891797394118197274) (lf 6241869909) (lf 6241869909)) (lf 3326251)) (node (node (lf 101715094446217) (lf 8855211860285916020764) (lf 101715094446217) (lf 101715094446217)) (node (lf 96718788214909369626001440) (lf 891790796242894862) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 62129856700463) (lf 107759924707366) (lf 62129856700463) (lf 62129856700463)) (lf 3539297)) (node (node (lf 1319069) (lf 1071967769371164705) (lf 1319069) (lf 1319069)) (node (lf 114912724082885) (lf 1071938082556903444) (lf 114912724082885) (lf 114912724082885)) (node (lf 139654554370230) (lf 1044942872669356082) (lf 139654554370230) (lf 139654554370230)) (lf 878296495538143256))) (node (node (node (lf 2885787659) (lf 1135002774548742190) (lf 2885787659) (lf 2885787659)) (node (lf 33538661834789) (lf 8559955859918876213260) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 1107967979624480790) (lf 47834326425623) (lf 47834326425623)) (lf 3211535)) (node (node (lf 84672462880915) (lf 1117009266760155220) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094124085) (lf 9224434963340837355532) (lf 4094124085) (lf 4094124085)) (node (lf 6376054815) (lf 135247849406500) (lf 6376054815) (lf 6376054815)) (lf 3506497)) (node (node (lf 102814874558611) (lf 837756396941819934) (lf 102814874558611) (lf 102814874558611)) (node (lf 1459208065542299652) (lf 1107963581577969678) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 111225898279995991730552880) (lf 1071986461069115430) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3375481)) (node (node (lf 15570698376) (lf 666607514191822856) (lf 15570698376) (lf 15570698376)) (node (lf 52232104534087) (lf 882786895388885012) (lf 52232104534087) (lf 52232104534087)) (node (lf 8523833403) (lf 1107996566926999602) (lf 8523833403) (lf 8523833403)) (lf 1144003925751349272))) (node (node (node (lf 81000834017453136196747268) (lf 918834390481076278) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34638307680295) (lf 882782497342259212) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 82471157383190) (lf 1777753) (lf 1777753)) (lf 3490073)) (node (node (lf 954862087250813074) (lf 1144050655733727352) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16980091061) (lf 675618014934253582) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 1062958370958917668) (lf 1908841) (lf 1908841)) (lf 3539273)) (node (node (lf 85837127663781805736230924) (lf 78073982910478) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14362927298) (lf 1071934784022396942) (lf 14362927298) (lf 14362927298)) (node (lf 974965) (lf 135247849472042) (lf 974965) (lf 974965)) (lf 3359103)) (node (node (lf 130304812884109) (lf 1071931485487136776) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 9076689878363098628116) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153060609606910140) (lf 1126030756914511922) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1144003926019784732)))) (node (node (node (node (lf 872488965) (lf 1134996726899245086) (lf 872488965) (lf 872488965)) (node (lf 130854635831471) (lf 74774575726600) (lf 130854635831471) (lf 130854635831471)) (node (lf 16174948557) (lf 8707556839604143472662) (lf 16174948557) (lf 16174948557)) (node (lf 1056893) (lf 1071965570347974726) (lf 1056893) (lf 1056893))) (node (node (lf 113811198828687) (lf 112161125400648) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639541) (lf 1107962482066276364) (lf 8120639541) (lf 8120639541)) (node (lf 51133398212635) (lf 84667898609690) (lf 51133398212635) (lf 51133398212635)) (lf 3309861)) (node (node (lf 963870386419851410) (lf 6420169582758764707864) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 78068681326606) (lf 12819292335) (lf 12819292335)) (node (lf 139104396091597) (lf 7784972326) (lf 139104396091597) (lf 139104396091597)) (lf 3424599)) (node (node (lf 105014031999119) (lf 8657715250) (lf 105014031999119) (lf 105014031999119)) (node (lf 1053962173398212802) (lf 9076473705580984451092) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 69827109511255) (lf 135247849734186) (lf 69827109511255) (lf 69827109511255)) (lf 954852740864573456))) (node (node (node (lf 2617434119) (lf 1144008874291871788) (lf 2617434119) (lf 2617434119)) (node (lf 11879686289) (lf 639588115719241740) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 1062931982679621654) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326211) (lf 1108016358136594514) (lf 3326211) (lf 3326211))) (node (node (lf 97316510998665) (lf 1135019267223158860) (lf 97316510998665) (lf 97316510998665)) (node (lf 67623924949019) (lf 9224254819355742208012) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820749) (lf 9224434971037418749978) (lf 6241820749) (lf 6241820749)) (lf 3309875)) (node (node (lf 7969822190145161576584) (lf 8043699236229295472668) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548473) (lf 1062927584633110542) (lf 1548473) (lf 1548473)) (node (lf 140203907735727) (lf 1071965570347876390) (lf 140203907735727) (lf 140203907735727)) (lf 3244397)) (node (node (lf 160531650748420) (lf 5460866824533992112136) (lf 160531650748420) (lf 160531650748420)) (node (lf 130305886871693) (lf 891794094777745428) (lf 130305886871693) (lf 130305886871693)) (node (lf 113643749955257345633878072) (lf 1107993268392067122) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819744752580083736))) (node (node (node (lf 5033287691) (lf 98966985834548) (lf 5033287691) (lf 5033287691)) (node (lf 31339638464533) (lf 9076464693983683182604) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 8560172038198548529174) (lf 65426780905495) (lf 65426780905495)) (lf 3408145)) (node (node (lf 46732801155093) (lf 1080981569252753494) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074925) (lf 7231790287708884205582) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 5503336484) (lf 778333) (lf 778333)) (lf 3195205)) (node (node (lf 120407194820755) (lf 7822230229749414133804) (lf 120407194820755) (lf 120407194820755)) (node (lf 14228693186) (lf 8707745986390446866446) (lf 14228693186) (lf 14228693186)) (node (lf 132507192107185) (lf 1126030756914511910) (lf 132507192107185) (lf 132507192107185)) (lf 3473785)) (node (node (lf 1342097980676988938) (lf 666607517144612872) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 61028197523471) (lf 1044916484390141972) (lf 61028197523471) (lf 61028197523471)) (node (lf 139105067032763) (lf 130849266352178) (lf 139105067032763) (lf 139105067032763)) (lf 810737553593761820))) (node (node (node (lf 112711552966797) (lf 963877534855512118) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 1062926485121433612) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 1071939182471790614) (lf 5973401625) (lf 5973401625)) (lf 3375389)) (node (node (lf 47830836387863) (lf 6346364587667236257808) (lf 47830836387863) (lf 47830836387863)) (node (lf 9298010295745849426076) (lf 693632410490978318) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 197920146923592) (lf 1062960569982205988) (lf 197920146923592) (lf 197920146923592)) (lf 3293515)) (node (node (lf 103914386137229) (lf 78073983565838) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 9076842997451894620174) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007735) (lf 1071964470836232234) (lf 1007735) (lf 1007735)) (lf 3473791)) (node (node (lf 1062952877965025420) (lf 891787497707978760) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1071971074416623758) (lf 9076707892761608142868) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2089087) (lf 891820483862380612) (lf 2089087) (lf 2089087)) (lf 878297595452440606)))) (node (node (node (node (lf 1409392645) (lf 819749701120606252) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 882780301540491272) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 1044917583901655062) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105597) (lf 9076861042636729712710) (lf 2105597) (lf 2105597))) (node (node (lf 113261375897743) (lf 117658683621448) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416639129) (lf 909804095509250060) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 84667898675226) (lf 67626072629275) (lf 67626072629275)) (lf 3227943)) (node (node (lf 84628054144109948558278664) (lf 9150287705672744402968) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 17114325167) (lf 78070828810254) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399416012) (lf 5503336486) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3490139)) (node (node (lf 855771900802187406) (lf 135247849472033) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 59928551710733) (lf 9076491719979493965844) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826975031351) (lf 1126029657402867754) (lf 69826975031351) (lf 69826975031351)) (lf 1116982327450206224))) (node (node (node (lf 40133852209159) (lf 95668450951214) (lf 40133852209159) (lf 40133852209159)) (node (lf 16174686353) (lf 8781289767206029213708) (lf 16174686353) (lf 16174686353)) (node (lf 14497259716) (lf 882787994900512790) (lf 14497259716) (lf 14497259716)) (node (lf 3514795) (lf 1071984262448529512) (lf 3514795) (lf 3514795))) (node (node (lf 6493974569610265067656) (lf 981897979403911246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 94905178124558541550600218) (lf 909804096046317580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241755165) (lf 130849265991716) (lf 6241755165) (lf 6241755165)) (lf 3359035)) (node (node (lf 50029859676187) (lf 774706002158518302) (lf 50029859676187) (lf 50029859676187)) (node (lf 1614019) (lf 882783596854001678) (lf 1614019) (lf 1614019)) (node (lf 1144046262788374702) (lf 1071967769371164710) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3285391)) (node (node (lf 161631833538599) (lf 8707493781512778776584) (lf 161631833538599) (lf 161631833538599)) (node (lf 130305886822541) (lf 1107966880112754708) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315055288) (lf 1071965570347876402) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 918823944382414872))) (node (node (node (lf 1155085) (lf 963869287243235380) (lf 1155085) (lf 1155085)) (node (lf 103366442524820) (lf 8707538819708075819020) (lf 103366442524820) (lf 103366442524820)) (node (lf 119311441649815) (lf 8560181045397803286550) (lf 119311441649815) (lf 119311441649815)) (lf 3277077)) (node (node (lf 86321931657363) (lf 1080983768276009050) (lf 86321931657363) (lf 86321931657363)) (node (lf 8389107757) (lf 9076464695083194810382) (lf 8389107757) (lf 8389107757)) (node (lf 729121) (lf 135247849472036) (lf 729121) (lf 729121)) (lf 3342661)) (node (node (lf 981886983818403986) (lf 9298113875234985246772) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 43435608825863) (lf 8560181040999756775438) (lf 43435608825863) (lf 43435608825863)) (node (lf 132507057856721) (lf 107756703334442) (lf 132507057856721) (lf 132507057856721)) (lf 3219847)) (node (node (lf 26941055131685) (lf 675614714251886600) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967755) (lf 1107966880112853012) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135045110511911098) (lf 1071984262045827122) (lf 1135045110511911098) (lf 1135045110511911098)) (lf 918823944650850332))) (node (node (node (lf 112161730035853) (lf 1135007172595253302) (lf 112161730035853) (lf 112161730035853)) (node (lf 135802102669463) (lf 1125976880844144652) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901705) (lf 1125982378402938902) (lf 8120901705) (lf 8120901705)) (lf 3490077)) (node (node (lf 10256632915856673923078) (lf 6346391609265000529936) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228341791) (lf 7453178238191565750286) (lf 4228341791) (lf 4228341791)) (node (lf 16846266603) (lf 7785300004) (lf 16846266603) (lf 16846266603)) (lf 3457357)) (node (node (lf 846764701413228684) (lf 882787994900373526) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99135754527527676485877768) (lf 9224443971639603740686) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1007667) (lf 108857154650154) (lf 1007667) (lf 1007667)) (lf 878285499884830736)) (node (node (lf 26941189349391) (lf 1125974681820905480) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 1107966880113115156) (lf 5436465225) (lf 5436465225)) (node (lf 115457138711704186634616894) (lf 909834884653596740) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 878304192522305566)))) (node (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 3288702993) (lf 1071931485487513608) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 891795194289373206) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 3195139) (lf 111058459705418) (lf 3195139) (lf 3195139))) (node (node (lf 82209907429036952849072136) (lf 138549404860488) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 1071933684510507020) (lf 16711622837) (lf 16711622837)) (node (lf 16779010250) (lf 84670180376602) (lf 16779010250) (lf 16779010250)) (lf 3162411)) (node (node (lf 84122774184073) (lf 6420178589958019465240) (lf 84122774184073) (lf 84122774184073)) (node (lf 516145) (lf 78073110511630) (lf 516145) (lf 516145)) (node (lf 1135039063399170220) (lf 137447141163046) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3440993)) (node (node (lf 270365) (lf 1107993268392067105) (lf 270365) (lf 270365)) (node (lf 100344827939109294114947140) (lf 882786895388770324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140204310192311) (lf 135247850012714) (lf 140204310192311) (lf 140204310192311)) (lf 878287699444989976))) (node (node (node (lf 10268844169) (lf 963865988708352046) (lf 10268844169) (lf 10268844169)) (node (lf 3959873587) (lf 666609713215078412) (lf 3959873587) (lf 3959873587)) (node (lf 118761551593620) (lf 1044917583901769750) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293449) (lf 1126030756914561134) (lf 3293449) (lf 3293449))) (node (node (lf 7674638256168252833928) (lf 1144027565989544014) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 9076842996352382992396) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523604059) (lf 108856349114404) (lf 8523604059) (lf 8523604059)) (lf 3375425)) (node (node (lf 10404369013426501148682) (lf 8043555122140730982430) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 46734412161093) (lf 1044913185855258638) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856946281) (lf 7785300006) (lf 62129856946281) (lf 62129856946281)) (lf 3457393)) (node (node (lf 15637815433) (lf 8707502788712033533960) (lf 15637815433) (lf 15637815433)) (node (lf 1062962225558880396) (lf 81369363726356) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69827377979483) (lf 111056177938482) (lf 69827377979483) (lf 69827377979483)) (lf 981874339165716504))) (node (node (node (lf 24740957921293) (lf 1135006073083625524) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 693631311784656908) (lf 1499191) (lf 1499191)) (node (lf 118761685827734) (lf 909809593604456470) (lf 118761685827734) (lf 118761685827734)) (lf 3375385)) (node (node (lf 117110136316053) (lf 1117024659922944112) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107357) (lf 675618012249899022) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 1071964470836232228) (lf 1925315) (lf 1925315)) (lf 3293511)) (node (node (lf 85835946946058649289785356) (lf 666609719321985036) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1468220762355195910) (lf 8707773007988211138574) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9445818464107210014928) (lf 127550328553514) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3441021)) (node (node (lf 59926403964941) (lf 8781325793804024987656) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 882786898610257940) (lf 131405666967695) (lf 131405666967695)) (node (lf 114852675792889672121417788) (lf 129750157590578) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 981874339434151964))) (node (node (node (lf 43433863553039) (lf 927843788759089210) (lf 43433863553039) (lf 43433863553039)) (node (lf 1107989974287310998) (lf 1071933684510408716) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16711885015) (lf 1062934181702828058) (lf 16711885015) (lf 16711885015)) (lf 3440927)) (node (node (lf 118208171548823) (lf 711647910793822224) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341879) (lf 78067876003854) (lf 8523341879) (lf 8523341879)) (node (lf 16846250187) (lf 130849669234724) (lf 16846250187) (lf 16846250187)) (lf 3539279)) (node (node (lf 86440483642843358226989070) (lf 3355787297) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 43435877294091) (lf 675621310784782356) (lf 43435877294091) (lf 43435877294091)) (node (lf 7852433461) (lf 1126008766681628714) (lf 7852433461) (lf 7852433461)) (lf 774708755769425936)) (node (node (lf 25841409253391) (lf 1107960283043020808) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965261) (lf 1062930883705405460) (lf 7583965261) (lf 7583965261)) (node (lf 140204578889919) (lf 1107993268392181828) (lf 140204578889919) (lf 140204578889919)) (lf 918841536971112478))))) (node (node (node (node (node (lf 1335443) (lf 981874339568369694) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 1044909887320375304) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448525) (lf 693636808537489430) (lf 14027448525) (lf 14027448525)) (node (lf 1153061709118554302) (lf 909835981883523142) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 96217938927759) (lf 1116994973108994106) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 76971317215244) (lf 3825655833) (lf 3825655833)) (node (lf 1117012018962530456) (lf 1107970178647638042) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3195173)) (node (node (lf 963857191877664914) (lf 9297870661063897497616) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819325103) (lf 1062927584633061390) (lf 12819325103) (lf 12819325103)) (node (lf 68726792233005) (lf 108856349114406) (lf 68726792233005) (lf 68726792233005)) (lf 3391829)) (node (node (lf 87421577519247) (lf 107756703334433) (lf 87421577519247) (lf 87421577519247)) (node (lf 120410416455883) (lf 675621313469136916) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 129749620506666) (lf 2023543) (lf 2023543)) (lf 89619861930000))) (node (node (node (lf 1543626759) (lf 1080958479508570156) (lf 1543626759) (lf 1543626759)) (node (lf 11879702673) (lf 5460875833932270125068) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610181) (lf 82466727870486) (lf 64327403610181) (lf 64327403610181)) (node (lf 3285391) (lf 129750157590610) (lf 3285391) (lf 3285391))) (node (node (lf 97316511015049) (lf 981896879892283468) (lf 97316511015049) (lf 97316511015049)) (node (lf 33539064487979) (lf 8707745985290935238668) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869901) (lf 9224263834251578359834) (lf 6241869901) (lf 6241869901)) (lf 3457325)) (node (node (lf 119307280490633) (lf 9297933718055750565916) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 909805195020812302) (lf 1564861) (lf 1564861)) (node (lf 69826438094895) (lf 1107993268392067110) (lf 69826438094895) (lf 69826438094895)) (lf 3178857)) (node (node (lf 1319065) (lf 7785300001) (lf 1319065) (lf 1319065)) (node (lf 130306155323595) (lf 81371645378580) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528440393833) (lf 1062957271447273522) (lf 66528440393833) (lf 66528440393833)) (lf 783715955561054232))) (node (node (node (lf 5033271307) (lf 1144009973803499566) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 8707529812508821061644) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 1125982378402398230) (lf 65426781003799) (lf 65426781003799)) (lf 3244303)) (node (node (lf 1220629) (lf 1135023665269669972) (lf 1220629) (lf 1220629)) (node (lf 4094124077) (lf 9076870017950147264524) (lf 4094124077) (lf 4094124077)) (node (lf 8523604047) (lf 137447141097508) (lf 8523604047) (lf 8523604047)) (lf 3522881)) (node (node (lf 120407060603027) (lf 7527109338470707314718) (lf 120407060603027) (lf 120407060603027)) (node (lf 1459212463588810756) (lf 1125977980355887118) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 111225898279994892218925104) (lf 129750157590566) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3408249)) (node (node (lf 15570763912) (lf 666607514460258312) (lf 15570763912) (lf 15570763912)) (node (lf 61028197556295) (lf 891794094777843732) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827243499579) (lf 1126010965704917042) (lf 69827243499579) (lf 69827243499579)) (lf 734173611149213724))) (node (node (node (lf 95118293082253) (lf 927841589735833654) (lf 95118293082253) (lf 95118293082253)) (node (lf 30239992635415) (lf 891789696731217932) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 1107967979624742934) (lf 5973401685) (lf 5973401685)) (lf 3522841)) (node (node (lf 954862087519248530) (lf 1144052854756982908) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992669) (lf 8781325797102559870990) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642313) (lf 1071965570347876388) (lf 66528037642313) (lf 66528037642313)) (lf 3162443)) (node (node (lf 86322065875085) (lf 78073983025166) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 78073110872078) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007733) (lf 137447141163050) (lf 1007733) (lf 1007733)) (lf 3383707)) (node (node (lf 103365905588364) (lf 74774575611912) (lf 103365905588364) (lf 103365905588364)) (node (lf 1071971074416656582) (lf 909808494092828692) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140754468946108) (lf 135247850012722) (lf 140754468946108) (lf 140754468946108)) (lf 774708756708950046)))) (node (node (node (node (lf 1409359877) (lf 1144003926154002462) (lf 1409359877) (lf 1409359877)) (node (lf 130853696299150) (lf 1107960283043086344) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027432081) (lf 9076491721079005593622) (lf 14027432081) (lf 14027432081)) (node (lf 1056889) (lf 108859436449862) (lf 1056889) (lf 1056889))) (node (node (lf 95668115996815) (lf 112163272884296) (lf 95668115996815) (lf 95668115996815)) (node (lf 8120639513) (lf 1125976880844193804) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 1062934181702877210) (lf 67626072694859) (lf 67626072694859)) (lf 3326245)) (node (node (lf 1253401) (lf 6641530511643681980440) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 882783596853903374) (lf 12819292319) (lf 12819292319)) (node (lf 139104396091565) (lf 107756703334438) (lf 139104396091565) (lf 139104396091565)) (lf 3359067)) (node (node (lf 7010483411371519295630) (lf 17247649842) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1679437) (lf 693635709831168020) (lf 1679437) (lf 1679437)) (node (lf 69827109511223) (lf 1071984262045827114) (lf 69827109511223) (lf 69827109511223)) (lf 963859940119330832))) (node (node (node (lf 4764917767) (lf 810743601377476654) (lf 4764917767) (lf 4764917767)) (node (lf 16174686381) (lf 639588116256112652) (lf 16174686381) (lf 16174686381)) (node (lf 102762974726248130400632852) (lf 1071939182068580374) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3350935) (lf 135247850012754) (lf 3350935) (lf 3350935))) (node (node (lf 114908697043081) (lf 1144026466477916236) (lf 114908697043081) (lf 114908697043081)) (node (lf 67623924883483) (lf 8707754992490189996044) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369941) (lf 1107970178648277018) (lf 8389369941) (lf 8389369941)) (lf 3391797)) (node (node (lf 7969822190145161560200) (lf 9298077833243826683932) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548465) (lf 1071934784022069262) (lf 1548465) (lf 1548465)) (node (lf 132507191861423) (lf 1107994367903711270) (lf 132507191861423) (lf 132507191861423)) (lf 3309933)) (node (node (lf 160532187619332) (lf 630578717038575624) (lf 160532187619332) (lf 160532187619332)) (node (lf 130306155323589) (lf 81369363693588) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905775456473) (lf 909835981346619442) (lf 136905775456473) (lf 136905775456473)) (lf 837759151089598488))) (node (node (node (lf 2885902347) (lf 918833290969448500) (lf 2885902347) (lf 2885902347)) (node (lf 33538661720085) (lf 675616913275142156) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 882787998121885718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440913)) (node (node (lf 46732801187861) (lf 1117010366271782998) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 666610815679496206) (lf 4094074909) (lf 4094074909)) (node (lf 778321) (lf 129749620244516) (lf 778321) (lf 778321)) (lf 3227973)) (node (node (lf 120409073901723) (lf 9297969755648862617644) (lf 120409073901723) (lf 120409073901723)) (node (lf 116561924366530) (lf 8781532962685419290638) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507192074449) (lf 135247850012710) (lf 132507192074449) (lf 132507192074449)) (lf 3506553)) (node (node (lf 1342104577746755594) (lf 666607519426314248) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 100948774286038799349235726) (lf 1062930883168059412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140204578660539) (lf 7785300018) (lf 140204578660539) (lf 140204578660539)) (lf 819744752848519196))) (node (node (node (lf 94568470151309) (lf 981884785264377910) (lf 94568470151309) (lf 94568470151309)) (node (lf 65425170161703) (lf 1071933684510392332) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385289) (lf 9076870023447705403414) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 47832447000599) (lf 6420151563962208682000) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 693632410759413774) (lf 1564735) (lf 1564735)) (node (lf 16712081641) (lf 1071967769371164708) (lf 16712081641) (lf 16712081641)) (lf 3342667)) (node (node (lf 6936696433977169445004) (lf 882786895388745748) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 8781713106670514438158) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 107759924707370) (lf 974931) (lf 974931)) (lf 3506559)) (node (node (lf 129754989961356) (lf 1062924286098194440) (lf 129754989961356) (lf 129754989961356)) (node (lf 1071970524325265550) (lf 1062930883168321556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 69827243728991) (lf 8560181070686570725444) (lf 69827243728991) (lf 69827243728991)) (lf 810737553727979550)))) (node (node (node (node (lf 2483134469) (lf 837764099630121004) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 8781541966586139164680) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 82471157006358) (lf 5839167571) (lf 5839167571)) (node (lf 2105593) (lf 9076870049835984470086) (lf 2105593) (lf 2105593))) (node (node (lf 1187857) (lf 119857706909768) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 76971317280780) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1044919782925025306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260711)) (node (node (lf 84628054252200188107210772) (lf 9297861658262689251352) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 17114325151) (lf 1044913185855160334) (lf 17114325151) (lf 17114325151)) (node (lf 1135039063399415980) (lf 130849266090022) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3318163)) (node (node (lf 855771900802154638) (lf 891820483057057825) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 59928820162629) (lf 81366410887188) (lf 59928820162629) (lf 59928820162629)) (node (lf 140204444672215) (lf 130849669234730) (lf 140204444672215) (lf 140204444672215)) (lf 1134996725959720976))) (node (node (node (lf 40133852274697) (lf 918829992434565166) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 639588120685297676) (lf 32439284441139) (lf 32439284441139)) (node (lf 14497259668) (lf 891795194289471510) (lf 14497259668) (lf 14497259668)) (node (lf 3547567) (lf 9076870068527682142312) (lf 3547567) (lf 3547567))) (node (node (lf 7674566190327676371080) (lf 1080977171206242382) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001394393243) (lf 8707773006888699510796) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369885) (lf 7784939556) (lf 8389369885) (lf 8389369885)) (lf 3391803)) (node (node (lf 50031738724379) (lf 7527046288075924013086) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630403) (lf 891790796242960398) (lf 1630403) (lf 1630403)) (node (lf 1080995317913600174) (lf 111058459639846) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3342703)) (node (node (lf 161631296610310) (lf 9076428662987640897544) (lf 161631296610310) (lf 161631296610310)) (node (lf 1062963875027697860) (lf 1125981278890672148) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9445854497302006923448) (lf 108859436351538) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 927831143637172248))) (node (node (node (lf 15944059559947) (lf 981883685752750132) (lf 15944059559947) (lf 15944059559947)) (node (lf 12617973941) (lf 9076473701182937939980) (lf 12617973941) (lf 12617973941)) (node (lf 135804250415255) (lf 891795197376643094) (lf 135804250415255) (lf 135804250415255)) (lf 3326229)) (node (node (lf 117108257235091) (lf 1117012565295038554) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107741) (lf 5682272792713718054926) (lf 8389107741) (lf 8389107741)) (node (lf 106390194915959185433296928) (lf 137447141163044) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162439)) (node (node (lf 981886983952621714) (lf 8043735291414593568844) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 47833655336967) (lf 8781541969884674048014) (lf 47833655336967) (lf 47833655336967)) (node (lf 132507057856689) (lf 108856349179946) (lf 132507057856689) (lf 132507057856689)) (lf 3375485)) (node (node (lf 33538124898341) (lf 7305586267904576503816) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300559) (lf 882786896328556564) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144052309766652090) (lf 127551134302258) (lf 1144052309766652090) (lf 1144052309766652090)) (lf 927831143905607708))) (node (node (node (lf 1171471) (lf 1144014371850010678) (lf 1171471) (lf 1171471)) (node (lf 135802505322647) (lf 76969169698828) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973286937) (lf 9224480004834669281302) (lf 5973286937) (lf 5973286937)) (lf 3522845)) (node (node (lf 10256777044239291965446) (lf 6420178585559972954128) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341883) (lf 693632413443768334) (lf 8523341883) (lf 8523341883)) (node (lf 15906726091) (lf 1071986461069115428) (lf 15906726091) (lf 15906726091)) (lf 3359055)) (node (node (lf 846764701413179532) (lf 1107967979624341526) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99135754527527676485861384) (lf 1107963581578510350) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 679987) (lf 1062958370958917674) (lf 679987) (lf 679987)) (lf 734172510832263184)) (node (node (lf 26941189316623) (lf 74770146476040) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965263) (lf 8781695095570539806740) (lf 7583965263) (lf 7583965263)) (node (lf 115457138711704186097745982) (lf 1062957271447388228) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 89620801454110)))) (node (node (node (node (lf 4630814725) (lf 927836092177694764) (lf 4630814725) (lf 4630814725)) (node (lf 7583703085) (lf 74774575988744) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 82468875321366) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 1107996566927065162) (lf 3219847) (lf 3219847))) (node (node (lf 82209907429036952849055752) (lf 139648916504648) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515673) (lf 76973598982156) (lf 1515673) (lf 1515673)) (node (lf 14698496154) (lf 1107970178647736346) (lf 14698496154) (lf 14698496154)) (lf 3195179)) (node (node (lf 119307280507029) (lf 6862900447727854010392) (lf 119307280507029) (lf 119307280507029)) (node (lf 516129) (lf 1107963581577871374) (lf 516129) (lf 516129)) (node (lf 1957999) (lf 909834881834975270) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 270361) (lf 1107994367903711265) (lf 270361) (lf 270361)) (node (lf 100344237589254090412032012) (lf 891794094777729044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654621749462) (lf 891820483057057842) (lf 139654621749462) (lf 139654621749462)) (lf 734173610880778264))) (node (node (node (lf 10201727113) (lf 981880387217866798) (lf 10201727113) (lf 10201727113)) (node (lf 1378133375436881971) (lf 666609713483513868) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1761367) (lf 1062931982679687190) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 9224480053213180903534) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 963886879429279828) (lf 10134659219) (lf 10134659219)) (node (lf 137451571470490) (lf 8781713105571002810380) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376087583) (lf 5503270948) (lf 6376087583) (lf 6376087583)) (lf 3408193)) (node (node (lf 87421711769747) (lf 783713201413275678) (lf 87421711769747) (lf 87421711769747)) (node (lf 42336097181701) (lf 1062927584633176078) (lf 42336097181701) (lf 42336097181701)) (node (lf 111225898279995991999184976) (lf 135247849734182) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3482023)) (node (node (lf 15637880969) (lf 8781289765007005958152) (lf 15637880969) (lf 15637880969)) (node (lf 1062963875027648652) (lf 1071938082556952596) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69827377979451) (lf 1062960569982206002) (lf 69827377979451) (lf 69827377979451)) (lf 1080953530968047640))) (node (node (node (lf 42333143965709) (lf 1144013272338382900) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 8707556834106585333772) (lf 31339772796967) (lf 31339772796967)) (node (lf 135254427492502) (lf 9076707893861119770646) (lf 135254427492502) (lf 135254427492502)) (lf 3408153)) (node (node (lf 117110136348821) (lf 1135039058432458864) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091067) (lf 675618012786769934) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 107759924707364) (lf 1925283) (lf 1925283)) (lf 3342663)) (node (node (lf 85837127537679366701088780) (lf 76974471397388) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1468220762757849094) (lf 8781559984283183562766) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9445818464107209818288) (lf 129749620244522) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3473789)) (node (node (lf 59926403915789) (lf 9076473698983914684424) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717255) (lf 891794095583313940) (lf 131405532717255) (lf 131405532717255)) (node (lf 114852675792886373586534460) (lf 1126029657402867762) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 1080953531236483100))) (node (node (node (lf 43433863667727) (lf 954865386523361338) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252279746710) (lf 76969169731596) (lf 135252279746710) (lf 135252279746710)) (node (lf 14564384921) (lf 84670180261914) (lf 14564384921) (lf 14564384921)) (lf 3473695)) (node (node (lf 118209782161559) (lf 7526983229984559317008) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 78068144439310) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 1108016358136594468) (lf 1941613) (lf 1941613)) (lf 3195219)) (node (node (lf 86441664234464075638292494) (lf 10804936746) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12175256455500821782538) (lf 675621311321653268) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 68727597867093) (lf 111056177938474) (lf 68727597867093) (lf 68727597867093)) (lf 783715955024183312)) (node (node (lf 61026049810471) (lf 882780298319118344) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 1071938082960162836) (lf 5436448785) (lf 5436448785)) (node (lf 140204578824383) (lf 9076861041537218084932) (lf 140204578824383) (lf 140204578824383)) (lf 927831144039825438))))))
set_option maxRecDepth 524288 in
private def p32890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e60d480b882e306940b8416f834a05ba0bac1a502e90e2619c8388832f068c0cb41938346064a2b0c6190ac1157e30c855e8abb18642ae434f866a0d3a1b2c33706c90d8e19b8362871b0ce41c6412f834e04ba095c1a702550e2e19c838a8b73185c2dc46098c2618222dbc6170b6d16d630b85b48b67185c2d94191834606420cac1a30329181e30986068c0b184c30246038c26180a300c6130c01179e30a85e68bcb18542f245e38c2a178a76dc1a91db50d2e19a834a8e93069c7a0472185ce1c82363c32509ae1d2436346bd8d7a0c927b4c3250d921b1a7b3c18701213d961f283609ec702840394f618186061c0ab4e33800206b2683cd071ec237ac2bb8e329ec315cc2ba8dd09a0f15bc2b8856d1ba5084e10282011a0d083e107832b04253d7e72686868d3700c434d4e6580563992312c62500093bfe77f835a9ebb007c1a346498e2e1922784c01f1e113d6e00f83488e671d0c3994f5993261b327abc1bb0c53001431486989eab111401786d89ea7030c0c3810c8db30d7c00286d90eaa18727a8c18701293d3e1e083849cef10fc1af46e586d20d12323c085000a39dc32346678dca199a7a6c037043a01743274f4b845a02e2092c12501c93b6e2088235017517a617585e88cf3101c76d4321830619e43b3864b0cda026c19081628a8b18442a24f49834e03f40cb4f478436150a0bbc1a502ed3d1616b85dc9e873c4c32e4f4181fe0a5479b43a3867a0fec1d1465189ae19440c2437188de0cf41b84f3f833a0b2409b81609e7b068402f84b502c93cee0ce82d300ba05922efc60d095e16142ef4f39849209445e34f3788fe04aa79ac03d011d1a6e34d81b89e673c0c1a346e58d921b92798c0cb09623c42329c7410e46194a797c221080a026a796c33706953cae0cf828f08f2045c78e85ac9e5312dc16b85df02c21a0e3b086758e4619d231bc6370d053c9e74f85469e4b067408d866f02c13c8e16b84b70bb63bd42d442538b020a341294f11833e3c42330c74b0cc11b0636083249ddb3bb4192464f833e046c04f86610e96193a790cecd02c53c7e14785a902363c763a786658e46199278dc21b0a8d3c66060800a9e2f03fc0964ef98b023be2328cf130e3118ce31986509e2b1ce4789c7670cf13c4608d866f02c93c3e08e80bf02113c3627881c29e173c1c1a24f0986923c1e74a81ae9e0b0d14781ce95035919be337875b0cbd1cf6319873c8dc71d3439f86e29e03030c0054eff868e3bf636586d69df7088420285469df30b442ef4ef785ae12dc2d685df1deb1d1c3acc75b0eb13bce74b81b89d2b1a34369c7170da51a3e00f868f1d2a0d22746c6370ccd18e63a986388d371a6c746835c9c9f09447274ef18c26136a494c22b0381248e49182cb058e249a491c92305aa24a2777c3250b563bb631886c08e0f3b340b24145828a002a218c4d70e0e10c2775c60b094a171c773c4d71dce17d2774c4d70bf23b9e3b287189dcb069426d4ed3851a183c16285c71da53b8e0d282dd060a0cca770c30d04f13b7e1988edd8652082a53bc26b04e229da2b1c6190ac53b6e1c383e89db3030407046bf8d7e0c9276bc53d0a513b561c383ba869b0cd41a64ed38bea3b1e76383249da3099c5da4ecf949615ac52047498c6e1c92318c6310e913b3626b866f0eb61c6a4c1c98302b91c860d2806d02e91c1e38d875b0e0d18d631a872109ad3b2e14285951d930c942fc8ec78d7a1d963b387649d8b0e1c24f46af8eb61aba334c7430cd13b0e11582e103cd3b0617082569d7f0b8411583328253069c094418f8346063a75ec4f509c5260e33a83250c6a1b124bfc98312fe0cca75dcd031a1b15ac6864eb9860a0aea75bc33700153ace0708eb301cd17ae30a85ea9d6b0a7c759c483025b069c0964eb1879237b2754c6eb0e011b6e75486da9d5f0cd40054ead93261ba2755c6951d531d0c3234ea78bf6169235ac7670d693a9627c84e28c47191c3118695036d0d8619b83608bf3182c2fc4ea38eb619ba750c6110a8a3a7e192873d0e7e1b0a313c2670c4d196626b870f0ece1c62313c0f50cb2189c34b81b88e171d9c3854e9d8e721bde3b386f69ceb39d434f4e9b8e6a196236ec7170db939e673c83848c4318840024e6d80a60e1473681d09d33012c0fe81d09d2f1a1434846a582f204f2317c62f0d493a5631786d49d271a8c315c0050c5318ac3144e918c5e1a6a747c69b06be3a3631786de8c8b1d543224e8b8dba1c5c34c46eb8e861baa744c01f03613a1e00f86a18d4206b431186889d0b18bc3474e8383621a1434e4e53800a394c0d847038e6a1c0a740c031037139fe0ff81cc9cfb02fc00540d3805208140dd401582b6005406946858ea61a12320c7530c811aae39a86aa9cf70e0c73cc0050dd639de3a186209ceb264c0db4e7380a60e0a738c01f035939be37683849cdb1a8c376c7170dd939ae1c883829cd301441c24e67878e39961c28e6386be398672686e89cbf0e0c72ec3490dcf1b9c365c7530d95396e00e83489cb302840494e57835e39560028e538d0a1d4c30d4e5187220d22727c01b03611a4e0dd89ab03a1187e30f8693037539363aa86d89c971d0c3504e4983fe3914723c1bb13571a7c4c9c7550d25263e4c785770ad2264a4c7c9ab0ad6263a722c04f03fe0742721c3c70709) (ReplayFast.packedGroup 6 0x417603c82ff0309416e1ff84ad0d89416614785a8a0af11ec1b250558622167430446578cae1b52827d04f20aa0f2c1e68daea0ab37041e48db4a0a70c5c0ca50518b02310a827cb41166e0f1c59c504d844e022c05c504b8b9e18127e1c3151f8541261888604a08f14cc29c82290ac541167ea85daa08713dc1c48517074e1582820c40707d540fe01e812ea07b16842d2847d0b7140ee1e58384a0730c3c0818196a06f08ac16d82c0a06b10b41a3503385ca179a36ec36909d60d6c36e872aa063145c20685609e5b3cb41a6836506c6101c817c47b066540b62fd859ea0570e447e950298612053c0c94f33803e3cca7e7c2671f9d409e038902585ce05ca14bc59b052d117e23d845e8d7f0bc414286bea04712dc031850702c61a0c2ee502181f604aa80fc28d0b0216a280ec05f02bd406e188859d0c09406617485130bc9405e24282a3025d405611a80bca0271214095416d82da038221cc34b0871404624285b8a01f0ed41a5500d8a924024805c3150a6540262a485369edf01d4038822d0175263e2a485188347263c0d14f2f931e3dba772c98f1e5d3b8e4c78ee48d93263c36444db931e3b8a199c98f09b50b064c78332857f0aac1578b8e84b70afc19382c084b3096c1968258a00f048c80146b38d021aca7e6cfcd0a893c1e00f8f07068d3b9e26583031dcd17de18185f6a00b137c2e8814f0ba5400e050803e924b1404492500182c618647ffc6330ce53ff621f825d0d353fee22682710d353fe621b834e9fef095c0724ff583b60e447824ff38dda1a327efc01b1fbd0d1600f83449fe318c43624fef82ce01d27f6c2411fd7059c06080e69eff3dfc0424fe9806e193a7f3c7450eca17d2790c19d05a6018c7904fe5830218dc26b4fe38c6619fa7f0c5a108bd3f7e12881ae9e0b007c7824f7b80a63dec1c04fdd82f602127edc205005206da7ecc6851ce13f5e423852110813a1e74381ce9fab1d6436146138c26194c30c4e6f9cde1a8a7e9c05307013f461c3849c8b7b16f43a54fcf8c5206e231fc63f0dbd3f3639e876c9f9713dc1d683889f9301140e64fc79dfa0d6a7e2c4f30a653f0e29886089f8305c40ba82e301c93efe16e81749f7b0c4c0ca4fbb861a3ee614a827a9f6f089c05e4f779eee07327dac3c707013ece1e386d89f633a4c0e74faf86120aea7d6c27115bd3eae16c82ba9f530cbc2f546bb8d760c927d3c3d11d3a15127d2ce9303993e8e2108bb29f4300143658e509f3f120c0954f9d845e157a32cc659092d3e6e29d84ea9f3300b40dc4f3780463cda763cec70bed3e5e37583829f2b14dc7c9c23501253d3600e8f4d1cb53dee7bd86ee8e6f18bc39b4f918c421bac77c4f8f8bae174416f85ea852f0a5c2da4ef787923bda140c86b04ff0a04194827e9f1b3d341a449d584d227527c5c4f11f130a842da4f879a4207f45a54efb814601ba0d1c0c102ce3b4c0a980e301ce0adc15c81a31df53e167a683449f0710342af4f818812157a7bfc6490d45190e32186d49efb089c1064f7b8c5e07327bcc20103993dde1c085250a113dd634083249ee718c43b5426f8d021ae20ddc1fd005206ea131c26f04c61b1a7b8c03106b93dbe1a6847b09b53db623e85b49ed71adc35f4f4f866a138a7a6c6cb00093d2e13d8295020d3d1e72581cc9e8b076c0d84f4183fa073279fc36d06b9398e01583c91cc60e0279bc00f0c393cbe15b8f2e9e63103c05d4f2f85720cca795c48501c93ca617581768e8f1d1c3ac85da9e4700bc1ae4ef99df20d8a72dc3910846396a78fc01103593c6e0f881cc9df70a6c1994ef987820e0277bc3811dd70e3c1a54ee18c2a39341ae4ed38182059c0aa4ecb8a7212247a74ebf8a861cf438c4321833a0c824c1c2fd1d951c1e0ce87068ecf06744c1475b85ee3baa3aac2f71da51d4e2018f4c8e97183479147438c1a3bda39fc60f1e3d1cd61498ee08e5b11cc7984729833a3ca2393c6111e8d1c963078f2a86e30fec1b8425385a2094a1d1c4ad07451c8e3068f448e2f183c77c47158c223c6a364c2991d7d16b630785ac8b57183c2d54163833a058a0b0c19d02c105760ce815c82bf06740af4165833a05922fac60b0be917de30585f68be3182c2f845f38c1617ca2d4c60f0b51176630685d8813f068404f409b8342026a2a0c6110a8114fe308853e8a8f18442a3411b833e046a08ac19f0229045e0cf81168227067c0894119833e04622edc60d0bb5177630685dc8a8718442a146778d9219da37dc7230e291aee39186fa8d031c8c340461d8d76187232bc6bb0cad190e35d86428c7f1aec31f465b8e2e196a31ec7170c791bd639f86f48d531cfc35446a78e7e1a9a386c74b0e191b863a586e08e231d6c38846f18eb61bc235bc75b0d6d1c3e3b3870e8cd71cd433546558e6a195238fc7430e591c763aa87288c771d5431d471b8ea61c9a26bc72509ad1c6638f84d68d8b1c7426b46c38e36135a316c71909ad0c9636283248c371b0c19240058c36001230ec62d0009185630e800482ff066c0bf4181833606020c1c19b030505f60cd817c813b068404e4185833606122f4c6150bd106a60d48f4a834f069c79b45df85a2177a30cc1a11e5d185e2558f3e8c27184477d41a5853224a205ec1a9017902de0d480b6816b06a405a40bb835202ea0b9c1a502e5)) (q (ReplayFast.packedGroup 6 0x195e2bb9196802b005432b8348a37f15dc5f951bd987602fc5e546438c860192843c01b210d447600b804503b2394a11dd11d1ca61a8c11d81cea37730ec0618c94981702fc6324b919722030405f8c0a97232e1c0618b909cef0f0473b51b98d221a148c24f199e322f2a8dbc5fb0bad46d62bb91b38ad236aa838d071036d46c61288ddca35f15dc8d6c5691ac5469e2b491a7188546ae61380c3191146a62b48a9ea34f030c64e50cf8462433a8cdc42323354696211842117f91bee37d8760a34708bc2b151a18ad62aa2746ce8d0ec5467e1238a4aa33b09241238bc0a33710845e04f198012001c78c8c94a333191404051978ad6362a8cac49b0715464e00d8bc499bf2f7400d8cde974f007c00e8ba6a32315ac6fd5155a2aa37ea8c7c5a31a0d46362b58c94a31738c46e785671ba538c62b585751c6146262b58bf2a30f126c1c651858036091c0d74e8383b6013c1548e82a30700947c251818d463d028bfc1db1e8144f61e0913ca10f09447294f458036091c7a24f9984ce3e62015c02b210d456e2b4915aa2fb0284037517b8aee15a46eb5179973602fc60851778ad22f4a5c7cb7f01862e3a8bac2a9039d45ce2b485771939458e8b18c7aa2e309a434d516f88ae40b28b6cc9b018631028b5cc3d017e2f328b4cc1b017e2ea28b3c0bf17a145965e780bf187d458e0618c10a2c327fc2b58a14943f15ac50f515f8ad62e9a8aec56f1b5945160129144a2b72f4c05f8c42a22f15dc59b4509a22e1422813d02700e54566707856b1b61455e2bb8db6a2ab15ac6d151539d2e3e628a8cccd229f15ac67a514d96762d9e2b58b6696172c2c2b58b00a29715a42bb8b42a29315a47055035801e0dac81a51478ad233c28a2c36b06b5450e2b48bea943715a450d50d1a1a2400a871c44521c53f1e1b48fc7219945061b58efea27f089c1604fa5805a3e9289ec1f11cb144ee222802f06bd3e960ff8fa4a2730c4c0c94f978922396c02883911f2e1b3a876c491083a43b4382513788460da400e9135868e3bf4899c4451e452d465a88569169544c60b9806ea25f059c071512da21e0ccc1e98388a2570e447c85129845e08d40394f3180de3cc403a512785c207a2892c25705c6038a891c1db009e394a890c47b0879447e31e868ca23b00bc315511b8522446616c8256a22f1c7c34450e3805e438a88ac1492215444e16f82baa2230c14160510f87520cca886c329032d442e16e8172a21341f41995107862214e2882c4d90879440e2fd85d0a2030c4c29c4af586a62b82579caf515f60f1c5794ad795be2b741548ad6a1ff01c41738072a1fb0c4c0cb50f7a1ee2b4c1238b42a1f70c5430347518c6e1d4287cc5eb1d72174a0f2c1e503c60b0287bc24904a22b2a87ac5fb0b4143ce248838287bf0f7c1b150f183fe06da877c1ff165143b6028861ca1d70da47b850e988fe0392873c3d507520e22872c10f007539ee24880511cf5438e0288ee09eb33d641a350e186a60e1286fc5af0b3d43761248b309e0f0dac78350db8452082a86cc42108462b4a77bc04d1ded426e0cf909a9307182c4c14f2783423c9a75fc1a11d7d3bbe0cf8eeea0c701348314f7f80963dfa7e7c02d1f9d432624184389dcf066c7734f21896a3c823adc4bd0eb51d5625e8754a1830bc4860508d87ea423282dc1a120b5419600f90648d7f0b1435f4e63809a398a3a9c4770ea51cfe0cf873e9ff3101c7fc50bf8442432285ac21b217d424600b9090a03b12d480e502385aa408a394c60d0e5142ae23c90b4a13310148555069896e41a20e3c483213107160e38331038941ce27c9072a0b311e482c500989e64022810c29520414036279900ca1af00c40db4723896e1c8a85bc30b216d422e173908aa1ab0c5c30250d3862e065a808c2a320210a5e23e8296a02b104480a50138546404a825c30b2095434614f812aa19f102c05c50cd86d20d127fcc4d91ff1432e195833104f10e8625683a0a193101404d86532155431e23a84e70b554316111820aa187086c2a250c1858a0a1430d50bf8a4a151285ec22521770c3410550b986620cbc12a50b78b9e181a85ac28f0b5542ce3308118a16311641b24f278442101479350af855209a443050ad89e6152429a507787c641da855c2210a853afe11084051d7d42a627b83ad07153ffe7ff809ea14f3a4c7e4472d85161cb2777c28f08f23bba2fbc4cb0bed42963a385aca14713f427150a18d8a427e386844ea13b18cc30d509b81d60a1c7ba8184a133035c0955097a10600c436f835aa12b415c1994d018ad63402849d093174e108c66f5093884210945ce509183b206b27a0c04b1e81423e0a18174a11b11a426084d6a11701b40bb5089845a02f2843c0490c394216027861ca10700c430e4e839d06073a840c2e104a903d6000817b01e941fe174822303cd3dfe7bf81d0a0fb0e2c203838c9f43014c7d0507b8dde0e1283cc1eb10353e3e27e8f8ea0ef13ec1c646558caa1a2a137c2f5056a09bc0c15075841a023a839c5fb0a6526462b48990a0e33a5c0d64f0586d63c12837c16103023c4c336506d8cc21b02835c4cb0606060a834c2d70bb5419e0b18fff013541963658685068e03340d7504d881641320f7c36b1ff507ae0f5832f03dd418e01583c90db1418611084050a89417e189852d0c11) (ReplayFast.packedGroup 6 0x15cc2bb8de89cb70d6472d44f789ee13ec2af4e698ad231ca6f4c5691bd139266818573000e002427185691c9213d46f44e4982b6340c6ee4e319c6213d427b8dc69c63377c27e8dbe9c4f12447344c97979a030464b4e21852609ea6b3c3170c1134ce01f82310385347631481ba836307240d84d039a063234686c5771c61340e2bb815b0ad6389a668c2ad1b2932a63858450991b00240038ebc990b00a4155804b24452d1e0d981d094a3308c2b88c1a93b315bc68a462f84a2373a2b3c22d224d056e0ad80070012138c27e862f14a218bc4ec85670ae6373a4ecc9d902b618bc668801f03b6001c00484e309fa46041f08b4695c715cc6ad4a519ace356a4ecc62f13b215cc68a49d982b618bc003800909c613f468e462f8aee48dc0ad461f8ad6353a284c5090359056e0ad862f0c3e36f238fceed0b51187e0ad862f0c3e334400f92491d0a1c7c6ad415b8c3e18bc6428ca919a2076c30f804f003e32340ad8fa50c5e32140048007228e496a0adccd1191a007c0ed91810c3e013c3178c850ade15cc61c8dc5018e108c0ad89d924c2453c6e349d999a2007c351862b004642c45718a5124022762654c5691b09323630f862f1a26321666892491d0a46b4623c01f0e3f076c0d6462f8aee187c668801f0c5e35fc74191e1009e091c35191cb0dda18ac016923e8c5f15dc2b8861f19a2007c1b292490c5e478438f912b185611646c6471f8c3e3344924862f23c2343230fc71f0c3e311c6de839119a2007c8dd802d1f22014c6ad4c478c3e479438f861f188e00b42b48cd1003e0e448fc8f90988f15cc6688009000e311c5c791e31d4a396c8b691ab0d9e076c02981ff1e8d187e38f8c8504ce00b42bb857519a200240038c8d239238847528d7f1c363d140ff861f0d0d32360168cd1003e0e447c8805304ce15dc7249153230932162bb8ca90aee2e44668920919191c7e6428d131a2a495c72d86cf0e3e1bac7258573072233448a88d0303b6014c7bb4c8599a215dc6998c851a1648267a2805324121a32930c1ff03b6013c0e652498dde4922643c26b190d497e00480071d49497602991aaa4b7013c6898dc7005a0abc7d85259984e02fc5dc4acb9596030457840f78092009c0bd80f70c4946060259180a1e743cc2cf5167a2ce310274dcbd10182326a07bce9b01ed495e5d480c119054546004800722a215dc27184f91a3945462bb8d1699a333448a88577196149562fc9163830a328631b8770988f311c0618ca09acf15cc6b351578012001c2bb85690ae6138c27e8de8a29f002400391479d4a3702851c56922ae32727d0c56917fd33468a890a31f4245448a78cd10012001c2b984e309f2335a7d0cfa122a2451c2bb9178a28f3e848a891470aee31ec0608b9aa28f45442bb8ccb22a21c0c3748993005a43c465d4fa1a4aa451c8a8857722c600b4211801d19963e8465d5147a28e49568a890a38aee15cc00480072146335a8a3d1510846007472f9146a4a72fc405f8c62a4a347046de5201a4020d92927c5710aea38fa926c57516e9492e1f28362a4930e440288ef8a48f32842b38c9ca25700b4895524586161822646cc8d2487030c615524180a60134594523f9a1634cc908902aa4034804801512d89fa44b291ec009000e138a643cc0f04ce321a91dc2a9055a331a91cce2f246937960168de4a46f002400384e309fa38c291acdd10aca373a724cbbd018232326f2c2a904ce39222b6cde30ada37927abc02d04ce3d5a717c5710ad638ba919cc53017e2f7a918c577186d329662980c3194948be8f58db099d3092c6744e0b8ad6382a72fc49100a20e4472f522d8ad2379a915c5691a3148160149204a30300a48c05229862a14c430352278ae23632912c04f055200a4911ce931d3135ee6bd856b1aad48862b28bd4a43f09c45ea521d80de0efa90dc56b16394866705856b1b5d34de689856b1a6d485e2b58cba8dc716ac3718374a42b15ac6bd521397c615ac5e3521187820d8a907cd8b0ad6356a707c56b1c1d005600f8014a41b0ecc199401584a210b400a51db83a6476a00ac39300291b9e81586e71ca1482e2168bbca4130e448ff47098cee1c22903c049240b18a47ed512b80a244aa901c3db0665480623f90d0a3ff1bb477c51fd893642a28fdcc8901822ee28fcc0531ac547de19581e8a3eb07f40db515781822f4a321c57723c90d262b4915682b700741cd815b0c860d228f9c629036d46063159180a3e30ba42e951e9a3d232428f7c0a100e147b630385a0a3d715a46db51e981822f1a722c2a91c89034e13380d2a3cf0ab46be51e183b645d2879c5a30622181a735c45306c90f861f083628e0701442488e6a8da3014487943598d9e1b5436886eb0e06108c02884910c3a10741ac8384971f47845c7507b893e175a669cccd0ad2334a015c051079200ac83d51e58ad2370a61ccc39017e2f228f1cc390186324a8f0c0c1017e30228efc309032539961e48e64a3bb324c0608bc8a29f15dc8a751db871e3d8a8ecc6f50e31475e62580bf17ad1bce1bb86e10de532165d780c1190947562f585d2a3a715dc6f94ca99952030c62e51d1898242828bac04f22e9473e8558f1d023147362b58c64a3972f9c05f8c5ca3932f9c0608ca8a38f0da489951c597de02fc63051c38ad636128e0c56b1c39))) (q (q (ReplayFast.packedGroup 6 0x23c206ac19f01aa066c0d088eb01f2019c48d80a10e4e1e843cf814520ca247a07cc19b033e03543d0879f0e4e162c07c89451236051c16e891f039224747808734828f1c9c06a819b033e1e843cf81450e4e03540cd819f0f421e7c0a38157018205da07cc1a10336067c06a88eb0b1608b4113891b123a072448f87270336067c06a87a10f3e051206ac58b0e4e03e43f6816712c2036c09380d50ff2103c77147f58456079a3f6c0f901aa1ff23f4c30d227d1dee20783b88df708b40f340f9807a03e43a482950e4e06840cd890302ee0b7417582e311f61bec241812b033606843bd87791e011bee0cd81a111f2241c3bd87790262134c19189010b0a051c48285c10fd21bec2ed4147828e002a3f4c4d309a217040e3c415092d03e639382950e9223f40e3858b0342066c07c87790ef63c040a288fb0e6a072447b40f98e4e0a543a488fd038e05ac2c58199033602b403484db05820c3407c87f503921fb207cc19b0b1624fc4a082950fd2250c241812b01f23c048a781c90fd51fa620f833d069e26642bb8986838f06840cd88f50fce1fa449d80691e02002c49a8937028e071c49e8939069e25c247ec7270e920a540d0819b00da019c47f87790ef6240c780812b090623f41a78901067a25d44cc844506ca265a393c1a103363c5c393894712c225ec050902511e925ee393894702e225860cd80d522a21ff44a4c2e7045a019c0f349478e4e3c5c0cf81a1033623ac48d8067014e251617381e690070b8c84d47279e2e067c0d0819b0e4e0284475808f0ffa03e439a47278e4e0a540b88175023a0c9c13c47fd8342066c3bc8efe8ff3066c1a789470ff2200c19e87fb0ffa002a401c8031002002a3fcc7f70ff2002a393c19b033e162c393891f039224743d0879f02e239f439a493f928a072449f494792c207644bd4943929207244a14941928207244a34f179e2e00f48a351518fce1fa4005514f8fe61fd40055147a29e06840cd914711ea162c85e88f703923efc47d514f8342066c3bd87791e2e453c0d0819b228e23d42c5913122160c9c19788fb0392082c47b51479e2e0b9c8a381a103361dec3bc8173229f03540054f17833e06840cd88eb1e2e451e173806702e93c5e0d0819b033e23ac2c5891b0e4e247c0e48f17123944ae113820aa24f0b7415d41a980ce06a2832c58b033e066c83281c91239425e0348174a0cb06840cd819f11d63c5e11390ba934f02844d34ef5852626124d3c30f1d22063a4cdcef50b5904ee248813a92e710448324971867a10544cc496f92de26644b8842d134d25be4b9896f084a266a4b9c421084625ca77fc77b00153a46080800a930b0b9c11582c092fb0504393c2dd1d711b7600f86148d4f15a44c2458b92fa15ac4c244ed85c605da0f0c2951e2d0166018801f06d23f1c36e912706b63bfc1fe86d70dbe1a1438d8e91035e13b40dc81b7059a0a242388583212e01640f0874d0b1616a20f0c21f0d4e1cf40f081ff0e4d449e7e385050db9444617f8182a2070a448884d1d8052347231ec63d0da600ec1a3810f083e0392873c17501c1438622191709e2f11fc78b5095802206bc74bce9721ad037606e812a9f4742541f64f9d8a223e72692cfa31a4234942128baa9f4743847d18baea1c310b42118d3ca16b0d8c23150a38822158284dc0d902e542160448190a0cb08d405c401d803a18e4832803a9f670c3411482c09f2f146428a8f9185d2179a7bbc4f922053d1e45690791e4f140c4544ee789e208cc0e04ebf861e09ea754d07d1de1399614981c09cc32134428835310a935b6172825687570eac1a54d059ada08146824d3b83fa080469d4e5f9082204428188449cb710849054e4983fa08146b0408582f20212721c36b0d3538c617d909a9307130c4c14e23809a39926c2c6111d7d33c63088f2699bf182c773456da49e15b25d3cba719bd332e1fb90b489f713ec8734c4782ce0542380c29b04ad1bfe1558d3083db08ac17481ec86bb0b6c15d435980c200e21aace551e3d00be2bb802f06aa469a1abc54909e10d562b9857706aa455c1ac835d0dfe00742118e5f229e332c02783571a251bfe2bb802f0e02455c2bb802f06ba013c1ac8c470ae50d761ac915706aa15dc01792591ab2007472d4359a2ae0d542bb802f1c920d747cb8dae86af00c4749926086ab15dc01785730dfe3d1c6c28357003a0d521abc5bb0012001c71884e286ab0d642118491009e0d1c678908506aa0d5c7138ea90839361600480071d7a4592678c7050dde438420e4c478012001c61c91690922420c75286ef1c86459a380c01f003a45e237fc5770ae600240038ebd1abd0d7661b80bf178d0cfe4c990d6805f15dc017801d067e428a017c33f0aee455c7a38445005e15cc91e84f906ba47748fd8e9b00a63eca1aecf470ae648f427a84f9005e11148ab85690aee370c8fc86d91e9a0f1c6ed434389fa46521a0c4fd230d0cfe2b9923d09fa0d740008f47088a15dc2b48dc3067e0d041a191331cc21b421aecf470ae648f427e85690dfe0d7467846ff805e111473d90ed067a438a1aec5691e8e00bc2b9923d09ea13f41ae804f000a1a146238e2286bb15cc27e8d84867f124420e86ff0e023934375835d067e1b427a3c5690aee39246db4eed86d21a6a741c47b0b4537a6119855e8ae7) (ReplayFast.packedGroup 6 0x29027dfc4ff03be0e5483c4fab892a3eaa7d9c821019e1f227d5c2af11053e8e00f8e509ef701c411681e89e8709446b14f379ac609445dc4e5b9cb635a42128bba9e5f018c5444f2da33635ba560c34f00ea2a9c560842d148d3cae239828f0afe1d0a78bc22b1e1f0b6c0f34f01853e01d4038822b1baf00f40e04bf98a2207aa5e6cbcd048e09446eb4bcd97f209245e6499b819a046a38bc28d0e2e16044cd450f85d2143c77fc22f03d12fbe1fe854697b32f648d28bee97fb2ff412391b097fb2f3c1248bfc9deb137c28d807515353bc6463857b10a515e62bc88529dcb217406788c69d9320bc067883a9d53088c1064e999b56108c6e74e93800e039c5d94e918aee27da63ec1fd1cbd15362a6853698f3015463e8a5f03ba31e267dc68320d12a8e6d383931b7d2a0652e8aa30552298252ec2af05562972532ca6503b62a041c88a8494cb29941c88a68998f2a6c1548a8894eb21ec45785bf139e29d40ef81dd198d273e72789cf19f539f654d8e6f8aea2b12700c3250cea058253aca7503b62a3a6b5ce011ad60aac6d34e4f958a2a6c1558a8898fb297c63e4e479112221c2bf887e9b2b1f6419e87d494bf297c0ef81d9191d297e52f81db14b536064108063114533b602e805f1035336e26f81eb0a2a08bc0f34c7b89760fcc07c456780e2159c03a4aa9955215a4552429d853a095a626c9e703b236041c98d6a93cf336c1c98cec939f07646ca49a986123eaa4d3cb8b1766099c5e94999800e415c410836508fa11fc22a845310520d8c3d1827f133220540e2803f0462070c1948299032e049440987e70b0603340758b8a93330f6c1999057069a20841f283e108fa11fc22a8453103220a43d1827f102a071401f9003046202241dc85610fce206c41380eb067a139c626499787d642a47c0499184420272094c29b0251262e0c38106930f054c16e82bc817f02fc08e8106930b0bac0b9497d92fa278c4f3824b138525f64be8a0d04a227224bec249048e273a4bdc4f9236d25d6203834a92e30d2c203891092c31a840e7494786960ec448849418112102c8428195064e0ca4195830f017625047874943805207f47bf4941881602fc05d811d126a3fda0a3c147028a1c944434147927e051c0e48725105124fe3d38725108524f6009836b2269223e74790d68fd3223444784e289f713ec19946238c461fa23d0c6230f4124ee3118fb29273188c75449378c46442249ac623205d249e3119102924b188c7d1491f8c46261248ec6232419246e31192029233188c89649178c46443a0f2c62303c9245631190369227188c79649118c463cba487c6231dc924363118ef08d93188c36443338c460cca160c6230581242e90b8cc29213179c28b4907871e39ea482c4450db1240e74981d092030e4c73948ff83fa204247ec1d9039923ee7a1817c91f300c431490d691ef0f2c71348f583fa391c74c46b38d6609ca0ddc1bb1d3123be00f81ae8c4723bc4c8898a8107188c04148f38022395a478c4211e0d23be2b58577135123b60ec8247102523ae4928926837726ac0dd48e99e6e1bba3fcce6f03991fb60fe90708d1f393c216868e86ab008c1aa47b182a60aea3d4c1fd21ad1e960ff83c71ef51e8621983328f3b0a7c0d3475d89023caa06ec48301b9148611880bc8227066c075828720da044a26ac2af055631ea269c30f021206421bac4c70c1608842908ec8863f04240c9427d8b4618120ccc29b01b204aa0c7c5cb21a9040606d81a681f30dec25386c30e22126206ac0f9052a040406a416f86a60dd206ac19d01aa066c07c81a1007a23ca0a6c35307a1052e187813f81f6065a080c30f031d03e606a819f033a066c484830f01f2065c06a819d033e066c484879b0f3a3a4207cc19d033e03543cd819b12121e74748819d033e03540d088e903362424043890d0b1603e448581c912220c3c3cd879d0016052c0c940f9833a067c0d080d511d2028407c832d0f4903e60ce819f01aa066c484830f034223a4053819905820b8448782db12220ba448b80a10f361e7426a84d306460c7c268827d0b0e07ac00584ff0326053448985c10bba1d5c3ae87650c6217d480f89190b32245206ac0d5061e03e40b78101027e05d43bac32d04f105be06a830f02de0b8c0cc829105821dd43f4822d0b1625f43d087ec8eeb162c06a897d061e0b8c0cc829105821e840cf81a1130a08943d8416f8f4203e406a830f052623ac3ba816f030e09e23bac8eb0f42067c0d082dd0f521dd43b9800a8f531ea43d080d50ff2162a475c7a90f42162c0cf88eb065e0b7485d872691d7035414987a90f4203e4187858b033e06643fe82c1028a08940a3416fa1ce05ba3fec1411f7d1fe604387ed833e1c9e0a28147828e1c9c00547b191de23b40e488f08f5303e406a830f03320b9c4c287a58662079a3d0c0d5061e1e8207cc0d5061e03e43d0c295031f03ec13c40f981aa0c3c0cf81a101f202843ba87730016040409f819281f30354187819901f202b40c782c102d606520c7c58b01aa03e4056897d00ce0c3c0cf818f027e05143d0800b0416051a3d0cedf0e4d063e056830f0b16067c0c78101217605140a389a70e4f1e8c0e487a6828f1e940e487a8828b1ebc3d8800a81f30354187858b033e06640d08ef511da42f447781c912fa)) (q (ReplayFast.packedGroup 6 0x11ce239899a88630fec25684309d8f182c76342a3890a0a8c2db424f87f611bc2568431049e1b1a37ac4ad08de1c6437a83a29e5b07fc1028adc9cb715a46e64bf39cb63cb46c54ba197962f4c2108bc4953f2e845f98249179529c6538919f153d2ade5428a69956e076c53451d987f625bc1d184ad23b14b8630584c30b2a3ba296fc5cd0bc94b7618185f499f733ec0b14f2388fa0d5a77ec4d908b91b963728efd06d23c8a96dc5a125b30c2c30352d782ce03827ffc21d1ffd4b5619c800b204e137c2058388a5a742e449352d186520cb415e402b892200aa967c3d707114b3608e8104827706740cd813aa59718fc1b152c989f241cc29c822921751a4e001800104ce0aa434952c79db602ec962c40f0a314b0e7a88e771ea546665b0856916b535be6b785691ad140ee26c83e89def1bb477b4041809a40ea010c041004202648cc8614a3070dac8c14e99848e3a6235fc2c5046e1afc35b82b29fc7026c7f1927aa583120c26c834d07714afe14380ef022d4af609a8160a577087425b8ffea5730c1c48a49198c0e18241f683eb08a62462108c2270a620c54108492785b2249a95bc40706654ad619b84e29d07120474152b3864e0cbc10552b182ae054c16e8176a55f415c1a64edd844a3b740e04fc983fe3f22956c29104f64aae1938256a55308c405a511fa23e00e2953c2a104ea168a31fc34b069a101c3d0403b8c7e00ea657c5710ad632ba779cef3035d449689280e4a54b0b8c12b52a382a649ac0aa52a1865e0cc412b4f0b86d63c2a94fc45506c93ac623f80e296973ac45a5529d8152024294dc317032549de261927699cb130c672529984664a5e14982c0a52b13fc2af4fff9e7601747ff52938bf613e429a52918806255a0a6c3f502994a0e2c19282a4ab02248695249899601fc29392549f4f0a7c0e04e9d999601fc17f924887ef0fdc7d343d187ee14946658e9d07a13dce25e82fd0b1e17d47b985aa82c712dc16b8162a51f032c258815ea51b0bec264818498ff480c7688b7a94c30c543024a5d848e092c63f4a5b94b62974530507f8a2a41fc28c4f15a0d63c54830528b860a2452327c40308ee00dc14580c90c9d4a26830865308094a1e15082c087fb182c29183fd1dd113de27b83870a354a160ce84b71faa1c8a218c46f067a10c284bc2eb212d4a0e14685ac8e0f017c38352818a1a178a93fc5af066549f619783270c0e17842af527b85ea060a93cc50d0abd49de2c685f494bf14341a683be94b3297c52c5275865a342a4abc0791263086404e492d92ae24c449584a5125924c625384ad1261255e25884b50956255a2d4c0eb050e0462238c4710b5149ce0cd83f900f649ca850c41509724282939c4c90ca149c609984c51e4149be2c1833d019e2f72936c2a3090a04b21b8d05b0dc20dc2935c309032d419e07d8192863b0c7418d90669aef121415185b499cb16542fa454387fa150a0a6c4c102992a0e1c4849c9323165c7b64405880a2642533ca6724d635dc0ef8a8294cf339453381dd197949ae0ed81d9155d266e145899aa4d33b541c3851709ea1272933c47f06653b562038ed49fd3100c1458fe88a3b0e3c283833d0a3a0d3c5534d0b865e070258acb151a76342a599c20503fe2cca932c2d9060e0b02931c5491f89495e1e381ff1cd9148620585209da309ac76849df9a92092468b49d5a4ae27544ef5261907222dc29188bc999f413c11b8ccea4b7137c1c688b513d2413a393c0070e4d495e90b8271141d493e16282d11111492678a8184a47f21c43098782a47b137c2a785369447137c2a7853293cb27945058249144548ee1a58434a46f30dc2218c3aa447311460c824918e5485e135826713e529d640d8a75115927a64378857046e220a4e8d21704d227444f4521793c2091c4e249d1848e09a44e8520d859e0572905c47308ee224a4facebb055627d2904c1331811480e13382691719315640f8353104503b6076886b01d62012076c0ed01de1fc21b7cc4918aa0dbc4eb52018fa61f6c1a987d6a3f3033406487d8a3c7022c76f4c1f983a308c2218c1ea3bb205403387cea373204403387caa2f30a4c8bc51b7846611fc14f83330a9e070a650c181194217d28d8c4c50996234a2d4c583051a16a28d2c0d904a938b62bb8e2ca337041c8cac3051f71461e6dc85771c21261e003825b060e261a86dc26710612f0e86d85328bf332842fc49fda37206e2094c9fd198a35945e182471d7609fc61982670222212409487aca3030a548bcc31104f545c66b2856b1b3945b6435835310c545a6112820aa2cb0d8c1ec8332a2bf00c436c5107800e137c083810d1f760a5404a827b220e2dca7ddc007020e3eec0865157802223e2853c1d9002e429a8a9cc450aee319a8a8c3ff0966026c2ee87590c99451e0388167093d44fe0e2803d053e048c0e183330456101c03951358a2201ac0f5512d819e03343cd510f89be0ea41c49109881601c27d9cfb31025440e47188c70b06217284dc40d09e1424e8af8b9aa0cb001c09380e2a06f071414f8ee6a05f22e41a9889a89a7134c0ca4cd985be0af2667c88b0a4e20ca63cc24b199d296663c8a5899032e8c0ee8a3a89ab13546404cd7a126336467a842d1741320666b923b19013dee0f582db1ef51a0e3418160a04b14ac3034ff784a2) (ReplayFast.packedGroup 6 0x4a64115822520e63f5c4168847012a01fc3164f81a3621694150827901d2161c650830325ba04c43b6876f0e7a1a040c28077217a3e4c175898505824a6405f821504623f5c0e284e50bd613fc2a0879300f622da4aac59f07320a842d28007229e1f1c3ff82eb05824a641158225046241cc3f380951fae1fac3bc807d0c5b072459744cd8b4a167c150827901d20e642e685870b761334469880f111622f444f84c505ea04cc1a9846903021144386867c899b13347c0862d10f225543fb4f81900a22044aac133194118b600384690c5a453c3ff82f706a625542fa462d88d2328496e81330ed621f4386835308a10e662cf82a10b4a161c00384df0b76174c2e8830504f203a4083848507324adc31684cf099a3e0c7c0889d11a2203445d846906a6255496e4f838f8e1f6c26692010fa64b742348954899f052489344cd899a133a7c0c62d09be167c00385a50542174c1828279020e12141cc92b70b0e16ec25b8f81099f133c26184c725fe22527c0c59f09be174c2d28305000e0a8413c8107090a0e6495b84b705ae0674316860b01d2161c2dd8ca919420c0c96e87690ede1d6434085dd030a01dc964813105760d74197807709fe42ec7c18e5f249201e40e0803d0f1532a640287ff0aa21fda316c4df0ba2167c00385a50542174c1828279020e12141cc92b701d2161c469880f11ce22f4262819b0c1a18b415d82dd0fca12dc44f855188d20d4c1fa85508c5b183495b88bd02920ccc3f2889f07e212dc23483530aa332a431643998b4a167c15084df0ba60c1413c80e90ba2161c2dd92fb07320cbc15d8131029233e42a88ca1105a1f9481188e699f31fec4578ca1a3620c0c65043998732147c26f859f0542174c2e885a5060a4bec28d800704f2041c24285870b76136c493820d00ea3e0419983f1069610d4495926118f240d43f44c79800e039c63c8ba310a621743e6884d25f2204a63cce5f17fa148c4134bfd8a0a141c46f4ba397fa2e8c63c8cf8a4c3001c07384df0a362324457882d0fca217c47380cf0a0e2f627ebd2611fae149c29288e0a5ff22cc3ff88bd08d2337a86ed0dd1641380e2a792fe9b0b2dbc51a839b169d0e662cf84df0ba6169418282a104f2001c08383990542137c2e985d1090a16e491d8e03065e4c0a1ccc34b0b3e137c2e985a5060a0a8413c85d125f60e6428d8007020e12142dc8435260e380c16c82dd01ce1214150903f1b09380e1509309058115463f3880d20461f1a1ccc34b09be167c15085d30b4a0c140038279020e121421a859f000e169415084df0ba60c1413c8107090a16e42a8834b0ba24bec28d85870b764c1c399930909b60704495803d1c060e6445484012069380e6d4856b1c050e6619e839911920c0441d5309890a0a842dc8007065e4a840de82bb202e052407353079f02156c1994f8189be243c7c093058712127a2a8c59f0542137c2e985a5060a001c13c8107090a16e42a89303a5fe153c199530188de11a445f52ffa52641cc10592fd87ba0cca2a8c551044a4a4a97dc35d05b6052466d81e51ef5426625984b50fc540d645187fb206a22ba1ccc3fb067a22fc3c688011186232423481a1098a4b74497876d07321cf484c52f980c6147295dc8ad10364aec3ea52f78c22183c46e4d85911a206444987870fee1f4c44a88990962131423385051b094bd618a83070ba5495e2648e9ca2c70c240a78194a273149403e8ad087a30d4c1e85133860a09ea855c31701293dc62608f70a09326e44f883cd13d940d62378cde9f3b05e421f80ed01e61eb27c9c7e50f9649243eb4f7989b20ee25c2c4cb22c617ca361c1a108d21b0a5c1c2291f252df6223827110d52dee5c48b7d16f62e0c92b8b8498bf316462f83c915d13dc61fa92849e8313041fa860d25093c9622685711b613c765d78bbd17e22f7c92b8be69daf42ac23c8f1d022d2c1e1b58f70945328a40ee8b0695672acc2b58a92947729c4125824914753a562cc90489ceb10347ce40dd8536037231cc0310c71319681a8e951fbd313e0fe8f41005239d2399c225061a083238dc5a30bfa09e234dc16700dd18e687889ab1f9118662bb8b288a530f347ed82050d2a1ccc294403980220db4012844522661a6c36b826d04c218e4342871b00723c7c0d784eb043a1864166909c970f024489c80928e6f08047bc87371dad2e0667a824b199925665c189591719254e4a98b8b189e108c632495392a62e1c2168c4a96f3305c608824b16f125563b5870d08a1254e21284211701042e0858109018606521cec4ad073925460448196929f252c4a782c712a5252e16a82d10596252a4a6c94d12a20b344aa494d85aa0b444a646c388061b0a746c35300f62d624acc443170d177e5fa857717a911ce2398e8d0bbd24ce167828b1e490e761fd839c8e5316140678728925f130c977492b926624ac25784b1125d24ae499892b096e2562499c4ad096612d449949218336067c4b78920873b0cf41ce4fbd810e3ef2979c1a10c694bc6123825118854bbe3058ee8853b0b9414e52ed8a1a0eda218c19b08614bae42f88510fde20bc924c2ff24914ba615092e2a5cf0a842dc52e58192032c42952e38466070a8cfc7e720ba1df2823d20316fd266e13f889f1126213443187b3112a033407785951719157626f90470ab9)))) (q (q (q (ReplayFast.packedGroup 6 0xacc3868399000e043462280ed03e6125c07987bb236216ec46992dd0ede1a0483580771a3635940fe883d1dbe09843b586310d6e04ac107851f193e09b40cd80dd01b621540a887db059e243c10a8ec68d6f1194241848506ca0d3444a88cf1b7236b41b485aa892f1c341cc800705660434622849710d518b66dc84451ba10ace1cc870d1aca346c0f9800709be16ec13f80e91f76041c14a913304f6174c17782b30262013c316813306ca36e47dd80e919aa359468d91b10d6e4b743b78681030a07f48ab87cb141e02fc4c246b7800e041c7dd8d651a36211c3f281ff03fa26146f19107168a047c1ee8ee28567001c13f8107052a09ec19382ef226603a48d88c9f194206040a8888b0cf6469435b885f058a0aca24cc5bb06f2126c46584a509311c361cc85771c5d18b6445883303fe07f45c2444f81b6054a20ac30725660aea0f9c3990b762014407841504fe1fc417e859519ca1dac330844f0e1a07cc3cf80ed08da4afc60c80c7048e1fbc14c83a185b209520f9c399101e0e844008415089e1c3440285bb04fe1fc417e8ce50ee2165430580dd0fde18b413f87f1050a25dc6118c19048a3da461981f303aa1fac3f3829f257118b61338cb9049218b2386c80504fe1fc42ca8c4506ca36e42228712889f20142dd880f0732105413f87f105fa33943b8859507422004305800709be174c8a7844f01da1e7c06e87ef058a0a1411b89951aca33547b4821503aa1f9c2878fa7007a20241108778889f001c8a7827f0fe23114619823705521fbc607825901be054220ac3a11002203c40284c30732001c26f85bb01d23eec08681070fd60a5424183012266174c8a785b51016163423592770ed61c3422785771a3635940ff81c91bc61f9c1e8c50f0a690e8640788050732001c26f83d10742175c40384150e26466c13f4713900a001c08687f10b2a374469f826718cd0f4640788050732001c26f85d3101a0f441509133021a1fc42ca862d0b0a44643f743d1901a2014003880b0afe16341e8862d232a0432316cde71a9e09fc63982670fe10f4600381070f3e09fc0768c728743001c4028467101e0e642dd85cd229e0bdc1d0880b0b1a49dc3b586310cc211c43f783d1020e1e7c13f80ed20b20a3c6338425022d0f4617287008743203c003880507320f442ca83a10fe10f4614e87ef000e17348a7880507320f4408687f1046e311424bcdd1088a0d946dc43d1800e0e641d0c27f1aee041a1ccc0070b76161c2d2859f05420e641e883a1100a203c261860b0c5a200423384970b9a453c17b85f50ede25ac95b83330ff60fc420584ad25e61de224bc467101e130c26f85bb0bae201c16f83050576129420a82790262125c074909f0e2518b61d0880f100a130c1e883990b3e0a842d28587000e137c240862d0bae0b7c18282bb086e09e40a980db020d18b6240860b053a1fbc00385bb0b9a4adc8a783330ff60d2c17b82c50812102c88285f510121de406387690ee208840d08ea31ed23cf414587c701b61e7a1d0c3d10b3e0a842d28587000e16ec1d0830d04f203a4083848519be24ec31692b706661db467c88c9093e04c46504cf9800e041c15090c9017e08940e0462d8b0e16942cf82a107320e84003830d04f2041c2428cdf127603a426f85bb0bae0b7c15d813102a632843164cdf87e20cca49dc5a50b3e0a841d0830d04f203a40cd83990b0e137c2dd8cdf0bae0b7c15d893b0262328446988db11c2119c25286112141337e003859f0b4a0a841d0830d04f2041c24280e92362066c1e883990b0e16ec2e692b7066610243b6849f0262328467c88d311162384256846705ea18447f2476d87aa0f5c10743a1a3620f442cf8399053a0a842d28587000e16ec1d0832705860bac16f827901d2041c2428333256e0fc493a811d086e337c445885f0fca232417a81330962033c83743a18b3e0e641e889552362066c150858709be16ec1b28f8106664adc1f8840908160d2c04783ef06f210d47c184e50bd613fc28c822b03ce24a402a803321864b743b4876d0de218cc39e9249074220ec4ab878ca49322a438a8836a187238444f88af1192184437a4f83a5ce167a66fcca119be21fc09987d899bf3e0c66f8f9388ce4c0444a4f83896212b43ea4f8185421694003896b890a16bc08390cb0385255694992e90a9217aa316c8c9099b036c21b406d8a2601b40f543d18b3e0e6414e82a10b4a161c26f85bb06c20f442eb838d05be0c1415d8279026203a42668539012a18b4975819b2362328445e8847209e0bfc03f81811e26137c29c8305058208549459299105a3f5c166896b12aa2c22316c09509be14e418282c1071a0d8440787ff0fde1fac82783010a4e4a2c94c82310fce20243bc82cd034201f41ba824316111336311893b012241cc10743d18b3e0e642d285870b76173426682ef06560c3404a83d1100a203c3ff87eb098617d43b6873d0542070c27284ef199620221e8c4df0a720a848d881c1038600cc27284ef1fae0f4496e876b0eda1dbc370873d0d0218b441c8891116e1004861462d8c5a20f441a846907ea05ba316c62d199622121e8d1b111a622f4423889f11c201fc1e8495584861af2316c07f0a4e49ec59782a9168113361cc85cd099a25541cc859f054216942dd8f81111622f43f282eb0582) (ReplayFast.packedGroup 6 0x218c424824704921c942738871214614b42958831012a219c03f8af4856b168c09a82b3000e043460c8c11182a09a443985a7182d0ace7ce80ed0f3d07de14980f10622001c13c827b020e166419981f5824640da09ac1f5026a0acc199413581e2001c0fa810d0622041c14a827b0b3217ec09a873303ee0702158c0ab011d0a9e0fe82011a8107de197883d100a137c94c823104560714466878f011e208c84d8079114a1464039850500c228ca0f9c4f1038904d6078800703ea04341888107052a09ec2fd8b37107a04d45cf817d82fa07cc5c28b0c83e707f41008d1682fb25fc75d413581e2001c0fa810d0622041c14a827b0bf62cdc41e80bf0b32233c07488050b7604d4153888102fa04c409987db130a234495281f282fb3aec0be825910a905f617f860f03360a3416282b50d721ad434086bd03ee05f2153c8cf0b964b4c46881f390aa16048ce8cc2826b2014078800703ea04341888107052a09ec2fd8b37107a0bfc05f8599119e16ec15388810b96173c96988d11196215425482d10b0212fc09a828d03e50a9e01983f1119e183c402819b054a0bd415482a70392208c8408855051a0ac416082150166186c3c7863312ad0ac642a88cf000e0ba417388d102a2160452e8b9284c3083c41e41f5900a03c42dd81f5110225dc3b185fd0bf609e443585a3132a03ac3dd848524da0ccc11e82611d76345c158820d107a08045868b9f8152023a158cd171d7602cc112808f107a08045864261900a03ac3dd82f5033609845cf82b101660894047883d12ff392459042b19ac226044bf820d058620f415881f91ed52e7e5cf820d107a07f40ff8f3516812e7e0598225107a023c0fe8b8583fe2d024cac0f10ec617f42fd8995184e306c62081ff107a2cde112820c932b07d4440876312ee03c42fe8279047a21aa3b1c1f5110209fc435823d0ec51ec675d826918651d8e3b188cf0f6224ec62247b184fe21ac40280eb1aee1eea3b1c27f10d625dc0fa8881100a03c400389950f62172446581570ec604e464347b184fe21ac44088d1166e215411b85810f612cde468880504fe21ac07587bb1102001c06e92a5117e05443ed857f0266321c64e499592ee07d4440880501e2001c59b85c9132a2e14952815124121f6a5c2c8d120a221524cac27f10d622044028007046e215495281510fb604cc4ca4b3784fe21ac4408805000e232c0ab8763027226566038269181d25de4bb829910a925de14989770f760a8446781f5110203c443580ed0b4608dc3b185c920a223424bbc2a1119e07d444080f1052a0a6c43585a310aa08dc3b185c911a2160462187b19a3209c46f347639102201400388cb02ae04e464f8c0904e2320a0fac0f10b9623444bb81f5166e03b43dd876305420a6c4ca476392ee03c42e588d103ea2cdc07687bb100a0c2c2e788cb026a001c88c88550b0a160445f88cf090210d47cf834b01b6054c199835d075e0ec452c882283eb2e144bb880501e20c2c2e788cb026a12fc2e588d1095216ec0fa88cf054209e443580ed05f61eec3ab885505a20a140f94757800e0b648d287b083eb2e144bb880501e20c2c2e788cb026a12fc2e588d1095216ec5cf886b01da0bec14487bb053e07cc16182d105ae21548d287da83e718340cd85db0eae1d8c7898f690306085403b81f503e52e7e1858ca0970b25dc078830b170a2e7c639886b19430a4c13c4c739d76097413382710b4635925cfcebb054209e443582671ac52e1675d8977100a03c418585cf119604d42e588d1166e21ac076826704e21eec6448d65056e168c150926d202206f41604b3784fe432c2cc8927132b233c2c08854826b04c409a82bb05ba1f6a4bbc977188615a461d49778aee47320f9c2c1256620f2078c0f10ae207ca4b5c443088e30a2386c88b108e0724416458d910e072442143998732091c1248be2873333a45cf4281953e2e041238a9e83e703c41cc8007050207cc221870d021a041c14a827b065635dc9568ccd1b9e070405f8bcb04a2217c2c6885a8ed30ebc1a5470d8886113461d41f3850203c40f983990ed20d94386493b8ade30ea474c58d0b2221da472c8e50b2a21ca386c27f186e1c347ce88770b1a35dc4394769850203c41cc800709be3eec0868107052a44cc2eb848906ca1da4423858d1aee210a3b4cd111aae137c0ff81fd1b6a2cdc29c83dd07820f8c1998daf023e048c0298385178e23a4500470d986e09c468842b3800e1c32140c8d301e20e64003828105661c3608386b7824612662429036892f3eb45864281892e1adc46980f103e646c41cc85bb107a12641818b21161a07fc2fb876f0d0206140748271050112660f9883d00fe01e445984990f1d1ade24b8593812a023c24cc40b0665125e46980f107323eec159c27f0b2621aa136c299223103c60f991b10732001c2dd870d1a36359466a82b3021a3114076849701e203cc13087bb11a64b743b586310d6e0d946dc826d009e05ec5a284991b8a0ccc3b488b30db2101c00f834b1b591da626f83c1078e02446f18713882214ca24cc4df09321b641e0838901221c4620783328933335400f80171b5a0eac550426d87321c340f98497000e0acc0868c4501e646c42dd88d325ba0d946dc876f0d021da43888c9f20d6374413688bf0932371420c8e2284db)) (q (ReplayFast.packedGroup 6 0x102c04a4159826a0564078830b01f20ad40bf82ff9942168a0bfc41b18cd056607885cf0616172c15a81f707e204d4003880711ae23640cd84c50c1e11ac0ac88a70966135c36286370c62407c42b82d9057604c40a9818102fe4a9417f82fb00ee0a4476f883082b304d407885cf100e131446b81f709be41f418580f9056a0d94203840d081e22d41918091044e40b462f40f9856a07dc1b284d907e204d4078800709be16ec074810d020e0c4414a827b0bf616640ac80f90baa0c6c3ab860d0a0e201c46b885703361314235901f051a16043a7874b0c6a1f7425784cd1181141e26c83f10952141c28e819b095212e430684d70d8a428433b86310bb6407c4298437018e036c3e682d72579176e25488c510b610dc16880c701b64af43f0450790161fbc23582d1203e16043a340f989be41f418885bb0b96141c07c840908160fbc0478ea9041a14647d442f58956129c3ea40f98a0e001c0ab84df20fa0fc4113809505ea1044287807301f2201c45a88970f22229c412835300f6018451840f9812a176c07c880b0ff61fdc3ff87790c1e129c0d0855081f3147407c860f110e40bc09c897885eb137c83e83f105e9122e2bb8b6485eb4bdc04a85db000e055c28e8651064603e43fd87f70ffe20243f584a706f614944d2855081f3066c07c887d114204e417a84a71fc903e60cd848b106620dc09c80f88ca3025446b880b1086122c45c450789be41f41f88407081a103c84d82270a0e147623584691135141e97b80950bb6001c0ab851d11ae202c28388b88a3b02542ed800702ae0c8c28e87f70ffe20243bc87eb09ce0d4c03e8b548a3b141c43e878b107222dc448813900f2139c57c4507891620cc3bf813900f62bca245c19b05fe01fc3288af3091a122c5ad4323900e22d444b88d5064620fa18dc4d907e2236447184b90c1e11ac18d8407081a089c3e3431b901a066c45684a7214248ec463415981e2001c0868311020e0a5413d85990bf603a415a81f707e204d426f85bb0b92173c4ab897712fe0c6c0ac8151093e0e243b6910f0812102c3a281eb25ee141c4068889115a49c4415450782b224ac28384c510021fec3fb87790fce017c28e4507833a135c94286371cbe467c2838f2692ff25dc1f88407081a103c11385db25ee1f1c528819b13b625fc4628995117129464008779095e0684654497f8336276c4bf88c3132a22da4edc893106a22443c384af05fe49ca4bfc19b09ce25fc41d8839132b12bc2a8497f83360bfc74e88b10f1612bc03c86508f8f2034471889d1176237c422832389ce3a7218dc977000e0434083829507e20c6c40688c70fc6238c456819b098a12b4952860f0d8a21743188470863725dc003810d020e0a544ac831b098a176c40587c70ff6102495288090fee1fbc28084e70e2d0c6e003810d020e0a5407483f109be0c6c098849f071210243a284f1064625fc4ca80bf038910c6306885b10a61fbc426857f0861265600392d502e125fe00380e70faa1f343ef850117450c8e003810704b24a8405f8fa68637001c26f831b254a3b040a8851b00ea29643e4431b92b20c6c0cd8323101620043f7901f0afe1d1a4bbc46b08ce23122edc4c509821ffa18dc60d12b2135c36286350c6e18c43b0831b1016407c3f7431b83020c6c17a8e470bb5256625784b31145255e26c800712ae127c266815092af13643d8c435074a0d2a15ac0f1000e161c15a810d2302041a3a2c4df080e102428a470b80f22b5a15ac58704fe07dc1b2813501e2137c22384510fe20ad4385844312d61d1443387b1012202542078411014a41fc53381eb10291ec657081fd00f620c43c1831522551d1613f8fc3081620c404781fd15c11c2e223827f1856314c431835310ce3f0c2058831011e07f457242b586ca04d45be8f2483ef04d400381f7021a0ad41b28333090a168c223846d08a2162443944bf888e11444318483069a48dc25f8c1318a6312c018836b13b6049c4fe8958897f21a42218c490842315a236c4850b460d948a99187088a38bc6e84447983e111c69784451a7d111e223844d1a5511461348271246d0ad61b2870b01e207dc15a86b509ca04d41598007021a13c4119846d097e11ac22844bf88da1c2c15a84f101e207dc35a81350566001c0868745097e307a3a2c2b503ee1ad409a82b3000e043491b8c44897f09a43d88c59205e3f0c295884303fe31ba228c591051231146198c23183231642d5826500621d1478984510f3e1ecc2628353030a12fc041c04b03fa020a228c5ab0e9e19943a28ed70232091c019845103820a643f7446d83ee1eb43858873051e04d423687f1098a218c15a84f1046603c435a82b3000e04344ab88671f8614ac418860907da0bfc19480770382061401990b30cf9255e1a9923118a524ee2bf90a48ec708c40e0473398ce09a461d470b83ee0ad435a81350566001c08686b90665089e106820f044e024235cc2a1000e12041a68365224a256412c895310a64bc45bc46b5a4fe168a15ac2b50542186e69981c4856b0ad40e24451898a3c4c385818508a2012c0fe9156856b07dc2d181350566001c0868a5103ee168c003810d026a0acc15a9152897f061482e807b0f4e3f0c3db42b583ee0ad409a82b3000e04340788365007e08c40e18299127609a43f887ad10e6) (ReplayFast.packedGroup 6 0x237c0308fff0c261f7a46fc8270b161f2246bd09917fa23ac413858b99da4002283d2bb0f11112e2dd807103d6141c2d182a1000e49b40e08215254213347598ba312fa397c44b8bfd0392162c22548978efa00dc3d14857a0a6126c1f746c585fe168c150809d062e1b1438a90d302161d7e1188dd68e2b02ac05481c08d8b027418b82ff0bf62cdc04990530262027418b82ff0bf61de459b809321a6042c2d182a109b20fc42dd86c50066047444b82c103860b0c2728259086e0bb43af871509fe07ac02a88570ce219cc370863304321e3c3c5878702df11a40b74219813e088410c884090af05740b18ee48ebf1ddc3eb87df0f9601f429292888e2b024c38a88df0f2e22ec4228ee522711c563068723096e1d7c3b087590e7a19d40b08ec90e2a23343c988b710ae226244bc2a109b222360de85b890af130436147f78f92480453346c585fe168c1508779013a0c5c1b284d907e2137c2dd809320a6434c085812f018e1f741608215038a08ac272869b0a2e4a8431b81a1098a201c4a587f70d8a1f22403c8d11056176c44e47f7896e058433986750c661cf43b085dd1cbe01f4665809b00ba209a3eec2a11a151de617f85fb013a0c5c20484110452024c8698233254e1de407985a28ef3104420483170bf608a4049813f0ef11f1e26f88190fd21f4c811889c8ef310443abc03f038108a6114820c8e9b0c5c1988275041a1d1e04990d285ff027418b8d6705fe15143a3854f0ccd1d1e04e83171ace151417f82a10e7713c4333470b80660712362c09d09be17ac533920102ea423c341c1410ba9199e14f8651807e0712325c8270a0220aa2a2c4110a8916265328a328887110c40c8829103e204462a807d0b122d62221c34b09be0e2453384430fd20d4c450444380c2299422146378f1e1df43c587870bb70d4c53342ff813a359c2a182fe8b6f1bdc0a6444b90ca22a443d844b109d151626f840b08d6021c29b418f800e063c2e481548a87153c26c8f8a8a3b1f3c07c88748a0f222443d87d12046205a266c85d109e204c81187cc898b219c45b887d10a2112e308844985e21afa17fd2e3000e027418b827b05fe434c08484d90b6e359c1b2844b08d611243c9916909b216dc26f8537080e22a446e84d9038a070c89f811d045642e421b882710b2230c030858314e1112623584d90b6e137c22491690a6e101c262822b03851316414879509be22ac039851900c2141453384439586110c55c446b89be102c89585368893137c22484e7038a070c115811d044a206485c8537109a101c44685190a0a2e8a224c4d90b6e4bdc13d851f07e2137c26287830342418439d873d0c6245a429b8407069621944318449051a21240e281c3023a42e2224c46b0b5610d443484ad067a1c642248dee898b11ac144859116da350c6c885ab03fa1d3439e90610a8a1dfc10a820a88974bdc003809d21a6042428f886b119e233414481c5038608ac08e803d042a089441190b9112a1e3c41e885509ce068483082f9059a3a7a17fc09d1ace05640e142b584ca42720fbc3dd09be024c208853682b30f7410480ab012504d619781c281f341a425b8682813b07dc26c8159054202742da40f1844a070494e820a813b056415080f903ee0d9409a80f10bfa17ec2cc809d01e60ad459b840b080e0fc400384df0b7605fc1f7907d068617242e7851505fe20243fd880d229e140461f8c0d055230b217fc4cd0a0e0bfc225883285ff13140cd8ad700f220d441b884508d20b2c17f4507910a1c2c42044cd898a066c3c487870f2e1e1423482cb0f260bfe25986110a023f542ee42b5844e05fc15a87ff107222dc308821b05fe1e2c225c07906372b7456d81ff15cd0bfe433883905f2066c118889103820b042348033007a0b0c3db85a9050e41b215ac22702fe0fc415a8213046207040e182c1006600f427282c305fe01fc41888350f4e11a40b786670b510bfe3f887eb10121e7c17c821b0a4a067c1438ea08427084c3f5807d0ef10ad65708adb15ce0d4c7968834842701fc03d877e81e70a84079409d81e205642cc85fb0bfa0a8407c81f706ca04d4159926d00662cdc5cf803d013a03ce27792e2813b03cc3f587f70ef22024234809d0ffe14941a9807d16ad0276308821903420fc400384df0b76101c1f787fb20fa17242e7880d229e12cc28082cb0bba1d7c3b086330e7a18d404e85430896084a079c3f109be066c26280f3106221c443187830c2211a403c92910c9618cc37b8719056a219c20383ef10ca41f425985c910e90ad6292814c82b303e407882ff0636056407c82b503ee0d9426c813504fe0acc14f812d006600f426680f310c61e0c28384091d1a219a283c86310e613c443881c309ce08946a18b6d1b2207f441844cd8a3a1fc440587f70512141c278880909ce13346a1450787e2102497187ff09ca135e1a986e2899b099c6ec431b81f207dc18d80f082b303e40fb80f102b20c6e0bf831506360f74296809109e202a40e2415981e2056418a916882b3056407c82b503ee0d9426c8135000e1334619827f188a306462c8c2315d20c8c025883110661fac42182fb051208dc15484c508d6455c4178c0f0302054433e81990cc204643d344cd81f203c417fc5fd05fd0c8e6198c2303fa2ba218dc609041a432c2d1417f811e))) (q (q (ReplayFast.packedGroup 6 0x137c14f81c3045601cc28c885714ce01646ff8d7103ba2aaa42bc82d104e148c408477986ca33fc70b8d4b00620bfc3bc83c1080e0d2c2788e051c6e007c1b4805906b63d7c0d6477981261de2403c30f1f711de61b28b731b32385c6a581fd0ec320f441c835310691c3e38788e5119d1d366f18cff1c2e3004391c2471cc11c8614f875e8be301b42cf809d0a0213c42f8471986263df22f8c0070be208c40e28109038602a4886470f91d2234c2c7886a8be30c3c71042ff86262cda085cfcd0be101b604e831705fe1de4085859900da4a6c83392a70bb51afe1478ed68bb714041188f0c8a0313c4328406d8216027418b806d030e32821d7c5190bd502d63dd87b30bb61e8a036c0b5013a12e417584df028641f43bc82ff0bf60c5c1b290d307de4a9c16083af045a01b420943af816a027425c82eb062e0bfc86992a7058213641d780b10a010ebe05a809d09720bac18b82ff21a64a9c085813f0ef2136400384df02ee17ac28c83af086a44920a3c007028d02d617f810b0b321de427880b4825f001c35f40b5825e02d408582ff0bf6027418b834b080e1d3413c80fb0ca11b1662a88188d7f17242e581548d071f2440980c90f45058e22581630f91071e5ae8b4d072628ca09bc4df0712215c36288d6825f02d4085809d062e13640038435025e0a4412c827901f64492097c00701ce408432840b585fe042c2cc812f0b9202743bc80b5081e13c41a58136816b137c207840b0712145427883170522159c13c80fb1a66127c0c392a1016904be3bc82ff02161664278840f0696027426f812f0baa446c09bc4d9000e10d40739021038a0a4c699412f800e1de417f810b0b3213c404e85cb02aa4a6c82992a70156070a085c2ff013a0c5c26c80070b460a8408585c90b960a740e3815520a60c7c09b840f01520d2c097843501cd04de04e8317021617242e581c705fe168c14e82a10ef216ec341813705d208ac160413789be41f435f870f080e1f5c3c588b710fa219c45a8851033a0874308813708911afe41388150f92205c3be8813104a184411082f1033a04dc35f470f89be1464037800702aa2964225870f14d21c642488ab903b629aa38cc8a7110623542828cc68e1f2a1453f8a87092227a2341c09d062e001c08585c90b96071c0aa905305fe17ec1e08b370125112e341805d08951a0e3bb80610fa919ce64081d903b6291a325c783046e1e120e3c10b05d6071c27f85ea838f16ec3bc810b0b960bfc2d1829d0542027418b82eb0582085426f85c920fa0d942fd864b07de414c098925b046219cc26284d907e2071c268c4e50b7113161f788b710e2221442c8237209d071e30885470e721cf438781c70d06214a0e3c4a51f2613140d084d1038e1e3a262c4c509761c62341c78d10fe21a40d090c08c970bfc2d182a1013a0c5c08582eb058202ac32581770bd619d61d981e500e5192e3bc82ff0b46042c00382eb0542027418b82c1015619cc14e864b01c919ce26c84350bd625d41d784128c970bfc2d182a1013a0c5c08582eb0582192c0c384d9111a04b2325c5a305420c5c17582c102ea192c0f185ea8c9702ac26c850180e624742f5410b85fe168c15085fb013a0c5c26f810b0972414c280864b224e1752325c4df0c96103c20593048c97192c0398175065e083424f83d70125192e2038093041a0cbc0ba83a9093d140604e84b920a60bfc2fd831709be3aa417382c1045a0d740b9809307ae1754390914719b512e626f81430d05112e0b1878888832ff4325416399da018c3be410b85fe168c1508779013a0c5c26f844b0216245428b410b89be112c2e7907d05fe168c15087790bf6161c04e83170b76042c203840f166e024c82990d30262243c074821502c608ac037416386ca0fc40f587f70c6e0674220860d096e058c411881f103213042a8416394ce01740b18ab6888307ac40388ba82c701740b186730cea18cc3b0809b0e460f2428188b682170a841b283f11ef601d408585010f1222a445288ad0faa229c83c86110a0633b425c8a67157211049424501854201d408584df20fa0d9444488df07de01dc04685010f921f8c10e8bfd00c20b548a8450199da23ac413882b0442140416b915091d708745fe82d3157e2a2453d915103fe211246fc2a100ea104c085c3170e2a434c085803d255122263c987970eee1e443be850100c62adc811849115711b1626f851503d622243e487d714ce2ff403086c49113137c28a81eb19da222441588bb14ce2ff4362488989be14540f588df00ee083c82981312046207c03e881090af137c28a807103d61e2445488a1115a1f5483c850319da299c362cab7078e2afa225c4df0baa1de417f85fb06ca02742dd86c5080e102c3a2807103d6215c03b808d089622243c488a9115a21ec3ea883720f2140c67681c91511222603881eb11ae22243e489230fc60184475488983d633b446f882b11122ff46638a5891bf07ac676909905ae23ac413881711be140466348eb843a2ff48a848d783d61e4c3bf87970f0a1ddc3be81c90a023cba225c09d0d8a0d9417f85fb09be175442b808d00ee1d14205840700e207ac2d18779062e0fc42dd8131030e1f1c2258033007e404c063850711ae1e5c3bb90230ef9235e15084d907e216e484c803309ca06f416082c311ae) (ReplayFast.packedGroup 6 0x1d7418986370a720d740798fd717622e245be8bf0900f161c24288070e1d255e2c3800702aa4a8c8998109090a1c3a09fc29f06520274003813f05260c7a4a8c56b17a1253e42987b90fb20d741678d811e21252e75d8d2510fe20840e4883a9277216c3d5885d10a63cac3e6492397fe3784475c24719f91d0e3d587b90f361ca43e146bb8c1e3dc209fc13f05420ca404e800705260a6408486bb09a21de43878ed90e8610ec1a581970a1a13c43338089010e063a3a1c0070212168c3a188eb0f821eac3dc87ad0b060d744d348eb91be21cc42488690b06033460148df81de308c823922325ca1f323a1c0070212233c43588bf10aa160c89689a68dfb0f8c1a046bb813a0ca415082930b461824003810921a63d9403b851f053204fc141832d06ae071433390030112021c37d86fd0f761f043d987a30f561edc3d687a70c1e16441a9814d059a0be410b899f0d751bf619682a1013a0ca414985a30c1204fc1ab8667000e042486981c520061bec043808900da0ccc2328f6500ee147c14c8131050616ec0cf8743088e237c4398863102a20c442488670c1e0d4c0a682cd042e1bf47b481fb22e225ac6ba48df813a0ca430490d31eca111c22880ef0ffb31649118e608e87067c019829905260a8414188cf10d62154411883d0c1e0b3417c8217064a1124332888102361ff406487da827f0cb4194809d000e04fc1498743063d1fde439886f10ca183c63d88668e470d84223845101de316460c8c450e46411a3a1c5eb09711c863078c7a8a071efc3d185030f851c6642d87cd10ba253c42984b11275110e15082830fb2231c46284b70b0242921aed12d23f21ee20eec0e304b104fe194809d000e0a4c084813f12a20d84196833103d2027403680070532038409f81dd00ea0e3c14981090542168c1948333032e119405081c509ca13c42f5853b088618dc2b882930a121c541ae89d88e2b4bc45bf435d85262df4138835d1ab514265bc850919622df4666450996f20a042848b7d172d18de42a884908a2111a284cb8116f2092c5be8cb6888704a42218d0119a9110e2218ba312fa076c008850888870d844098e6103b638521aec29905260a841418873102a21243e788750b02076c3a141dd85420a4c2d1829906620ca426f80bd017206fc04380890ac614dc304818f89be14dc1b285a30e1e3f5c3a6413f800e0a64070829302120a842d1832d066207a4194806d013a01bc0c7819706ba058c09f870f03b90d761948ed5077641dc0f6c6091f1d063e196833103d201bc194806d013a063c1dd83410325063e196833103d201bc15085a3013a058c38a813f8b764a6c098818f099a042e51d8a711fee298a036c09d00da07b438c810b046610443ab810b046607b4206834b08221024036836509b20274390835d0a1e17ac039832705d618dc0b192e30a9e0834049813f0b4a16d421a84430e1e225445288bf067a2aaa1aec72102161044206840900da0d9404e84df0ba617441ae83092232133c97d9029144601c40b180fb20222acc2d2870f1cc22a84539824915911c860f6806d013a1c6619687158bd61346196832909be174c2e8814f057507b60f6829f02161554971435d89be174c184835c83db042c2aa84110ca1077656485691575042e036836509b2027400384df03ba0a842f8810b081e102c38c834b1fae134414e875f0462070405480af09a61de476c8435016a14642f081e6816b137c1c4834b03da1fdc36280b525ca2fec5f48fbf149102d605a87b68d8b32d46738cf719de33746608cf3174a00c40298f4c89a301b404e81dd02160a8426f85d30ba21c548b1410b83ba0a8426c84d102150fde3bc898486bb137c2e985d1029e458c7d78093065e0832085c09d00da07742f882a106ca13641f8800709be16ec39084070d8a0ecc1d388df06ba145c14e85e10b6a16e42c385a5061e09e407d82ff058206f40708fd7012608541fb88eb0f321e4c085878a91d7248c90088eb00ba2a72491ca17156202645ab48eb9cc2480402e8a3a87ef0fdc3be435d89be144c2e985d10612053c1ae46c58e4201b40ee82a10d8a0ea446f806f11ca23a626f89150456174c17482c091cb0c9c8fb48df880e01b404e84df0ef2237c0498195061241ea46fc09d00da17c417f46c5813a01b42f882ff013a0d9403685f10e42101c36281eb0c6e024c1fb805d0fee1de40ba832703290fde7eb882d1046209c40f88191022130c1108c5500fa0fda362c1eb05fe3f5c558844b0d891c8603681dd0542136439085a50b69112e5378a8b03b62afa0b1c44b02c6206a46bc673147d1c860ee82a1013a0c3c13c80fb0e42235601f89288217131c085477989be050c0a085d68e43104c04e830f00da17c41b2872107de0d0c0ca4721813a0774150830f04f203ec01f84df0a3201b40c381c1065e43e22f8c4df0be10776036809d09be07742f8c5350a660f74189916883bb0274036859f0be2201c38787210ef216ec0ee88b585fe3f5a446c1d90c7107762cf88070e1e1c843bc83650782101c0ee8889811a083a0eec4f106961c3c2cf81dd1a86349c6978369113e2264291883483bb0d2c387859f111207746708ceb198a0da40ff8834911313c4387859f1bb236440ff8847107a210c4208831106a130c14482651fce431a0eec4f10696)) (q (ReplayFast.packedGroup 6 0x111c2368509097d033e467886b0fb622fc42a80cf026f160c4d34135816a01b4199813f013a137c3bc814109720fcc18b82c1042a04d42428483234a0d941a685eb09fe157413c819724aa168c03b808d0c12176c28f86fd0a56146481b92c1024e01544a586b90a1211b44358895117e23344b784e7026d142631b850904e22df454f82511d3221a235cc06d0666121404e8317027e09e42d18483069a0d944a988bf097e11b22aec333030e047c1f491fd02ed15363dd87ad09df276422344c78342131a09ac09d0ef20c5c09f83f3097205040a180b500da0ccc1b28135030e022413c803f0a82121c14e84ee8a830c5c2408e830c1214ac0f944ef813a0c5c09f827900da0ccc003848701ca05dc02a900309de14ac97486b50c1113be04e8317027e09e40448077058208540368333038a139435a86090bd6147c27f923f0776184c09b84c7833e1dca1ddc8cd0f7e03bc35c41378c221504309873d0f0243043c24135827e01b404e800707da434c4bd8ebf021102d60368333027e027409b818b030e09e409a8485016a0eec16082090c121ad430d43bb816a01b41998135090a027409b818b027e0d0419783f3025e0eec26381eb20060702263c481069a137c0f28f7901e614521ddc09d07760fce17584b8877701b4199813509020adc05a8485000e04bc071825905d902d60368333026a12041a68485013a04dc0c5813f030e09e41a08361000e137c3bc85a5200a038c14e83bb065e0ba42f085b3076e01d42778533041a3f5c05a43bb80da0ccc240834d027e137c160818f1df63de42f585190aae16ca0c7c22d0446024a09ac09d026e062c09f813511d2027409b818b027e061c13c81350e1e1de4036833308ca16ec0c788cf10d61f6c46988b31046183c144819d05fa131c16985f50ed61dc43188f690b56085410f84e507761574466418f826a027409b818b027e137c0c783bb07e62e0c28c43f3826e027409a8779027e062c0c783bb1df60824950818704f21c3c2d1834106c201b419984df25823b643a6854d20520fcc2e8454d86c204dc09f809d03160eec104818704f2168c387877900da0ccc1a08efb25823b643a684df0ba60fce28688b48777137c48782c10bc2174a0c7c09d026a1de409b818b027e061c13c8341026201b419985bb031e0eec77d917d0381063e1b085a3088e1c3c2328075031e25ac0b1808707e620a43f0806311550fce03a8361088e25ac232860f0512153440f87c91022206c41684c7033a0be429383f3096a3ba22a6c36114ce48040ce82d300c6228441b88af098e0be429382171d8d063e439886710ee1f3c40a88650c1e131c1f98f20826b027409b818b027e061c13c85a306820d84098806d09be16ec304818f0972082416082c30a9a0b8412c81350a6e145c043806f0776058c35d844713b21ccc43949d988a225ae52b826715411aee3ed88d11046408c45241358a9a0964063809d026e062c09f818704f2168c304820905820b84161890f031e12e41b0813120be176c307813510d61f6c4688881107a208c144819d096e0bc410b8e00826b0d8404e8137030e062c09f82790b461824104890f0a9a0b04170905f0bb609640c782c309720d04098806d0b76111c35d81350a921ccc2c887a184ce18b2399c0c70f9e21d440a851d204615fc43288690f420eda35dc5a306c21aec4308831102a0724619896b18551aee1b085a3088e176c2c88e690e65176e2d188cf10e6210c4438829088e07242288c73186515362a68137013a062c09f818704f2168c30482091e19153604e813f026e062c0c382790b4618240c784b90412243c16082ed20be15340f58e591251153604e813f026e062c0c382790b46182482f900925c5082626f82091f29063e26f812f05d60b042f582090a9904de0368333013a063c86986b7013a063c86980e9062e0d04036813f000e16ec084827b0b0e17ec2cc85db026e0ccc232800709be4a8412b82591d8215842af82c324fa0b8c06391250f42139427f851b1ef23cc401985dd0f761f043db879b0f661aec3e145dd822a1afc32f88e30fc21d6425b85dc934b08141008eba826f176c0c7813f013a0c5c00390d3021209ec2fd820f0b320d041b0806d09be16ec95082572232096476082e305ca44943d08517076e13c42b381371a6602f2140c20f050222e43db88390b0603344918bc104022b4a140d04f05020e644ca8923084a267e1248ba4932b0f341e390f71605176e003809d031e434c084813f062e09ec2cc834100da0ccc24385db25ae03843d083b9097205a416085eb2532137c11585188bb7001c04e818f21a6042409f831704f616642ed8007013a063c8698109027e0c5c13d859900da0ccc243843b0bf608cc0e0855f201e02e401f418f80da0ccc09f818f0b3e12144bcc5af0c35255e1ae92e50f55063e4ab809d0ef201b4199813f09be3afc4bb819724d60bbc193832b0626174c4bc899504ae01b4199848109be14e404e87791db2063c2af850d069610ea4cac00701c6095400380e309be14e41b08333090e1d344bfc0f31fad25e6232848308da225445f87db11a622cc41e819d09620fd4263852725dd25de00389758d6e04224abc09d0ef201b4199813f09be161c4ab814f0ba63afc19988070b0e0d8400384df02121c3c0cb829d0902) (q (ReplayFast.packedGroup 6 0x3941f981768983050c24f421b843608843bf44bf854201b426f81e513220c240c4907a889707ac51a8a8b089623fc53e4401853a0a84036899120090f3e1ae89570f990eee2cb8608863f1f0c67d879a85970c4c106413f80da040c1878ca0819f027422e40b5a20a1da42f5409d87b60d8a036c09d00da04fc19980cf090a02d406fc30f12f209ea067c0df00da0ccc09f809d205a3afc06780b5024e126205ac0df016a027400384df09a6042494d91df05960f8c83d40cf813a04fc06f902d1d7e02d40368333019e25dc165c4df253644040c940cf81be02d404e84df019e0b2c2e985d520a60f8c24f42cb813a04fc06f902d1d7e02d40368333000e0c248ef81f5063d033e05a809d130a033c1849112819f0d9404e813f01be40b475f806d06660b2c24381f5019d0b2e05a806d0666027400384df090610ec084834b25363b142eb428d873236dc79c8cc8825309643dd87c10f561ecc3e187b70b020d4c1cc8db681bf027409f806d066604a41dd858701d202d4232800708020c5c82984bf0b46419c28480c7051a135c06f82cb0a9a226a06fc0b5013a100418b85bb027e01b419981290776001c25f85a320ce14242a8828d09ae031c829858701d2119426f85d5093e0de406f82cb8a8e1afa06fc0c700ee233c44d888711c60b2c06f81170cba198c37b8633079e222404488430f2a100c01b8930879f226c45c902f07ea13041e740df818e0a2c42d80df2542155c0e1803309ca13c494a85dc8aa3001c15d82dd05b203822a6c0070a9a35b4070454d818e0bac06f82c102ea216c10a80a300aa3fa43ca44d7813a0c5c05a813f00da0ccc09483bb000e12fc2d1906722490a3604e80b5027e01b419981290776001c25f85a30b0e03a418b90670f82183c3dd9053066611943d98557007e34cc06a81bd09ae250427882c1051a1edc93e87ab09824a943e18551096e1e6a284c09d08020c5c05a813f00da0ccc09483bb000e12fc2d1906720a6161c232854d0a121eec3e0828d0aae135e3d98033007e34cc04484e50f6e0fd426b4509813a02d42dd813f00da142409444b1918a1f843ca882909623cea284c28b062e0ccc1dd8007097e168c83390530b0e03a42328557006600fc8038d33037a0464044817109ca13c416086650abe49f43a784ff0b5614222abc1c1038a08cc278454d813a100418b80b5027e01b419981290776001c25f85a320ce161c074846504b2216c3d5884d051e150408c86650e9e16ac2a3c4e50c35150601980370ec61e02284c8cf1172226c3f08f4111c512fe18b84850b320c7a200c09d027e01b41998129077616942cf80fb12f10eee0038ebf12e904a605a806d0666027426f929b0326477c2e9832706560c3c18985d70b4a04a41dd8509210a3b1420084bf0a82374468d8d651b7231140ff84451079150604e806d066602d48ef84df2536174c0c9832706560c3c2eb8129077614248428ec5097e10042d28caf013a02d494d8193061e169430f809d016a064c94d830f0b4a454c6f29170897f4a6c2d28007100e1c3c240829d01ca05cc81381e702c61532200c0070252137c04e80b52536477c0c9830f0b4a174c0368333080238b4403870f097e120414e80e507ed142694d8193061e1694189832b03220ccc26f8b870712425c93c8fd7080238b425fc007100e1c3c240829d01c6169420088070e1e18dc240835d0aee2fc2200cde3188237345be8d168777027405a929b09be477c83d413590ce20c429388768253137c04e80b52536477c2eb819107c2127a05ac09d016a1de418b813f123e04a205ac365026a04a405a806d027e027400383bb0312061c08490c507da0fa413d8343093617ec94985111f1d0eee09f8129026a0d9405a809d0a82022446a4135825204fc760806d06660d942418485000e039c35b84bf019d04a6036833302521adc09a8007013a04a40c3806d016a0d941f4849b02aa0adc1f68189027e042413d902d1eee42f44aa412986ca04fc04e81350a82062c13c80b5011201b4284803f02521ad40e241298a12157409a80b5013a1504044806f031601b41998465027e001c75f812909020d342ed8155056e243c12a82150a9a058c38d8f79077e177c37e84ff0c1216cc4cd84e50aae0eec20085470e82199435c88df0fb6208c02e878e8d730a1c31b835d153e31fc08b8b7d1751153601f806f0a9a1ae42ef863706ba31fc52045db80da0ccc05a809d026a1504044812909020d3409f8ebf0a1200fc2ae806f09360ee40b1854d0d72176c53b85df8f9e205443188690f06100c06584b1006e3ffa2edc56f14a5150605a806d000e0fa424d92a2825302742a09005027e3afc387850900da0ccc243855d026a02d4037803f0252176c12a86b90e36177c60c8c4511da2e322efc5df0d751c6e3cd87a300ba1dca35dca210aee283a2efc1110bbd1ae62a68a57136e044452645db800e0adc2f0815508763b541a545418a1201b41998487013a04fc75f80b524aa00fc2a0455d826a02d4098806d066604fc04e800709be16ec07080e3090212fc12b91191d7e0c9c16182e502aa065c2e9849b0c120224046852b00de176c28b92690e661aec0b184ee8a1304d40368333090a120c25f80cf20ca40da25fc13f0e36167a067c06d0666120c2428259069a04fc04e8ebf019e) (ReplayFast.packedGroup 6 0x2ac26c89110112137c05385c9071a1dec2e5847f08f61194043813f000e0cc41968283017a1bec019829901ca135c4a583cf025e24b4268929b129e27a4074845717e61c9c08a865f1d46045c1348617972a2fb42488bf4822f1f3c30b8860814f010c044806d01560d8c26c891108fe11f423d8087027e10fc00384df0a72168408b80a1014e13c47eb8d33065a0a640928177079e2fdc6008bd117622f845ed818d84d23bb2053c043022e029c050806d015611fc04484df010e14e426c891108fa11ec00385610abe13940df84ff224a096426b83cf031a297c89a893b153e184e2bb84d08bbf335c0ec8bf288e71e8c4158473104113462ed8ba11041063608b80ab0086022426f80870a7213640538561037e157c0c685d30ba2146c18492fa831b137c0218089071201b4055847b022e029c043853909b2157c23f80070ac206fc89282590142135c1e7847d027e1684488850f0bc20b040c683f7026a31fc5e28a411792176c1c9881a87ef25445ff41178086022426f80870a7201b405584d908fe11f423d800703e608d480a85610962155c07284d107ee143c93c80748157010c1998411015602a408b45dd8df60eba2aec45d00d9033e20881f2813b001c160890f07e60552021c06d008603f423f8333019e0274036804308fe03f409f90d31fc10276036804308fe0ccc07e84df013a15740c891df170e175c1eb849e8b671e0430988588abb01b402180fd08fe0274132829d2026001c3bc80e708ba4b2c21a4265a00a099204ec317013a10062cb846084cb137c94d91df0ba5010e03684df00860994171855d054211f4200829d066626a42e983170776414c0ac82c08abb00fc13285418962071204ec33322ca02746b38459032d12c614c8ee6887b143c286807284cb010c01f806d087a0bac2588779062e099426b854d0bd647f42a083330aba3c8c0e24541807e19d42a0873a8abb359c18b84d908ae114c17f819707ce024a2a6c31708fa0eec2cb8547a2ca116a132c04309621de421e82eb00da24d42f58265007e14042a0c555038912c6036843d000e010c1758175130a039423d85eb201e10d221ec043097210f4258450986121544885443d80da11ec19984b909be10f415a85d10baa0c5c2a842b588f60ad221ec06d08f605c44a3843c896300fc00380e524ea05ca021c03f008601c40378439045e14440f4832d125110e611580b483bb001c0ee42b58f62127a021c043007e0ad20c9c47d07760ccc29681f6822f027c0f940438086142405ac03f0a02027e15081c08087001c070806d008611ec199840d0871010e284803f00860ca40e04043879e001c070804303a6027c0ca80b506661024206809302c608a42a588d6816b027c036819301d2010c0e980b5027e177c23e8455079e0a1c90581170cbe3a8c0e984b1000e03842ed834d007e071427285b30e4a27145cb8bad17562ebc12488f08a1308cc04f832f1f5e01b419581950662010c0e984df0a12140423e833302b20eec8ea450989be146403684df00b611f44c883330bae0e9c24f405b807e155a021c04304561422021c09f007e04fc40a88190efa225c15a87c9000e03843418813138226b44e489c3138e010c02d823712c1142601f8508816b027c01f813f0f5a02d43d1822b0a13079c255c32d038102d601f80b5056b0a6495081c0816b1dcc3cd805d043a074c3d98403007e131c3d580b503820ca419682a1032a3ebc3e080770f5e183c04d8633218102d619782251f5e1c9c3d7823714fd027e01f813f00da001c09882b5054211f4199840101c2027c3d687730f361eac14282cf0956074c10e805d01e607040e282250f7e0cbc27287a70c220be43b38cf1079e02d428144ab800e0ad420080e10955027e00382b508020384036813f013e12ae150803f12520dd601f88191026225c4be42d388fa3e22132c2a11321027e23e833307e20a8401f84c704ca213442487cd0f021504143805d12b6027a132c2a1026200fc16982650fa601743c3426588fa0ccc0e98163080e1034166828b000e03841f884c70aba11dc255803700ba151c2a689d10fae1f7c13282690b2e0dd43f244ab859a04c43bb87930f16032430885db0c96053c3c884ab09760c7e766816085a70b34145800701c200fc18f855d0a1200dc3bb81c10192085416945098a8e26bc12389ac863f0b3414588630fa61e1c064821d05a725742ed8a3d04ca1d9a15ac03f027e001c2808557038a08cc196829909ca079c07082b505a6226c3d988630fa61e1c426805d0192176c2d98a3c85a704fc280803f0aae0a640e284e504660cb40f382b505a61f043ca87e10a12216c10e864e85a704fc01f85bb026214042ab8283053207142728233065a079c15a855d000e0384263860f08ea0b4c2ee87730e361eac10e84490f5e053c3de8f730f8a04bc18f85810f85177601b87770f0203242ed85b31d7628f40ec8b968bb729045cd81d9177116ce13382690d7d15763d687830f9e2124064875285a715342a384750c1e131c16987730f36100c04f454d9d7627840ec89b08a8f278c4fb81d913650b4e1338269239d0ad600380e1007e205441488190d06204c3d18897138627144e4824904ce1c9204fc2d3043a017404f89b1056a26ca284c7950fc2017c02e88ab17f220a226bc0071f82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11fc23e84d90156029c04e91630086137c7de819520a614e4194832b0ba6127c05d83891a6649e427840ab814e02748b1804300da137c20583330a1202ac0c88fbd032a414c4a08455064e174c0b98ec507da0f4403a40ab80da010c053840b0a122444199809d09be126c0a183eb2076115492a826521fa14d428792ed00e902760538043013a102c05581a3046202ea055c06d0086029c04e840b0a120ccc05584df0ef201a492a838b08aa40ea0d1c06d0086029c04e840b0a1202b40d183330156001c951815508aa0b7c1f490a90bd5068e0368043014e02742058509066611ec05581a308fe11f4232891109be16ec80285d509720c5c92a8211121e077422b8455079e18241f4852b071642a403583f317e634945ec8e5f03fa2b3c86c8acc87e7224c461894d10a623142738442813b02ac09880a7008601b400384df0b760e3404e84b9200a1754951831701fa0fcc199840f082215141b1851507763dec067c4f1019e34cc14c8ed9099a10dc5d182810893110445143f38086029c055809d200a0c5c895806d000e12e495180fd01d2137c2ea81310b761364232847b08fa115c1a681dd0c120f3c29b8edb12e608d40198055121e06fc141856309fe1d0c0cf81190cbe1d6475186f105da01ac49585df02be1f4c1d187d485db07743a183cf000e038c23982ed129a05743ec42ed99ae2fcc94781d70f9a1f8c3f085830bb1027626f838d0156010c03682ed025e02742078069126a0d343bd409d814e0bb486980e900860c5c895806d1e92172c0558131027e16ec1f984111db625cc11a850f066624d4019834f00aa3b4c04e846508fa115c0df82990506187c2b184ff129614743d387c10f5e1e8c3d587b9042e183c4b784488a3b067c08c865f0cca1bc43a7851d0bbe335c2ee8249109a0e8c42745dd974210942168da28a3b1474134856f1b9d14765bb8d9d20b2163462743f381560bb409783f30086137c2ee806d05da0c5c02180a72256137c29b90d31ace115c19980ab025e0fcc05880af00ce4b1c2f542ed89be02ac02185d705da0ccc208851d016202bc48782a103e514760218411081e137c16f85dc85db010c05384df0bae0c2489584d905da142611880b885db02ac3bc8007014e01b426f85d706123d2423d80e309b22444935845508ae11f4232838d026204fc2dd8539022e01d430f850f0d923f5c1e78bd1180209a45d8411789be14e4003806d08f6038c26c843f071e4bb47eb8259079e2b445f48e6317c102ae05384df032a414c18485d6814f010c03684df0112021c05584d91222029c08b82ed0b920e34284806925da04bc29b929b08ae359a284c06d027e010c04480870156029c08b847f20060bb42e585c90a120d8c26c891108fa11ec23285bb0a3a13c4258850f0aae01d419685eb129605cc7918131030e187c2a086170f721c9c5f9461789be0e340cf86170bbf177c451461792a62e8408880cd1416280c50083c710a1177e45888c10e4223122a0c26712a6214c11b887e8a3b01b4055847f022e400c0e2450988fe11f423d80070a820392176c11700da02ac23f847b0086022400384df05da038c25c850900d24c142ea42ed80da02ac23e847f022e400c2ab806d015611ec23e825905da11fc08b9003014e0c5c26c891108ca010c04385bb065a0a0c0e284e50a3a03a40c3817305760f3c38c924f0886335c5f98ba10492051a28ec06d015611f423f8117200611ec12c813f038a13c427280430146029c26c891108ca02242dd929b216a04c425c85fb079e157c26b84ff12750bb603680ab08f611f40218117014611fc80180a7062e13644888465027e001c2dd806701c607741e782ed058207a427f81c509ca3c8c49d8d6708ae4a6c09884d789ae0b4416787e289af110c66b8d251742254c12482670a390bb603680ab08fe11f408b900304a70cb42ab411780da02ac053847f08fa11ec23284d90086022409f800709be045c12990890df607ac11689451e1e00cc19682e109fe038c2ea81c3079e13942788f23127644d46b383891256115c24f81310e8624cc3e787e30fc216044d3425380da02ac23d847d022e029c26c891108fe010c044800709be094c196912504b2135c1e782ed0c2e169c2e7838d0ef6146c33990791032208441487c924de204a129c06d015611ec23e811709b2244423f8465027e001c2dd866301c6077430b82530f462054415882110521f2440982870b023494134874a84a701b4055847b09b22444053831708fa045c003847f0cc6038c0ee8617079e169c2328043010e022426f86730a2e146c11a90150ef60b0401981bf071a0d0482185cf253617ec07482528b4f2e645f9919d10a5094e0ee83cf000e038c39381150cbe1abc2c68253148a292c2d38a4c84a7177c0ec885304a6231a239c4731025198e25c81748c2f001c07181dd0cc5045e03680ab014e0c5c02184d9122211fc23d81170c2e193c33a868384620b0233ac00705d60b940718663879e1342327c2e90df5185e08b806d015611fc23d80070c2e449412c461f8f5a067c3fb4617822e010c04484df014e17241c685cb00da02ac18b84d9122211fc23e847b010e04fc00380e509ae27a41e7812f253603a422b86090a6e40542878d331296139430b826910e61eb442488690b061c9208bc04300da) (ReplayFast.packedGroup 6 0x1b42dd817f066611ec23f8035000e11fc23d80e308fa11941a581c512520694111815f09ca0f3c287855f125613fc49d80cb0886226c38b889c8197032c5d54443925636541678165088619c419e86310b674a0c45540cb97b607fc5dd403580ce001c071806b0696074c8dc8837106a20ec3d3833d01962e745d589cb002200d483845139db6057a1d1c363099a0e8c25f836b161e13ee0ff8b22897f2c440ff8b24874722642928890827f02c4021806d000e04fc26c847b08fa11fc488803f074607c404784bf038a13c4258822b1252143c73a855f01ca0ca4196829300e205cc082819323fa18241f58e6b022e0c6c27d89bf16122d3c5b88b5718ca2b4227dc17d099a13ec0ff826717e621a227dcb151a4a2c3c49e8b10899b26ec0ff89b8874701b41d1813e897f01b409f847f007e088a259c4df218a4bd42ff850f0a650e8e23f803f09b211f42328223007e08ac0e28929034a139427883290a1e39d42af8229108a13fc41b882f108612cc38b422388fa07144948f2309e20cb477f413f8162074c021806d087e137c09f850f05d20e8c25f84b9099a07c411190c5062a07a480683070782175c8b2848909f6144c28892190a3a35ea289cebb0a3a34da266d2931f1512fe02184cd0a2612fc0f889a5011e133e57f81ff15f912fe289806d027e143c1d184bf09e20ba411581e9052e0a844c88929006613fc199840707e20a741e084e50162015421f84df04324ae4107876d0bae01dc48d84890b6648fc2ef85111d7632cc2678cb08bbf338c66484cf1979144e266806d027e143c1d184bf09e20ba411581e9052e0a844c880b103ca0bbc494803f006613fc199840700e20fc414e894709ca01540e980430a2615ac2ec82192572083c03b85b3247e090c11b82450c9633c4442421990821dfc41b821b17de194c10c45d983e22694047854d966207fc58e45138666101c02184df0a2624dc2eb83070572023c88583ef01b60d440be83718fd621043bf8847106a20dc41d84cb0c2211bc1b8451380da0ccc1e08043087e12242e6831903e2083c3b6891b0a2614446d78d570a3b014c3fc45139d76343c6898e7100a63fcc1c245118062223a267c2371cd913362608e5b1bc113062b585771c5512fe0218091041e045c09f850f097e033e7eb80ce897f0e8c09f850f00da0ccc20984f10a2623941dd44b9a5fa02421e8c5f70be6202c2c787f085db2c5c5b481ff165504fe0588333027e1034894807105ce07a42aa8667027e02c4199840d00e20b9c89481e90aaa070a09fc3330162010c03684df027e239417684070122431429b83d105420eec47443d1a1360e8e115866703850bb6058813f05c301c41738265845607a20c9c4df0ba2133c2e94191967a2c141248b6a827f137c48e85148163010c26f81eb016214442898191032604fc1998745012214dc97a90c4832704fc0c94213880e0fb4108c4530665065648883b8832306440f580b10a26144403684df053e3c5c11585d303ce070c19383bb09e1064e38880b0832302c409f81910e2200fa0c8c0b103d614440afc1f3054224a209fc1eb01621444036847d08fe13c40e28d33007e0cb437d40b183d613fc0e9804300da137c058850f045e336c7878945064e0cb417085d302be04fc2088973202a0ccc49a80950326419423f834f0a560f3c699860909ca39ac49d921321262a7c7d0819114822ea431c8bb88323092451d85a70c722eca0afc52d1d5104fe26f85d30baa010c036808f027e0e243a2852b06660fb42298608827f010c0038151093d04be067811784261ffc3c580791071033e5b8856b168102ee8928176816307ac26f8515014f0ba43fa409d8086001c2e585c902ad010e26f8043014e02c44b98509081e0274055c1eb0c9e145204ec4df0156010c03680a701621424207838906c613644b9809d0b76146405d81310286117422d80fd20e6045c097854d019d045e02180a700da027405580b10176142426c836308ba0624895897308b641cc07e814309be103c1c4834b027e40147eb85a108960a7421a8ed9079e1b145f48fbf17f502ee26f8509081e4c12058c0ab013a010c26f80bb0666103c1c480b1098201d2058c4df0156010c05d8333081e0e240578411014e02c40c8819511ca12fc0f940b1808602ac03680bb06660d8c058809d027e117422d8189022e172417492870b41045e03680bb00860ccc0578411200a15340f940bb80aa02ac04e80a7008604fc036800709be1364232847b08fa11fc1a68363017604c40a180e3042203a40c484572256045c03a8f6f045a00cc36483cf04ca04bc304892b0a6e0bb427f856309ca057c08a87b50f821e6c3d587b924de1eca0afc65f0cca3a8c3a7815f0f9a1f8494187d885db24ac1e78743022a197c75186f102be1f4c3ea83a30fb1099602180a7225602ac26f90050a7223a428781bf1fae2ec46008bf717b62f845e88bf106d2438208bc06d027e029c055847d04220154021806b022d084685a90d30b41045e04e80bb028601b423f847b000e038c1a680ab068213641db8259079e13fc098847d08ca029c02185bb01d2045c76d92ed00661d0c08a81a38cbe1d6475182ec822f010c05380bb031244ac036845708f60d34055834109b20edc04e814306c611fc26f85370a2e359c08b40bb80da)) (q (ReplayFast.packedGroup 6 0xf341e583631c1504ce02187eb0992066c03685bb1d8e211c92285cb0b9e165c422883f108620d430684a907ea11d4363412f808601ac0678035134a0be409781330fce085c01a80430fce045c2dd8231121e0a0c150829f0532202c3cf822d0c1e067c23c82cd0d7a1b043b2863107a2203c92285cb0b0e407c4064133934a010c0358117019e025403f8133116e04fc48782a103e60a8445c8007007a06fc44881050f6e139c0758c68827f08c408b413388223b6c11a8561037e243a097c13f0fe5033e021809500da001c09780cf0266045c03584111db608d44b983330abe15847e5836308f611fc28981bf224a096411682370fe620cc09fc07f10f904ce0978043012a00d40998b0102fa2bc459088110fd620cc09c81db03b220fc59f8a2f1f96127a099c12f0086025401a8007091604fc0d288110fd620e441884c9046e20bc0d38ebb15de099c0998ad70f96200c08241a785f6066c16382a915da2bac4b1818304be07547ba41a58c320aa40ff8aec827f20cc90d81ff0c31033e0978043012a00d409f80cf034a0bb4153848b034e0794433823705322142176c043012a00d426f8b01168205f45788b21034e20443f5813903b620fc59f85c90a2d0a9e097813f019e010c04a80350916069c0f2881f10721ffc43381c9046e2bbc428813304ae0b8c3eb41e5a5ee079440488dd104e21c4420819b09920bec14482c7042e07241928ebb0d02099c0c241e58a4a20443f5884310620b1c10f819b09920bec1448237064a38c441786810f4e09640c180d902661f2a0d3c8851066149443e41a59fae168457d8b41165e2c6c8578b72819f010c04a806d05422644067413f825e010c0368117034a04fc150899106321a0a09fc1a500da04bc021811706c601ac04a8035000e137c2788231038a070c01e8299020a08b40d385eb0a32425c20780e1017224d47e5835d0a2608dc1cc887d132a04fa0d3c04300da00d40978117034a08c427881c3053208b400381c5007a04141b1806b012a10fc26f85bb0a2e175424481a703ca103c05782b5071205d487384c50a260d745d1853d0732388c5f441e5800e0ccc488893508ca03940b9894b07e60d742a08ba0834f0d8c00381a7126a03940b98bcd06ba424a0d3c40f015e05d40d341a580da04bc26f8327065e0cb40d282e50ba60eec78641a789be0e2403a8513034e26944088839079a299a0d2c32d065e01b40978043022e0d8c0358095000e137c11682ed08fa264404f83330ba63f5c2eb840f056a0bac01e8389020a144c11b81a482cb26941538d8e825f010c01a806d025e05940f28fd706160eec15d82ed865e0cb4786419183220bb441741e5812a079403a8973022e058c517856b146d079600382dd22160aec0ba832900e64464208833308f643a20b2c12f02ca010c04a806d000e0794199847b08fa11fc1a6810506c606541db8513096604d42d0850f05760ca488c912502e61302287c00705b20b740b684c1879e31fa259c4ff00da0d8c23d847f08fa00d426f830b0b960aec2a88517065e0b6416e8561079e1394909893b132a0a0445841e5881a3f5c18583bb0576426c197832d03850596021806d000e137c1c4838d0b9e0b3c7eb840d066504be021809500da001c26f81e502ca0e342e782cf0666103c09742cf88fa11fc2d081dd820a42d20b2c1e506c60a94021809500da001c289848b022e103c199819508f611fc03481dd020a03840b2422d905e214403f87ee83cb010c26f838906c602542608512834f15ac71a41a5800e039c0d38165879e04fe5e88bb1177e2e2456880b18052099c47a406b8fe2219c03f8830806b02c409f806700d601b4003834b006a05940f28d33053206940709120834b001c02181e5006a05946998293020a04fc116832d03d20a6414180b100ce01ac05781a50066074c26f80e3079e0ccc23282cf134e10c42d084b30bf6428c28a44b3806a07940b28d33052602c409f806700d602bc0d2806d000e010c08280e305320f3c0e9803305060ccc23282cf134e10c42d08453045a0cb40f480a11dbe143c94985c907da42a42b58512886331fc91042cf80aa477443287ad109212d41678f1083cb02c409f8035015e499c03641a5888601b20b2c0b1027e00d4057806d02ca110c278416589ca02c409f8035014202bc035834b00ce08b40e9806d0a1e0ccc23d847d08fe41940ee83cf037e0694218855f09fe079449d816507da11542299093153e09fc87b8fa10966269463f8ba11075059603680b1027e00d4057833308fe11ec23e806703ba24ec1e7906508ca0284019806b00aa074c021800709be0d8c1c48165054a4a2c18585a1020a17442448b7b09663b44289d04f02fa20e2259c87323ba21a43d68f2b10e905960ee83cf1256493c0b24431816204fc01a80a1034a01b4057850f066611f40df847f00ce11ec0ee83cf00d624ac832846509ca00cc02a80431e46239477f8f7b11d20b0c295816510a21fbc427885d099210c20b2c34b096605945ce8bc504922f72259c7b30fa61cb444941659b2a059433686711e2618c42598801107622c443f807f099204cc93d44b3867a16ca0d2c20f0a5e069201ac035038a24a40af8329065a0a8411483571dfd110e23e8332834b12cc1074035827e144c058813f00ce01ac11680550086) (ReplayFast.packedGroup 6 0x32c039807508160ccc23d847f01460fac1a1819b00da05cc4c283271232064a051c06d013600d409980cb00e6102c199847f08fa400c12980cb00da026c01a813300e6102c199847f2006028c0f682c10532026c01a8133019601cc0b28007008601b4205833308fe11f423d8075069603940b981c50686139409f860905120c9466b82ed04a23a62176c34b05d90c96410883b100221a43dc88c511920b3410b82fb0b1e183c77742ed974215dc54f4289800e04143f7884910a61eac10cc0eb12a507b6065806d013600d4099807308160ccc23f900308fa0ca42ab41658116083a065c0cb02ca4a841068299255505960368035013604cc0b280cb03da0d2c00380e101ce11fc21a41eda09a058c1a584df04b205d489083cf08fe0ccc0eb84090eda214c28c8ac1109e29947d941d7947629c41288a6282eb058c76740cb82ca01b404d8133006a010c00381750066075c199847b08fa11fc832810504b20f3c767834b03da032c10c8d8104de0cf4031881884df09644278865026e22aa10ccd950fa507b640887cb00c620da0ebc4df07e2102c204817f02c6146422581a510221f2c420877f106e12d47ff8505018e2e8c12c882e834b269451581ff1459064672f826f043105d60b2813300da026c01a8043000e14840e28163011e05d47d381c105420a6427880e108120ccc1f6892508a60f3c5268571148105d6021809b0a42023c0998165006a058c036834b09be16ec195832f066208cc95085570a3211f42da89910bd6112c19985870ba60fc415d81310f8e10d4930892b18f240d20b2c13300da026c01a804309be059429081c502e2023c0ba855703822644079832b065e0ebc0c94175865a0a840ba84f1068610241f54171844a0704194820c82cb04cc04d803500da001c26f81ed081214640b281bd02e2075c106417180da026c26f8007006a04cc0f6840b007e0a7c204816509e2264426c8f8b034a00cc1a58043011e05c4080855d06a206441b8417180da116408e83ef068605c20c8c40b011e137c20485190322112c14482a705620b5666081fd19690ac60ef81d91b250a9e3f380790ef90a26225825f165e36140ec881a8323102c047817d09be102428c8857134a176425f825f07a609243c0884f00c216220b2c06d0136137c0038035026607b4205803f053e0694204851909b20fc401980430b72070c195832f044a05d40bb85eb05620d0c08e80db03260fbc30483510b0e05940c8826f02fa15ac2ec426f906a210c27388408323112c1378191042720443bf8061106d06460be8213032109be225825f16be3efc5b7421383fa352465a8c210492009c88e41918ad6365a0b2c19102ca20c441a883b108611bc14486e283db0ccc23d847d08fe00fc11881ed03860cb414c812502ed07b627881bf0abe4494794851a83af0c9c2f592f4827f0ccc22983e6826701b404d8043000e101c488833308f611fc099813f1f820ee41c392b1033744940c1c29901c904fe099806d0136101c199847f08fa01a401f855700860ca41989075027d04ce003804300da026c203833308fe041423e847b08ca244401a85bb01c609641e78133026205440a985cd070e0fac0ca83b71df6400c27f890f038a139426b893a826701b404d84070666001c021847f020a11ec0718259079e11f448883c1006a10fc09983b9077e424c27f84d10b4e060c019803f0462142482683e108c6484c2d085fd03360aec2e5832d08e6070c0ec84e5147624ea0cdc259129615042888815039221820c1c40700da24441dc8387066611f426f855703e60ca4198832d24f20aec2ea413380da101c199847d006a137c037823102660ca419682bb027e02840e284f124f23b142ea413f80da41041098387075a07b2099c231080e155c0e180a109e241044cb855f24f213da097c431134d026e01a804300da001c26f809b041e089c0488327062a4bd42f580cf059e0cca067c4112589026e01a8043012a033c098812f026604fc40887eb107220c43bf819b05f613241fc821d030619fc7898633013601743e581d7034a20bc16682850d7a25b44b3824912c9075e41887eb000e04143d3825f01d6076456e413f825e010c04a81d7027d08d60e487e683ab212c42887ef03aa204a0d2c2e30e0104ce09780cf0682010c04a8007034a05441b18513054e20c44198237026620ba0f2c4fb169d075626482c7039209ba0d2c043012a033c0978131056e075414182a1046a079438081a502fa0a9e2b5813e83af02542b5817c834b010c04a8007020a097c01a88110fd620e441881a510861e9c264860f01d638c40eb8adc84bf2bf458081a721b62b6211ac043012a04bc58581d5054204bc0678043012a00d410f88110fd620e441881a510860b34264860f053e38c43d3421f82fa092409f41e58086025401a882f10a21fbc424881310b6069c0cd82fb0992085c30791110cfe3c4c35486bd05aa075c42e82070b96149c42f41d5819e08c448741a7899e2c2209fc54d16e104be06783410086025409783630a2504be021806b019e001c09782a5046e0544116813385c60a6412b412f808601ac08b80cf012a00d409787eb107220cc17d813f034a069c0998283050a446411641a790220b34136822c834b00d44088215043e243c4208edb037e428a09fc8390682))) (q (q (ReplayFast.packedGroup 6 0x4940bb8055056a0d340038105025e1fc4439886310ee21a443284cb0c1e476204ec06d08fe11ec0418063000e137c2e885d3222a09b4072408380c601fc01a804300da001c26f85ff0bf645e4169808302260cc4196829f0532092c082833308f624440728173013a0adc14490b508c614ac29883e50a2e252c14b8c7d1745044e036807f0bf60b4c8bc85ff00c600d40218007026e11ec23f91250aae09640c880331a660b0427882c305d614b40f6811302b22f4c2b88c0282b30754881857f10b5044e410880110d21ee441d82fb042e044a09bc4df0666150c11a8553038a0cbc11282310a6e101c1ec8d3300e61184070c11d02ed020e03f85ff00c60b7415d85cb04da17ec8bc806d006a010c00384df01060cc414f824b020a0ccc23d891101ca0a2485a84630a560f7c28b83b717460bb4224408380fe17ec036890f0462155c01f847f0a8d018e03f804300da001c041829b00c617fc2fd85cf02b245e40a9847d020a0aec0c8832d0501018e041807f008601b409f847d026e0c1c0318293037e3882031c13700da010c01a807f010609b4070829b027e13644888063060e44ac0458007059d04de036804300fe020c09f847d0536001c26f853903460f9409b8293020a1684231413780fe137c29c81a307c601b40218035010609b4070829b027e1364488806308fa064423d81c10386400c791877b03ba04dc8998305037f45bc13c4137800e04142d081368347137c03f853900da010c01a808304da038414d813f09b22444031847d032202e403a81a3064e0ca40e18f230bd606fa0d1c03500da010c03f8083027e0a6c070847d03221364136891100c602e403a805509be14d476d853908f611940d182c103860b7c79181bf8ba20e1c1db41a3806600d42dd832d050606fc15d8563026213fc28687430346046a031c47d08f61364003806f007e0dd42ab81c505263c8c08285a1077e018c09b88a2827f137c19982a704de04fa153c3dd0e2612e214dc0e1010601fc021806d09be11fc14f8159207e12e48db853504df0c1c8b440e1810609b4036800702660384137815980fe00d4021806d0bfe17ec0ac833284df00d414f875f00de010c03f800700da04cc25c826f05360a9c2e691b7086a41cc934834a854f01fc021800709be17440a982df1d7210542f590ad20790a6e03f806d04de117c49a811d0a860712137c00701c6039c14d9118826711ec758408380da001c041811508fe04cc23d80e2826701b4041811508fe11f426f85d70ba6001c021815100fe00d40998191054e0ad4082826f093e010c0368007070e0b3a15ac2931c42070c19380b4854f01b423f847d09b201fc01a84df22de43d439a849f052614e41f18387038201d4284803e822b01fc021806d06660454193832f065a092c70181c284df09fc12c8075026e0a9c43f413780ea09fc12c826f00c6205441481371025018e13f82590bb631fc42487cf00c628ea153c82110a621a411b85da83bb01d441087d91146018c46b40b59e4617aa041c007008601fc01a806d0bfe17ec7108159066611ec23e847f069a04140718191054e02d404b81dd078214c415a8297129600a404182b784b2169c5dc42b587ca118a0eec06d008600d403f85ff0bf60564199847f000e38840ee42a780da010c01a807f0bfe17ec0ac833308f6001c710847f020a038c295852d012a0a5c097806a852f2b542b28ad28503070c129c4f10a5642d20c8c3310462016a0acc4df07e21364125832f0662154c0ac8225046226442a1853700de071420383d9006634cc28c816308c217ac08e8191144e235c153424b89b238840038235053e04148b28460846b150c0e141ed8c1a183c47141d58b0a440a0c2c811059a20ba0bac0a908d504fe29a84090a71045603f803509be174c2f5854b0a66101c28c40ff85d6064a04dc40b0812140203fc09b052601fa065c8510a4e20ba051c3b300e501fe036809b20aa028c14b8035000e137c03f832b065e432c13d80ff08ae11641998115054a0aec06585eb032617440708489093610dc1e7813f1e3a01d41a786128197137c0654115813601b482a807f065609ec8658457066603fc1978297006a137c2e985eb01971564067850080ff026c01a806d000e137c06582c1060a174c2f5807f022a05d41b18407081214620bac4d91dfa09dc22d4115866624d423f912480ff032c26f809b05820c142e985eb0bae0c3417780a300da0a5c01a80430b761d2408a817302ee04c424d81750a3201cc2088935038202841f583630a2606141408399107622c4400899503aa01fc56841d5849623aa0c2c82f045a075208ac297000e0544099811502eb14347864133856a24d208ac0750e9210fc1e7834f02660ccc0e08033007e142403b80950782045413f845309a2252c90985a70a2207fc1fb411588ca001c07484d10b4e1c3439381150cba3c4c0ba87eb046a453a0bac4cb030904ce26f8075019e05d2065c09b00da0a5c021800709be0c9c13c827b01fe115c199813305be0bac2eb8151093e04fc065413381360c9c13d806d04f2115c19980ff052e137c2e885d3056e127c099813f881e016a099c09b04f601b413c8457066603fc14b84df01970e24205805a814701b426f92a105224ab449382570b3a0b942e9409b806a01b4003809b0266) (ReplayFast.packedGroup 6 0x2cea156c2af006a096c41983df11020db42518365055a3254641844503fa07fc6048af1087a326a157c36d0946137c1c5838d0a2600d426a85c70b820abc64182d30a0a24e491482bf07c62bc40fe884520322042282c03511ce406441642d3806a07640ed82d321521412251c5131912124c6ad42bf87be00d400386010c0e43cc193832906220c5c240848504ae44941a682bf05110f7e1b684df20fa144c01a825b0a620ab41f083df0422128a298c4df06da0e3483e8911087e0f04289803504b6491c29888830a7b0abc57145318926368c6668d5b1a2a007c027915e855b144c01a825b19220ab46d884931105128e300817d041e211c41f85c710650db6289803504b6128c1b68531248d0db601a84a304b6324c29e836d110514f62898c93055e3562293c87d117a16fc45d42bf89aa144c79b82af0a4e0afa26ac03509aa32ea298cfab15c5149e1288c9c8a430a34425451589be14e415d4513806a15cc6e9450f9caa4242282c5050a1e3344647450f85560aa465645059abe377c1578c9889f700bc0ad8d031b9513de5de801b197d11ce239890289e7076462741d180a60742273c4590219136e1eb83328403136c10282011a11136e58981ff164d135e28f8b15040a43ba269c4110125133e69d8b64899707a487f81ea898b1b8437c42ad855a355c8f38c8a855b131415682af1b75131664882ab194d1306044803e896705e47bf42ad855a0aa46be44a9874e0cca1c1c6ef0daa0e0c20c8e5082e7434c0b9449f888a388a1aac01106a9126e6308e2916c634e46e580b11b0d1256302820b0a7102c615580b0891f15a450a447984a22e02239c04b009e2bda056cd55166a07f4687407f815a28b403f8afe88bf091c88e42a783b2117c153446b8722142a22fc0170d4111260ec90dc887b41dc1f18f51094110c6694848f1a4110560ed8e8687f308c401f43f7809a18aa1f9c269055206ea11cc23903710fae13482ab03750f6610280d31d560dd21e8c0351d490eee23492e087730a7c01e812c876f0cdc22e43b3807a1eac0054387a0120ebc1e08386875f13cc4c743ad809607f48f9439ba1aa0e6624e8156870f0e3c7e943758092009c7ee4371a45634521b6c36d1ba612546de436d8922124c6e3435da2962cea1a0c01b06810d3e00d8e5523090d0e2b88dfc868300b48f943258182328a190c5691be900860ed8020863b46cc6d1430383b6369a16ac02304d20b52180c56b1be10bb62bb919085cb0a94244897a85c337a427841e585c2079458742e19a0a07f41008d2285af116405f811d09a50b560088ef285a72a0452d8a7f055a2a3a01dc045214d0096012803a843f087c0d342bb87de144a010c04b0e6d004e0099182801b003401042b780521fb215ac04b1a390076011801c82b3107c0ac40f985ae03e209dc05102750a9e02388fc853701547df4297883e3e4a143c0c125ad0a06061898a84a70bf467241cd80a60732125c053070908d616f92de83db0c7419041078186041a0eec0531cf1075e154823e83ab0b840f541bf83fa0f2486b8ead1fa500ee1b6803b1e7d06960ed868d1ce1068e00f81db1ca21b547428e70832715dc6aa41738b4a168477e8442826f091c584412f881e0d341db412586260c340824115807e34cc0b2852f09e1044e03483be81ff0a1c147887280f722843fd807b0f1102b651481d903b628ca04ec08303fa351469a8d2d03b60f2440f4083934a0b52036c1f1034e01b40d2807f1036071c1ca839b169101fe0ec81df165901b65b78b5f1f7e112a031c36b06d24a22021c1f102fe137c1c4840b08120d2c0398809104e1e4c454807900c206946c24035806a01b426f807f00c6031c12c8083008602742fd80ad06660cc41188233026e01bc29b840707aa058c28c834b03ae44844098853109e29945604043810601fc0218225022a02b6041807f008601b42ff85fb04960cca04ec1250107018c063825900da11ec23f8043015a00cc03f80830bf617fc710834d013a0a2205ac8130f46033441040ad800e010c036847f00fe020c2fd85ff1c42041423e825303890276003804300da11fc03f80830bf617fc710810500c6031c23d847d09b200d44be803f0462031c12c83cf09be42d4231852b07ca13c405c81c300d20cb428c85eb1746140c22080cd1145020e03180c704b201b423d847f079e0d3423e846500fe147c01a8043000e137c2dd80ff02ee2484041809d020a0b3c144846307ca02b419482831dbe064c29a85eb087a3b6c791803313320b3405a811306020c0c3f541138c160f443b587710cc23da410b87eb106216a43d340b58f8a033446440ad800e01b4021847b00c6031c12c847f079e03fc0b9809d059e05dc23e807f0aae34cc01f80ad09e20b04487852f06310276041807f00da137c1498e2122660cac15a85d28107018c063825900da11ec23f83cf01fe11f403f84df22de43d4865829309b6070c05a85d280c701fc0368063010603fc089812f08fa02748b790f50bd6432c14981919e46070a097c083024b01fc02181148227018c04180ff00fe010c0898115827e045207fc32701fd044e036847f010601fc26f809d0bd63c8c0e281131f8a34cc01f91e30a69044e036807f013a17ac79181c509fe11fc23d846505a6020c0318043000e08cc28681c30532)) (q (ReplayFast.packedGroup 6 0x542153c7270e7e0a0e2c6882884db0654046826d066611f423f84f11a6509b61ed8efc832b065423e891b08b90656046855681d702340ca833308fa03ac2ab411b93aa046c4f541f382d60b02075c195066611fc23e808d011207c401a8d33098213c40f980eb0632088e295860081d70c9c199847f200609b4199847b08fe096c00380e502ee03aa0f9c195066611fc0468d33037a130412d8007058207cc16e80eb81d6054a0f9c195066611fc260825b000e055c075c03508c60f8424e408d811207c412d800706520cb415084b1011a03ac0ca833308fe11ec260900302a20a64072817681d7096c01a80070b42181c0fb83e3066611fc2608398811b0a841948035011a168481281f2811b0a8404680eb0f821eb425887af065200d430281950f8a0ccc2c7847b0f720a643d582370b06379a0cac4d907b6118208dc9d5242e274a075c08d09620a841968329011207c401a8007038a0a6427284f109a6409419985a108ca11ec07285e701d606544ea81e10236044461381ff016a088c62041e1a406487c8234195865a00d415085e709620a0c4398861109221dc4348875058a160c2df84af2149046e01a82d30236212442f885d04ce09a42df8c76823708dc066886881d703ac08d8861109621fc0668c7e823703ac75d803513ea0aac6128111176d03ae60d89eb02222ea2044c035023620d404480eb011a1e9c0ca8831038a078419482a1053212c442184f1105e20cc8128237108e168415741e1806a0704195832f04620af43bf8833006e27d44f54195a19639920b2c4b1060a09e2075c11b106a01dc12d81310066059426087a70fd611dc075855d106103ae17d80eb11f616a20b2c033023601dc12d813108fe0bd419988330aba1024203840b1062210441b877f0c22088420281a10f3a193431980c71d46430480e882f01b21f2a044c089087e0f04288411b81120d441b7808d017b0714112809f02c902360f082a681130224046809b07c20dbc044808d01360f8c0b8409b806a1272046c08d04b6001c1cf8156811302f412d8035000e20d40ca809b10620a9c3d3808912360f6c1f28211255e415c23e86010236210c423912f0b1e2ed4611811113e5022660e89ed01d600dc3f580890efd0a9e01a847f24da04b4199891b08c20ca41ee91ec832b02f475d8035032a11fc17a891b10661bfc6884195817a00d4260900302fe164c488811b1a2215d4698411b88f600d41f08195093a0ab441f84311a3d02f601a80bd02360f8448d83db07ca0844957854b20ae11f423f92d9093a09fc2609003073e20c43f5819510861e9c42380eb0b1e0ab4628411b817a00cc153807704b604c401a836f106620d417a87a7098200fc80184770b261fac1188f0f08fa11ec40888431076299c14784b11a66139479192d9108e41ac33e86310cc21b842d6811b085a0dca258c03525a10bd603b825b026200d423f83330b261024203840b0316053c0a088410efe0af441f87cb05ea0a7c48a82c30b150dbe0458553007d02f6153809b017a13641ee83db081611840b88035106620d4418877f25b6153493680370f4d02f604d8035066611fc05e836f07c2152c24e839f106a1e9c41889d5006e1dfc11892d103810e7e01a808d130d0dbe23180bd866611ec23f847d1222026c1538035042216849148833106a20c496d84b10a5613c41b7409b806a09fc0f0859b013602f4182877505790a9e15282a704fe432c2cd8559013602f62ae90cb04fe166c01a901b066611ec05e854704b6023c0c58ca0817b01dc12d8131006a001c0458089017a20d442387eb1076055c0a8805500d241ac24e8837055a19ec1bc83fb095a1bc41cf455da19609fc2cd85590b0e00d480d807704b604c4260803f0e6a0a4c0e1840b126a210c3d388470fd61394905828f20d61d442d5455988fe0a5419984091e190a9e152854b054e154e23f845c854f0a942a585510aa60ccc26d83dd0812101c205803f0ab2099c6ab8cc91b5e0a9c0af80731525156601f81711061154e152854b0aa211f423d84b11062022c0b28650896312c404580890f4e03ac3f54551806a30dc61482ab18b512c6003803f038a12c40b2882f01ca0a322a6ca0104ce275a2a5c25b006a001c1f0891b07b6084424e847f04fe055c0468089098220d43d388310efe00dc4ea45478b3e168422b87348a8700d426f853309e216bc30240cb8196217a29ec03508ae341a269c40909a5096e12d80351a1914c601a860721f642aa297c57518ed144e2ba85f48a0b001c7a5827e89af001c150848110fe44944a942b38b460a844bc40ed81da0acc3dd44d580623a3c7404145828a21e401b8784899f135c26744a3a5663b7c12a420184022d7a092c00709be083c0928bc28943406c0824493806a31c41558c2e887b432c85d43df8b4a341a1b6d16d10cd02d605a81f103921c9c169c87f019a212a15fc4df07124b3c1ea817c855f163c68d416589e214bc0b88165007d0ab641b883b067a20d212dc0350942144c01a825b055a220c29e803504b60ab444184d506da137c1c5838d0a26322464182d3104a406446c85bf11b624e491482bf107e0f8c0fe8af0855b00d412d851306da137c1c682af055a48a42e1888a855b0abc1b684a309be0e34289803504b620cc15684931a2a07fc0fe8dcd07c6) (q (ReplayFast.packedGroup 6 0x4c40d0811b10ee2324445848301ba3e7c06d82f10666217c06387e5081208dc14282c500be12d4470895f01d5046e06a80bd00ce03342d2808b053e00d408d84b5028a1654236812b02be1f4484c8115206608dc3e6415f81b2036c43f8853046e04520a2c8690f9e036c7cf411b81aa130c30580cd01160a7c12d81310236218c43486c31f3e036c75180c7203a1f3a08dc0d509860ffc0d080bd00ce03342d2808b053e096c003859505fa11b409583330812046c43c888510fe11a41dd80db07fa147c0a888891065046e14f812b022a08dc08d80d901b6214a08dc29f0256031c096803307fe046c06e8ec310423ffc3ec411b8986182c1ff884d0f9a11a41648706822b165401a85c51bd5035605e8067019a1694045829f0ebe096c098878f10d6234c45288810342182c17e80d5117e120c06e8f9f0666215406380db08120a1416287db119a12d4075c2211c0103563c78895080622941a5825b02620a5c256833d01aa208c11581d51d86079c4a282e909fe21543ed872911a1035630581a1006a018410e82c7155629e455685ef04c50336045829f0ebe02f4033836504b600d400384df04fe432c39a816504f2161c2cf81c103860bbc193830f090a404c079803301aa13941998151173e311c29a85e707e2101c06d894507de1d140b9837914ea040408a829701d6033444a41158f1a018441040eb88ce12b40668835113e2264291892e819b0e7419e86f2817b022c0338035053e02f44868485019a09e413e40cd806a0cac18881c30b46088c27840bd817a022c14f80352452096c00384df09b21024203812d025603341958317173e054462389450a3217a40b9857309350336203834b01160a7c26c812b017a00d4914806704b6001c13c827d0c0e07dc1ea819702be036c0a840bd81160a7c3af80352452019c12d84df02ca0c2c96c891504fa409415e848520260b7416f83330d36145c20381f702c605cc080408b80ce090c05e840b0462070c04580eb06160332075c08b02ca019c2d282a5048602f411881c308160d9426f833301d649ac1f683e9219e09bc07681150a6a15241d5870f18d631446198c1915d2012c20a40eb8116059403385a5054a090c05e8231038607041b29003098203b408a870f18b230cc6118c1914ae00c402281d9002e3ec2045c243017a08c40e181c10816019c12d8035000e137c199811b21be09fc04582c101d613040ab81511fa2247c175811504da146c1704115a1be09fc076800709020d348928259055d03ae1188197219e082c075408b864e046c05e840b0666090c11881c30382019c1b2825b04fe022c08a84f1090e0c640c583e912e60eac12d8257050e10ea045c27f064e046c05e840b0666090c0338365000e03cc240834d224a095c0a2808b21fa03b4157c28912a6488c45f88690b2a23220a2c25b09be0c6429a818b07d9046e05e840b0666090c11881c30382019c1b2825b006a001c914925502ae05447e8834b019a0c9c18882b301da088c30084f104da12040d4912504ae254c4a58289117e21a42289222819b00d413c827d019a181205ec24300ce096c01a8007007e071405e81c10aae0cac19790cb057a046c2d280cd0c0e07dc1ea81970731046e121803f03820cac01a832f057a432c1198215038a139449480bd00ce181408d92a1006d046e01f8007055e046c05d8145007e046c2638237058a0bcc44b81c91d76356c6b28b7d184d0bce44f88951132148c4c142af898e20c443187ad10c221dc3c1887108060a2c17982c50a463a8201bc03f109221343d58781006e046a136c25b006a001c26083e30731090e03382a1052600d48c7421985421024205873a83e71c3c2978c44819b16942d7890c811b169486980ec811300d42f34067811225c412d8035000e0234033847f053e0ccc20480cd03e6057c27881c306560cbc0cb82bd0731057e14f812d0066101c204812b04b6057c0cc816902ce1fd414f875f006a137c28c85e9202213940de82c105de05cc0808195189a2a8c4f3882710261df4122824319e107ce19983d308b90656432884f20f222a43c48285059a33c20b9c4df0a3211047a34101806a04020afc40708120fc4063829f0ebe00d40038f0101ce0a7476187450a0e058c2208101958a2a6c5198a8914f602c452a40cd88fe0ccc12d8035000e0404951845d07a61272033c08912e2096c01a800700ce0ccc2048407081600fc0e2815f09e201cc15081c106560cbc0cb82bd02a205dc21a800709e20a8489240b5816a1c9c41d80cd105d019e01a80671a0d03ae12d800702a20c640f940bb906a1e9c01b877e80cf11ec23e84d9011a02244b8843f0782096c01a800709be114c2d083ed02e648a429584f1038a34cc01f832d09620a64284815101ca019c03485e712960a2428c828d1746135422085030ff60864451408d811225c421f83c104b61384003825d087a40e413f90cb0b360594149815702a2161c0e081c30066139427884090666084449a846508fe19e401f8509035244bc952894b09aa0a3442683b310b6213c1fd828f0dc5022612d8007011207c4046827f2196166c0b285590526070413c84c120060c9c2c9815108f602ea046c19501d6023404481f104b600d4003826d09a603cc19985a108fe11ec29590250982400c96d83270176) (ReplayFast.packedGroup 6 0x3afc2cc828106ca0fa41f784090be1003601084850032096c01a800709be003407e83330812101c205804300e2054405387450a320b7c08a40a78032003407e825b000e010c0a9815100421214199840708163dec11a81630666101c205807108120362021c021090a0ccc20584070812096c26f80a7008605ac0b482e705d60b8c0b9851903e9010e01084850666102c20380e7008607540394043806a039c2f480210542001c12d8019001a03f40538157090a0ccc203840912e2137c0bb81eb02e6047406d809f1322089429a8a75032a05fc24e804302b21c340c085231a89039e010848501ce0cca053c021090a00341998409003203f4150825b006a137c16e8149057a24dc4c3830b0a6a05fc1f790b11ed90036010848506660064006811d006a1024203840b014e039c2f481d500e613b40bb817305ba07d60fa8ba300c31e044098061109d07d601a8a6d1536393c52382471095071e17585e6814f102c203840909be01c40e38745014e14620e3c407081601c4204803503d6058c2f180d983d600d40b98e6f1de900361b28021090a00d480b81c7001a0a7406c83330812101c20587450ace07ac0b181731cf9071e0109017090a036c199841f078200d42048407081618fc03880e703d6058c0e381ed8bc605ca0e3c9b514da29ec5538aaf0022008c8a0410d82f2061c4a18a3281cf101c204803509be3e5a006c021202e096c00380e702d23fac1a68485003200d46bb85e7001a043413b8599057a055c1998fd1093a10243a28cdb07ae1db41ea8a7502e606540ac84cf030215a46a3418183fe07f46c241599d762cb41028d92801b008480884e5202e096c00380e702d200d42f38d771fd60d3424280190782137c0bc818701f605040a183330b4a24e4204840708161d1491481d502e605640ca800d030215cc6c3400d9632003453d4195869a00d441982ad1ad506060fd81fd038e06520acc34d142627e44f789bd03fa0ab2066c159019a214a0afc93f15a607f45d9413f8526155a070c853109620bc40981c917e5008600c80210a7a038401084d90032096c1b2813f05020fb429581458b3e019a09fc02103ea0062070c4f10042136400c825b006a001c26f81c502464a7c01f8d3323c60a4c0828109030e115c1f690d50a69008619984090816140414f801904b604fc199840909e20f040c3840b0a02101c07e80fb0b46062401a827d0e1e44fc07081c309be08ac11281630a3214d45618abd158e2a3451c802114e504fe09f8219066504fe12d8007027e0544199840909e2038600c8557038634cc197913f01c104fe01a8333081213c40e1811b86560cbc15e41159e1e0cac15e40eb800e449206ac03505b20af2066c1592206160446240bd9782358c1238cc2811700d46f38e410556367203cc0ed22a5019e01a8d0680bf1e842234057919617b42d2886b006a015c44085c71bd6354c1338c7680af232c25e85ed0b4a21ac17e825b026200d40a080ed130e20146198c23030220f40ff85f88033096c0988067011602f414f875f019a006402b8f1700be0d2c06a88950f1e234c452882307fe182c03080eb029e052440287db236212d479081ed08ca01dc03c813f04c103ae14f875f0f1e2294030860b07fe068426f838b1196299425e84a70dea22fc75a8f9f01b600cc0638fff0fb5035678b85a5053e1d7c1b280d510ee22bc3cc882d00c213ba06acf170b4a0a7c3af836501d6165423685951e2e096c22380d512d6058c0a0813e81d7130c305834b04b604c426f88630f06219440a846907f606840308f210f9e05140a486f50716299206ac4470b2a25ac3d08c59186630644468c6e80af015c02fc40706660334045829f0ebe02f4033803508ca12142419037024e1c3c7e8825908da22543c788d3119e22fc42a88cb080606843058471094a12f47f840578032022c14f875f00ce0d9412d84df1e0201cc0a0814902ce4ae4047838b207604aa00cc0cd01160a7c3af80bd00ce096c01a805700323c0487f807302ce469411581d502563e7c80981c309fe119438785e709ca11b446888cf10aa256438b4057819a022c14f875f017a019c01a8407066611942428483206e049c3878fd1069a11b446588950f1e234c44088bf12de100c3ad4019817a019c06685a501160a7c3af83650696035400c829700ae12b408a80eb0f0e1e0c1fd833d0b2a0bf44ce805e822b111c43b889f08a20cf46d6826718a103ae14b811510c221e417e80ea822b068414b83ff095a182c26186350ede16941b2844705ee03ac431859504a604541558267186503ae261860b20b61b841ff81a1095a169419e80eb0e1e017e02f8dac81d749b4151803309ca0dda02fc60b098618d43b7851280af02f403380cd0b4a0d94223829701160a7c3af803509be1fa4432878910f622bc201859503421d6c23688a70666127426d876d106e0c8c13382be803303541a580bd00ce03342d2808b053e1d7c1b284df00be1fa4432878910f6228c45784030b2a0bf40d0848301ba3e7c06d8333109e1f542048237050a0b144548dad154236e468d8c451aca088400c836900ae01747d28ea080bf0354045829f0ebe02f412d813100be1e1c3cc87850f1a11a41fd860b098603747cf80db0f02031c3bb82c5033a12d418f405f819a022c14f80bd04b6))))) (q (q (q (ReplayFast.packedGroup 6 0xd341e78ba71d262f045e98beb1716014c7e7405f88ca003401a90d501d60d84387812900be03fc46788d111a61f6c42a88cb0b0216f203cc02104b6050400c8037001a0ccc23280790b0e16842d18e830422434c21f80cd069a024c4a480b512962f8c5e089a717ba390c1534079806a435407580578e1e015c02fc00d06c204a43918114804300dc12d8035000e017c0a98157130e12c416e92a5057a0c2c18285a1020a008407580788043003426f8539012a03640be802101b609a41168083134a277a02fc0370032003412d803509be017c49a834d0666096406680e7021a0f3c0a4811308ae12741c4908b016a0c3471040b584b2038405a80bc822700dc00c805f126a096406680e7021a0f3c006803509be432c39a813f093a025401f838900d202e2086d1bf17a5039e02f8935003200dc12c80cd006a039c602857517a5039e00c803700be24d419980e7069a0964066800d04b600d426f83cf029212741448389017a422c05a822521f60c54296820b0a2e044c04840e581ca096413482ab017a2122072c0e51d75039e003800d059d03961558d18816f0b4c3d740898b42096401a808903c221cc43a886110ee21242c085bf1809022601a8ebb17662ea45db82ab1c8d017e01b825b006a041c044805f01da168c0f985a304b600d4003904b02a209f4193817680bf096c003805e8113096c08380070112059413f90cb02a2167c0b58311252d022601b825b020e00341b0800701da168c04481510962412c3878c59171a311460c824707423982044c5a301da00dc12d8107001a0d8401a814902d6022413e832904aa02dc2a88520816f00341b68e6116f21c549788c7e814f00341b087fc8113168c076825b020e00341b08019006a1c3c62c8c3318ee3114155852710f20d4c440405f82ca09fc0a8859f02ee0c443ba405b801a02dc7db8094806f096c044805b0286029c0b38169001a001c01b82310df602e404a805f126a066a02fc25b006a041c39a80ed0b46039c530870e806f096c044805b0286029c0b38169018e00340038091007e04fc76e8557038a041408b8331053213940f380e5126a03b42d18adf15b22b740a38249006d016e053825b011205a401a800702ae016c86a83170666017c0cb845702124a9c16083f9027d017e01a805b000e096c0538157062e181c19990d5001a02240b482090582017c741818280bf096c0448169001a00d402d8007014e055c18b860704124a5a02dc00704b6029c0ab805b021a017c2d08293026d0436003825b014e055c7b0810d20720512086c333000e042423d819a80bf001c12d80a702ae016c044816702d2003413f819701d60d843878057021a063c07382150662017c95287ad10e6218443b886f1092067c3aa410d84fe079c073862d00be21842b5808a81d7003485a40e7806a31dc6198c451832295c15581d9102d016e12d808902ce0ca4195818b0172016a053c25b0112059c0b4800d006a001c26f814102920af44c3832b06160c1404a853903ce168408280b9022e097c03580db168a2c7c1338ae881130ccc00380e304b63b64063813320ae10cc04492ad12ee0a64956803504ae4464193827d0e1e05fc8a980a7245a3742053c00d04ce15dc1b68e1081134a8420f8241001a096c01a800709be161c2cf8e830622249c148860702a2055413c82571d821274074818725660e2429b838f0112158c27280a712163c246b740a78e4e1afc141408986ae070a00cc035014e039c12d80070032071c0aa4019806a127400c80a7021a0ccc01a860701d6096c044832f065a06040c3827904fa06442f1418181120cbc01a800d09be0e24053810d0c0e082c9408536821b006401a810d0b42341a02bc05711a505fe0068361006a3aec2238d1b1aa60aac440415998b234bc1338db8822b00341b0884906da2f946dc824719d5043608680a70032045409bc27b04f2040c2cf4115806a0cb42f3410d814e03ae073825b006a001c0e3815081cf00d466c40db81b2125c135831a80d7003409a8815146a07645974021801a0254424813500d6008206cc8471086163c41840a7806a0c9c2f3404384b600d4003830b0735008609b8ad080330a74150800d04b600d400384df0bce178c193832f05d60b7c174815506661214240875d069a0f3c24e83891f961434268861b0a8616bc301820d1fae03844cf8bfe801b096c01a800709be006401082a1001a010c053833308fa0d9414081070212179c2f183ed25663afc2cc90ad25d214d2053c0a7008600d426f8409080e14642f140a7808600d47c84043801a0084150801904b6001c05380430e8a0362021c00d00420a8400c825b000e137c0f588e500860ccc23e83650502041c08483ed218a3afc2cc85af234614d2021c043080e4422053c0db0e8a029a06dc00d00420a8400c825b000e0366199847d020e037c08440a78086003401082a100320f0412d8035000e1024203840b00e600fc0b181731c9e2a2453d810d0382041c082832b0b363882021c0a7001a010c010847d0666102c01f87dc814f010c010847d12e210d4053800d00420a8407540a7801a010c010847d0666102c01f8407054205dc49480728087003401082a10032096c00384df020e04240a18ebf008641f44bc833280870084150800d0032096c08380070212) (ReplayFast.packedGroup 6 0x64006825b006a001c26f853700863d9c2078389093a016a021c00d09be010a034c3c706d6224201bc4bf16ad008612d8035030e03ec0c480fd004200dc119807921aa021c01a800d041e01a203cc00d006a137c2d2860700873b7429b40379f4e008600680fd04b6062407d8187006a047409080210b4a010c1058089058200dc38780f300d33f5c2b64037801a0d8400c80371fae14ec208840d25c643fc1a5855500d2269402b87611a5d01a60f5800d09be0e241b08b5900da1d8202bc1eb134a14a45338810806f00d401b40438b4a003401a84df046614cc1078fd7037a0a8c38780379802352c71f8b731bc6366467f801b19090086006803509be09f430380f322d214da00cc021011602dc01b800d00f20d8402b802104b600d400384df0172404c2d180c9014e434c199860509060064193830b008609641a6863702a20e241468177211601a41b6894b022e09a424b40a780f200dc01080b920261c3c199801980f200dc01080b92026168c00c848304b2033405381151a9e099c6f340c980f200dc01080b92026168c02b8019006a3b7c2518f9f019a29841a6870f04de05fc08a85411bcd02e60458021024e0cca01bc079004202e4064827f006e167a064c021016e022a05ec035249902e6010829501160c4413c80b782460cca05ac07f00da2042045c02109320cca044c00d04b600d426f81890929021e006803509be14dc29990d51f7501e6933802080eb3f5c92640578042499c02b405b930e055a02bc021006e015c010800d04b6001c03a85a30b3e0a541888279030e3d447b381510c460ccc0b5812300b501d6006825b00f201d40c5809480eb01e4186831500e901e6010807900ea0a5475f850480eb1c3c03a4079806a181203ac01904b63d4c03a80570042021c44088cf00f2037445f857f011501e603c88ce810f096c7a9802108da0cca03ac00d06c222ec468889d10ea021c471405780ea015c02f408786a616440ac407589620084006875f0125017e033800d060e0b2c113405780ae019c25880210032003412d803509be017c0b285a300ea14e4387830724ca0af416e82db0112053c043838d066601bc24192c1019a058c5644089801a12c4010875f012101d6006803521aa412c4c3809480bf12c4006802104b61d7c7b34057804200de242833280430064006825b000e137c01082a100ae017c07980670382070c1b1803720063c3c199851708fa12041a685af0502446489283bf226605cc5d186371c7500de0108443006e003401080f309be017c137853700ae096c1858309060a3f5c08380ed18d900de02f806700420a840e0803f0172003407984df04de006412d8035000e0af406a891505ba05b428b80750112053c1c68037025d022600684df0a6e096c01a8007020e054c0b290b701da16947eb8c6f18e230bc6108c4107d62b9a033c0350235017e02b802100be019c199800704b6055c0aa82a1001a00d426f8481007e34cc1a689490b5e03cc89290d50a660bfc05a80bc80cf001c02f84df001a0e3402b8021054203cc0e081c512520d8c11282310a6e024c15d833309020d342d79125016a022202fc0210542110c02f833300ce037c4bb406780be008403382ff0042015c02f825b02860ccc03380070902038c150800d006a02dc69985af01e6096486a83cf017b3f5c5ff40b78032008402f825b02860ccc00684df006a120424e8389069a0a8407981c1125208c428b921c80cf003426f806701e614da033c2a1001a43f404382090ead017e010844304b6041c150805f04f203b402b80670665017e0108443001a00d402f8095061a0c541ef405f84b60084221810700ae017c188833301da019e240834d006a135c63a8c310556310a02fc00d09be017c107853301e6008202fc32b064e001c12d815100ae00841508019001a137c29c805f022e06a405c816700d2095428d822d0abe3f5c491405f80ae2d0c00684df0a72122c006897f0041015e010805709020cca02bc0210542001c892805704b2006442e82590af1015e01082a1000e449402b80350ae62a7a02bc0210032031c12c80371de20084063803704b210b4212847900420ccc006847d06c60d347308dec806f120421b40218042015c1878ca1006e096402b825b0042061c85e800d00ae00840818035061e019c2cf860709be14dc00680570042040c1b08037003204a403382750b0e096c1998465030e03a41878131027e4a6411992e3006600fc27280b900aa05ac02f828d0516480408c80c90cde483202fc00d1cc2214442d884d051e0fd43714057804200dc00c800d04b600d400384df00ae03a40c38109066610fc23d845708aa0d3486a8259024a033429c805f028605041c68515011202dc04580d901ca35445998e3c811300d45e08bb3180a2b4c1f58c0280bf096406683cf1d262f8c5e08bd317ba300c0c6815e80af008401b801904b6015c0a1833300be022474180cd079e0432044c05f0042015c12d8143205200dc00c803521aa02f449a83cf011102f600683610e1e04a4053811501de220446788d100f321542c0808a80bf00dc12c4057806e096401080790626006401b8035066643f404380bd21aa03ac02b805e817b003401a85a10c0e14b401f8543038901e600c84df001a0e34010803700f20ccc02f8e83019a)) (q (ReplayFast.packedGroup 6 0x184177832703ce204402e87cb033220bc0c280671fae00f474a81170892097a033c0270efe068410d8037006600641f8800d25123a8408b8285029620c2030c00d0032103426f8537081e009c3bf8841006e00cc0108035032e181c08b8fd72511017e01b802700420064006803509be010c003840f007e0a7c0e1832b00ce089441980930a6e065c30381171fae2d045ba82ab165d001e02f8055006e009c00c800d09be001c41b907f00c202cc054805680d3402c107406180aa41e40f5800d04b600d40b185e9115a01840488141028621ec45385c1139d018683c8027106e008400690fd00f601fa02fc055003200341c7805f00f2104a02fc38f001a006420984df071e1464003800d071200dc0138019016602a41a58c4d1022015e107900b0415001e02a80370042006412d8035000e13fc0f581730bca17a416f832702c605440548196806f006402b8061006d015e01b8021001a00d426f85370a66298439a822503820a84036802100323bf42d14037806e071403584e502e2017c01388410042003412d8131006a01a43bf8093032e181c3f581171fae3c544234037838a01ac03680270032003426f853b082210342aa855b00b60e2441c809301760aec01b9049099601cc408805700fd016e00c8411001a096c10782290316024201ec021001a1d1c7eb4027803200340f88027012602a40e28027003207c4006809303ee14c42698086804f07c401e802700b601ac010800d00be045c034819680bf00642088231013e13c202dc05b00bd01b6006836280b700f4013800d03e2006491e803500b63f5c30383290656070202dc9a5004e00340f88019007a48f426f840d07120d2c02d406b8042006426c829f0259009e00681f1003200f491e84df00d610442068555007e0e241a581d5021e01cc01389a500d901ae006803d06c600640f8923d0042136401a84df09e201ac20783b9010e02bc30084011d2a01e404680cf06362694041406b807a0064278800d06c607c491e802109b200d401f810f004e3f5c4d284bf0c0e10041938701043e3982013c00d03e2006401e923d02fa008401a805f022e05e4935806b0926009c75d82ab1a9901ae006887d00fa1e12013c05f004e00340f88019007a48f4313817c80bf00340f88019007a48f405e817c807b07c400684df038a010c29b803c80870064208803f053e4b8a01ec17d038a07c4010801909b2003412d8035007a103c01f829f038604ac19590cb0456065c303869b022e3f5c0d3831b1636099c035403d838a003412d8035000e137c1c48043007a34cc2588398808700340e28019082607c4006802121a63f5c00c8197064e137c1c48035015e0d8c1a58079019e1794036817300bd00f601e81c4806f008401a89bf13e227ec51280b113b9008600c80210086104401f803700c3153c0e2403780c2003412d8019008610447b384df081a0e241b1820f057600dc010803f046607041498299096204d40658237199e21f2030c00d04b6006402184111ece137c206838906c6083c15d8037004200fc1a5803500ea01cc11981c503820a4c14c8555065a12c422585e514ea01846c2864b0132279203ac01900861044010803f045e12ac12d8019008610440068f67041e0d8c20684df071201d408b8189045e07a416085550ccd017e04e8d928087006402f8021008600dc043800d06c61364003823103860a8414981090b42116a043c00d09be0064207838909e208c415081c1015202bc1078fd700f2033c225808316de2c2414d8b5e810700d4107844b03da33dc6a284f31b2501e600c840f09be02aa02fc0210872017a03ac20f017a0aea02fc00d0086096c7b3820f006e3f5c010805f0ca2083c01a803f09e226fc4f88a0b13f6289415081fd05560704033883280d30ca41958756806f00d43038317006d017e021800d04b63d9c1078fd700be02f45a0405f801a010c12d8f67041e3f5c01981c50042006401a805f00d20d8c84d82a103820cbc033807501460ea42f2809d1b3635e46c183c90a4d01d602f8083006a137c484820f08960ac404c877c80d30064031c00d0825017e10780ba8087006400684df0a6614dc18a8037008615142094043801a006426f85370042096c2078f67007e3b7201bc02104b600d400384a1020d008600c800d09be0084021812100be103401b85330a6e0c54078403780d20034010801900be103c04884d906c61034074820f022e018c48b83a703d601fc40f87e710222064413925703ca0da401b40638032017c2078021001a0244107811706c6103401a8063057501a600c805f0086008408e825b006a001c1d283b1093a4ac202fc0210086048402f803c80c701d4010825b006a001c96c8398807b003400c803d0825017e00684df07120064208834b25c602442a78555041e075408b80730169010e0108019001a096c01a800709be010c2068389093a01e202dc00d06c6080401b84cd00d20792021c0210032096c003808700860d341d283b10136113c95840438086016c1078021001a0064043840f022e13641b1825b000e017c0ab809b122e12a40f5807f102220643be8827074600dc03181e4810f0084006825b000e137c1c4809b00f3055c02fc0671f4d016e0108019001a096c01a800709be3d447b3805f081e2a0c0ab40438042) (ReplayFast.packedGroup 6 0x127c2bb811f80120f448b34117803615dc078c00907a203c2082c3d11c3503c66e08dbd18720f3408f407d805601f409780f112262d42081c3d11bf103be1e88da880fb00ac03c812d025e03bc03e891305da045c6d1407d81de006c91783010aee48cc03e808509f23832077c02900a218743778103122604141b2843f01de15dc6258459068504160828da2820700a408192252429040e6cf81031b6104be017800922b200dc27d412d825a03f607e8913243104b6004802f1c0e056c01b8e188257008c03541298ad62b4a092ce8b228904861288dc2810b0f2c1ec402b805604848a6402b824200ac0088125143e01e4015801b0242049400f807b000600040988df31ad23e1c5eb83f305521a4c6fe81bb03a2312c12e869f05ae4b343228b4b0109049e34c87a882130f24001834b071e0e0437481bf02123622092c02b0242048e03d80ae824300ac03d811682370f2408d411f840a0dd436d913a8237092c37489930f5104662fd84f923a9045e2bb80bc81ff00d490c40e191ee1ba44c98fda805700ac8a680ff00f200ac92880310792038490740fb81f638aa070c13103fa0774070813908e5045627c807c805700ac8a54113812236a2088c3ad1b0504368fa8d58805701e407f802b0c850426102833e81ff03fc083c03522b104062b58b6081ff452c07f8100820b48447134101809200a430e86ef00f2040419b80f311ee040c0828703236904162b483d11c71040e483834a82030124014861d0dde18ac080810311ee0cd402480290c561a8c1e88e1322fe35e2081c6a31c1245fc6b94101809200a430e86ef229215dc6cf87031b6503fe01e834881fb474c6d040fb8ad6373207bc07924a203ce03c864281e3445c5a940ef84ce03da076c3d11b1103ae0e590d681cf00a41d640e58182047c1408105087e097426a40e383b23e946d440e1809600a40fe864681bf2fcc7c640dd8d463f2206dc45725cd036606a8a1108660d3206ac1272005033e74b8f1e819b074c0d640cb803e464a064c0910c2902f600f91b28177007c6aa40b9888a006c01886d9227a0d0205bc577177102d601880170c2a18ec1b5835506b2004a059c56f154102c62b58e24815f007c6d140ab952e2cec2798d5a80f313f419c807881530f1c36c841b1cf1029e4d581d081470dac8a2801d0dad027e01883c700a6006c0ee841b0db102761c981d90f49026e1da8f6281330e441c1409383a607c40e64061a2e60182048c9931c9a17ec27c80311d02435c12e81f11d4e39dc29c408d80a6076c041408780a6021a045c02311e502260ec83548087007c211861d1f1a106c36f804280b300c41b483c706b601647ec86d6810f18a4878408383fe39fc34f869d13261a1471981b680ff105c7704007800e4ad203ec0071e9d01ee0038eae8017001c0054079800e138a03ac1ff067d0066018801f003215f4779407386d243347e386cd07821c747cd907280db00c400f81ff078e018a035c62b1cae1a6411c4069802e143a033c4890495018e02c907080c34634655405f80a617ec93190ad078207c419f869f0dd20744172838480bb0e440d286d30dda3e8c1a2902b1ce6109c21583f50976196202dc63b21c9015e00383351d79010e1bd835e807b001c19b8ebc806f001c75e4035800e3ada012c36b1eb9003e00781110049009e5838f5f11dd00862fd926280333a041b48f58801b120c01f400789be003400c83f109b2008401b8033008610342078363007e0a7c01a800700ee024c0488057044a0bfc0e1851f0a660d5c272840100d64a2429f87870f161e3c2db8738800f00d400c8043081e103400380270042003426f805b065608940cb88410a6e1dfc01e8117217d016e00c804309b2017448e805b006e103c01f829f081a009c00684df03860b040f384e521360bbc8068517041e0a74420803d105e0614033405d80b600d401b80190086103c01f802109b20a7c095800704b60404132869a806b0064021840d004e00d427f805700b6179402e82250456397a02ec4ff006a015c02d85e5006e0064021840f007e0a7c2068027001a137c16081e900d2397a02dc0370032010c207803f053e0c9c19792b3038613940304057806e0064021840f007e008426c829f0256031c0068363081a001c019825b026200d426f807701260244112831305fe070c160851f0a66139484d82c302d2100403585e30c224a243c3878b0f2e1ddc3c784b7033a057433b908c8087016c006804309be015c29b8533062a00dc0ba8018807b009c420821b0efe003441c800700320fc412d8131006a3f5c01e92d90fd6045c41984c91fc5016e00c804300c5015e021800d09be0e240038037004e008400c834b082602bc0548079019e0404107881114ca20da021c00d09be0e240038037004e008400c84110086153c2aa805b06960754269883700e620445328100800f009c00c805500be015c00384110a9e155402d81eb0425015e01b801900be06f403684e50066008426c83f1001a137c206840f2136015c03b809301220b2c28f8533080201ac94487870f1601743c7406b806e0064272803307e2003444c88b7119a01760a684c502dd015e00c840d006e017c0de800d09be015c01b801900be103c01f909b081a06f42728055004e008426c800d006a137c420877f0a6e))) (q (q (ReplayFast.packedGroup 6 0x14c2bb8031210615bc054809900822f3c5ea805f17a102ae8d7920e807700c401d80cd015635a422f8bd6815700c409880ab008e03d45de40cd9b46356c5e5839303b21a3c6e7403b8aee011c01880cd1aaa0764841862b00761bbc35181f103fe073c6d482a5010a4572066c0470726037c05bc393008e00c48418f8d0dde106448040298052041a059c0351c1d012601a8db0805303fc00080b70aee03740498001021e02042118029005a02cc01a80a1186e061c7b3808f078201241c7900703e21b9c7b18db303a6078c28e84b90912083415c8f6081672a4c52790b1016500a62118053000218ac7c680cd0d1a0e3c014810a821f00d45e340dd8aee034e01a8d56816f02dc06e8577008e01546cf924b01a642c48ae40dd83b20e4c2bb80dd08463c0c7ad40dd872607640238bc7249647fc06e8bd0816f064c0238393016e108c7ad86cf0dd615dc77c8d5681ff01e49288079064201e4021800101fe04948a1810f048e0482087c57708462a54068d003021e034432a88ee824f394c8ed8f8c824b00c40928be708be36f2092c0312286117c090911c8087470c6ac40418846010c02040df8062037a08dc0351ae90336029862b0d1a23ba040c0cd010201ec00f91548233391403a869e819b01ec06641118062028c12389fd1e163c1c0138267072e12b421491d0820300c41e3812521e103ee1b58ff481f30dac0189095036e090431e869881db076484880cf0d0e07c4726900907824512066c0cd010201e4030925100a203b40738da281db01e40308081019a038492840e3877a07ac40e40e180a200c42dd862b0e5e038490780e71b96076c89180e30af611aa073c03100d5038e028861d0dde18ac39786a3072247840ed912320563e14739898d131211ac16883c507860d9c246904481c300c40288615241e48e403a805f01f5034e6aa8a9101c630d2066c0cd006a020470740cd806a02046d840ad80f236f2040c57700f602f403c8061235a013c02590830dde02048f28eeb0da102068f2804f006218ac35190830dde124473c86d1021215bc03f83c1071e36a46d6808109f217ec6d3853903b63c6a049c0351b3d01fe248807e8103402404983ae80ff00c40208e7b067a01fa026c1091ac1012e01a91ea808300c48418e790e0a1b5420e83531eb900ae03c91e4805303347b14001805200ac03080010182010400d81291595010601480790056018400080c10186010459d8acf16b62b94123802d04ce2ca4920862b0d1a1ab411f81b11ead01068a5802980f200ac0308001018200a400f801b00822f5c8e4891317be044427b40418036007c06080c30aee2f145e48b7f12260d2c07091e8805301e4015806100020104040804b005201346bf4029810200a4004862b0d32490c06980ec810300a46de83f70d46356c8bf8c8d1b95010603c802b00c200042bb80e7005e01044898d548083030c6ab8d59184e111483140018082000407c8b66800301ec040801b003e010403c802b00c203e408080010159040607c81010101044677b8126800304445eb80011be5044600b801f2341040600f8d68815b03e4040801f006a37b2040c041015a0202055c03108be014c2bb90830c56001437786d50d1a190405540ad815a0402010ce191c3e008470d41018cae010207cc577008103d6063839301bd02b6020804b83fa012c0148903047a0ad2032c0050c821874398839503be142c7298065049203e2055c1d90726240474480651eb60d142528249048a05842378709085d010603c802b00c2010403d80ac8003059c0fe80010792046c24480ab1da503861c784451cc502b600d8017003e000459a8da115222f140b380351b3e0f246aa80ad023612240aa80ab82a60a94259408589f217ec765897a80830d74042802b00c203840148041246a356c0fe82b7036e074c34c86910d2a1bb43428e4b03a20a944bd84891ce602ac6e7838f1fbe3fbc5e54041805239240db86990d221a5437686851c96356c0e882a51b9e3f7c02080ab1da62f2a020c48900823732070c029075a46b2042c079167200a41d68d5880fb13e42fd91f10231012672e8fd2800f13d40038db0807f13d400391ea805700ac03c804900fa038401f80818aee2d9a01fc1010022006c00f80e10062014400483c90aee0444133817b010a3e6434c86490cb6020407a8097021e00fc1e88a1c822300248eb8111022f0f4492941119fb63bdc34c410181c200c4077c05100d503860188051001203bc00d80e1167612448ad84451cce04b2078c3d11b9903be0778b3b00a200c431086690c561a64346802f02763a040db8e57035a0a1417c82170222438c22289050ad243b41e28e7b083e093c1a6896881df040407883c900a2420c3778009005e12441bf838f069603ba088c2f900a218843348491164207740e4813d0ade1acc946410d8922014431586211cae39e434686990e5619a42b78569035a06dc0dc813b059a080c0fc8525050a13a4275860f08ea1c7a080c029075a356a07ed25f1ba903c60289204809303f40249199001203c408b810481e3006c07883cd07b215dc8e540fd8092007c07e404980920404097925f00520442024cb39009200a43158699021904be0149206825b0f445a04109878e389a070c0e1003e00246d183d10211038600d849101c2) (ReplayFast.packedGroup 6 0x9a019c031021a009e30a856f022636b2009c0050056012c018800100b20034030801300a615bc36e8e4d132643ac740843f04ba3d4c62080911889004e025802b001a018400f8005002a00046138a7f002627dc0138042801b007c0064015802a01546aa4015802a46b2002c02b009600c40038d5d187a3694029801f00fe018400a8a990066001450340338002061c0038da5003e028404781f111f1005600f80b68027061c00f803101423d9c04783c103e2018a006c05100fd002e3768040800f001c0058001002600dc00b801b002200ec00a803300b6018406180c10019016e2b58119022a38aa026c009022d00ee01b801b003e001c00580151ad200ec1928bd68077007c00d91d70012379408140378026001c07b81070067001c8cb80158aee001a009c00b000e15dc00989131c1d004e2bb8e0f0ad6340c6fd4007806e03dc0058001002a00b400380330026373c6ad8f1900a60944843911d03b62a5c8078dca802700b407480510262356c0628013069a035c8018069152d00ce0038001001603dc01b8015005a02bc0268061018200ec6e78d5b1e32368c54b85dd00a609440938033140901360708da2801b290c4e680a1069a00348684007806e001c4898db0800f00dc6d1800b006e36c400384fa802b46f4012801b01be46f400d91bb1b62244c6d18dcf04a20054216808b152e034450240419dd63ed201bc0f7001600240208031006e46b4029805b00c203048bb801b120a0f1c026405b80a61114018805780121244733804d8ad2013201bc04101ee002c8d380310012124401b915b003615a40ee83c7009b0f446f04037806200241e880368083002c01ec03d122647aa01ec02f236500de01291ab24b2006c30e86ef009900a60178d54804b014492e4021809e039a00ec1ff078e1442009ca05066a03c40ff80cf03b6015c6e5400b80f6002c009801f232215dc005c0130022007c8b080130196005c00f80bb1b4601e400080811b4200d46cf800b1552059c06a80a1021e01bc1c7891d03a61e942b78da91b5a01741db8ea7205a432c2d8890f00f9004e000808100f200a400e8021007a008c00985771be635a402980351bda3f3c625803f006e2a92009c023010201e4009857700d6008c01a8d7506d601045438025071e3c2c1a282410d9a016c14340138aee35fc01a8e0706d600dc55a802501f20e3c00981cb1e0900f62bb8a1e804300a40108da300f2123c6d080931aaa014c1aa803d060500fe0c38c47007e0a940f880a7036d015644690911b5215bc34380911b5900f602983552106455c0e986ef03e207fc1c38da8804300740148081000201e40108049140a356c6de803d01f6372a01ec1011b9a03b402f8a971ba207bc07c8c3b03e200fa010c0810042008c015803d000a009a012c02302ce3fbc03881d3012e447c78f400580a60dac0028ee1082e1b2c01240278002009c53f8041808e02d2013c0f903e200fc6138445127a03d4013403f830e3d4404783c1014a0394199403d81a6014c01f835503b600d46d94037808a0222010c05500423a440298031210615bc0548099141e282c02f8a08804327dc500803d0842283200ec02900f2007403280211be62f5c6b48a11048e0102010c079006e287c0108075048e028c785837d011501d6018806b177900865f38d7f1346268412380a305aa42541e0811103fe008201bc079143e01d404e8247230a022c34680530da635d419b80371b0e2fcc7d1409d80f201d45de8053025501d60118be71afe381c8c283370d0e264c878810480cb00740148079140a36f46ad8053179600ce01180dc803b15dc014801d006627fc0118bc51aaa014c315868d1fbe36aa020c053011500ce03c8320803b00a4019801d0aee010406680439772108c05180250ade0f1c3668d6501223582020c0311d22014c02089c8803b15dc03c804300622f24211805506d60074799869101d6001202ac079143500ce014803300aa15dc029800100ca0cdc8bb8423007a008c7a6862b0d3243c492580371bb500f601e81a3141101960298a01051a022a02ac5770066355c19b8bb9084600dc6af83911e863c22019c02900f2010c2bb800100f236bc5018337004600dc6df81db1e3e1a1c4c9924b21e23702014c001010200cc014803501ee01546b78053013a02ac6f6803100ca2a9406c80a1021e1a6c1c781d30f4a37e402e823b189501960408029006a01540558ded013a03dc6b780c7026200c402985bb0ae218540328dfd00ea37dc02f8df8815715dc04ec055063901760c384b880ab03dc0558055020e0172035c05300d5017602e80b300a901762bb8055815603dc0008081005204c42dd810b131a262402a8a9701aa043c48e8dcb00ba373a02ac001010200d46d8800b00f201540ec809d0726038c6e6805f1ba202fc61d846304fe1134138886c817f002c26e8035030e03fc05f410b81ee02ac0858028821f059c8f7410b80a60204000804b006202dc84180990ade15a40548ddd0216059c06a80a1123a01c2085caa100be2a7207fcf230a92116c9499073256e41fa07ac41f1fd900a607f8029006203d46b780530216368c5eb85710c56185403a8dfd0d1a37e47a2805f1bed042e8da80f581fe00a405580f5020f014c07340f5819a2f2c02980df806203763178e56819b)) (q (ReplayFast.packedGroup 5 0x96000800500120034007801d00c215c48c280231856061c34389931c9a27f40db825d03e2363427392c31ae9008e8c2868b0d561a343768571048e014c1a7802303e206cc0ff823f054a00947a88f610782019a012cc67010a318a011c6891c961a1c4c981b5047a074200ed1850d161aac3448e4b048e01441a7803102360144011400f801215ac007800d0012001400e8b910552013c4b081db191a471200ec00d001246143448e4b004a0024002807918ba030c0308e450039009600491850d161aac3448e4b0d1a091c006800500a618ac018802300c232940618d031226312a011c2a9168e075a006c00d001215ac007c0051b150036004856b1f9e001403c80531c39002600480051ab500260078005000201e40048003002e00440578dbd152e281492f8dcd011a020c6e581d3013500260078009001a001403c802d1b7a021c078401d80120412007c00502460014007807b1b45003e002800d000e372403c8dbd1ab6014c007802d00da0da46e68ffb0192374200cc07b17ad005603d8df2802701ec6b4400d800a01e40068031002646ec6de91bd00a2006c06e4013801a001461d8007000a01e46de8dc91ab601ec6d1806d1b9a373c00c856504ba37442fd8ea701b61682006c005000e0004006800f1ab6004c92f8dcc802746f400d80c723760144098851f010e023404180231b96074c0ec8a0509ea2a5c0508f6322620cbc2f09030801f0014024400d815a00162bb800d002a111401680f3000a00240038001004a009c00e801b001e00a41e88d611416014c00980b9235100a60068007000a03cc00a802500f201840138445003a003c00d80c106a2000428f83c7013e3d54288802913ee011c0f88a7f1cb23fe41f3401d888a00248fd801d07a23a6a013cc971aba027c07e4025802a00340798005005a01442228056801b15dc07980050012001c0008025002a009c0068061171e46ac061809f07a23102006c031004a01dc248802b003618ac0868e5711f215bc3468699049a00340d68e81042e0be413982070d521ac2015d2590066047a013c02f22d6369400d90830dde010407e4015807a0012006c62b0c4a39e434686990cd60f040d681b703e207243528094800b15dc03d80bd0056009c00685691b56001401680530ad2185472691c7006a36da006c0270056001400080770d4e26046aa80d3088a005400691370dca00e453f806117720e3c08789f6804f001c8bd400580f60012009c0450a1d001602580010056001400a80131aaa30d45488027003600445e289ff006f04748014033806243c47568108804f014c01880010066018401f8bc5013e) (q (ReplayFast.packedGroup 3 0xc2b5800f23ae0134006800b0d463912006cc0b0019003e1338f990d2a1a5c72586ab22ea06ac0eb400d97be244c5eb4007801a0024002800701610036011800500f235fc03c800500460094703801d17ce003462e800f0002009c50c811d002a37cc1b48021030e0a047fe92cc8043008c002807900120094703802100c1005619d8014804f001c3854025801e00d2011c0230062003c00480050165008e00e800f001200140358bbd004603bc030807b1ad2489c02c8d8906d2024403986870d9a0e4c0d7834701ea2a1a011c06b0235007603c800500124704004800f001a0014000801d00c2008c01280310235) (ReplayFast.packedGroup 2 0x500060002002c00306e1000666980010009000e2bb8002800b15cc8c540038ad6343469e8cf5000301e400280092382001c00d801f00120014000800301824622001c56b00f637ea000c061000e004400d8017003e0024002800100060064009800f00f6284462580371549000e8cb801b003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32890 : (runProg 6 (evenMask 217) (s32890,get4 s32890 0) p32890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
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
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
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
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h83 h84 h85 h89 h100 h105 h110 h111 h114 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s32890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4226,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1164,(R Z6830 u89 89),Z1164,Z1164⟩,⟨(R u48 Z2047 48),Z7288,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3258 u111 111),Z7762,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z322,Z4530,Z322,Z322⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6972 u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2280 112),(R Z7410 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3465⟩,⟨⟨Z550,Z4777,Z550,Z550⟩,⟨(R u32 Z1581 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2748,(R (R Z7564 u82 82) u122 122),Z2748,Z2748⟩,Z3701⟩,⟨⟨Z747,(R (R Z6451 u85 85) u89 89),Z747,Z747⟩,⟨(R (R Z1894 u33 33) u53 53),Z7178,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2959,(R Z7662 u85 85),Z2959,Z2959⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4342,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u32 Z1221 32),(R Z6867 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,(R Z7328 u83 83),Z2144,Z2144⟩,⟨Z3321,(R Z7802 u105 105),Z3321,Z3321⟩⟩,⟨⟨Z380,Z4590,Z380,Z380⟩,⟨(R u96 (R u84 Z1457 84) 96),(R Z6990 u89 89),(R u96 (R u84 Z1457 84) 96),(R u96 (R u84 Z1457 84) 96)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u111 111),(R Z7443 u89 89),(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z2344 u105 105) u110 110) u111 111)⟩,Z3521⟩,⟨⟨Z599,Z4930,Z599,Z599⟩,⟨(R u32 Z1633 32),(R (R Z7107 u85 85) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2795,(R (R Z7590 u83 83) u105 105),Z2795,Z2795⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6601 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1948,(R (R Z7208 u82 82) u105 105),Z1948,Z1948⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7689 u89 89),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4406,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R Z6906 u89 89),Z1307,Z1307⟩,⟨Z2191,(R Z7349 u89 89),Z2191,Z2191⟩,⟨Z3372,(R Z7852 u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z437 65),Z4654,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7028 u122 122),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2406 48),(R (R Z7508 u82 82) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3616⟩,⟨⟨Z647,Z5226,Z647,Z647⟩,⟨Z1727,(R Z7124 u89 89),Z1727,Z1727⟩,⟨Z2862,(R Z7619 u83 83),Z2862,Z2862⟩,Z3831⟩,⟨⟨(R u84 (R (R Z1036 u82 82) u83 83) 84),Z6749,(R u84 (R (R Z1036 u82 82) u83 83) 84),(R u84 (R (R Z1036 u82 82) u83 83) 84)⟩,⟨Z1977,(R (R Z7235 u85 85) u122 122),Z1977,Z1977⟩,⟨Z3115,(R Z7708 u89 89),Z3115,Z3115⟩,Z4110⟩⟩,⟨⟨⟨Z263,Z4470,Z263,Z263⟩,⟨Z1368,Z6945,Z1368,Z1368⟩,⟨(R Z2240 u111 111),(R Z7378 u105 105),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3434⟩,⟨⟨(R Z506 u66 66),Z4718,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1556 96),Z7059,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2520 113),(R Z7529 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3654⟩,⟨⟨Z694,Z6061,Z694,Z694⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z7149 u122 122),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨Z2891,(R (R Z7639 u85 85) u89 89),Z2891,Z2891⟩,Z3878⟩,⟨⟨Z1119,(R (R Z6793 u82 82) u83 83),Z1119,Z1119⟩,⟨Z2016,Z7261,Z2016,Z2016⟩,⟨Z3193,(R (R Z7727 u89 89) u122 122),Z3193,Z3193⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4238,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1184,(R Z6834 u89 89),Z1184,Z1184⟩,⟨(R u112 Z2064 112),(R Z7296 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3262 u111 111),Z7771,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z335,Z4546,Z335,Z335⟩,⟨(R u32 Z1420 32),(R Z6977 u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R (R Z7423 u85 85) u89 89),Z2295,Z2295⟩,Z3491⟩,⟨⟨(R Z562 u67 67),Z4904,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1601 96),(R Z7091 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7570 u83 83) u85 85),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3715⟩,⟨⟨Z762,(R (R Z6505 u89 89) u105 105),Z762,Z762⟩,⟨(R Z1920 u69 69),Z7184,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z3002 57),(R (R Z7669 u85 85) u105 105),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4014⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4358,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u96 Z1236 96),(R Z6887 u82 82),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2151,(R Z7334 u85 85),Z2151,Z2151⟩,⟨Z3325,(R Z7826 u105 105),Z3325,Z3325⟩⟩,⟨⟨Z386,Z4606,Z386,Z386⟩,⟨Z1483,(R Z6998 u122 122),Z1483,Z1483⟩,⟨(R u48 Z2351 48),(R Z7461 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3540⟩,⟨⟨Z612,Z5146,Z612,Z612⟩,⟨(R u96 Z1644 96),(R (R Z7111 u85 85) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7596 u83 83),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3794⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6642 u105 105) u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1954,(R (R Z7216 u83 83) u89 89),Z1954,Z1954⟩,⟨Z3075,(R Z7693 u89 89),Z3075,Z3075⟩,Z4068⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4422,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1316,Z6913,Z1316,Z1316⟩,⟨Z2206,Z7353,Z2206,Z2206⟩,Z3388⟩,⟨⟨Z471,Z4670,Z471,Z471⟩,⟨(R u32 Z1522 32),(R Z7034 u122 122),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3620⟩,⟨⟨Z654,Z5261,Z654,Z654⟩,⟨(R (R Z1737 u33 33) u50 50),Z7129,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2867,(R (R Z7627 u83 83) u122 122),Z2867,Z2867⟩,Z3860⟩,⟨⟨Z1044,(R Z6753 u89 89),Z1044,Z1044⟩,⟨Z1990,(R Z7240 u89 89),Z1990,Z1990⟩,⟨Z3134,(R (R Z7712 u89 89) u105 105),Z3134,Z3134⟩,Z4130⟩⟩,⟨⟨⟨Z288,Z4486,Z288,Z288⟩,⟨Z1375,(R Z6951 u82 82),Z1375,Z1375⟩,⟨(R u48 Z2247 48),Z7384,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3445⟩,⟨⟨Z512,Z4733,Z512,Z512⟩,⟨(R u96 Z1560 96),Z7066,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R (R Z2650 u20 20) u50 50) u51 51),(R (R Z7536 u82 82) u122 122),(R (R (R Z2650 u20 20) u50 50) u51 51),(R (R (R Z2650 u20 20) u50 50) u51 51)⟩,Z3663⟩,⟨⟨Z703,Z6131,Z703,Z703⟩,⟨Z1821,Z7159,Z1821,Z1821⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z7645 u85 85) u105 105),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z3882⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6804 u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z2025 u111 111),Z7268,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z3208 u110 110),(R (R Z7731 u89 89) u122 122),(R Z3208 u110 110),(R Z3208 u110 110)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4314,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u85 85),(R Z6841 u105 105),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2076 112),(R (R Z7309 u82 82) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7780 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z4558 u100 100),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),(R Z6982 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,(R Z7435 u89 89),Z2313,Z2313⟩,Z3498⟩,⟨⟨Z567,Z4910,Z567,Z567⟩,⟨(R u96 Z1605 96),(R Z7098 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2776,(R (R Z7579 u83 83) u89 89),Z2776,Z2776⟩,Z3735⟩,⟨⟨(R Z772 u111 111),(R (R Z6522 u89 89) u122 122),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1930,(R Z7195 u105 105),Z1930,Z1930⟩,⟨Z3009,(R Z7676 u85 85),Z3009,Z3009⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4374,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u96 (R u84 Z1244 84) 96),Z6892,(R u96 (R u84 Z1244 84) 96),(R u96 (R u84 Z1244 84) 96)⟩,⟨Z2162,(R (R Z7340 u85 85) u122 122),Z2162,Z2162⟩,⟨Z3333,(R (R Z7831 u105 105) u122 122),Z3333,Z3333⟩⟩,⟨⟨Z395,Z4622,Z395,Z395⟩,⟨Z1488,Z7005,Z1488,Z1488⟩,⟨(R u48 Z2361 48),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3577⟩,⟨⟨Z618,Z5173,Z618,Z618⟩,⟨(R u96 Z1652 96),(R (R Z7115 u85 85) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2833,(R Z7604 u83 83),Z2833,Z2833⟩,Z3817⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6718 u83 83),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1963,(R Z7223 u83 83),Z1963,Z1963⟩,⟨Z3087,(R (R Z7698 u89 89) u105 105),Z3087,Z3087⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4438,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1327,Z6924,Z1327,Z1327⟩,⟨Z2214,Z7360,Z2214,Z2214⟩,Z3395⟩,⟨⟨(R Z483 u9 9),Z4686,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1532 32),Z7049,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2460 48),(R (R Z7518 u82 82) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3637⟩,⟨⟨(R Z665 u69 69),Z5492,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1765,(R Z7134 u122 122),Z1765,Z1765⟩,⟨Z2873,(R (R Z7631 u83 83) u122 122),Z2873,Z2873⟩,Z3864⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6762,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2002,(R Z7244 u89 89),Z2002,Z2002⟩,⟨(R Z3152 u121 121),(R (R Z7716 u89 89) u105 105),(R Z3152 u121 121),(R Z3152 u121 121)⟩,Z4146⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4498,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1380,(R (R Z6956 u82 82) u122 122),Z1380,Z1380⟩,⟨(R u48 Z2254 48),Z7394,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3454⟩,⟨⟨Z529,Z4740,Z529,Z529⟩,⟨(R u32 Z1573 32),(R Z7071 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R Z7543 u82 82) u122 122),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,Z3672⟩,⟨⟨(R Z719 u110 110),(R Z6205 u105 105),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1840,(R Z7167 u122 122),Z1840,Z1840⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7650 u85 85),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩,Z3886⟩,⟨⟨Z1148,(R Z6814 u83 83),Z1148,Z1148⟩,⟨Z2030,(R Z7274 u105 105),Z2030,Z2030⟩,⟨Z3232,(R Z7738 u122 122),Z3232,Z3232⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4330 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1209 32),(R Z6856 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u57 Z2089 57),(R Z7318 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7798 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z354,(R Z4574 u100 100),Z354,Z354⟩,⟨(R u96 (R u84 Z1450 84) 96),(R Z6986 u89 89),(R u96 (R u84 Z1450 84) 96),(R u96 (R u84 Z1450 84) 96)⟩,⟨Z2319,(R Z7439 u89 89),Z2319,Z2319⟩,Z3505⟩,⟨⟨Z590,Z4920,Z590,Z590⟩,⟨Z1624,(R Z7102 u83 83),Z1624,Z1624⟩,⟨(R Z2783 u114 114),(R (R (R Z7585 u83 83) u89 89) u122 122),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3758⟩,⟨⟨Z777,(R Z6541 u105 105),Z777,Z777⟩,⟨Z1941,(R (R Z7203 u82 82) u85 85),Z1941,Z1941⟩,⟨Z3032,(R Z7683 u85 85),Z3032,Z3032⟩,Z4046⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4390,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1258 57),Z6899,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7345 u89 89),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3351,(R Z7843 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z403,Z4638,Z403,Z403⟩,⟨Z1508,(R Z7017 u105 105),Z1508,Z1508⟩,⟨(R u48 Z2402 48),(R (R Z7499 u82 82) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3595⟩,⟨⟨Z634,Z5215,Z634,Z634⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7120 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2839 u115 115),(R (R Z7613 u83 83) u105 105),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3826⟩,⟨⟨(R (R (R Z960 u17 17) u20 20) u51 51),(R Z6735 u83 83),(R (R (R Z960 u17 17) u20 20) u51 51),(R (R (R Z960 u17 17) u20 20) u51 51)⟩,⟨(R Z1972 u110 110),(R (R Z7227 u85 85) u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3104 u122 122),(R Z7703 u89 89),(R Z3104 u122 122),(R Z3104 u122 122)⟩,Z4094⟩⟩,⟨⟨⟨Z257,Z4454,Z257,Z257⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R Z6932 u82 82),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨Z2235,Z7368,Z2235,Z2235⟩,Z3427⟩,⟨⟨Z497,Z4702,Z497,Z497⟩,⟨(R u96 Z1546 96),(R Z7054 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2481 112),(R (R Z7524 u82 82) u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3644⟩,⟨⟨Z671,Z5800,Z671,Z671⟩,⟨Z1783,Z7143,Z1783,Z1783⟩,⟨Z2882,(R (R Z7635 u85 85) u89 89),Z2882,Z2882⟩,Z3874⟩,⟨⟨Z1101,Z6771,Z1101,Z1101⟩,⟨Z2009,Z7252,Z2009,Z2009⟩,⟨Z3180,(R Z7721 u89 89),Z3180,Z3180⟩,Z4162⟩⟩,⟨⟨⟨Z308,(R Z4514 u100 100),Z308,Z308⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6961 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z7399 u82 82) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3460⟩,⟨⟨Z541,Z4771,Z541,Z541⟩,⟨(R u32 Z1577 32),Z7076,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2718 113),(R (R Z7558 u82 82) u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3683⟩,⟨⟨Z724,Z6315,Z724,Z724⟩,⟨Z1871,(R Z7174 u82 82),Z1871,Z1871⟩,⟨(R u57 Z2952 57),(R Z7656 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3982⟩,⟨⟨Z1155,(R Z6824 u85 85),Z1155,Z1155⟩,⟨(R u48 Z2039 48),(R Z7280 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3236,(R Z7750 u105 105),Z3236,Z3236⟩,(R Z4216 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4228,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1166,(R Z6831 u89 89),Z1166,Z1166⟩,⟨(R u48 Z2048 48),(R Z7290 u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3259,(R Z7763 u122 122),Z3259,Z3259⟩⟩,⟨⟨Z323,Z4534,Z323,Z323⟩,⟨Z1413,(R Z6973 u85 85),Z1413,Z1413⟩,⟨(R u112 Z2281 112),(R (R Z7412 u83 83) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3467⟩,⟨⟨Z557,Z4778,Z557,Z557⟩,⟨(R u32 Z1582 32),(R Z7087 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2749,(R (R (R Z7567 u83 83) u85 85) u89 89),Z2749,Z2749⟩,Z3703⟩,⟨⟨Z748,(R (R Z6452 u85 85) u89 89),Z748,Z748⟩,⟨(R (R Z1896 u33 33) u53 53),Z7179,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2962,(R Z7663 u85 85),Z2962,Z2962⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4346,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1229 96),(R Z6878 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2145,(R Z7330 u83 83),Z2145,Z2145⟩,⟨Z3322,(R Z7809 u122 122),Z3322,Z3322⟩⟩,⟨⟨Z382,Z4594,Z382,Z382⟩,⟨(R u96 Z1458 96),(R Z6991 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z7446 u105 105),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3524⟩,⟨⟨Z600,Z5091,Z600,Z600⟩,⟨(R u32 Z1634 32),(R Z7108 u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2796,(R Z7593 u83 83),Z2796,Z2796⟩,Z3763⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6603 u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1950,(R Z7210 u82 82),Z1950,Z1950⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7690 u89 89) u105 105),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4410,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1309,(R Z6910 u105 105),Z1309,Z1309⟩,⟨Z2203,(R (R Z7350 u89 89) u122 122),Z2203,Z2203⟩,Z3380⟩,⟨⟨(R u65 Z443 65),Z4658,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1519,Z7029,Z1519,Z1519⟩,⟨(R u48 Z2407 48),(R (R (R Z7509 u82 82) u85 85) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3617⟩,⟨⟨Z648,Z5228,Z648,Z648⟩,⟨Z1730,(R (R Z7125 u89 89) u122 122),Z1730,Z1730⟩,⟨Z2864,(R Z7621 u83 83),Z2864,Z2864⟩,Z3854⟩,⟨⟨(R u84 (R (R Z1037 u82 82) u83 83) 84),(R Z6750 u82 82),(R u84 (R (R Z1037 u82 82) u83 83) 84),(R u84 (R (R Z1037 u82 82) u83 83) 84)⟩,⟨Z1978,(R Z7236 u85 85),Z1978,Z1978⟩,⟨(R u57 Z3117 57),(R (R Z7709 u89 89) u122 122),(R u57 Z3117 57),(R u57 Z3117 57)⟩,Z4114⟩⟩,⟨⟨⟨Z267,(R Z4474 u100 100),Z267,Z267⟩,⟨Z1369,(R (R Z6948 u82 82) u89 89),Z1369,Z1369⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z7379 u105 105),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,Z3436⟩,⟨⟨(R Z507 u66 66),Z4722,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1557 96),Z7060,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R Z7531 u82 82),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,Z3656⟩,⟨⟨Z695,Z6111,Z695,Z695⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z7153 u105 105),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨Z2892,(R (R (R Z7640 u85 85) u89 89) u122 122),Z2892,Z2892⟩,Z3879⟩,⟨⟨Z1137,(R (R Z6795 u82 82) u89 89),Z1137,Z1137⟩,⟨Z2019,(R Z7262 u122 122),Z2019,Z2019⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7728 u89 89),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4242,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z6835 u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2065 112),(R Z7300 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7773 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z336,Z4550,Z336,Z336⟩,⟨(R u32 Z1425 32),(R Z6978 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2302,(R Z7425 u85 85),Z2302,Z2302⟩,Z3493⟩,⟨⟨(R Z563 u67 67),Z4906,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1602 96),(R (R Z7092 u82 82) u122 122),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z7571 u83 83) u85 85) u105 105),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3716⟩,⟨⟨Z764,(R (R Z6506 u89 89) u105 105),Z764,Z764⟩,⟨(R Z1922 u69 69),(R Z7185 u122 122),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z3003 57),(R (R (R Z7670 u85 85) u105 105) u122 122),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4362,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u96 (R u84 Z1238 84) 96),(R Z6888 u83 83),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2153,(R (R Z7336 u85 85) u105 105),Z2153,Z2153⟩,⟨Z3326,(R (R Z7827 u105 105) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z389,Z4610,Z389,Z389⟩,⟨Z1484,Z6999,Z1484,Z1484⟩,⟨(R u48 Z2352 48),(R (R Z7471 u105 105) u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3559⟩,⟨⟨Z614,Z5158,Z614,Z614⟩,⟨(R u96 Z1645 96),(R Z7112 u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2821,(R (R Z7598 u83 83) u105 105),Z2821,Z2821⟩,Z3799⟩,⟨⟨Z900,(R (R Z6644 u105 105) u122 122),Z900,Z900⟩,⟨Z1957,(R Z7217 u83 83),Z1957,Z1957⟩,⟨Z3077,(R (R Z7694 u89 89) u122 122),Z3077,Z3077⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4426,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,(R Z6914 u122 122),Z1317,Z1317⟩,⟨Z2207,(R Z7355 u105 105),Z2207,Z2207⟩,Z3392⟩,⟨⟨Z472,Z4674,Z472,Z472⟩,⟨(R u32 Z1523 32),(R Z7042 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3632⟩,⟨⟨Z656,Z5432,Z656,Z656⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R Z7130 u105 105),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨Z2869,(R Z7628 u83 83),Z2869,Z2869⟩,Z3861⟩,⟨⟨Z1045,Z6754,Z1045,Z1045⟩,⟨Z1993,(R (R Z7241 u89 89) u105 105),Z1993,Z1993⟩,⟨Z3135,(R (R Z7713 u89 89) u105 105),Z3135,Z3135⟩,Z4134⟩⟩,⟨⟨⟨Z289,Z4490,Z289,Z289⟩,⟨Z1376,(R (R Z6952 u82 82) u105 105),Z1376,Z1376⟩,⟨(R u48 Z2248 48),Z7390,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3446⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨(R u96 Z1561 96),(R Z7068 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R (R Z2651 u20 20) u50 50) u51 51),(R Z7537 u82 82),(R (R (R Z2651 u20 20) u50 50) u51 51),(R (R (R Z2651 u20 20) u50 50) u51 51)⟩,Z3665⟩,⟨⟨Z705,Z6155,Z705,Z705⟩,⟨Z1822,(R Z7160 u122 122),Z1822,Z1822⟩,⟨(R u57 (R u49 Z2902 49) 57),(R Z7647 u85 85),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩,Z3883⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z6807 u83 83) u89 89),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R Z2027 u111 111),(R Z7269 u122 122),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z3210 u110 110) u122 122),(R Z7732 u89 89),(R (R Z3210 u110 110) u122 122),(R (R Z3210 u110 110) u122 122)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z6843,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2079 u100 100),(R (R Z7313 u82 82) u105 105),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7787,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z4562 u100 100),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 (R u84 Z1444 84) 96),(R Z6983 u89 89),(R u96 (R u84 Z1444 84) 96),(R u96 (R u84 Z1444 84) 96)⟩,⟨Z2314,(R Z7436 u89 89),Z2314,Z2314⟩,Z3500⟩,⟨⟨Z586,Z4916,Z586,Z586⟩,⟨(R u96 Z1606 96),(R Z7099 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2780,(R (R Z7580 u83 83) u89 89),Z2780,Z2780⟩,Z3737⟩,⟨⟨(R Z773 u111 111),(R (R Z6524 u89 89) u122 122),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1931,(R Z7199 u122 122),Z1931,Z1931⟩,⟨(R u57 Z3012 57),(R Z7678 u85 85),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4034⟩⟩,⟨⟨⟨Z141,Z4378,Z141,Z141⟩,⟨(R u96 (R u84 Z1245 84) 96),Z6896,(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2177,(R Z7341 u85 85),Z2177,Z2177⟩,⟨Z3335,(R Z7832 u105 105),Z3335,Z3335⟩⟩,⟨⟨Z398,Z4626,Z398,Z398⟩,⟨Z1489,(R Z7006 u122 122),Z1489,Z1489⟩,⟨(R u48 Z2362 48),(R (R Z7493 u82 82) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3578⟩,⟨⟨Z621,Z5176,Z621,Z621⟩,⟨(R u96 Z1658 96),(R Z7117 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2834 u115 115),(R (R Z7605 u83 83) u105 105),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3821⟩,⟨⟨Z953,(R Z6720 u89 89),Z953,Z953⟩,⟨Z1966,(R (R Z7224 u83 83) u122 122),Z1966,Z1966⟩,⟨(R Z3100 u122 122),(R Z7700 u89 89),(R Z3100 u122 122),(R Z3100 u122 122)⟩,(R Z4082 u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4442,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1333,(R Z6925 u105 105),Z1333,Z1333⟩,⟨Z2223,(R Z7363 u105 105),Z2223,Z2223⟩,Z3397⟩,⟨⟨(R Z484 u9 9),Z4690,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1533 32),(R Z7050 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2464 48),(R (R (R Z7519 u82 82) u89 89) u122 122),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3639⟩,⟨⟨(R Z666 u69 69),Z5606,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1770,(R Z7138 u105 105),Z1770,Z1770⟩,⟨Z2876,(R Z7632 u83 83),Z2876,Z2876⟩,Z3866⟩,⟨⟨Z1095,(R Z6766 u83 83),Z1095,Z1095⟩,⟨Z2004,(R (R Z7245 u89 89) u122 122),Z2004,Z2004⟩,⟨(R Z3153 u121 121),(R (R Z7717 u89 89) u105 105),(R Z3153 u121 121),(R Z3153 u121 121)⟩,(R Z4150 u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4502,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1383,(R Z6957 u82 82),Z1383,Z1383⟩,⟨(R u48 Z2255 48),(R Z7395 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3455⟩,⟨⟨Z531,Z4751,Z531,Z531⟩,⟨(R u32 Z1574 32),Z7073,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2708 113),(R (R Z7548 u82 82) u105 105),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3674⟩,⟨⟨(R Z720 u110 110),(R Z6221 u122 122),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1842,Z7168,Z1842,Z1842⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7652 u85 85),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z3974⟩,⟨⟨Z1149,(R Z6816 u83 83),Z1149,Z1149⟩,⟨(R u48 Z2032 48),(R (R Z7275 u105 105) u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3233,(R Z7741 u105 105),Z3233,Z3233⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4334,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1210 32),(R Z6860 u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u57 Z2095 57),(R (R Z7321 u83 83) u89 89),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z7799 u105 105),Z3317,Z3317⟩⟩,⟨⟨Z377,(R Z4578 u100 100),Z377,Z377⟩,⟨(R u96 Z1451 96),(R Z6987 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2341,(R Z7440 u89 89),Z2341,Z2341⟩,Z3506⟩,⟨⟨Z591,Z4922,Z591,Z591⟩,⟨(R u32 Z1627 32),(R Z7103 u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2785 u114 114),(R (R Z7586 u83 83) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6557 u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1943,(R (R Z7204 u82 82) u89 89),Z1943,Z1943⟩,⟨Z3035,(R Z7684 u85 85),Z3035,Z3035⟩,Z4050⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4394,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u57 Z1261 57),(R Z6903 u82 82),(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R Z7346 u89 89) u105 105),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3352,(R Z7846 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z404,Z4642,Z404,Z404⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7020 u105 105),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2403 48),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3613⟩,⟨⟨(R Z640 u9 9),Z5216,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1712,(R (R Z7121 u89 89) u105 105),Z1712,Z1712⟩,⟨Z2840,(R (R Z7614 u83 83) u105 105),Z2840,Z2840⟩,Z3828⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6736 u85 85),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1974 u110 110),(R Z7228 u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3105,(R Z7704 u89 89),Z3105,Z3105⟩,Z4098⟩⟩,⟨⟨⟨Z258,Z4458,Z258,Z258⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R Z6934 u85 85),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R (R Z2236 u105 105) u111 111),Z7369,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,Z3428⟩,⟨⟨Z498,Z4706,Z498,Z498⟩,⟨(R u96 Z1547 96),(R Z7055 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z7526 u82 82),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3645⟩,⟨⟨Z676,Z5955,Z676,Z676⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z7145 u105 105),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2885,(R (R (R Z7636 u85 85) u89 89) u105 105),Z2885,Z2885⟩,Z3875⟩,⟨⟨Z1102,(R Z6772 u105 105),Z1102,Z1102⟩,⟨Z2010,Z7253,Z2010,Z2010⟩,⟨Z3181,(R Z7723 u89 89),Z3181,Z3181⟩,Z4166⟩⟩,⟨⟨⟨Z309,Z4518,Z309,Z309⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6966 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7400 u82 82) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3462⟩,⟨⟨Z544,Z4773,Z544,Z544⟩,⟨(R u32 Z1578 32),Z7078,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2719 113),(R Z7560 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3686⟩,⟨⟨Z735,(R Z6361 u82 82),Z735,Z735⟩,⟨Z1873,(R Z7175 u83 83),Z1873,Z1873⟩,⟨(R u57 Z2953 57),(R (R Z7657 u85 85) u122 122),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3984⟩,⟨⟨Z1159,(R Z6825 u85 85),Z1159,Z1159⟩,⟨(R u48 Z2041 48),Z7283,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3248,(R (R Z7751 u105 105) u122 122),Z3248,Z3248⟩,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4230,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1167,(R (R Z6832 u89 89) u105 105),Z1167,Z1167⟩,⟨(R u48 Z2050 48),(R Z7291 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3260 u111 111),Z7764,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z326,Z4538,Z326,Z326⟩,⟨(R u32 Z1414 32),(R Z6974 u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2287 112),(R (R Z7416 u83 83) u105 105),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3488⟩,⟨⟨(R Z559 u67 67),Z4779,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1599 96),(R Z7089 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2750,(R (R Z7568 u83 83) u85 85),Z2750,Z2750⟩,Z3706⟩,⟨⟨Z749,(R (R Z6481 u85 85) u122 122),Z749,Z749⟩,⟨(R (R Z1897 u33 33) u53 53),Z7180,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2965,(R (R Z7664 u85 85) u122 122),Z2965,Z2965⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4350,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 (R u84 Z1232 84) 96),Z6880,(R u96 (R u84 Z1232 84) 96),(R u96 (R u84 Z1232 84) 96)⟩,⟨Z2146,(R Z7331 u83 83),Z2146,Z2146⟩,⟨Z3323,(R (R Z7820 u105 105) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z383,Z4598,Z383,Z383⟩,⟨Z1466,(R Z6994 u105 105),Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R Z7454 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3525⟩,⟨⟨Z605,Z5098,Z605,Z605⟩,⟨(R u32 Z1642 32),(R Z7109 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2797,(R (R Z7594 u83 83) u122 122),Z2797,Z2797⟩,Z3764⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6613,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1951,(R Z7211 u82 82),Z1951,Z1951⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7691 u89 89),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4414,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1312,Z6911,Z1312,Z1312⟩,⟨Z2204,(R Z7351 u89 89),Z2204,Z2204⟩,Z3384⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4662,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u32 Z1520 32),Z7030,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2408 48),(R (R Z7510 u82 82) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3618⟩,⟨⟨Z650,(R Z5258 u100 100),Z650,Z650⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7126 u89 89),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2865,(R Z7623 u83 83),Z2865,Z2865⟩,Z3858⟩,⟨⟨(R u84 (R (R Z1038 u82 82) u83 83) 84),(R Z6751 u83 83),(R u84 (R (R Z1038 u82 82) u83 83) 84),(R u84 (R (R Z1038 u82 82) u83 83) 84)⟩,⟨Z1988,(R Z7238 u89 89),Z1988,Z1988⟩,⟨(R u57 Z3118 57),(R Z7710 u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4118⟩⟩,⟨⟨⟨Z272,Z4478,Z272,Z272⟩,⟨Z1371,(R Z6949 u82 82),Z1371,Z1371⟩,⟨Z2242,(R (R Z7380 u105 105) u122 122),Z2242,Z2242⟩,Z3437⟩,⟨⟨(R Z509 u66 66),Z4726,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1558 96),(R Z7061 u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2628,(R Z7534 u82 82),Z2628,Z2628⟩,Z3660⟩,⟨⟨Z697,(R Z6115 u82 82),Z697,Z697⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R Z7154 u105 105),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R (R Z7641 u85 85) u89 89),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z3880⟩,⟨⟨Z1141,(R Z6802 u82 82),Z1141,Z1141⟩,⟨Z2022,Z7263,Z2022,Z2022⟩,⟨(R Z3206 u122 122),(R Z7729 u89 89),(R Z3206 u122 122),(R Z3206 u122 122)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1196 u83 83) u85 85),(R (R Z6836 u89 89) u122 122),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2070 112),Z7302,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7778 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z346,(R Z4554 u100 100),Z346,Z346⟩,⟨(R u32 Z1426 32),(R Z6980 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2304,(R (R Z7427 u85 85) u105 105),Z2304,Z2304⟩,Z3495⟩,⟨⟨(R Z564 u67 67),Z4907,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1603 96),(R (R Z7096 u83 83) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2774,(R (R (R Z7575 u83 83) u85 85) u122 122),Z2774,Z2774⟩,Z3719⟩,⟨⟨Z767,(R (R Z6507 u89 89) u105 105),Z767,Z767⟩,⟨(R Z1923 u69 69),Z7186,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3005,(R (R Z7671 u85 85) u105 105),Z3005,Z3005⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4366,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u96 Z1241 96),(R Z6889 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2156,(R Z7338 u85 85),Z2156,Z2156⟩,⟨Z3327,(R Z7828 u105 105),Z3327,Z3327⟩⟩,⟨⟨Z391,Z4614,Z391,Z391⟩,⟨Z1485,Z7000,Z1485,Z1485⟩,⟨(R u48 Z2359 48),Z7482,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3560⟩,⟨⟨Z616,Z5160,Z616,Z616⟩,⟨(R u96 Z1648 96),(R Z7113 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2822,(R Z7601 u83 83),Z2822,Z2822⟩,Z3813⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u50 50),Z6714,(R (R (R Z906 u17 17) u20 20) u50 50),(R (R (R Z906 u17 17) u20 20) u50 50)⟩,⟨Z1960,(R Z7218 u83 83),Z1960,Z1960⟩,⟨Z3078,(R Z7695 u89 89),Z3078,Z3078⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4430 u100 100),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1321,Z6915,Z1321,Z1321⟩,⟨Z2209,Z7356,Z2209,Z2209⟩,Z3393⟩,⟨⟨Z475,Z4678,Z475,Z475⟩,⟨(R u32 Z1530 32),Z7043,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2456 48),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3633⟩,⟨⟨Z657,Z5436,Z657,Z657⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z7132,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨Z2870,(R Z7629 u83 83),Z2870,Z2870⟩,Z3862⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6757 u105 105),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1996,(R Z7242 u89 89),Z1996,Z1996⟩,⟨Z3141,(R (R Z7714 u89 89) u105 105),Z3141,Z3141⟩,Z4138⟩⟩,⟨⟨⟨Z293,Z4492,Z293,Z293⟩,⟨Z1377,(R Z6954 u82 82),Z1377,Z1377⟩,⟨(R u48 Z2249 48),(R Z7392 u122 122),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3451⟩,⟨⟨Z519,Z4736,Z519,Z519⟩,⟨Z1570,(R Z7069 u83 83),Z1570,Z1570⟩,⟨(R (R (R Z2652 u20 20) u50 50) u51 51),(R Z7541 u82 82),(R (R (R Z2652 u20 20) u50 50) u51 51),(R (R (R Z2652 u20 20) u50 50) u51 51)⟩,Z3668⟩,⟨⟨Z714,(R Z6159 u122 122),Z714,Z714⟩,⟨Z1828,Z7161,Z1828,Z1828⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7648 u85 85),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z3884⟩,⟨⟨(R Z1145 u85 85),(R Z6809 u83 83),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2028 u111 111),Z7270,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3211,(R Z7734 u105 105),Z3211,Z3211⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4322,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1201,(R Z6845 u122 122),Z1201,Z1201⟩,⟨Z2084,(R Z7314 u82 82),Z2084,Z2084⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7789,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z4566 u100 100),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),(R Z6984 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,(R (R Z7437 u89 89) u105 105),Z2315,Z2315⟩,Z3501⟩,⟨⟨Z587,Z4918,Z587,Z587⟩,⟨(R u96 Z1607 96),(R (R Z7100 u83 83) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2781 u114 114),(R (R (R Z7581 u83 83) u89 89) u105 105),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3739⟩,⟨⟨(R Z774 u111 111),(R Z6525 u89 89),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1934,Z7200,Z1934,Z1934⟩,⟨Z3018,(R Z7681 u85 85),Z3018,Z3018⟩,Z4038⟩⟩,⟨⟨⟨Z150,(R Z4382 u100 100),Z150,Z150⟩,⟨(R u96 Z1247 96),Z6897,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),(R Z7343 u89 89),(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨Z3337,(R Z7837 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z400,Z4630,Z400,Z400⟩,⟨Z1490,(R Z7009 u105 105),Z1490,Z1490⟩,⟨(R u48 Z2363 48),(R (R Z7497 u82 82) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3589⟩,⟨⟨Z622,(R Z5212 u100 100),Z622,Z622⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7118 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2835 u115 115),(R Z7608 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3823⟩,⟨⟨(R (R (R Z958 u17 17) u20 20) u51 51),Z6726,(R (R (R Z958 u17 17) u20 20) u51 51),(R (R (R Z958 u17 17) u20 20) u51 51)⟩,⟨Z1969,(R Z7225 u83 83),Z1969,Z1969⟩,⟨(R Z3101 u122 122),(R Z7701 u89 89),(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z4086⟩⟩,⟨⟨⟨Z247,Z4446,Z247,Z247⟩,⟨(R (R Z1354 u82 82) u89 89),Z6927,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2224,Z7364,Z2224,Z2224⟩,Z3417⟩,⟨⟨Z486,Z4694,Z486,Z486⟩,⟨(R u32 Z1534 32),Z7051,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2467 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3641⟩,⟨⟨(R Z669 u69 69),Z5636,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1772,Z7139,Z1772,Z1772⟩,⟨Z2878,(R (R Z7633 u85 85) u89 89),Z2878,Z2878⟩,Z3868⟩,⟨⟨Z1096,(R Z6768 u89 89),Z1096,Z1096⟩,⟨Z2006,(R Z7246 u89 89),Z2006,Z2006⟩,⟨(R Z3156 u121 121),(R Z7719 u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩,Z4154⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4506,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1396,(R Z6958 u82 82),Z1396,Z1396⟩,⟨(R u48 Z2259 48),(R Z7396 u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3456⟩,⟨⟨(R Z533 u9 9),Z4769,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1575 32),Z7074,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2712 113),(R (R (R Z7549 u82 82) u105 105) u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3675⟩,⟨⟨(R Z721 u110 110),Z6253,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1843,Z7169,Z1843,Z1843⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7653 u85 85) u105 105),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z3976⟩,⟨⟨Z1151,(R Z6817 u83 83),Z1151,Z1151⟩,⟨(R u48 Z2035 48),(R Z7276 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3234,(R Z7745 u122 122),Z3234,Z3234⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4336,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1215 32),(R Z6865 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7323 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3319,(R (R Z7800 u105 105) u122 122),Z3319,Z3319⟩⟩,⟨⟨Z378,(R Z4582 u100 100),Z378,Z378⟩,⟨(R u96 Z1452 96),(R Z6988 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R Z7441 u89 89) u122 122),(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R Z2342 u105 105) u110 110) u111 111)⟩,Z3517⟩,⟨⟨Z593,Z4923,Z593,Z593⟩,⟨(R u32 Z1629 32),(R (R Z7104 u83 83) u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2786 u114 114),(R (R Z7587 u83 83) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6561,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1945,(R Z7205 u82 82),Z1945,Z1945⟩,⟨Z3044,(R (R Z7685 u85 85) u122 122),Z3044,Z3044⟩,Z4052⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4398,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u57 Z1267 57),(R Z6904 u83 83),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7347 u89 89),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3357,(R Z7850 u122 122),Z3357,Z3357⟩⟩,⟨⟨Z405,Z4646,Z405,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),Z7025,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2404 48),(R (R Z7503 u82 82) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3614⟩,⟨⟨(R Z644 u9 9),Z5217,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1723,(R Z7122 u89 89),Z1723,Z1723⟩,⟨Z2841,(R (R (R Z7615 u83 83) u105 105) u122 122),Z2841,Z2841⟩,Z3829⟩,⟨⟨(R u84 Z1034 84),Z6743,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1975 u110 110),(R (R Z7231 u85 85) u105 105),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3108,(R (R Z7705 u89 89) u105 105),Z3108,Z3108⟩,Z4102⟩⟩,⟨⟨⟨Z261,Z4462,Z261,Z261⟩,⟨Z1360,(R Z6935 u89 89),Z1360,Z1360⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z7370 u105 105),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3432⟩,⟨⟨Z501,Z4710,Z501,Z501⟩,⟨(R u96 Z1548 96),(R Z7056 u85 85),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2516 113),(R Z7527 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩,⟨⟨Z692,Z6035,Z692,Z692⟩,⟨(R (R Z1789 u33 33) u51 51),Z7147,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2887,(R (R Z7637 u85 85) u89 89),Z2887,Z2887⟩,Z3876⟩,⟨⟨Z1105,Z6775,Z1105,Z1105⟩,⟨Z2013,(R Z7254 u122 122),Z2013,Z2013⟩,⟨Z3182,(R (R Z7724 u89 89) u122 122),Z3182,Z3182⟩,Z4170⟩⟩,⟨⟨⟨Z310,Z4522,Z310,Z310⟩,⟨(R Z1409 u89 89),(R Z6967 u83 83),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2274 112),(R Z7406 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3463⟩,⟨⟨Z545,(R Z4774 u100 100),Z545,Z545⟩,⟨(R u32 Z1579 32),(R (R Z7082 u82 82) u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2724 113),(R (R Z7561 u82 82) u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3688⟩,⟨⟨Z745,(R (R Z6449 u85 85) u89 89),Z745,Z745⟩,⟨Z1875,(R Z7176 u85 85),Z1875,Z1875⟩,⟨(R u57 Z2956 57),(R Z7659 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3990⟩,⟨⟨Z1160,(R Z6827 u85 85),Z1160,Z1160⟩,⟨(R u48 Z2044 48),(R Z7284 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3250,(R Z7752 u105 105),Z3250,Z3250⟩,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1172,(R Z6833 u89 89),Z1172,Z1172⟩,⟨(R u112 Z2058 112),(R Z7294 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3261 u111 111),(R Z7769 u105 105),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z334,Z4542,Z334,Z334⟩,⟨(R u32 Z1419 32),(R (R Z6975 u85 85) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2292 u100 100),(R Z7421 u83 83),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3489⟩,⟨⟨(R Z560 u67 67),Z4782,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1600 96),(R Z7090 u82 82),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2754,(R (R Z7569 u83 83) u85 85),Z2754,Z2754⟩,Z3708⟩,⟨⟨Z761,(R Z6493 u89 89),Z761,Z761⟩,⟨Z1899,(R Z7181 u105 105),Z1899,Z1899⟩,⟨Z2999,(R (R Z7668 u85 85) u105 105),Z2999,Z2999⟩,(R Z4010 u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4354,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u96 Z1235 96),Z6884,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2150,(R (R Z7332 u85 85) u89 89),Z2150,Z2150⟩,⟨Z3324,(R (R Z7824 u105 105) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z385,Z4602,Z385,Z385⟩,⟨Z1471,Z6996,Z1471,Z1471⟩,⟨(R u48 Z2350 48),Z7460,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3531⟩,⟨⟨Z606,Z5100,Z606,Z606⟩,⟨(R u96 Z1643 96),(R Z7110 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2807,(R Z7595 u83 83),Z2807,Z2807⟩,Z3793⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6641 u105 105) u122 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1953,(R (R Z7212 u82 82) u122 122),Z1953,Z1953⟩,⟨Z3054,(R Z7692 u89 89),Z3054,Z3054⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4418,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1315,Z6912,Z1315,Z1315⟩,⟨Z2205,(R Z7352 u89 89),Z2205,Z2205⟩,Z3385⟩,⟨⟨Z459,Z4666,Z459,Z459⟩,⟨(R u32 Z1521 32),Z7032,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2409 48),(R (R Z7511 u82 82) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3619⟩,⟨⟨Z651,Z5259,Z651,Z651⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7127 u89 89),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2866,(R (R Z7624 u83 83) u122 122),Z2866,Z2866⟩,Z3859⟩,⟨⟨(R u84 (R (R Z1039 u82 82) u83 83) 84),(R Z6752 u85 85),(R u84 (R (R Z1039 u82 82) u83 83) 84),(R u84 (R (R Z1039 u82 82) u83 83) 84)⟩,⟨Z1989,(R Z7239 u89 89),Z1989,Z1989⟩,⟨Z3121,(R Z7711 u89 89),Z3121,Z3121⟩,Z4122⟩⟩,⟨⟨⟨Z287,Z4482,Z287,Z287⟩,⟨Z1374,(R Z6950 u82 82),Z1374,Z1374⟩,⟨(R u48 Z2243 48),(R Z7381 u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3439⟩,⟨⟨(R Z510 u66 66),Z4730,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1559 96),Z7064,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2645,(R Z7535 u82 82),Z2645,Z2645⟩,Z3661⟩,⟨⟨Z702,(R Z6127 u89 89),Z702,Z702⟩,⟨Z1820,(R (R Z7155 u105 105) u122 122),Z1820,Z1820⟩,⟨(R u57 (R u49 Z2898 49) 57),(R (R Z7642 u85 85) u89 89),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z3881⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6803 u82 82) u122 122),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2024 u111 111),(R Z7265 u105 105),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7730 u89 89) u122 122),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4250,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1197 u83 83) u85 85),(R Z6837 u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z7305,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7779 u105 105) u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z4556 u100 100),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),(R Z6981 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R Z7429 u85 85),Z2312,Z2312⟩,Z3496⟩,⟨⟨Z565,Z4908,Z565,Z565⟩,⟨(R u96 Z1604 96),(R Z7097 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2775,(R (R Z7578 u83 83) u89 89),Z2775,Z2775⟩,Z3733⟩,⟨⟨Z771,(R (R Z6508 u89 89) u105 105),Z771,Z771⟩,⟨Z1924,(R Z7191 u89 89),Z1924,Z1924⟩,⟨Z3006,(R Z7674 u85 85),Z3006,Z3006⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4370,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 Z1242 96),(R Z6890 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2159,(R Z7339 u85 85),Z2159,Z2159⟩,⟨Z3328,(R (R Z7830 u105 105) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z392,Z4618,Z392,Z392⟩,⟨Z1486,Z7004,Z1486,Z1486⟩,⟨(R u48 Z2360 48),(R Z7486 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3564⟩,⟨⟨Z617,Z5163,Z617,Z617⟩,⟨(R u96 Z1649 96),(R Z7114 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2823,(R Z7603 u83 83),Z2823,Z2823⟩,Z3816⟩,⟨⟨(R (R (R Z907 u17 17) u20 20) u50 50),(R Z6717 u82 82),(R (R (R Z907 u17 17) u20 20) u50 50),(R (R (R Z907 u17 17) u20 20) u50 50)⟩,⟨Z1962,(R (R Z7220 u83 83) u105 105),Z1962,Z1962⟩,⟨Z3086,(R Z7697 u89 89),Z3086,Z3086⟩,Z4078⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4434,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1324,(R Z6921 u89 89),Z1324,Z1324⟩,⟨Z2212,(R Z7359 u122 122),Z2212,Z2212⟩,Z3394⟩,⟨⟨Z478,Z4682,Z478,Z478⟩,⟨(R u32 Z1531 32),(R Z7046 u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2458 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3635⟩,⟨⟨Z660,Z5441,Z660,Z660⟩,⟨(R (R Z1763 u66 66) u114 114),Z7133,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2872,(R (R Z7630 u83 83) u122 122),Z2872,Z2872⟩,Z3863⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6761 u122 122),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1999,(R Z7243 u89 89),Z1999,Z1999⟩,⟨Z3147,(R (R (R Z7715 u89 89) u105 105) u122 122),Z3147,Z3147⟩,Z4142⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4494,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1378,(R Z6955 u82 82),Z1378,Z1378⟩,⟨(R u48 Z2253 48),Z7393,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3452⟩,⟨⟨Z522,Z4737,Z522,Z522⟩,⟨Z1572,(R Z7070 u85 85),Z1572,Z1572⟩,⟨(R u84 Z2672 84),(R Z7542 u82 82),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3670⟩,⟨⟨Z718,Z6193,Z718,Z718⟩,⟨Z1834,Z7163,Z1834,Z1834⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R Z7649 u85 85) u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z3885⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R Z6813 u83 83),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R Z2029 u111 111),(R Z7273 u105 105),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3223,Z7735,Z3223,Z3223⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1203 32),Z6852,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u57 Z2086 57),(R (R Z7317 u82 82) u122 122),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7792,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z353,(R Z4570 u100 100),Z353,Z353⟩,⟨(R u96 Z1446 96),(R (R Z6985 u89 89) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2318,(R Z7438 u89 89),Z2318,Z2318⟩,Z3503⟩,⟨⟨Z588,Z4919,Z588,Z588⟩,⟨(R u96 Z1608 96),(R Z7101 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2782 u114 114),(R (R Z7584 u83 83) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3756⟩,⟨⟨(R Z775 u111 111),Z6533,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1936,(R (R Z7202 u82 82) u83 83),Z1936,Z1936⟩,⟨Z3031,(R (R Z7682 u85 85) u122 122),Z3031,Z3031⟩,Z4042⟩⟩,⟨⟨⟨Z159,Z4386,Z159,Z159⟩,⟨Z1255,(R Z6898 u122 122),Z1255,Z1255⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),(R Z7344 u89 89),(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨Z3339,Z7838,Z3339,Z3339⟩⟩,⟨⟨Z401,Z4634,Z401,Z401⟩,⟨Z1502,Z7011,Z1502,Z1502⟩,⟨(R u48 Z2364 48),(R (R (R Z7498 u82 82) u83 83) u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3591⟩,⟨⟨Z628,Z5213,Z628,Z628⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7119 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2836 u115 115),(R (R Z7609 u83 83) u122 122),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3825⟩,⟨⟨(R (R (R Z959 u17 17) u20 20) u51 51),Z6729,(R (R (R Z959 u17 17) u20 20) u51 51),(R (R (R Z959 u17 17) u20 20) u51 51)⟩,⟨(R Z1971 u110 110),(R Z7226 u83 83),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3103,(R (R Z7702 u89 89) u122 122),Z3103,Z3103⟩,Z4090⟩⟩,⟨⟨⟨Z249,Z4450,Z249,Z249⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z6930,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2225,(R Z7367 u122 122),Z2225,Z2225⟩,Z3420⟩,⟨⟨Z489,Z4698,Z489,Z489⟩,⟨(R u32 Z1535 32),Z7053,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2471 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3642⟩,⟨⟨(R Z670 u69 69),Z5797,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1774,Z7141,Z1774,Z1774⟩,⟨Z2879,(R (R Z7634 u85 85) u89 89),Z2879,Z2879⟩,Z3873⟩,⟨⟨Z1100,Z6770,Z1100,Z1100⟩,⟨Z2007,(R Z7250 u105 105),Z2007,Z2007⟩,⟨(R Z3157 u121 121),(R (R Z7720 u89 89) u122 122),(R Z3157 u121 121),(R Z3157 u121 121)⟩,Z4158⟩⟩,⟨⟨⟨Z300,Z4510,Z300,Z300⟩,⟨Z1405,(R (R Z6960 u83 83) u89 89),Z1405,Z1405⟩,⟨(R u48 Z2260 48),Z7397,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3458⟩,⟨⟨(R Z538 u9 9),Z4770,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1576 32),(R Z7075 u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2713 113),(R Z7557 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3680⟩,⟨⟨(R Z723 u110 110),Z6285,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1844,(R Z7170 u122 122),Z1844,Z1844⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7655 u85 85),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z3978⟩,⟨⟨Z1154,(R (R Z6818 u85 85) u89 89),Z1154,Z1154⟩,⟨(R u48 Z2038 48),Z7279,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3235,(R Z7749 u105 105),Z3235,Z3235⟩,(R Z4214 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4338,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1216 32),(R (R Z6866 u105 105) u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R (R Z7325 u83 83) u105 105),Z2136,Z2136⟩,⟨Z3320,(R Z7801 u105 105),Z3320,Z3320⟩⟩,⟨⟨Z379,(R Z4586 u100 100),Z379,Z379⟩,⟨(R u96 (R u84 Z1456 84) 96),(R (R Z6989 u89 89) u122 122),(R u96 (R u84 Z1456 84) 96),(R u96 (R u84 Z1456 84) 96)⟩,⟨(R (R (R Z2343 u105 105) u110 110) u111 111),(R Z7442 u89 89),(R (R (R Z2343 u105 105) u110 110) u111 111),(R (R (R Z2343 u105 105) u110 110) u111 111)⟩,Z3519⟩,⟨⟨Z595,Z4926,Z595,Z595⟩,⟨(R u32 Z1630 32),(R Z7105 u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2787,(R Z7589 u83 83),Z2787,Z2787⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6593,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1946,(R Z7206 u82 82),Z1946,Z1946⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7688 u89 89),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z4054⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4402,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6905 u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2189,(R Z7348 u89 89),Z2189,Z2189⟩,⟨Z3359,Z7851,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z434 65),Z4650,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1517 u85 85) u89 89),Z7027,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2405 48),(R (R (R Z7505 u82 82) u85 85) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3615⟩,⟨⟨Z645,(R Z5225 u100 100),Z645,Z645⟩,⟨Z1725,(R Z7123 u89 89),Z1725,Z1725⟩,⟨Z2861,(R (R Z7616 u83 83) u105 105),Z2861,Z2861⟩,Z3830⟩,⟨⟨(R u84 Z1035 84),Z6744,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1976 u110 110),(R Z7234 u85 85),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3109,(R Z7707 u89 89),Z3109,Z3109⟩,Z4106⟩⟩,⟨⟨⟨Z262,Z4466,Z262,Z262⟩,⟨Z1362,Z6941,Z1362,Z1362⟩,⟨(R (R Z2238 u105 105) u111 111),Z7375,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,Z3433⟩,⟨⟨Z504,Z4714,Z504,Z504⟩,⟨(R u96 Z1549 96),(R Z7057 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2517 113),(R (R Z7528 u82 82) u122 122),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩,⟨⟨Z693,(R Z6059 u89 89),Z693,Z693⟩,⟨(R (R Z1791 u33 33) u51 51),Z7148,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2890,(R (R Z7638 u85 85) u89 89),Z2890,Z2890⟩,Z3877⟩,⟨⟨Z1114,Z6777,Z1114,Z1114⟩,⟨Z2015,(R Z7258 u105 105),Z2015,Z2015⟩,⟨Z3184,(R Z7726 u89 89),Z3184,Z3184⟩,Z4174⟩⟩,⟨⟨⟨Z320,Z4526,Z320,Z320⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6971 u85 85) u89 89),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z7408 u82 82) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3464⟩,⟨⟨Z548,Z4775,Z548,Z548⟩,⟨(R u32 Z1580 32),(R (R Z7083 u82 82) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2734,(R Z7562 u82 82),Z2734,Z2734⟩,Z3699⟩,⟨⟨Z746,(R (R Z6450 u85 85) u89 89),Z746,Z746⟩,⟨(R Z1893 u33 33),(R Z7177 u89 89),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2958,(R (R Z7660 u85 85) u105 105),Z2958,Z2958⟩,Z3994⟩,⟨⟨Z1161,(R Z6829 u89 89),Z1161,Z1161⟩,⟨(R u48 Z2045 48),(R Z7287 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3252,Z7761,Z3252,Z3252⟩,Z4222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32890 ok32890)
